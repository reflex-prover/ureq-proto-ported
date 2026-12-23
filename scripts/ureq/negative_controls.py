#!/usr/bin/env python3
"""Mutate copies of the case. A compiler error, timeout or failed baseline never counts.

With --evidence FILE, also write each change and Verus's whole output to FILE."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from wrong_ports import CASES as WRONG_PORTS

CASE = Path(__file__).resolve().parents[2]
# The reflex checkout this repository is mounted in (scripts/ureq/reflex.sh).
REFLEX = Path(os.environ.get("REFLEX_ROOT") or subprocess.run(
    ["git", "-C", str(CASE), "rev-parse", "--show-superproject-working-tree"],
    text=True, stdout=subprocess.PIPE, check=True).stdout.strip() or "/nonexistent")
MOUNT = "cases/ureq-proto-ported"
VERUS = os.environ.get("VERUS_BIN", "verus")
P = "ports/ureq/"
# (label, edits, the clauses it must break and nothing else). An edit is (path under src/, old, new).
# An empty list of clauses is a control that must verify.
FALSE = "        proof { assert(false); }\n"
C = P + "client/"
X = P + "exec_bridge.rs"
# Changes to a view break its users in other modules, so the whole case is verified.
WHOLE = ("Connection is viewed as a field no rule reads", "HTTP/1.0 is viewed as HTTP/1.1", "a status under 100 is a response",
         "2-high-1xx: a 1xx above 103 is given as the final response, and is_informational says less",
         "host-one-head: HeadParser promises that all heads are the same, so nothing after a 100 needs a look")
GIVE_UP = "            self.inner.close_reason.push(CloseReason::Not100Continue);\n"
END = "        if !self.can_proceed() {\n            return None;\n        }\n\n"
CASES = [
    # ---- what is written, taken and told is what the log records (guide section 11) ----
    ("a request head goes out with no record", [
        (C + "sendreq.rs", "            self.inner.journal.tick(Ghost(Event::Request(self.inner.request@)));\n", "")], [(C + "sendreq.rs", 'self.inner.sending(), output@.len() == old(output)@.len(),')]),
    ("request body octets go out with no record", [
        (P + "coupling.rs", "            self.output.borrow_mut().cross(seq![Msg::Out(bytes@)]);\n", "")],
        [(P + "coupling.rs", "ensures self.did(*old(self), Event::Write(bytes@)),")]),
    ("content is recorded as other octets than the caller got", [
        (P + "coupling.rs", "cross(seq![Msg::Data(data@)]);", "cross(seq![Msg::Data(bytes@)]);")],
        [(P + "coupling.rs", "self.did(*old(self), Event::Body(bytes@)),")]),
    ("a verdict is given without its guard", [
        (C + "recvbody.rs", "report(self.inner.close_reason.is_empty())", "report(true)")], [(C + "recvbody.rs", 'self.inner.journal.report(true);')]),
    ("a verdict is given before the body has ended", [
        (C + "recvbody.rs", END, "")], [(C + "recvbody.rs", 'can_end(self.inner);')]),
    # ---- clause 1: the content is the body, in order and within its bounds ----
    ("a sized body is read past its length", [
        (P + "body.rs", "src.len().min(dst.len()).min(left_usize)", "src.len().min(dst.len())")], [(P + "body.rs", '*left -= to_read as u64;')]),
    ("a sized body is copied from the wrong place", [
        (P + "body.rs", "        dst[..to_read].copy_from_slice(&src[..to_read]);\n\n        *left -= to_read as u64;",
         "        dst[..to_read].copy_from_slice(&src[src.len() - to_read..]);\n\n        *left -= to_read as u64;")], [(P + "body.rs", 'assert(src@.take(to_read as int) =~= dst@.take(to_read as int));')]),
    ("the end of a chunk's data is not checked", [
        (P + "chunk.rs", "        if i > 0 {\n            return Err(Error::ChunkExpectedCrLf);\n        }\n\n        pos.index_in += 2;",
         "        pos.index_in += i + 2;")], [(P + "chunk.rs", 'crlf_step(src@.take(2));')]),
    ("a chunked body ends at its last chunk, its trailer left behind", [
        (P + "chunk.rs", "            Self::Ending\n        } else {\n            Self::Chunk(len)", "            Self::Ended\n        } else {\n            Self::Chunk(len)")], [(P + "chunk.rs", 'i + 2, At::Size, self.at());')]),
    ("a response to HEAD is given a body", [
        (P + "body.rs", "let body_allowed = response_body_allowed(method, status_code);", "let body_allowed = true;")], [(P + "body.rs", 'framed(method@, force_recv,')]),
    ("the octets behind the head are dropped", [
        (C + "recvresp.rs", "        Ok((input_used, Some(response)))\n    }", "        Ok((input.len(), Some(response)))\n    }")], [(C + "recvresp.rs", 'r matches Ok(p) ==> p.0 <= input@.len() && (p.1 is None == self.')]),
    ("a read error is reported as the end of the input", [
        (C + "recvbody.rs", "        let (i, o) = r?;\n", "        let (i, o) = match r { Ok(n) => n, Err(_) => (input.len(), 0) };\n")], [(C + "recvbody.rs", 'may_read(before, rbm, input@.take(i as int), output@.take(o as int));')]),
    ("a cut head is given to a caller that did not allow it", [
        (C + "recvresp.rs", "                if !allow_partial_redirect {\n                    return Ok(None);\n                }\n", "")],
        [(C + "recvresp.rs", "r matches Ok(Some(p)) ==> p.0 <= input@.len() && {")]),
    ("a body is forced that the caller did not ask for, and the contract says so", [
        (C + "sendbody.rs", "        Some(Call::wrap(self.inner))\n", "        let mut c: Call<RecvResponse> = Call::wrap(self.inner);\n        c.force_recv_body();\n        Some(c)\n"),
        (C + "sendbody.rs", "c.inner.journal.did(self.inner.journal, Event::Sent)\n                && c.inner == (Inner { journal: c.inner.journal, ..self.inner }),", "(exists|m: crate::ports::ureq::coupling::Journal| #[trigger] m.did(self.inner.journal, Event::Sent) && c.inner.journal.did(m, Event::Force))\n                && c.inner == (Inner { journal: c.inner.journal, force_recv_body: true, ..self.inner }),")],
        [(P + "published.rs", 'r matches Some(c) ==> c.inner.receiving() && c.inner.state.reade'), (X, 'coupled(r, *o, g, whole, q, extra),')]),
    # ---- clause 2: a 1xx is never final ----
    ("103 is given to the caller as the response", [
        (C + "recvresp.rs", "} else if status.is_informational() {", "} else if status == StatusCode::CONTINUE {")], [(C + "recvresp.rs", 'self.take_response(&input[..input_used], &response, Ghost(old(se')]),
    ("101 is dropped", [
        (C + "recvresp.rs", "        } else if status == StatusCode::SWITCHING_PROTOCOLS {\n",
         "        } else if status == StatusCode::SWITCHING_PROTOCOLS {\n            self.inner.journal.drop_interim(&input[..input_used], Ghost(response@));\n            return Ok((input_used, None));\n        } else if status == StatusCode::CONTINUE {\n")], [(C + "recvresp.rs", 'self.inner.journal.drop_interim(&input[..input_used], Ghost(response@));')]),
    ("an interim head is taken and not reported", [
        (C + "await100.rs", "        Ok(used)\n", "        Ok(0)\n")], [(C + "await100.rs", 'r matches Ok(n) ==> n <= input@.len() && if n > 0 {')]),
    # ---- clause 3: a connection is reusable only when the rules allow it ----
    ("the server's close is ignored", [
        (C + "recvresp.rs", "        if has_close {\n", "        if false {\n")], [(C + "recvresp.rs", '!self.inner.closes() ==> response@.status == 101 || persists(sel')]),
    ("HTTP/1.0 persists by default", [
        (C + "recvresp.rs", "let is_http10 = response.version() == Version::HTTP_10;", "let is_http10 = false;")], [(C + "recvresp.rs", '!self.inner.closes() ==> response@.status == 101 || persists(sel')]),
    ("the client's own close is ignored", [
        (C + "prepare.rs", "        if has_close && !already_marked {", "        if false {")], [(C + "prepare.rs", 'r is Ok, self.inner.prepared(),')]),
    ("the connection is reused after the request body was given up", [
        (C + "await100.rs", GIVE_UP, "")], [(C + "await100.rs", 'self.inner.awaiting(), self.inner.journal.grammar() == grammar(host),')]),
    ("the request body is not finished", [
        (C + "sendbody.rs", END, "")], [(C + "sendbody.rs", 'assert(request_complete(s));')]),
    ("a redirect's cut head is taken for a whole one", [
        (C + "recvresp.rs", "                r.headers.insert(header::CONNECTION, HeaderValue::from_slice(&close_bytes()));\n", "")], [(C + "recvresp.rs", 'assert(cut_ok(grammar(host), input@, r@));')]),
    # ---- clause 4: upgraded, tunnelled and close-delimited connections do not return ----
    ("an upgraded connection returns to the pool", [
        (C + "recvresp.rs", "            self.inner.close_reason.push(CloseReason::ProtocolSwitch);\n", "")], [(C + "recvresp.rs", 'self.take_response(&input[..input_used], &response, Ghost(old(se')]),
    ("a tunnel returns to the pool", [
        (C + "recvresp.rs", "            self.inner.close_reason.push(CloseReason::ConnectTunnel);\n", "")], [(C + "recvresp.rs", '!self.inner.closes() ==> response@.status == 101 || persists(sel')]),
    ("a close-delimited connection returns to the pool", [
        (C + "recvresp.rs", "            if self.is_close_delimited() {", "            if false {")], [(C + "recvresp.rs", 'r matches Some(RecvResponseResult::RecvBody(c)) ==> c.inner.read')]),
    ("the verdict told to the caller is not the one recorded", [
        (C + "mod.rs", "        self.close_reason().is_some()\n", "        false\n")], [(C + "mod.rs", 'ensures self.inner.s().over == Some(!r),')]),
    # ---- the views the theorem is stated through ----
    ("Connection is viewed as a field no rule reads", [
        (P + "http.rs", "            HeaderName::CONNECTION => Name::Connection,\n", "")], [
            (X, "l.0@ == match l.0 {"), (C + "recvresp.rs", "!self.inner.closes() ==> response@.status == 101 || persists(sel"),
            (P + "http.rs", "ensures r matches Some(n) ==> n@ == name_of(name@) && well_named"),
            (P + "http.rs", "ensures other_lines(fields(without(v, HeaderName::CONNECTION)), "),
            (P + "http.rs", "other_lines(self@, Name::Connection) == other_lines(old(self)@, ")]),
    ("HTTP/1.0 is viewed as HTTP/1.1", [
        (P + "http.rs", "Version::HTTP_10 => framing::Version::V10,", "Version::HTTP_10 => framing::Version::V11,")], [
            (X, "(super::http::Version::HTTP_10)@ is V10,"), (C + "recvresp.rs", "r matches Ok(Some(p)) ==> p.0 <= input@.len() && {"),
            (P + "parser.rs", "(grammar(host).head)(input@.take(p.0 as int)) == Some(p.1@),"),
            (P + "parser.rs", "(grammar(host).partial)(input@) == Some(p@)),")]),
    ("a status under 100 is a response", [
        (P + "parser.rs", "h.version <= 1 && 100 <= h.code <= 999", "h.version <= 1 && h.code <= 999")],
        [(X, "lift(Some(h)) is Some == (h.version <= 1 && 100 <= h.code <= 999),")]),
    ("what was taken leaves out interim heads", [
        (P + "coupling.rs", "            Entry::Recv(_, Msg::In(b)) => h.push(b),\n            _ => h,", "            Entry::Recv(_, Msg::In(b)) => if b.len() > 40 { h.push(b) } else { h },\n            _ => h,")], [(P + "coupling.rs", 'rx(l.push(x)) == match x {')]),
    # ---- the model ----
    ("the model lets any connection be reused", [
        ("protocol/Http1/mod.rs", "            &&& reuse ==> reusable(s)\n", "")], [("protocol/Http1/safety.rs", 'ensures safe(g, advance(s, e)),')]),
    ("the model lets a body run past its end", [
        ("protocol/Http1/mod.rs", "Event::Body(b) => s.last is Some && !s.cut && within(s.framing, s.raw + b),", "Event::Body(b) => s.last is Some && !s.cut,")], [("protocol/Http1/safety.rs", 'ensures safe(g, advance(s, e)),')]),
    # ---- F8: upstream's code, and another fix ----
    ("F8: CONNECT without an authority is let through, as upstream does", [
        (C + "sendreq.rs", """        } else if method == Method::CONNECT {
            // [fix F8]
            return Err(Error::BadHostHeader);
        }""", "        }")], [(C + "sendreq.rs", 'self.inner.sending(), self.inner.journal.kept(old(self).inner.journal),')]),
    ("F8, fixed in another place", [
        (C + "sendreq.rs", """        } else if method == Method::CONNECT {
            // [fix F8]
            return Err(Error::BadHostHeader);
        }""", "        }"),
        (C + "sendreq.rs", "        if !send_body && info.body_mode.has_body() {", """        if method == Method::CONNECT && self.inner.request.uri().authority.is_none() {
            return Err(Error::UnsupportedVersion);
        }

        if !send_body && info.body_mode.has_body() {""")], []),
    # ---- the calls surface/top.txt lists ----
    ("the end-to-end theorem without theorem_log_refines", [(X, "    theorem_log_refines::<P>(l, g);\n", "")], [(X, 'theorem_safe(g, t);')]),
    ("the end-to-end theorem without theorem_safe", [(X, "    theorem_safe(g, t);\n", "")], [(X, 'assert(safe(g, t[t.len() - 1]));')]),
    ("the end-to-end theorem without reusable_is_clean", [
        (X, "    if s.over == Some(true) { reusable_is_clean(g, s); }\n", "")], [(X, 'ensures reuse_is_right(s, o),')]),
    # ---- nothing is proved from a contradiction ----
    ("assert(false) at the end of theorem_exec_ureq", [(X, "    done\n}", "    proof { assert(false); }\n    done\n}")], [(X, 'assert(false);')]),
    ("assert(false) at the end of exchange", [(X, "    (Ghost(j), o, next)\n", "    proof { assert(false); }\n    (Ghost(j), o, next)\n")], [(X, 'assert(false);')]),
] + [
    (f"assert(false) at the end of {name}", [(C + file, old, old + FALSE if after else FALSE + old)], [(C + file, "assert(false)")])
    for name, file, old, after in [
        ("new", "prepare.rs", '        Ok(Call::wrap(inner))\n', False),
        ("allow_non_standard_methods", "prepare.rs", '        self.inner.state.allow_non_standard_methods = v;\n', True),
        ("absolute_form", "prepare.rs", '        self.inner.state.absolute_form = v;\n', True),
        ("force_send_body", "prepare.rs", '        self.inner.force_send_body = true;\n', True),
        ("header", "prepare.rs", '            self.inner.close_reason.push(reason);\n        }\n', True),
        ("Prepare::proceed", "prepare.rs", '        Call::wrap(self.inner)\n', False),
        ("SendRequest::write", "sendreq.rs", '        Ok(output_used)\n', False),
        ("SendRequest::proceed", "sendreq.rs", '            Ok(Some(SendRequestResult::RecvResponse(call)))\n', False),
        ("try_read_100", "await100.rs", '        Ok(used)\n', False),
        ("Await100::proceed", "await100.rs", '            Ok(Await100Result::SendBody(call))\n', False),
        ("SendBody::write", "sendbody.rs", '        Ok((input_used, output_used))\n', False),
        ("consume_direct_write", "sendbody.rs", '        Ok(())\n', False),
        ("SendBody::proceed", "sendbody.rs", '        Some(Call::wrap(self.inner))\n', False),
        ("try_response", "recvresp.rs", '        Ok((input_used, Some(response)))\n', False),
        ("RecvResponse::proceed", "recvresp.rs", '            Some(RecvResponseResult::RecvBody(Call::wrap(self.inner)))\n', False),
        ("force_recv_body", "recvresp.rs", '        self.inner.journal.tick(Ghost(Event::Force));\n', True),
        ("read", "recvbody.rs", '        Ok((i, o))\n', False),
        ("stop_on_chunk_boundary", "recvbody.rs", '        self.inner.state.stop_on_chunk_boundary = enabled;\n', True),
        ("RecvBody::proceed", "recvbody.rs", '        self.inner.journal.report(self.inner.close_reason.is_empty());\n', True),
        ("as_new_call", "redirect.rs", '        Ok(Some(next))\n', False),
        ("Redirect::proceed", "redirect.rs", '        Call::wrap(self.inner)\n', False),
    ]
] + WRONG_PORTS


def verify(path, module=None):
    cmd = [VERUS, "--cfg", "vstd_hash_wf", "--crate-type=lib", f"{MOUNT}/src/ureq_harness.rs"]
    if module:
        cmd.extend(["--verify-only-module", "ports::ureq::" + module])
    return subprocess.run(cmd, cwd=path, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, timeout=600)


def state(path):
    """The commit at path, and a hash of the files that differ from it (scripts/ureq/reflex.sh)."""
    git = lambda *a: subprocess.run(["git", "-C", str(path), *a], text=True, stdout=subprocess.PIPE,
                                    check=True).stdout
    head = git("rev-parse", "HEAD").strip()
    dirty = sorted(line[3:] for line in git("status", "--porcelain", "--untracked-files=all",
                                            "--ignore-submodules=all").splitlines())
    if not dirty:
        return head
    content = b"".join((path / f).read_bytes() for f in dirty if (path / f).is_file())
    return f"{head} plus {len(dirty)} changed files, content {hashlib.sha256(content).hexdigest()[:16]}"


def main():
    evidence = None
    if len(sys.argv) == 3 and sys.argv[1] == "--evidence":
        evidence = open(sys.argv[2], "w")
    elif len(sys.argv) != 1:
        raise SystemExit("usage: negative_controls.py [--evidence FILE]")
    version = subprocess.run([VERUS, "--version"], text=True, stdout=subprocess.PIPE).stdout.strip()
    header = f"{version}\nreflex {state(REFLEX)}\ncase {state(CASE)}"
    print(header, flush=True)
    if evidence:
        evidence.write(header + "\n")
    with tempfile.TemporaryDirectory(prefix="ureq-controls-") as scratch:
        if not (REFLEX / "src/protocol/ghost_log_core.rs").is_file():
            raise SystemExit("Run inside a reflex checkout (scripts/ureq/reflex.sh)")
        root = Path(scratch)
        framework = root / "src/protocol"
        framework.mkdir(parents=True)
        for name in ("core", "handle", "io", "local", "node"):
            shutil.copy(REFLEX / f"src/protocol/ghost_log_{name}.rs", framework)
        case = root / MOUNT / "src"
        (case / "protocol").mkdir(parents=True)
        shutil.copy(CASE / "src/ureq_harness.rs", case)
        shutil.copytree(CASE / "src/protocol/Http1", case / "protocol/Http1")
        port = case / "ports/ureq"
        shutil.copytree(CASE / "src/ports/ureq", port)
        baseline = verify(root)
        if baseline.returncode or "0 errors" not in baseline.stdout:
            raise SystemExit("baseline failed\n" + baseline.stdout)
        print(baseline.stdout.strip(), flush=True)
        rejected = accepted = 0
        for label, edits, clauses in CASES:
            originals = {}
            for file, old, new in edits:
                source = case / file
                current = source.read_text()
                originals.setdefault(source, current)
                if current.count(old) != 1:
                    raise SystemExit(f"{label}: stale mutation site in {file}")
                source.write_text(current.replace(old, new))
            module = None
            if len(edits) == 1 and edits[0][0].startswith(P) and label not in WHOLE:
                module = edits[0][0].removeprefix(P).removesuffix(".rs").removesuffix("/mod").replace("/", "::")
            result = verify(root, module)
            for source, text in originals.items():
                source.write_text(text)
            out = result.stdout
            if evidence:
                evidence.write(f"\n=== {label}\n" + (f"(verified only ports::ureq::{module})\n" if module else ""))
                for file, old, new in edits:
                    evidence.write(f"--- src/{file}\n-{old}\n+{new}\n")
                evidence.write(f"exit {result.returncode}\n{out}")
            if "resource limit" in out or "timed out" in out or "error[" in out:
                raise SystemExit(f"{label}: not a proof outcome\n{out}")
            summary = re.search(r"verification results:: \d+ verified, (\d+) errors?", out)
            if not summary:
                raise SystemExit(f"{label}: no verification result\n{out}")
            if not clauses:
                if result.returncode or summary.group(1) != "0":
                    raise SystemExit(f"{label}: expected to verify\n{out}")
                print(f"accepted: {label} ({summary.group(0)})", flush=True)
                accepted += 1
                continue
            # Every expected clause fails, in as many functions as there are clauses, and
            # every error Verus reports is in a file where one of them is.
            failed = re.findall(r"^error: .*\n\s*--> " + re.escape(MOUNT) + r"/src/(\S+?):\d+", out, re.M)
            files = {c[0] for c in clauses}
            missing = [c for c in clauses if c[0] not in failed or (c[1] and c[1] not in out)]
            if (result.returncode != 1 or int(summary.group(1)) != len(clauses) or missing
                    or not failed or any(f not in files for f in failed)):
                raise SystemExit(f"{label}: expected exactly {clauses}, got {failed}\n{out}")
            where = ", ".join(f"{f}" + (f" `{t}`" if t else "") for f, t in clauses)
            print(f"rejected: {label} ({summary.group(0)}" + (f" in ports::ureq::{module}" if module else "")
                  + f": {where})", flush=True)
            rejected += 1
        print(f"Rejected {rejected} changes and accepted {accepted}, as expected.")


if __name__ == "__main__":
    main()
