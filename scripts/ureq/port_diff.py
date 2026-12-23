#!/usr/bin/env python3
"""Compare the port with the pinned upstream, function by function, and check that every difference is accounted for.

  scripts/ureq/port_diff.py <upstream src> [--show [name]]

Both sides are read as tokens, without comments, attributes and tests. On the port's side what Verus erases is
removed first: contracts, proof blocks, ghost lets and arguments, specification functions, and the calls that record
an action in the journal. What is left must be upstream's function token for token. If it is not:

- the port's function carries a `[port, T<n>]` or `[fix F<n>]` tag for each kind of change, and
- docs/ghost-log/ureq/port-audit.md has a row for the function that names the same tags.

An upstream function with no counterpart needs a `not ported` row, and a port function with no counterpart a row with
its tags. A row for a function that does not differ is an error too.
"""
import difflib
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CASE = os.path.join(HERE, "..", "..")
PORT = os.path.join(CASE, "src/ports/ureq")
AUDIT = os.path.join(CASE, "docs/ghost-log/ureq/port-audit.md")
FILES = ["body.rs", "chunk.rs", "close_reason.rs", "ext.rs", "parser.rs", "util.rs"] + [
    f"client/{n}.rs" for n in "mod prepare sendreq await100 sendbody recvresp recvbody redirect amended".split()]
TOKEN = re.compile(r"""b?"(?:\\.|[^"\\])*"|b?'(?:\\.[^']*|[^'\\])'|'\w+|\d[\w.]*(?<!\.)|\w+|=>|->|::|==|!=|<=|>=|&&|\|\||\.\.=?|[-+*/%]=|\S""", re.S)
TAG = re.compile(r"\[port, (T\d+)\]|\[fix (F\d+)")
JOURNAL = "tick send_body drop_interim give_response give_body report".split()


def strip_comments(text):
    out = []
    for line in text.split("\n"):
        quoted = False
        for i, c in enumerate(line):
            if c == '"' and line[i - 1:i] != "\\" and line[i - 1:i + 2] != "'\"'":
                quoted = not quoted
            if not quoted and line.startswith("//", i):
                line = line[:i]
                break
        out.append(line)
    return "\n".join(out)


def close(tokens, i):
    """The index after the bracket that closes the one at i."""
    depth = 0
    while True:
        depth += (tokens[i] in "([{") - (tokens[i] in ")]}")
        i += 1
        if depth == 0:
            return i


def erase_contracts(text):
    """Drop requires / ensures / invariant / decreases up to the line that opens the body (`{` alone, by the port's
    layout)."""
    out, skipping = [], False
    for line in text.split("\n"):
        if re.match(r"\s*(requires|ensures|invariant|invariant_except_break|decreases)\b", line):
            skipping = True
        if skipping and re.match(r"\s*\{\s*$", line):
            skipping = False
        if not skipping:
            out.append(line)
    return "\n".join(out)


def erase_proofs(text):
    while m := re.search(r"\bproof \{", text):
        i, depth = m.end(), 1
        while depth:
            depth += (text[i] == "{") - (text[i] == "}")
            i += 1
        text = text[:m.start()] + text[i:]
    return text


def erase_ghost(t):
    out, i = [], 0
    while i < len(t):
        if t[i] == "let" and t[i + 1] == "ghost":
            while t[i] != ";":
                i = close(t, i) if t[i] in "([{" else i + 1
            i += 1
        elif t[i] == "Ghost" and t[i + 1] == "(":
            i = close(t, i + 1)
            if i < len(t) and t[i] == ":":  # a parameter: its type goes too
                depth = 0
                while not (depth == 0 and t[i] in ",)"):
                    depth += (t[i] in "<(") - (t[i] in ">)")
                    i += 1
            if out[-1] == ",":
                out.pop()
        elif t[i] == "self" and t[i:i + 5] == ["self", ".", "inner", ".", "journal"] and t[i + 6] in JOURNAL:
            i = close(t, i + 7) + 1
        elif t[i] == "->" and t[i + 1] == "(" and t[i + 3] == ":":
            end = close(t, i + 1)
            out += ["->"] + t[i + 4:end - 1]
            i = end
        else:
            out.append(t[i])
            i += 1
    return out


def normal(t):
    """Layout only: trailing commas, and the visibility of items."""
    out = []
    for i, x in enumerate(t):
        if x == "," and i + 1 < len(t) and t[i + 1] in ")]}":
            continue
        out.append(x)
    return out


def functions(path, port):
    """{(impl type, name): (tokens, tags)} of a file."""
    text = open(path).read()
    if not port:
        text = re.split(r"\n#\[cfg\(test\)\]\nmod \w+ \{", text)[0]
    lines, found = text.split("\n"), {}
    owner, depth_of_owner = "", 0
    i = 0
    while i < len(lines):
        line = lines[i]
        m = re.match(r"(\s*)(?:unsafe )?(?:impl|trait|pub trait|pub\(crate\) trait)(?:<[^{]*?>)?\s+(.*?)\s*(?:where.*)?\{?\s*$", line)
        if m and re.match(r"\s*(impl|trait|pub)", line) and " fn " not in line:
            owner = re.sub(r"^.* for ", "", m[2])
            owner = re.sub(r"&?'\w+ ?|<'\w+>", "", owner).strip()
        if re.match(r"\}", line):
            owner = ""
        m = re.match(r"(\s*)(?:pub(?:\(\w+\))? )?((?:open |closed |uninterp |broadcast )*(?:spec|proof) )?fn (\w+)", line)
        if m:
            # up to the `}` at the function's own indentation, or a one-line body
            j = i
            while not (re.match(re.escape(m[1]) + r"\}", lines[j]) or (j == i and re.search(r"[;}]\s*$", line)) or re.match(re.escape(m[1]) + r"(\) .*|.*);\s*$", lines[j]) and "{" not in "".join(lines[i:j + 1])):
                j += 1
            head = i
            while head > 0 and re.match(r"\s*(//|#\[)", lines[head - 1]):
                head -= 1
            body = "\n".join(lines[i:j + 1])
            if not m[2]:
                tags = {a or b for a, b in TAG.findall("\n".join(lines[head:j + 1]))}
                code = strip_comments(body)
                if port:
                    code = erase_contracts(erase_proofs(code))
                name = f"{path}: {m[3]}"
                tokens = TOKEN.findall(re.sub(r"#\[[^\n]*\]", "", code))
                if port:
                    try:
                        tokens = erase_ghost(tokens)
                    except IndexError:
                        sys.exit(f"{name}: unbalanced\n{code}")
                if tokens[0] == "pub":
                    tokens = tokens[close(tokens, 1) if tokens[1] == "(" else 1:]
                found[(owner, m[3])] = (normal(tokens), tags)
            i = j
        i += 1
    return found


def audited():
    """{function: tags, or None when it is not ported} from the tables of port-audit.md."""
    rows = {}
    for line in open(AUDIT):
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 3 or not cells[0].startswith("`"):
            continue
        for name in re.findall(r"`([^`]+)`", cells[0]):
            rows[name] = None if cells[1] == "not ported" else set(re.findall(r"[TF]\d+", cells[1]))
    return rows


def main():
    up_dir = sys.argv[1]
    show = "--show" in sys.argv
    only = sys.argv[-1] if show and sys.argv[-1] != "--show" else None
    rows, used, errors = audited(), set(), []
    verbatim = changed = missing = own = 0
    for f in FILES:
        up, port = functions(os.path.join(up_dir, f), False), functions(os.path.join(PORT, f), True)
        for key in sorted(set(up) | set(port)):
            name = f"{f}: {key[0]}::{key[1]}" if key[0] else f"{f}: {key[1]}"
            a, (b, tags) = up.get(key, (None, None))[0], port.get(key, (None, set()))
            if a == b:
                verbatim += 1
                if name in rows:
                    errors.append(f"{name}: has a row and does not differ")
                continue
            used.add(name)
            if show and (only is None or only in name):
                print(f"--- {name}  tags {sorted(tags)}")
                if a and b:
                    for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(a=a, b=b, autojunk=False).get_opcodes():
                        if tag != "equal":
                            print(f"    - {' '.join(a[i1:i2])}\n    + {' '.join(b[j1:j2])}")
                else:
                    print("    upstream only" if a else "    port only")
            if b is None:
                missing += 1
                if name not in rows or rows[name] is not None:
                    errors.append(f"{name}: not in the port, and no `not ported` row")
                continue
            changed += a is not None
            own += a is None
            if not tags:
                errors.append(f"{name}: differs and carries no tag")
            elif rows.get(name) != tags:
                errors.append(f"{name}: tags {sorted(tags)}, audited as {sorted(rows[name]) if rows.get(name) else rows.get(name, 'no row')}")
    for name in sorted(set(rows) - used):
        errors.append(f"{name}: a row for no difference")
    print(f"{verbatim} functions as upstream, {changed} changed, {own} only in the port, {missing} not ported")
    if not show:
        print("\n".join(errors))
    if errors and not show:
        sys.exit(1)
    if verbatim + changed == 0:
        sys.exit("nothing compared")


main()
