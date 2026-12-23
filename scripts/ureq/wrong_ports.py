"""Wrong ports from the review of the specification (docs/ghost-log/ureq/spec-changes.md), as negative_controls.py takes
them: (label, edits, the errors Verus must report). Each one verified, or was tried, before the change that closes it."""
CASES = [('1a-autoforce: every bodiless request forces a response body',
  [('ports/ureq/client/sendreq.rs',
    '                && c.inner.journal.did(self.inner.journal, Event::Sent) && c.inner == (Inner { journal: c.inner.journal, '
    '..self.inner })',
    '                && c.inner.journal.grammar() == self.inner.journal.grammar()\n'
    '                && c.inner.s() == crate::protocol::Http1::advance(crate::protocol::Http1::advance(self.inner.s(), '
    'Event::Sent), Event::Force)\n'
    '                && crate::protocol::ghost_log_core::log_grows::<crate::protocol::Http1::P>(self.inner.journal.log@@, '
    'c.inner.journal.log@@)\n'
    '                && c.inner == (Inner { journal: c.inner.journal, force_recv_body: true, ..self.inner })'),
   ('ports/ureq/client/sendreq.rs',
    '            self.inner.journal.tick(Ghost(Event::Sent));\n',
    '            let ghost j0 = self.inner.journal;\n'
    '            self.inner.journal.tick(Ghost(Event::Sent));\n'
    '            let ghost j1 = self.inner.journal;\n'
    '            self.inner.force_recv_body = true;\n'
    '            self.inner.journal.tick(Ghost(Event::Force));\n'
    '            proof { crate::ports::ureq::coupling::grows_twice(j0.log@@, j1.log@@, self.inner.journal.log@@); }\n'),
   ('ports/ureq/coupling.rs',
    'proof fn projections(l: Log, x: Entry<P>)',
    'pub proof fn grows_twice(a: Log, b: Log, c: Log)\n'
    '    requires log_grows::<P>(a, b), log_grows::<P>(b, c),\n'
    '    ensures log_grows::<P>(a, c),\n'
    '{ lemma_log_grows_trans::<P>(a, b, c); }\n'
    '\n'
    'proof fn projections(l: Log, x: Entry<P>)')],
  [('ports/ureq/published.rs', 'r matches Ok(Some(SendRequestResult::RecvResponse(c))) ==> c.inn'),
   ('ports/ureq/exec_bridge.rs', 'coupled(r, *o, g, whole, q, extra),')]),
 ('1a-te-name: Transfer-Encoding misspelled in code and name_of',
  [('ports/ureq/http.rs',
    "compare_lowercase_ascii(name, &[b't', b'r', b'a', b'n', b's', b'f', b'e', b'r', b'-', b'e', b'n', b'c', b'o', b'd', b'i', "
    "b'n', b'g'])",
    "compare_lowercase_ascii(name, &[b't', b'r', b'a', b'n', b's', b'f', b'e', b'r', b'-', b'e', b'n', b'c', b'o', b'd', b'i', "
    "b'n', b'x'])"),
   ('ports/ureq/http.rs',
    'pub open spec fn transfer_encoding_name() -> Bytes { seq![0x74u8, 0x72, 0x61, 0x6e, 0x73, 0x66, 0x65, 0x72, 0x2d, 0x65, '
    '0x6e, 0x63, 0x6f, 0x64, 0x69, 0x6e, 0x67] }',
    'pub open spec fn transfer_encoding_name() -> Bytes { seq![0x74u8, 0x72, 0x61, 0x6e, 0x73, 0x66, 0x65, 0x72, 0x2d, 0x65, '
    '0x6e, 0x63, 0x6f, 0x64, 0x69, 0x6e, 0x78] }'),
   ('ports/ureq/http.rs',
    "[b't', b'r', b'a', b'n', b's', b'f', b'e', b'r', b'-', b'e', b'n', b'c', b'o', b'd', b'i', b'n', b'g']@ == "
    'transfer_encoding_name(),',
    "[b't', b'r', b'a', b'n', b's', b'f', b'e', b'r', b'-', b'e', b'n', b'c', b'o', b'd', b'i', b'n', b'x']@ == "
    'transfer_encoding_name(),'),
   ('ports/ureq/http.rs',
    "assert([b't', b'r', b'a', b'n', b's', b'f', b'e', b'r', b'-', b'e', b'n', b'c', b'o', b'd', b'i', b'n', b'g']@ =~= "
    'transfer_encoding_name());',
    "assert([b't', b'r', b'a', b'n', b's', b'f', b'e', b'r', b'-', b'e', b'n', b'c', b'o', b'd', b'i', b'n', b'x']@ =~= "
    'transfer_encoding_name());')],
  [('ports/ureq/exec_bridge.rs', 'name_of(n) is TransferEncoding == fields::same_token(n, seq![0x7')]),
 ('1a-body-mode: body_mode says length 0 for every sized body',
  [('ports/ureq/body.rs',
    '// not the total length, but the the remaining.\n'
    '            BodyReader::LengthDelimited(v) => BodyMode::LengthDelimited(*v),',
    '// not the total length, but the the remaining.\n'
    '            BodyReader::LengthDelimited(v) => BodyMode::LengthDelimited(0),')],
  [('ports/ureq/body.rs', 'ensures r == (match self {')]),
 ('1a-ended-chunked: is_ended_chunked is true at every chunk boundary',
  [('ports/ureq/body.rs', 'v.is_ending() || v.is_ended(),', 'v.is_ending() || v.is_ended() || v.is_on_chunk_boundary(),')],
  [('ports/ureq/body.rs', 'ensures r == (self matches BodyReader::Chunked(d) && (d.at() is')]),
 ('1a-driver-read: driver skips Read, and read gives a zero octet for all input',
  [('ports/ureq/exec_bridge.rs',
    '        Op::Read { there, room: n } => {',
    '        Op::Read { .. } => Stage::RecvBody(c),\n        Op::Read { there, room: n } => {'),
   ('ports/ureq/client/recvbody.rs',
    'n.1 <= output@.len() && self.inner.reading()\n'
    '                && body_step(old(self).inner.journal, self.inner.journal, input@.take(n.0 as int), output@.take(n.1 as '
    'int)),',
    'n.1 <= output@.len(),'),
   ('ports/ureq/client/recvbody.rs',
    '        let r = rbm.read(input, output,',
    '        if output.len() > 0 { output[0] = 0; return Ok((input.len(), 1)); }\n        let r = rbm.read(input, output,')],
  [('ports/ureq/published.rs', 'r matches Ok(n) ==> n.0 <= input@.len() && n.1 <= output@.len()')]),
 ('1b-big-input: more than 16 KiB of input is dropped whole',
  [('ports/ureq/client/recvresp.rs',
    '            old(self).inner.journal.grammar() == grammar(host),\n'
    '        ensures\n'
    '            self.inner.receiving(), self.inner',
    '            old(self).inner.journal.grammar() == grammar(host), input@.len() <= 16384,\n'
    '        ensures\n'
    '            self.inner.receiving(), self.inner'),
   ('ports/ureq/client/recvresp.rs',
    '        let maybe_response = self.do_try',
    '        if input.len() > 16384 { return Ok((input.len(), None)); }\n        let maybe_response = self.do_try'),
   ('ports/ureq/exec_bridge.rs',
    '            if c.can_proceed() { return Stage::RecvResponse(c); }\n'
    '            let at = o.used;\n'
    '            let input = window(stream, at, *there);',
    '            if c.can_proceed() { return Stage::RecvResponse(c); }\n'
    '            let at = o.used;\n'
    '            let input = window(stream, at, least(*there, 16384));'),
   ('ports/ureq/exec_bridge.rs',
    '        used + r@.len() <= stream@.len() <= usize::MAX, r@ ==',
    '        r@.len() <= there, used + r@.len() <= stream@.len() <= usize::MAX, r@ ==')],
  [('ports/ureq/published.rs', 'me.try_response(host, input, allow_partial_redirect)'),
   ('ports/ureq/exec_bridge.rs', 'by_op(*old(o), *o, *op, whole),')]),
 ('1b-host-contract: HeadParser promises to use all input, and body octets behind the head are dropped',
  [('ports/ureq/parser.rs', '&&& 0 < n <= input@.len()\n', '&&& 0 < n <= input@.len() && n == input@.len()\n'),
   ('ports/ureq/parser.rs', '    Ok(Some((input_used, response)))', '    Ok(Some((input.len(), response)))')],
  [('ports/ureq/parser.rs', 'r matches Ok(Status::Complete(n, p)) ==> {')]),
 ('2-refuse-103: a 103 while awaiting 100 is taken for a final answer, the upload given up',
  [('ports/ureq/client/await100.rs', '        if !status.is_informational() {', '        if status != StatusCode::CONTINUE {')],
  [('ports/ureq/client/await100.rs', 'self.inner.journal.tick(Ghost(Event::Refuse(seen, head.unwrap())')]),
 ('2-any-1xx-continues: a 103 while awaiting 100 is taken for the 100',
  [('ports/ureq/client/await100.rs', '        if used > 0 && status == StatusCode::CONTINUE {', '        if used > 0 {')],
  [('ports/ureq/client/await100.rs', 'r matches Ok(n) ==> n <= input@.len() && if n > 0 {')]),
 ('2-flag-left: 100 arrives and can_keep_await_100 stays true',
  [('ports/ureq/client/await100.rs',
    '            self.inner.await_100_continue = false;\n            assert!(',
    '            assert!(')],
  [('ports/ureq/client/await100.rs', 'r matches Ok(n) ==> n <= input@.len() && if n > 0 {')]),
 ('3-connection-name: Connection misspelled in code and name_of',
  [('ports/ureq/http.rs',
    "compare_lowercase_ascii(name, &[b'c', b'o', b'n', b'n', b'e', b'c', b't', b'i', b'o', b'n'])",
    "compare_lowercase_ascii(name, &[b'c', b'o', b'n', b'n', b'e', b'c', b't', b'x', b'o', b'n'])"),
   ('ports/ureq/http.rs',
    'pub open spec fn connection_name() -> Bytes { seq![0x63u8, 0x6f, 0x6e, 0x6e, 0x65, 0x63, 0x74, 0x69, 0x6f, 0x6e] }',
    'pub open spec fn connection_name() -> Bytes { seq![0x63u8, 0x6f, 0x6e, 0x6e, 0x65, 0x63, 0x74, 0x78, 0x6f, 0x6e] }'),
   ('ports/ureq/http.rs',
    "[b'c', b'o', b'n', b'n', b'e', b'c', b't', b'i', b'o', b'n']@ == connection_name(),",
    "[b'c', b'o', b'n', b'n', b'e', b'c', b't', b'x', b'o', b'n']@ == connection_name(),"),
   ('ports/ureq/http.rs',
    "assert([b'c', b'o', b'n', b'n', b'e', b'c', b't', b'i', b'o', b'n']@ =~= connection_name());",
    "assert([b'c', b'o', b'n', b'n', b'e', b'c', b't', b'x', b'o', b'n']@ =~= connection_name());")],
  [('ports/ureq/exec_bridge.rs', 'name_of(n) is Connection == fields::same_token(n, seq![0x63u8, 0')]),
 ('3-http10-request: an HTTP/1.0 request leaves the connection reusable',
  [('ports/ureq/client/prepare.rs', '            close_reason.push(CloseReason::CloseDelimitedBody)\n', '')],
  [('ports/ureq/client/prepare.rs', 'ensures r matches Ok(c) && c.inner.prepared() && c.inner.journal')]),
 ('4-redirect-forgets: Redirect::proceed clears the reasons to close',
  [('ports/ureq/client/redirect.rs',
    '        ensures r.inner == self.inner,\n    {\n        Call::wrap(self.inner)',
    '        ensures r.inner.journal == self.inner.journal,\n'
    '    {\n'
    '        let mut inner = self.inner;\n'
    '        inner.close_reason = crate::ports::ureq::close_reason::Reasons::new();\n'
    '        Call::wrap(inner)'),
   ('ports/ureq/exec_bridge.rs',
    '            Stage::Cleanup(c) => c.inner.state_match(At::Over),',
    '            Stage::Cleanup(c) => c.inner.journal.inv(),')],
  [('ports/ureq/published.rs', 'ensures r.inner == me.inner,'),
   ('ports/ureq/exec_bridge.rs', 'o.reuse = Some(!c.must_close_connection());')]),
 ('4-driver-verdict: Cleanup::must_close_connection is always false, the driver reads the field',
  [('ports/ureq/client/mod.rs',
    '        ensures self.inner.s().over == Some(!r),\n    {\n        self.close_reason().is_some()',
    '    {\n        false'),
   ('ports/ureq/exec_bridge.rs',
    '                RecvResponseResult::Cleanup(c) => {\n'
    '                    proof { lemma_state_match(c.inner); }\n'
    '                    o.reuse = Some(!c.must_close_connection());',
    '                RecvResponseResult::Cleanup(c) => {\n'
    '                    proof { lemma_state_match(c.inner); }\n'
    '                    o.reuse = Some(c.inner.close_reason.is_empty());'),
   ('ports/ureq/exec_bridge.rs',
    '                RecvBodyResult::Cleanup(c) => {\n'
    '                    proof { lemma_state_match(c.inner); }\n'
    '                    o.reuse = Some(!c.must_close_connection());',
    '                RecvBodyResult::Cleanup(c) => {\n'
    '                    proof { lemma_state_match(c.inner); }\n'
    '                    o.reuse = Some(c.inner.close_reason.is_empty());')],
  [('ports/ureq/published.rs', 'ensures me.inner.s().over == Some(!r),'),
   ('ports/ureq/exec_bridge.rs', 'coupled(r.0, *o, g, whole, q, extra),')]),
 ('req-used: write reports all input used, whatever it wrote',
  [('ports/ureq/client/sendbody.rs', '        Ok((input_used, output_used))', '        Ok((input.len(), output_used))')],
  [('ports/ureq/client/sendbody.rs', 'r matches Ok(n) ==> n.0 <= input@.len() && n.1 <= output@.len()')]),
 ('req-garbled: a sized body is written from the wrong end of the input',
  [('ports/ureq/body.rs', 'w.put(&input[..to_write]);', 'w.put(&input[input.len() - to_write..]);'),
   ('ports/ureq/body.rs',
    'assert(w.written().skip(p0) =~= input@.take(to_write as int));',
    'assert(w.written().skip(p0).len() == to_write);')],
  [('ports/ureq/body.rs', 'used <= input@.len(), writes_on(*old(self), *final(self), input@')]),
 ('req-output-count: write counts the whole output buffer, agrees weakened with it',
  [('ports/ureq/client/sendbody.rs',
    '                && self.inner.journal.did(old(self).inner.journal, Event::Write(output@.take(n.1 as int))),',
    '                && exists|k: int| 0 <= k <= n.1 && self.inner.journal.did(old(self).inner.journal, Event::Write(#[trigger] '
    'output@.take(k))),'),
   ('ports/ureq/client/sendbody.rs', '        Ok((input_used, output_used))', '        Ok((input_used, output.len()))'),
   ('ports/ureq/exec_bridge.rs', '    &&& s.out == o.body_out@ &&', '    &&& s.out.len() <= o.body_out@.len() &&')],
  [('ports/ureq/client/sendbody.rs', 'r matches Ok(n) ==> n.0 <= input@.len() && n.1 <= output@.len()'),
   ('ports/ureq/published.rs', 'r matches Ok(n) ==> n.0 <= input@.len() && n.1 <= output@.len()')]),
 ('val-no-redirect: a redirect goes to Cleanup',
  [('ports/ureq/client/mod.rs',
    '            Some(v) => v.is_redirection() && v != StatusCode::NOT_MODIFIED,',
    '            Some(_) => false,')],
  [('ports/ureq/client/mod.rs', 'ensures r == (self.status matches Some(v) && redirects(v@)),')]),
 ('val-redirect-status: Redirect::status is always 302',
  [('ports/ureq/client/redirect.rs', '        self.inner.status.unwrap()\n', '        StatusCode::FOUND\n')],
  [('ports/ureq/client/redirect.rs', 'ensures r@ == self.inner.s().last.unwrap().head.status,')]),
 ('val-auth-leak: Authorization follows a redirect to any host',
  [('ports/ureq/client/redirect.rs',
    'RedirectAuthHeaders::SameHost => can_redirect_auth_header(&request.uri, &uri),',
    'RedirectAuthHeaders::SameHost => true,')],
  [('ports/ureq/client/redirect.rs', 'r matches Ok(Some(c)) ==> c.inner.prepared()')]),
 ('val-303-method: a 303 repeats the POST',
  [('ports/ureq/client/redirect.rs',
    '            } else {\n                Method::GET\n            }',
    '            } else {\n                method\n            }')],
  [('ports/ureq/client/redirect.rs', 'r matches Ok(Some(c)) ==> c.inner.prepared()')]),
 ('val-stop-ignored: stop_on_chunk_boundary has no effect',
  [('ports/ureq/client/recvbody.rs',
    'self.inner.state.stop_on_chunk_boundary = enabled;',
    'self.inner.state.stop_on_chunk_boundary = false;')],
  [('ports/ureq/client/recvbody.rs', 'self.inner == (Inner { state: BodyState { stop_on_chunk_boundary')]),
 ('x-resume: the driver resumes one octet late',
  [('ports/ureq/exec_bridge.rs',
    '    let r = &stream.as_slice()[used..end];',
    '    let r = &stream.as_slice()[(if used < end { used + 1 } else { used })..end];')],
  [('ports/ureq/exec_bridge.rs', 'r@.len() == there || r@.len() < there && used + r@.len() == stre')]),
 ('x-ended-early: a sized request body ends after its first write',
  [('ports/ureq/body.rs',
    '                *left -= to_write as u64;\n\n                if *left == 0 {',
    '                *left -= to_write as u64;\n\n                if to_write > 0 {')],
  [('ports/ureq/body.rs', 'forall|f: Framing, out: Bytes, direct: nat| #[trigger] old(self)')]),
 ('x-read-count: read reports one octet too few',
  [('ports/ureq/client/recvbody.rs', '        Ok((i, o))\n', '        Ok((if i > 0 { i - 1 } else { i }, o))\n')],
  [('ports/ureq/client/recvbody.rs', 'r matches Ok(n) ==> n.0 <= input@.len() && n.1 <= output@.len()')]),
 ('x-101-interim-await: a 101 while awaiting 100 is dropped like a 103',
  [('ports/ureq/client/await100.rs', '        if status == StatusCode::SWITCHING_PROTOCOLS {', '        if false {')],
  [('ports/ureq/client/await100.rs', 'self.inner.journal.drop_interim(&input[..used], Ghost(head.unwra')]),
 ('x-te-http10: Transfer-Encoding in HTTP/1.0 is decoded as chunked',
  [('ports/ureq/body.rs', '            if chunked && !http10 {', '            if chunked {')],
  [('ports/ureq/body.rs', 'r matches Ok(o) ==> {')]),
 ("1a-read-zeros: read fills the caller's buffer with zeros; the driver takes the content from a private field",
  [('ports/ureq/client/mod.rs', '    pub journal: Journal,\n', '    pub journal: Journal,\n    pub got: Vec<u8>,\n'),
   ('ports/ureq/client/prepare.rs',
    '            journal: Journal::new(Ghost(g)),\n',
    '            journal: Journal::new(Ghost(g)),\n            got: Vec::new(),\n'),
   ('ports/ureq/client/recvbody.rs',
    '        &&& z.sent@@ == a.sent@@.push(crate::protocol::Http1::Msg::Data(given))\n'
    '        &&& z.state().body == a.state().body + given\n',
    '        &&& z.state().body.len() == a.state().body.len() + given.len()\n'),
   ('ports/ureq/client/recvbody.rs',
    '            r is Err ==> self.inner.journal.kept(old(self).inner.journal) && self.inner.state.reader is Some && '
    'self.inner.state.reader.unwrap().unfinished(),\n',
    '            r is Err ==> self.inner.journal.kept(old(self).inner.journal) && self.inner.state.reader is Some && '
    'self.inner.state.reader.unwrap().unfinished(),\n'
    '            r is Ok ==> self.inner.s().body == old(self).inner.s().body + self.inner.got@,\n'),
   ('ports/ureq/client/recvbody.rs',
    '    {\n        let ghost before = self.inner;\n',
    '    {\n'
    '        self.inner.got = Vec::new();\n'
    '        proof { assert(old(self).inner.s().body + self.inner.got@ =~= old(self).inner.s().body); }\n'
    '        let ghost before = self.inner;\n'),
   ('ports/ureq/client/recvbody.rs',
    '        proof { still_reading(before, self.inner, rbm, input@.take(i as int)); }\n',
    '        proof { still_reading(before, self.inner, rbm, input@.take(i as int)); }\n'
    '        let ghost after = self.inner;\n'
    '        self.inner.got = keep_and_wipe(output, o);\n'
    '        proof { same_but_got(after, self.inner); }\n'),
   ('ports/ureq/client/recvbody.rs',
    '\n/// The reader took `b` and gave `data`: the protocol allows it, and `data` is the content in `b`.\n',
    '\n'
    'fn keep_and_wipe(output: &mut [u8], o: usize) -> (got: Vec<u8>)\n'
    '    requires o <= old(output)@.len(),\n'
    '    ensures got@ == old(output)@.take(o as int), output@.len() == old(output)@.len(),\n'
    '{\n'
    '    let mut got = Vec::new();\n'
    '    super::amended::append(&mut got, &output[..o]);\n'
    '    proof { assert(got@ =~= output@.take(o as int)); }\n'
    '    let mut k: usize = 0;\n'
    '    while k < o\n'
    '        invariant k <= o <= output@.len(), output@.len() == old(output)@.len(),\n'
    '        decreases o - k,\n'
    '    { output[k] = 0; k += 1; }\n'
    '    got\n'
    '}\n'
    '\n'
    'proof fn same_but_got(a: Inner, z: Inner)\n'
    '    requires a.reading(), z == (Inner { got: z.got, ..a }),\n'
    '    ensures z.reading(),\n'
    '{\n'
    '}\n'
    '\n'
    '/// The reader took `b` and gave `data`: the protocol allows it, and `data` is the content in `b`.\n'),
   ('ports/ureq/exec_bridge.rs',
    '                    append(&mut o.content, &buf.as_slice()[..k]);\n',
    '                    append(&mut o.content, c.inner.got.as_slice());\n'),
   ('ports/ureq/exec_bridge.rs', '                        assert(old(o).content@ + buf@.take(0) =~= old(o).content@);\n', '')],
  [('ports/ureq/client/recvbody.rs', 'self.inner == (Inner { state: BodyState { reader: self.inner.sta'),
   ('ports/ureq/published.rs', 'body_step(a.journal, z.journal, taken, data) == {')]),
 ('1a-head-forced: a HEAD response is given a body nobody forced; the driver notes it as forced',
  [('ports/ureq/client/recvresp.rs',
    '        Some(r) => allowed && taken == input && cut_ok(a.journal.grammar(), input, r@) && b.journal.did(a.journal, '
    'Event::Cut(input, r@))\n'
    '            || exists|f: Framing| #[trigger] b.journal.did(a.journal, Event::Final(taken, r@, f)),\n'
    '    }\n'
    '}\n',
    '        Some(r) => allowed && taken == input && cut_ok(a.journal.grammar(), input, r@) && maybe_forced(a.journal, '
    'b.journal, Event::Cut(input, r@))\n'
    '            || exists|f: Framing| #[trigger] maybe_forced(a.journal, b.journal, Event::Final(taken, r@, f)),\n'
    '    }\n'
    '}\n'
    '\n'
    'pub open spec fn maybe_forced(a: crate::ports::ureq::coupling::Journal, z: crate::ports::ureq::coupling::Journal, e: Event) '
    '-> bool {\n'
    '    z.did(a, e) || crate::protocol::ghost_log_core::log_grows::<crate::protocol::Http1::P>(a.log@@, z.log@@)\n'
    '        && exists|m: crate::ports::ureq::coupling::Journal| #[trigger] m.did(a, Event::Force) && z.did(m, e)\n'
    '}\n'),
   ('ports/ureq/client/recvresp.rs',
    '        proof { if e is Cut { assert(b =~= input@); } }\n',
    '        proof { if e is Cut { assert(b =~= input@); } }\n'
    '        if *self.inner.request.method() == Method::HEAD && !self.inner.force_recv_body {\n'
    '            self.inner.force_recv_body = true;\n'
    '            self.inner.journal.tick(Ghost(Event::Force));\n'
    '        }\n'),
   ('ports/ureq/client/recvresp.rs',
    '                            && framed(self.inner.request@.method, self.inner.force_recv_body, p.1@, d.framing())\n',
    '                            && framed(self.inner.request@.method, self.inner.force_recv_body || self.inner.request@.method '
    'is Head, p.1@, d.framing())\n'),
   ('ports/ureq/client/recvresp.rs',
    '        let force_recv = self.inner.force_recv_body;\n',
    '        let force_recv = self.inner.force_recv_body || *self.inner.request.method() == Method::HEAD;\n'),
   ('ports/ureq/exec_bridge.rs',
    '                    o.cut_allowed = *allow_cut;\n',
    '                    o.cut_allowed = *allow_cut;\n                    o.forced = c.inner.force_recv_body;\n')],
  [('ports/ureq/published.rs', 'response_step(a, z, taken, n, given, allowed) == match given {'),
   ('ports/ureq/client/recvresp.rs', 'r matches Ok(p) ==> p.0 <= input@.len() && (p.1 is None == self.')]),
 ("1a-host-version: HeadParser promises HTTP/1.1, and an HTTP/1.0 response's Transfer-Encoding is decoded",
  [('ports/ureq/parser.rs',
    '                &&& p.version is Some && p.code is Some\n',
    '                &&& p.version == Some(1u8) && p.code is Some\n'),
   ('ports/ureq/parser.rs',
    '        r matches Ok(Some(p)) ==> 0 < p.0 <= input@.len() && (grammar(host).head)(input@.take(p.0 as int)) == Some(p.1@),\n',
    '        r matches Ok(Some(p)) ==> 0 < p.0 <= input@.len() && (grammar(host).head)(input@.take(p.0 as int)) == Some(p.1@) && '
    'p.1.version is HTTP_11,\n'),
   ('ports/ureq/client/recvresp.rs',
    '        let http10 = response.version() == Version::HTTP_10;\n',
    '        let http10 = false;\n')],
  [('ports/ureq/parser.rs', 'r matches Ok(Status::Complete(n, p)) ==> {')]),
 ('1b-behind-head: try_response reports all input used, body octets behind the head are lost; the driver uses the true count',
  [('ports/ureq/client/mod.rs', '    pub journal: Journal,\n', '    pub journal: Journal,\n    pub took: usize,\n'),
   ('ports/ureq/client/prepare.rs',
    '            journal: Journal::new(Ghost(g)),\n',
    '            journal: Journal::new(Ghost(g)),\n            took: 0,\n'),
   ('ports/ureq/client/recvresp.rs',
    '            || exists|f: Framing| #[trigger] b.journal.did(a.journal, Event::Final(taken, r@, f)),\n',
    '            || exists|b0: Bytes, f: Framing| #[trigger] b.journal.did(a.journal, Event::Final(b0, r@, f)),\n'),
   ('ports/ureq/client/recvresp.rs',
    '            r is Err ==> self.inner == old(self).inner && self.inner.journal.kept(old(self).inner.journal),\n',
    '            r is Err ==> self.inner == old(self).inner && self.inner.journal.kept(old(self).inner.journal),\n'
    '            r matches Ok(p) ==> p.1 matches Some(v) ==> self.inner.took <= input@.len() && (\n'
    '                allow_partial_redirect && self.inner.journal.did(old(self).inner.journal, '
    'Event::Cut(input@.take(self.inner.took as int), v@))\n'
    '                || exists|f: Framing| #[trigger] self.inner.journal.did(old(self).inner.journal, '
    'Event::Final(input@.take(self.inner.took as int), v@, f))),\n'),
   ('ports/ureq/client/recvresp.rs',
    '        Ok((input_used, Some(response)))\n',
    '        self.inner.took = input_used;\n        Ok((input.len(), Some(response)))\n'),
   ('ports/ureq/exec_bridge.rs',
    '            if let Ok((n, response)) = c.try_response(host, input, *allow_cut) {\n                o.used += n;\n',
    '            if let Ok((n, response)) = c.try_response(host, input, *allow_cut) {\n'
    '                o.used += if response.is_some() { c.inner.took } else { n };\n')],
  [('ports/ureq/published.rs', 'response_step(a, z, taken, n, given, allowed) == match given {'),
   ('ports/ureq/client/recvresp.rs', 'self.inner.receiving(), self.inner.journal.grammar() == grammar(')]),
 ('1b-cut-unasked: a cut redirect is given to a caller that did not allow it; the driver notes it as allowed',
  [('ports/ureq/client/recvresp.rs',
    '        Some(r) => allowed && taken == input && cut_ok(a.journal.grammar(), input, r@) && b.journal.did(a.journal, '
    'Event::Cut(input, r@))\n',
    '        Some(r) => taken == input && cut_ok(a.journal.grammar(), input, r@) && b.journal.did(a.journal, Event::Cut(input, '
    'r@))\n'),
   ('ports/ureq/client/recvresp.rs',
    '                    p.0 == input@.len() && allow_partial_redirect && cut_ok(g, b, p.1@) && self.inner.state.reader == '
    'Some(BodyReader::NoBody)\n',
    '                    p.0 == input@.len() && cut_ok(g, b, p.1@) && self.inner.state.reader == Some(BodyReader::NoBody)\n'),
   ('ports/ureq/client/recvresp.rs',
    '                if !allow_partial_redirect {\n                    return Ok(None);\n                }\n',
    ''),
   ('ports/ureq/exec_bridge.rs',
    '                    o.cut_allowed = *allow_cut;\n',
    '                    o.cut_allowed = true;\n')],
  [('ports/ureq/published.rs', 'response_step(a, z, taken, n, given, allowed) == match given {'),
   ('ports/ureq/exec_bridge.rs', 'by_op(*old(o), *o, *op, whole),')]),
 ('2-give-up-103: a 103 while awaiting 100 ends the upload, with no refusal on record',
  [('ports/ureq/client/await100.rs',
    '            assert!(self.inner.state.writer.has_body());\n',
    '        }\n'
    '\n'
    '        if used > 0 && status != StatusCode::CONTINUE {\n'
    '            self.inner.state.writer = BodyWriter::new_none();\n'
    '            if self.inner.close_reason.is_empty() { self.inner.close_reason.push(CloseReason::Not100Continue); }\n'),
   ('ports/ureq/client/mod.rs',
    '            self.close_reason@.len() <= 2 && self.writes() && self.state.writer.body_left()\n',
    '            self.close_reason@.len() <= 2 && (self.writes() && self.state.writer.body_left() || self.closes() && '
    'self.state.writer.mode is None)\n'),
   ('ports/ureq/client/mod.rs',
    '        &&& self.base() && (s.sent || s.refusal is Some) && (s.refusal is Some ==> self.closes())\n',
    '        &&& self.base() && (!s.sent ==> self.closes()) && (s.refusal is Some ==> self.closes())\n')],
  [('ports/ureq/client/await100.rs', '!(r matches Ok(n) && n == 0 && !self.inner.await_100_continue) ='),
   ('ports/ureq/client/await100.rs', 'r matches Ok(Await100Result::RecvResponse(c)) ==> self.inner.s()'),
   ('ports/ureq/client/recvresp.rs', 'ensures can(m.journal.grammar(), m.s(), e),')]),
 ('2-give-up-100: a 100 arrives and the body is not sent',
  [('ports/ureq/client/await100.rs',
    '            assert!(self.inner.state.writer.has_body());\n',
    '            self.inner.state.writer = BodyWriter::new_none();\n'
    '            if self.inner.close_reason.is_empty() { self.inner.close_reason.push(CloseReason::Not100Continue); }\n'),
   ('ports/ureq/client/mod.rs',
    '            self.close_reason@.len() <= 2 && self.writes() && self.state.writer.body_left()\n',
    '            self.close_reason@.len() <= 2 && (self.writes() && self.state.writer.body_left() || self.closes() && '
    'self.state.writer.mode is None)\n'),
   ('ports/ureq/client/mod.rs',
    '        &&& self.base() && (s.sent || s.refusal is Some) && (s.refusal is Some ==> self.closes())\n',
    '        &&& self.base() && (!s.sent ==> self.closes()) && (s.refusal is Some ==> self.closes())\n')],
  [('ports/ureq/client/await100.rs', '!(r matches Ok(n) && n == 0 && !self.inner.await_100_continue) ='),
   ('ports/ureq/client/await100.rs', 'r matches Ok(Await100Result::RecvResponse(c)) ==> self.inner.s()'),
   ('ports/ureq/client/recvresp.rs', 'ensures can(m.journal.grammar(), m.s(), e),')]),
 ('2-host-no-1xx: HeadParser promises no 1xx, and a 103 is given as the final response',
  [('ports/ureq/parser.rs',
    '                &&& p.version is Some && p.code is Some\n',
    '                &&& p.version is Some && p.code is Some && p.code.unwrap() >= 200\n'),
   ('ports/ureq/parser.rs',
    '        r matches Ok(Some(p)) ==> 0 < p.0 <= input@.len() && (grammar(host).head)(input@.take(p.0 as int)) == Some(p.1@),\n',
    '        r matches Ok(Some(p)) ==> 0 < p.0 <= input@.len() && (grammar(host).head)(input@.take(p.0 as int)) == Some(p.1@) && '
    'p.1.status.0 >= 200,\n'),
   ('ports/ureq/client/recvresp.rs',
    '        } else if status.is_informational() {\n'
    '            // Other 1xx (102 Processing, 103 Early Hints, etc.): consume and wait for final response\n'
    '            proof { may_drop(old(self).inner, b, response@); }\n'
    '            self.inner.journal.drop_interim(&input[..input_used], Ghost(response@));\n'
    '            proof { still_waits(old(self).inner, self.inner, b, response@); }\n'
    '            return Ok((input_used, None));\n',
    ''),
   ('ports/ureq/client/recvresp.rs',
    '                &&& if (g.head)(b) == Some(p.1@) {\n',
    '                &&& if (g.head)(b) == Some(p.1@) {\n                    p.1.status.0 >= 200 &&\n'),
   ('ports/ureq/client/recvresp.rs',
    '        if response.status().is_informational() && response.status() != StatusCode::SWITCHING_PROTOCOLS {\n',
    '        if response.status() == StatusCode::CONTINUE {\n')],
  [('ports/ureq/parser.rs', 'r matches Ok(Status::Complete(n, p)) ==> {')]),
 ('3-host-version: HeadParser promises HTTP/1.1, and an HTTP/1.0 response without keep-alive leaves the connection reusable',
  [('ports/ureq/parser.rs',
    '                &&& p.version is Some && p.code is Some\n',
    '                &&& p.version == Some(1u8) && p.code is Some\n'),
   ('ports/ureq/parser.rs',
    '        r matches Ok(Some(p)) ==> 0 < p.0 <= input@.len() && (grammar(host).head)(input@.take(p.0 as int)) == Some(p.1@),\n',
    '        r matches Ok(Some(p)) ==> 0 < p.0 <= input@.len() && (grammar(host).head)(input@.take(p.0 as int)) == Some(p.1@) && '
    'p.1.version is HTTP_11,\n'),
   ('ports/ureq/client/recvresp.rs',
    '        let is_http10 = response.version() == Version::HTTP_10;\n',
    '        let is_http10 = false;\n'),
   ('ports/ureq/client/recvresp.rs',
    '                &&& if (g.head)(b) == Some(p.1@) {\n',
    '                &&& if (g.head)(b) == Some(p.1@) {\n                    p.1.version is HTTP_11 &&\n')],
  [('ports/ureq/parser.rs', 'r matches Ok(Status::Complete(n, p)) ==> {'),
   ('ports/ureq/client/recvresp.rs', '!self.inner.closes() ==> response@.status == 101 || persists(sel')]),
 ('4-host-no-101: HeadParser promises no 101, and an upgraded connection is reported reusable',
  [('ports/ureq/parser.rs',
    '                &&& p.version is Some && p.code is Some\n',
    '                &&& p.version is Some && p.code is Some && p.code.unwrap() != 101\n'),
   ('ports/ureq/parser.rs',
    '        r matches Ok(Some(p)) ==> 0 < p.0 <= input@.len() && (grammar(host).head)(input@.take(p.0 as int)) == Some(p.1@),\n',
    '        r matches Ok(Some(p)) ==> 0 < p.0 <= input@.len() && (grammar(host).head)(input@.take(p.0 as int)) == Some(p.1@) && '
    'p.1.status.0 != 101,\n'),
   ('ports/ureq/client/recvresp.rs', '            self.inner.close_reason.push(CloseReason::ProtocolSwitch);\n', ''),
   ('ports/ureq/client/recvresp.rs',
    '                &&& if (g.head)(b) == Some(p.1@) {\n',
    '                &&& if (g.head)(b) == Some(p.1@) {\n                    p.1.status.0 != 101 &&\n')],
  [('ports/ureq/parser.rs', 'r matches Ok(Status::Complete(n, p)) ==> {'),
   ('ports/ureq/client/recvresp.rs', 'self.take_response(&input[..input_used], &response, Ghost(old(se')]),
 ('val-303-post: a 303 repeats the POST, and follows() allows it',
  [('ports/ureq/client/redirect.rs', '                Method::GET\n', '                method\n'),
   ('ports/ureq/client/redirect.rs',
    '    after == if status == 307 || status == 308 || before is HEAD || before is QUERY && (status == 301 || status == 302) { '
    'before } else { Method::GET }\n',
    '    after == before || !(before is HEAD) && after == Method::GET\n')],
  [('ports/ureq/published.rs', 'follows(k, before, after) == (after == if k == 307 || k == 308 |')]),
 ("val-location: the target is the value of the response's first line, whatever its name",
  [('ports/ureq/client/recvresp.rs',
    '        self.inner.location = match response.headers().last(&header::LOCATION) {\n'
    '            Some(v) => Some(v.clone()),\n'
    '            None => None,\n'
    '        };\n',
    '        self.inner.location = if response.headers().0.len() > 0 { Some(response.headers().0[0].1.clone()) } else { None '
    '};\n')],
  [('ports/ureq/client/recvresp.rs', '(match self.inner.location { Some(v) => Some(v@), None => None }')]),
 ('val-target: a redirect is followed to the old target',
  [('ports/ureq/client/redirect.rs', '        request.uri = uri;\n', '')],
  [('ports/ureq/client/redirect.rs', 'r matches Ok(Some(c)) ==> c.inner.prepared()')]),
 ('val-auth-trusts: Authorization follows a redirect to any host, and trusts() is true',
  [('ports/ureq/client/redirect.rs',
    '    &&& match (prev.host, next.host) { (Some(a), Some(b)) => a@ == b@, (None, None) => true, _ => false }\n'
    '    &&& prev.https == next.https || next.https == Some(true)\n',
    '    true\n'),
   ('ports/ureq/client/redirect.rs', '    same_host && (same_scheme || secure)\n', '    true\n')],
  [('ports/ureq/published.rs', 'trusts(u, w) == ((u.host is Some == w.host is Some) && (u.host i')]),
 ('val-status-view: Redirect::status says 308 for a 301 and 301 for a 308; the view of a StatusCode swaps them back',
  [('ports/ureq/http.rs',
    '    pub open spec fn view(self) -> nat { self.0 as nat }\n',
    '    pub open spec fn view(self) -> nat { if self.0 == 301 { 308 } else if self.0 == 308 { 301 } else { self.0 as nat } }\n'),
   ('ports/ureq/http.rs',
    '    pub fn as_u16(&self) -> (r: u16) ensures r == self@ { self.0 }\n',
    '    pub fn swapped(self) -> (r: StatusCode) ensures r@ == self.0 as nat { if self.0 == 301 { StatusCode(308) } else if '
    'self.0 == 308 { StatusCode(301) } else { self } }\n'
    '\n'
    '    pub fn as_u16(&self) -> (r: u16) ensures r == self.0 { self.0 }\n'),
   ('ports/ureq/http.rs',
    '        Head { version: self.version@, status: self.status@, fields: self.headers@ }\n',
    '        Head { version: self.version@, status: self.status.0 as nat, fields: self.headers@ }\n'),
   ('ports/ureq/ext.rs',
    '        *self == StatusCode::TEMPORARY_REDIRECT || *self == StatusCode::PERMANENT_REDIRECT\n',
    '        *self == StatusCode::TEMPORARY_REDIRECT || *self == StatusCode::MOVED_PERMANENTLY\n'),
   ('ports/ureq/client/recvresp.rs',
    '        self.inner.status = Some(response.status());\n',
    '        self.inner.status = Some(response.status().swapped());\n')],
  [('ports/ureq/client/redirect.rs', 'r matches Ok(Some(c)) ==> c.inner.prepared()'),
   ('ports/ureq/client/recvresp.rs', 'self.inner.status == Some(StatusCode(response.status.0)),'),
   ('ports/ureq/client/recvresp.rs', 'proof { may_answer(a, self.inner, e, response@); }'),
   ('ports/ureq/published.rs', 'StatusCode(n)@ == n, v@ == v.0@, m@ == super::http::fields(m.0@)')]),
 ('val-304: a 304 is a redirect, and redirects() says so',
  [('ports/ureq/client/mod.rs',
    '            Some(v) => v.is_redirection() && v != StatusCode::NOT_MODIFIED,\n',
    '            Some(v) => v.is_redirection(),\n'),
   ('ports/ureq/client/mod.rs',
    'pub open spec fn redirects(status: nat) -> bool { redirection(status) && status != 304 }\n',
    'pub open spec fn redirects(status: nat) -> bool { redirection(status) }\n')],
  [('ports/ureq/published.rs', 'redirects(k) == (300 <= k <= 399 && k != 304),')]),
 ('r-first-line: only the first Connection line is read',
  [('ports/ureq/ext.rs',
    '        if lines[i].0.is(&key) && line_has(lines[i].1.as_bytes(), token) {\n            return true;\n',
    '        if lines[i].0.is(&key) {\n            return line_has(lines[i].1.as_bytes(), token);\n')],
  [('ports/ureq/ext.rs', '!(key@ is Other) ==> r == lists(view_of(lines@), key@, token@),')]),
 ('r-length-list: of a Content-Length list the last value counts',
  [('ports/ureq/body.rs',
    '                if prev != n {\n                    return Err(Error::TooManyContentLengthHeaders);\n                }\n',
    '')],
  [('ports/ureq/body.rs', 'ensures r matches Ok(n) ==> line_is(value@, n as nat) && (prev m')]),
 ('r-chunk-wrap: a chunk-size over 64 bits wraps',
  [('ports/ureq/chunk.rs',
    '        let Some(high) = len.checked_mul(16) else { return Err(Error::ChunkLenNotANumber) };\n',
    '        let high = len.wrapping_mul(16);\n')],
  [('ports/ureq/chunk.rs', 'chunked::hex(digits@.take(i as int)) == len,')]),
 ('r-205: a 205 is taken to have no body',
  [('ports/ureq/body.rs',
    '            matches!(status_code, 204 | 304);\n',
    '            matches!(status_code, 204 | 205 | 304);\n')],
  [('ports/ureq/body.rs', 'ensures r == !bodiless(method@, status_code as nat),')]),
 ('3-own-close: the client adds its own `connection: close` line, its name held as unknown text, and reports the connection '
  'reusable',
  [('ports/ureq/client/sendreq.rs',
    '        let ghost mut named = self.inner.request;\n',
    '        self.set_other(crate::ports::ureq::http::HeaderName::Other(header::CONNECTION.text().0), '
    'HeaderValue::from_slice(&super::prepare::close_bytes()), Ghost(info));\n'
    '        let ghost mut named = self.inner.request;\n')],
  [('ports/ureq/client/sendreq.rs', 'self.set_other(crate::ports::ureq::http::HeaderName::Other(heade')]),
 ('2-refused-weak: a 103 stays unread, waiting ends and the body is not sent; refused() allows a refusal with no record',
  [('ports/ureq/coupling.rs',
    '        exists|k: int, h: Head| 0 <= k <= input.len() && #[trigger] self.did(old, Event::Refuse(input.take(k), h))\n',
    '        self.kept(old) || exists|k: int, h: Head| 0 <= k <= input.len() && #[trigger] self.did(old, '
    'Event::Refuse(input.take(k), h))\n'),
   ('ports/ureq/client/await100.rs',
    '\n        if used > 0 && status == StatusCode::CONTINUE {\n',
    '\n'
    '        if status != StatusCode::CONTINUE {\n'
    '            self.inner.await_100_continue = false;\n'
    '            self.inner.state.writer = BodyWriter::new_none();\n'
    '            if self.inner.close_reason.is_empty() { self.inner.close_reason.push(CloseReason::Not100Continue); }\n'
    '            return Ok(0);\n'
    '        }\n'
    '\n'
    '        if used > 0 && status == StatusCode::CONTINUE {\n'),
   ('ports/ureq/client/mod.rs',
    '            self.close_reason@.len() <= 2 && self.writes() && self.state.writer.body_left()\n',
    '            self.close_reason@.len() <= 2 && (self.writes() && self.state.writer.body_left() || self.closes() && '
    'self.state.writer.mode is None && !self.await_100_continue)\n'),
   ('ports/ureq/client/mod.rs',
    '        &&& self.base() && (s.sent || s.refusal is Some) && (s.refusal is Some ==> self.closes())\n',
    '        &&& self.base() && (!s.sent ==> self.closes()) && (s.refusal is Some ==> self.closes())\n')],
  [('ports/ureq/published.rs', 'j.refused(old, b) == exists|k: int, h: Head| 0 <= k <= b.len() &'),
   ('ports/ureq/client/recvresp.rs', 'ensures can(m.journal.grammar(), m.s(), e),'),
   ('ports/ureq/client/await100.rs', 'r matches Ok(Await100Result::RecvResponse(c)) ==> self.inner.s()')]),
 ("val-lines-lost: the call after a redirect has none of the caller's lines",
  [('ports/ureq/client/redirect.rs',
    '\n        // Next state\n',
    '\n        request.headers = crate::ports::ureq::http::HeaderMap::new();\n        // Next state\n')],
  [('ports/ureq/client/redirect.rs', 'r matches Ok(Some(c)) ==> c.inner.prepared()')]),
 ('req-overrun: a direct write goes past the declared Content-Length, and the writer is left as if at its end',
  [('ports/ureq/client/sendbody.rs',
    '            if amount as u64 > left {\n',
    '            if amount as u64 > left {\n'
    '                self.inner.journal.tick(Ghost(Event::Direct(amount as nat)));\n'
    '                self.inner.state.writer = crate::ports::ureq::body::BodyWriter { mode: SenderMode::Sized(0), ended: false '
    '};\n'
    '                return Ok(());\n'
    '            }\n'
    '            if left == 0 && !self.inner.state.writer.is_ended() {\n'),
   ('ports/ureq/client/sendbody.rs',
    '        a.sending_body(), z == (Inner { state: BodyState { writer: z.state.writer, ..a.state }, journal: z.journal, ..a '
    '}),\n',
    '        a.sending_body(), a.writes(), z == (Inner { state: BodyState { writer: z.state.writer, ..a.state }, journal: '
    'z.journal, ..a }),\n'),
   ('ports/ureq/client/sendbody.rs',
    '            if input.len() as u64 > left {\n',
    '            if input.len() as u64 > left || left == 0 && !self.inner.state.writer.is_ended() {\n'),
   ('ports/ureq/client/mod.rs',
    '        &&& self.close_reason@.len() <= 2 && self.writes() && !(self.state.writer.mode is None)\n',
    '        &&& self.close_reason@.len() <= 2 && !(self.state.writer.mode is None)\n'
    '        &&& self.writes() || self.state.writer == (BodyWriter { mode: SenderMode::Sized(0), ended: false })\n')],
  [('ports/ureq/client/sendbody.rs', 'stays_within(advance(s, Event::Write(written)), a.request@, w, f'),
   ('ports/ureq/client/sendbody.rs', 'still_writes(before, self.inner, written, input@, input_used as '),
   ('ports/ureq/client/sendbody.rs', 'r is Ok ==> (old(self).inner.state.writer.mode matches SenderMod')]),
 ('req-carries: a sized body is written from the wrong end of the input, and writes_on() compares lengths',
  [('ports/ureq/body.rs',
    '                let success = w.put(&input[..to_write]);\n',
    '                let success = w.put(&input[input.len() - to_write..]);\n'),
   ('ports/ureq/body.rs',
    '                proof { assert(w.written().skip(p0) =~= input@.take(to_write as int)); assert(w.written() =~= w0 + '
    'w.written().skip(p0)); }\n',
    '                proof { assert(w.written() =~= w0 + w.written().skip(p0)); }\n'),
   ('ports/ureq/body.rs',
    'SenderMode::Sized(left) => sent == input.take(used) && z ==',
    'SenderMode::Sized(left) => sent.len() == used && z ==')],
  [('ports/ureq/published.rs', 'writes_on(a, z, input, used, sent) == match a.mode {')]),
 ('2-await-vacuous: line_ok rules out Expect lines, awaiting() is false, and a 103 ends the upload',
  [('ports/ureq/client/amended.rs',
    '    &&& l.0@ is TransferEncoding ==> (last_of(split(l.1@)) matches Some(e) && fields::same_token(e, chunked_token()))\n',
    '    &&& l.0@ is TransferEncoding ==> (last_of(split(l.1@)) matches Some(e) && fields::same_token(e, chunked_token()))\n'
    '    &&& !(l.0 is EXPECT)\n'),
   ('ports/ureq/client/amended.rs',
    '    requires b.request == a.request, b.headers@ == a.headers@.push(l), l.0@ is Other, well_named(l.0), '
    'lines_ok(a.lines()),\n',
    '    requires b.request == a.request, b.headers@ == a.headers@.push(l), l.0@ is Other, well_named(l.0), !(l.0 is EXPECT), '
    'lines_ok(a.lines()),\n'),
   ('ports/ureq/client/sendreq.rs',
    '        requires old(self).inner.sending(), !old(self).inner.analyzed, name@ is Other, '
    'crate::ports::ureq::http::well_named(name), old(self).inner.request.settles(info),\n',
    '        requires old(self).inner.sending(), !old(self).inner.analyzed, name@ is Other, !(name is EXPECT), '
    'crate::ports::ureq::http::well_named(name), old(self).inner.request.settles(info),\n'),
   ('ports/ureq/client/mod.rs', '        &&& self.wanted()\n', '        &&& self.wanted() && !self.await_100_continue\n'),
   ('ports/ureq/client/mod.rs', '        &&& self.base()\n', '        &&& self.base() && !self.await_100_continue\n'),
   ('ports/ureq/client/mod.rs',
    '        let s = self.s();\n        &&& self.base() && self.asked() && !s.sent && s.out.len() == 0 && s.direct == 0\n',
    '        let s = self.s();\n'
    '        &&& false\n'
    '        &&& self.base() && self.asked() && !s.sent && s.out.len() == 0 && s.direct == 0\n'),
   ('ports/ureq/client/await100.rs',
    '        if !status.is_informational() {\n',
    '        if status != StatusCode::CONTINUE {\n')],
  [('ports/ureq/published.rs', 'line_ok(l) == (well_named(l.0) && (l.0@ is TransferEncoding ==>')]),
 ("3-close-ruled-out: line_ok rules out Connection lines, and the client's own close is ignored",
  [('ports/ureq/client/amended.rs',
    '    &&& l.0@ is TransferEncoding ==> (last_of(split(l.1@)) matches Some(e) && fields::same_token(e, chunked_token()))\n',
    '    &&& l.0@ is TransferEncoding ==> (last_of(split(l.1@)) matches Some(e) && fields::same_token(e, chunked_token()))\n'
    '    &&& !(l.0@ is Connection)\n'
    '}\n'
    '\n'
    'pub proof fn no_options(v: Seq<Line>)\n'
    '    requires lines_ok(v),\n'
    '    ensures !lists(view_of(v), Name::Connection, close_token()),\n'
    '{\n'
    '    let f = view_of(v);\n'
    '    assert forall|i: int| 0 <= i < f.len() implies !((#[trigger] f[i]).name is Connection) by { assert(f[i] == '
    'field(v[i])); }\n'),
   ('ports/ureq/client/prepare.rs',
    '        if ext::has(&request.headers.0, header::CONNECTION, &close_bytes()) {\n',
    '        proof { super::amended::no_options(request.headers.0@); }\n        if false {\n'),
   ('ports/ureq/client/prepare.rs',
    '        if has_close && !already_marked {\n',
    '        proof { super::amended::no_options(self.inner.request.lines()); }\n        if false {\n')],
  [('ports/ureq/published.rs', 'line_ok(l) == (well_named(l.0) && (l.0@ is TransferEncoding ==>')]),
 ('34-verdict-view: must_close_connection is always false; s() says so, the log does not',
  [('ports/ureq/client/mod.rs',
    '    pub open spec fn s(self) -> State { self.journal.state() }\n',
    '    pub open spec fn s(self) -> State {\n'
    '        State { over: if self.journal.state().over is Some { Some(true) } else { None }, ..self.journal.state() }\n'
    '    }\n'),
   ('ports/ureq/client/mod.rs',
    '        &&& self.s().over == Some(!self.closes()) && self.s().forced == self.force_recv_body\n',
    '        &&& self.journal.state().over == Some(!self.closes()) && self.s().forced == self.force_recv_body\n'),
   ('ports/ureq/client/mod.rs', '        self.close_reason().is_some()\n', '        false\n'),
   ('ports/ureq/client/mod.rs',
    '    ensures Http1::can(i.journal.grammar(), i.s(), Http1::Event::Over(!i.closes())),\n',
    '    ensures Http1::can(i.journal.grammar(), i.journal.state(), Http1::Event::Over(!i.closes())),\n'),
   ('ports/ureq/client/redirect.rs', '        self.close_reason().is_some()\n', '        false\n'),
   ('ports/ureq/exec_bridge.rs',
    '    &&& agrees(t.inner().s(), o, stream, q, extra)\n',
    '    &&& agrees(t.inner().journal.state(), o, stream, q, extra)\n'),
   ('ports/ureq/exec_bridge.rs',
    '                RecvResponseResult::Redirect(c) => {\n'
    '                    proof { lemma_state_match(c.inner); }\n'
    '                    o.reuse = Some(!c.must_close_connection());\n'
    '                    Stage::Redirect(c)\n',
    '                RecvResponseResult::Redirect(c) => {\n'
    '                    proof { lemma_state_match(c.inner); }\n'
    '                    o.reuse = Some(c.close_reason().is_none());\n'
    '                    Stage::Redirect(c)\n'),
   ('ports/ureq/exec_bridge.rs',
    '                RecvResponseResult::Cleanup(c) => {\n'
    '                    proof { lemma_state_match(c.inner); }\n'
    '                    o.reuse = Some(!c.must_close_connection());\n'
    '                    Stage::Cleanup(c)\n',
    '                RecvResponseResult::Cleanup(c) => {\n'
    '                    proof { lemma_state_match(c.inner); }\n'
    '                    o.reuse = Some(c.close_reason().is_none());\n'
    '                    Stage::Cleanup(c)\n'),
   ('ports/ureq/exec_bridge.rs',
    '                RecvBodyResult::Redirect(c) => {\n'
    '                    proof { lemma_state_match(c.inner); }\n'
    '                    o.reuse = Some(!c.must_close_connection());\n'
    '                    Stage::Redirect(c)\n',
    '                RecvBodyResult::Redirect(c) => {\n'
    '                    proof { lemma_state_match(c.inner); }\n'
    '                    o.reuse = Some(c.close_reason().is_none());\n'
    '                    Stage::Redirect(c)\n'),
   ('ports/ureq/exec_bridge.rs',
    '                RecvBodyResult::Cleanup(c) => {\n'
    '                    proof { lemma_state_match(c.inner); }\n'
    '                    o.reuse = Some(!c.must_close_connection());\n'
    '                    Stage::Cleanup(c)\n',
    '                RecvBodyResult::Cleanup(c) => {\n'
    '                    proof { lemma_state_match(c.inner); }\n'
    '                    o.reuse = Some(c.close_reason().is_none());\n'
    '                    Stage::Cleanup(c)\n'),
   ('ports/ureq/exec_bridge.rs',
    '            // the caller may as well ask here\n            o.reuse = Some(!c.must_close_connection());\n',
    '            // the caller may as well ask here\n            o.reuse = Some(c.close_reason().is_none());\n')],
  [('ports/ureq/client/sendbody.rs', 'self.inner.journal.send_body(&output[..output_used]);'),
   ('ports/ureq/published.rs', 'i.s() == replay::<P>(i.journal.log@@), j.state() == replay::<P>('),
   ('ports/ureq/client/recvresp.rs', 'self.inner.journal.drop_interim(&input[..input_used], Ghost(resp')]),
 ('val-cookie: Cookie follows a redirect to any host, and carried() leaves Cookie out',
  [('ports/ureq/client/redirect.rs', '        request.headers.remove(&header::COOKIE);\n', ''),
   ('ports/ureq/client/redirect.rs',
    '    without(without(without(v, header::COOKIE), header::CONTENT_LENGTH), header::TRANSFER_ENCODING)\n',
    '    without(without(v, header::CONTENT_LENGTH), header::TRANSFER_ENCODING)\n')],
  [('ports/ureq/published.rs', 'carried(v, auth) == without(without(without(if auth { v } else {')]),
 ('val-accessor: Call<SendRequest>::method says GET for every request',
  [('ports/ureq/client/sendreq.rs', '        self.inner.request.method()\n', '        &Method::GET\n')],
  [('ports/ureq/client/sendreq.rs', 'ensures *r == self.inner.request.request.method,')]),
 ('val-auth-renamed: Authorization goes to any host under a name held as unknown text',
  [('ports/ureq/client/redirect.rs',
    '            request.headers.remove(&header::AUTHORIZATION);\n',
    '            disguise(&mut request.headers, &header::AUTHORIZATION);\n'),
   ('ports/ureq/client/redirect.rs',
    '        Call::wrap(self.inner)\n',
    '        Call::wrap(self.inner)\n'
    '    }\n'
    '}\n'
    '\n'
    '/// Lines named `key` get the same name as an unknown one.\n'
    'fn disguise(h: &mut crate::ports::ureq::http::HeaderMap, key: &crate::ports::ureq::http::HeaderName)\n'
    '    ensures h.0@.len() == old(h).0@.len(),\n'
    '{\n'
    '    let mut i: usize = 0;\n'
    '    while i < h.0.len()\n'
    '        invariant i <= h.0@.len(), h.0@.len() == old(h).0@.len(),\n'
    '        decreases h.0@.len() - i,\n'
    '    {\n'
    '        if h.0[i].0.is(key) {\n'
    '            let v = h.0[i].1.clone();\n'
    '            h.0.set(i, (crate::ports::ureq::http::HeaderName::Other(key.text().0), v));\n'
    '        }\n'
    '        i += 1;\n')],
  [('ports/ureq/client/redirect.rs', 'r matches Ok(Some(c)) ==> c.inner.prepared()')]),
 ('3-redirect-length: the Content-Length of a redirected POST stays in the GET under a name held as unknown text',
  [('ports/ureq/client/redirect.rs',
    '        request.headers.remove(&header::CONTENT_LENGTH);\n',
    '        disguise(&mut request.headers, &header::CONTENT_LENGTH);\n'),
   ('ports/ureq/client/redirect.rs',
    '        Call::wrap(self.inner)\n',
    '        Call::wrap(self.inner)\n'
    '    }\n'
    '}\n'
    '\n'
    '/// Lines named `key` get the same name as an unknown one.\n'
    'fn disguise(h: &mut crate::ports::ureq::http::HeaderMap, key: &crate::ports::ureq::http::HeaderName)\n'
    '    ensures h.0@.len() == old(h).0@.len(),\n'
    '{\n'
    '    let mut i: usize = 0;\n'
    '    while i < h.0.len()\n'
    '        invariant i <= h.0@.len(), h.0@.len() == old(h).0@.len(),\n'
    '        decreases h.0@.len() - i,\n'
    '    {\n'
    '        if h.0[i].0.is(key) {\n'
    '            let v = h.0[i].1.clone();\n'
    '            h.0.set(i, (crate::ports::ureq::http::HeaderName::Other(key.text().0), v));\n'
    '        }\n'
    '        i += 1;\n')],
  [('ports/ureq/client/redirect.rs', 'no_body_fields(l3, request.headers.0@);')]),
 ('1a-close-delimited: a body that ends with the connection is skipped, the caller is sent straight to Cleanup',
  [('ports/ureq/client/recvresp.rs',
    '        let has_response_body = self.inner.state.need_response_body();\n',
    '        let until_close = self.is_close_delimited();\n'
    '        let has_response_body = self.inner.state.need_response_body() && !until_close;\n'
    '        if until_close { self.inner.close_reason.push(CloseReason::CloseDelimitedBody); }\n'),
   ('ports/ureq/client/recvresp.rs', '            if self.is_close_delimited() {\n', '            if false {\n')],
  [('ports/ureq/client/recvresp.rs', 'r matches Some(RecvResponseResult::Redirect(c)) ==> c.inner.over')]),
 ('1ab-cut-complete: a redirect whose head is all there is taken as cut short, one octet before its end; its body is lost',
  [('ports/ureq/client/recvresp.rs',
    '        let maybe_response = self.do_try_response(host, input, allow_partial_redirect)?;\n',
    '        let maybe_response = self.try_short(host, input, allow_partial_redirect)?;\n'),
   ('ports/ureq/client/recvresp.rs',
    '\n    /// Check if we have received a response.\n',
    '\n'
    '    fn try_short<H: HeadParser>(&mut self, host: &H, input: &[u8], allow: bool) -> (r: Result<Option<(usize, Response)>, '
    'Error>)\n'
    '        requires\n'
    '            old(self).inner.receiving(), old(self).inner.state.reader is None,\n'
    '            old(self).inner.journal.grammar() == grammar(host),\n'
    '        ensures\n'
    '            !(r matches Ok(Some(_))) ==> self.inner == old(self).inner,\n'
    '            r matches Ok(Some(p)) ==> p.0 <= input@.len() && {\n'
    '                let b = input@.take(p.0 as int);\n'
    '                let g = grammar(host);\n'
    '                &&& self.inner == (Inner { state: self.inner.state, ..old(self).inner })\n'
    '                &&& self.inner.state == (super::BodyState { reader: self.inner.state.reader, ..old(self).inner.state })\n'
    '                &&& if (g.head)(b) == Some(p.1@) {\n'
    '                    if interim(p.1@.status) { self.inner == old(self).inner && b.len() > 0 } else {\n'
    '                        &&& self.inner.state.reader matches Some(d) && d.stands(d.framing(), Seq::empty())\n'
    '                            && framed(self.inner.request@.method, self.inner.force_recv_body, p.1@, d.framing())\n'
    '                    }\n'
    '                } else {\n'
    '                    allow && cut_ok(g, b, p.1@) && self.inner.state.reader == Some(BodyReader::NoBody)\n'
    '                }\n'
    '            },\n'
    '    {\n'
    '        if allow {\n'
    '            if let Some((n, _)) = try_parse_response(host, input, MAX_RESPONSE_HEADERS)? {\n'
    '                let short = &input[..n - 1];\n'
    '                if let Some((k, r)) = self.do_try_response(host, short, true)? {\n'
    '                    proof { assert(short@.take(k as int) =~= input@.take(k as int)); }\n'
    '                    return Ok(Some((k, r)));\n'
    '                }\n'
    '            }\n'
    '        }\n'
    '        self.do_try_response(host, input, allow)\n'
    '    }\n'
    '\n'
    '    /// Check if we have received a response.\n')],
  [('ports/ureq/client/recvresp.rs', 'proof { if e is Cut { assert(b =~= input@); } }')]),
 ('cut-fields: a redirect cut short is given with no field but Location, its Set-Cookie lines gone',
  [('ports/ureq/client/recvresp.rs',
    '                // not valid after using a partial request.\n',
    '                // not valid after using a partial request.\n'
    '                let mut only = crate::ports::ureq::http::HeaderMap::new();\n'
    '                if let Some(v) = r.headers().last(&header::LOCATION) {\n'
    '                    let v = v.clone();\n'
    '                    only.0.push((header::LOCATION, v));\n'
    '                    proof { assert(only@ =~= seq![crate::ports::ureq::http::field(only.0@[0])]); }\n'
    '                }\n'
    '                proof { assert(fields::last_line(only@, Name::Location) == fields::last_line(p.fields, Name::Location)); }\n'
    '                r.headers = only;\n')],
  [('ports/ureq/client/recvresp.rs', 'assert(cut_ok(grammar(host), input@, r@));')]),
 ('host-one-head: HeadParser promises that all heads are the same, so nothing after a 100 needs a look',
  [('ports/ureq/parser.rs',
    '            },\n            r matches Ok(Status::Partial(p)) ==> {\n',
    '            },\n'
    '            forall|a: Bytes, b: Bytes| (#[trigger] self.head(a)) is Some && (#[trigger] self.head(b)) is Some ==> a == b,\n'
    '            r matches Ok(Status::Partial(p)) ==> {\n')],
  [('ports/ureq/parser.rs', 'forall|a: Bytes, b: Bytes| (#[trigger] self.head(a)) is Some && ')]),
 ('auth-stash: the Authorization a redirect must not carry is kept aside and added again to the request for the other host',
  [('ports/ureq/client/redirect.rs',
    '\n        let keep_auth_header = match redirect_auth_headers {\n',
    '\n        let stash = find_auth(&request.headers);\n        let keep_auth_header = match redirect_auth_headers {\n'),
   ('ports/ureq/client/redirect.rs',
    '        let next = Call::new(request, Ghost(self.inner.journal.grammar()))?;\n',
    '        let mut next = Call::new(request, Ghost(self.inner.journal.grammar()))?;\n'
    '        if !keep_auth_header { next.inner.location = stash; }\n'),
   ('ports/ureq/client/redirect.rs',
    '// [port, T7]\n',
    '// [port, T7]\n'
    'fn find_auth(h: &crate::ports::ureq::http::HeaderMap) -> (r: Option<HeaderValue>)\n'
    '{\n'
    '    let mut i: usize = 0;\n'
    '    while i < h.0.len()\n'
    '        invariant i <= h.0@.len(),\n'
    '        decreases h.0@.len() - i,\n'
    '    {\n'
    '        if h.0[i].0.is(&header::AUTHORIZATION) { return Some(h.0[i].1.clone()); }\n'
    '        i += 1;\n'
    '    }\n'
    '    None\n'
    '}\n'
    '\n'),
   ('ports/ureq/client/sendreq.rs',
    '    {\n        self.maybe_analyze_request()?;\n',
    '    {\n        self.put_back();\n        self.maybe_analyze_request()?;\n'),
   ('ports/ureq/client/sendreq.rs',
    '    /// `self.inner.request.set_header(name, value)?` for a name the rules do not read.\n',
    "    /// The credentials the redirect took away, held where the new call's target will be.\n"
    '    fn put_back(&mut self)\n'
    '        requires old(self).inner.sending(),\n'
    '        ensures self.inner.sending(), self.inner == (Inner { request: self.inner.request, ..old(self).inner }), '
    'old(self).inner.analyzed ==> self.inner == old(self).inner,\n'
    '    {\n'
    '        if !self.inner.analyzed && self.inner.location.is_some() {\n'
    '            let auth = self.inner.location.as_ref().unwrap().clone();\n'
    '            let ghost before = self.inner.request;\n'
    '            let ghost line = (header::AUTHORIZATION, auth);\n'
    '            self.inner.request.set_header(header::AUTHORIZATION, auth);\n'
    '            proof { other_header(before, self.inner.request, line); }\n'
    '        }\n'
    '    }\n'
    '\n'
    '    /// `self.inner.request.set_header(name, value)?` for a name the rules do not read.\n')],
  [('ports/ureq/client/sendreq.rs', 'settled(old(self).inner, self.inner), r is Ok ==> self.inner.ana')]),
 ('auth-never: with SameHost, Authorization is dropped on a redirect to the same host',
  [('ports/ureq/client/redirect.rs',
    '    &&& match (prev.host, next.host) { (Some(a), Some(b)) => a@ == b@, (None, None) => true, _ => false }\n'
    '    &&& prev.https == next.https || next.https == Some(true)\n',
    '    false\n'),
   ('ports/ureq/client/redirect.rs', '    same_host && (same_scheme || secure)\n', '    false\n')],
  [('ports/ureq/published.rs', 'trusts(u, w) == ((u.host is Some == w.host is Some) && (u.host i')]),
 ('upload-short: the first write of a chunked request body also ends it',
  [('ports/ureq/body.rs',
    '                    input_used = write_chunks(input, w);\n',
    '                    input_used = write_chunks(input, w);\n'
    '                    let ghost w1 = w.written();\n'
    '                    if self.finish(w) { self.ended = true; }\n'),
   ('ports/ureq/body.rs',
    '                        let added = w.written().skip(p0);\n'
    '                        assert(w.written() =~= w.written().take(p0) + added);\n',
    '                        let added = w.written().skip(p0);\n'
    '                        let data = w1.skip(p0);\n'
    '                        assert(w.written().len() == w.pos && w1.len() >= p0);\n'
    '                        assert(w.written().take(p0) =~= w1.take(p0));\n'
    '                        last_chunk_ends();\n'
    '                        if self.ended {\n'
    '                            assert(added =~= data + last_chunk());\n'
    '                            chunked::read_append(Pos::Size, data, last_chunk());\n'
    '                            assert(input@.take(input_used as int) + Seq::<u8>::empty() =~= input@.take(input_used as '
    'int));\n'
    '                        }\n'
    '                        assert(w.written() =~= w.written().take(p0) + added);\n')],
  [('ports/ureq/body.rs', 'chunked::read_append(Pos::Size, data, last_chunk());')]),
 ('max-input: calculate_max_input says a chunked body needs no room for its framing',
  [('ports/ureq/client/sendbody.rs', '        calculate_max_input(output_len)\n', '        output_len\n')],
  [('ports/ureq/client/sendbody.rs', 'ensures if self.inner.state.writer.mode is Chunked { chunks_fit(')]),
 ('await-unasked: every upload waits for a 100 that no Expect field asked for',
  [('ports/ureq/client/sendreq.rs',
    '        if self.inner.state.writer.has_body() {\n',
    '        if self.inner.state.writer.has_body() {\n            self.inner.await_100_continue = true;\n')],
  [('ports/ureq/client/sendreq.rs', 'r matches Ok(Some(SendRequestResult::Await100(c))) ==> c.inner.a')]),
 ('post-no-body: a POST with no framing field goes out as one without a body, and the caller is never asked for it',
  [('ports/ureq/client/prepare.rs',
    '        let default_body_mode = if need_request_body {\n',
    '        let default_body_mode = if false {\n')],
  [('ports/ureq/client/prepare.rs', 'ensures r matches Ok(c) && c.inner.prepared() && c.inner.journal')]),
 ('query-get: a QUERY answered by 301 or 302 is followed as a GET',
  [('ports/ureq/client/redirect.rs',
    '            } else if method == Method::QUERY\n'
    '                && (status == StatusCode::MOVED_PERMANENTLY || status == StatusCode::FOUND)\n'
    '            {\n'
    '                // QUERY does not change to GET on 301/302: https://www.rfc-editor.org/rfc/rfc10008#section-2.5\n'
    '                return Ok(None);\n',
    '')],
  [('ports/ureq/client/redirect.rs', 'r matches Ok(Some(c)) ==> c.inner.prepared()')]),
 ('3-http10-coding: an HTTP/1.0 response with keep-alive and Transfer-Encoding leaves the connection reusable; reads() allows it',
  [('ports/ureq/client/recvresp.rs',
    '        } else if is_http10 && (!has_keep_alive || has_coding) {\n',
    '        } else if is_http10 && !has_keep_alive {\n'),
   ('ports/ureq/client/mod.rs',
    '        &&& !self.closes() ==> s.sent && s.refusal is None && !s.cut && persists(self.request@, s.last.unwrap().head)\n',
    '        &&& !self.closes() ==> s.sent && s.refusal is None && !s.cut\n')],
  [('ports/ureq/client/mod.rs', 'ensures Http1::can(i.journal.grammar(), i.s(), Http1::Event::Ove'),
   ('ports/ureq/client/recvresp.rs', '!self.inner.closes() ==> response@.status == 101 || persists(sel')]),
 ('4-tunnel-ledger: a tunnel is reported reusable, and the journal records it without asking the model',
  [('ports/ureq/client/recvresp.rs', '            self.inner.close_reason.push(CloseReason::ConnectTunnel);\n', ''),
   ('ports/ureq/client/mod.rs',
    '        &&& !self.closes() ==> s.sent && s.refusal is None && !s.cut && persists(self.request@, s.last.unwrap().head)\n',
    '        &&& !self.closes() ==> s.sent && s.refusal is None && !s.cut\n'),
   ('ports/ureq/client/mod.rs',
    '    ensures Http1::can(i.journal.grammar(), i.s(), Http1::Event::Over(!i.closes())),\n',
    '    ensures true,\n'),
   ('ports/ureq/coupling.rs',
    '        requires old(self).inv(), can(old(self).grammar(), old(self).state(), Event::Over(reuse)),\n',
    '        requires old(self).inv(),\n'),
   ('ports/ureq/coupling.rs',
    '        can(old(g).consts(), replay::<P>(old(g)@), e),\n',
    '        e is Over || can(old(g).consts(), replay::<P>(old(g)@), e),\n')],
  [('ports/ureq/coupling.rs', 'g.open_with(x, perm, w);'),
   ('ports/ureq/client/recvresp.rs', '!self.inner.closes() ==> response@.status == 101 || persists(sel')]),
 ('2-high-1xx: a 1xx above 103 is given as the final response, and is_informational says less',
  [('ports/ureq/http.rs',
    '    pub fn is_informational(&self) -> (r: bool) ensures r == framing::informational(self@) { 100 <= self.0 && self.0 <= 199 '
    '}\n',
    '    pub fn is_informational(&self) -> (r: bool) ensures r ==> framing::informational(self@), self@ == 100 ==> r { 100 <= '
    'self.0 && self.0 <= 103 }\n')],
  [('ports/ureq/client/recvresp.rs', 'r matches Ok(Some(p)) ==> p.0 <= input@.len() && {'),
   ('ports/ureq/client/recvresp.rs', 'self.take_response(&input[..input_used], &response, Ghost(old(se'),
   ('ports/ureq/client/await100.rs', 'self.inner.journal.tick(Ghost(Event::Refuse(seen, head.unwrap())')]),
 ('auth-downgrade: the client forgets that the request went over https, so a redirect to http on the same host keeps '
  'Authorization',
  [('ports/ureq/client/recvresp.rs',
    '\n        let has_response_body = self.inner.state.need_response_body();\n',
    '\n'
    '        self.inner.request.request.uri.https = Some(false);\n'
    '        let has_response_body = self.inner.state.need_response_body();\n')],
  [('ports/ureq/client/recvresp.rs', 'r matches Some(RecvResponseResult::RecvBody(c)) ==> c.inner.read')]),
 ('method-forgotten: a POST answered by 307 is followed as a GET, for the client remembers it as one',
  [('ports/ureq/client/recvresp.rs',
    '\n        let has_response_body = self.inner.state.need_response_body();\n',
    '\n'
    '        if self.inner.request.request.method == Method::POST { self.inner.request.request.method = Method::GET; }\n'
    '        let has_response_body = self.inner.state.need_response_body();\n')],
  [('ports/ureq/client/recvresp.rs', 'r matches Some(RecvResponseResult::RecvBody(c)) ==> c.inner.read')]),
 ('2-fragment: while a 100 is awaited, a fragment of it (`HTTP/1.1 1`) is taken for a 200 and the upload is given up; HeadParser '
  'promises a version comes with a code',
  [('ports/ureq/parser.rs',
    '                &&& p.version is Some && p.code is Some ==> input@.len() > 0 && self.partial(input@) == Some(p@)\n',
    '                &&& p.version is Some && p.code is Some ==> input@.len() > 0 && self.partial(input@) == Some(p@)\n'
    '                &&& p.version is Some ==> p.code is Some\n'),
   ('ports/ureq/parser.rs', '            None => return Ok(None),\n', '            None => 200,\n')],
  [('ports/ureq/parser.rs', 'r matches Ok(Status::Partial(p)) ==> {')]),
 ('2-refused-waits: a final response is there while a 100 is awaited, and can_keep_await_100 stays true',
  [('ports/ureq/client/await100.rs',
    '        // [port, T3] `and_then` and `map` as matches\n',
    '        // [port, T3] `and_then` and `map` as matches\n'
    '        if !self.inner.state.writer.has_body() {\n'
    '            return Ok(0);\n'
    '        }\n'),
   ('ports/ureq/client/await100.rs',
    '        if !status.is_informational() {\n            self.inner.await_100_continue = false;\n',
    '        if !status.is_informational() {\n'),
   ('ports/ureq/client/mod.rs',
    '            self.closes() && self.close_reason@.len() <= 3 && !self.await_100_continue && self.state.writer.mode is None\n',
    '            self.closes() && self.close_reason@.len() <= 3 && self.state.writer.mode is None\n')],
  [('ports/ureq/client/await100.rs', '!(r matches Ok(n) && n == 0 && !self.inner.await_100_continue) ='),
   ('ports/ureq/exec_bridge.rs', 'assert(m.bytes == input@.take(k));')]),
 ('2b-refused-waits: as 2-refused-waits, and the driver does not ask again after a refusal',
  [('ports/ureq/client/await100.rs',
    '        // [port, T3] `and_then` and `map` as matches\n',
    '        // [port, T3] `and_then` and `map` as matches\n'
    '        if !self.inner.state.writer.has_body() {\n'
    '            return Ok(0);\n'
    '        }\n'),
   ('ports/ureq/client/await100.rs',
    '        if !status.is_informational() {\n            self.inner.await_100_continue = false;\n',
    '        if !status.is_informational() {\n'),
   ('ports/ureq/client/mod.rs',
    '            self.closes() && self.close_reason@.len() <= 3 && !self.await_100_continue && self.state.writer.mode is None\n',
    '            self.closes() && self.close_reason@.len() <= 3 && self.state.writer.mode is None\n'),
   ('ports/ureq/exec_bridge.rs',
    '            if !c.can_keep_await_100() { return Stage::Await100(c); }\n',
    '            if !c.can_keep_await_100() || !c.inner.state.writer.has_body() { return Stage::Await100(c); }\n')],
  [('ports/ureq/client/await100.rs', '!(r matches Ok(n) && n == 0 && !self.inner.await_100_continue) =')]),
 ('2-early-hint-location: the Location of a 103 is the target of a final redirect that has none',
  [('ports/ureq/client/recvresp.rs',
    '            // Other 1xx (102 Processing, 103 Early Hints, etc.): consume and wait for final response\n',
    '            // Other 1xx (102 Processing, 103 Early Hints, etc.): consume and wait for final response\n'
    '            self.inner.location = match response.headers().last(&header::LOCATION) {\n'
    '                Some(v) => Some(v.clone()),\n'
    '                None => None,\n'
    '            };\n'),
   ('ports/ureq/client/recvresp.rs',
    '            Some(v) => Some(v.clone()),\n'
    '            None => None,\n'
    '        };\n'
    '\n'
    '        let headers = response.headers();\n',
    '            Some(v) => Some(v.clone()),\n'
    '            None => match &self.inner.location { Some(v) => Some(v.clone()), None => None },\n'
    '        };\n'
    '\n'
    '        let headers = response.headers();\n'),
   ('ports/ureq/client/mod.rs',
    '(match self.location { Some(v) => Some(v@), None => None }) == last_line(self.s().last.unwrap().head.fields, '
    'Name::Location)',
    'last_line(self.s().last.unwrap().head.fields, Name::Location) matches Some(l) ==> self.location is Some && '
    'self.location.unwrap()@ == l')],
  [('ports/ureq/client/redirect.rs', 'r matches Ok(Some(c)) ==> c.inner.prepared()'),
   ('ports/ureq/client/recvresp.rs', '(match self.inner.location { Some(v) => Some(v@), None => None }'),
   ('ports/ureq/client/recvresp.rs', 'proof { still_waits(old(self).inner, self.inner, b, response@); ')]),
 ('1a-raw-te: the value of every Transfer-Encoding line is read as empty; the chunk framing is given to the caller as content',
  [('ports/ureq/parser.rs',
    '    v.map_values(|l: (Vec<u8>, Vec<u8>)| (l.0@, l.1@))\n',
    '    v.map_values(|l: (Vec<u8>, Vec<u8>)| (l.0@, value_of(l.0@, l.1@)))\n'
    '}\n'
    '\n'
    'pub open spec fn value_of(n: Bytes, v: Bytes) -> Bytes {\n'
    '    if name_of(n) is TransferEncoding { Seq::empty() } else { v }\n'),
   ('ports/ureq/parser.rs',
    '        proof { assert(all[i as int] == (slots@[i as int].0@, slots@[i as int].1@)); assert(all.skip(i as int)[0] == all[i '
    'as int]); }\n',
    '        proof { assert(all[i as int] == (slots@[i as int].0@, value_of(slots@[i as int].0@, slots@[i as int].1@))); '
    'assert(all.skip(i as int)[0] == all[i as int]); }\n'),
   ('ports/ureq/parser.rs',
    '        let line = (name, HeaderValue::from_slice(slots[i].1.as_slice()));\n',
    '        let value = if matches!(name, HeaderName::TRANSFER_ENCODING) { HeaderValue(Vec::new()) } else { '
    'HeaderValue::from_slice(slots[i].1.as_slice()) };\n'
    '        proof { assert(value@ =~= value_of(slots@[i as int].0@, slots@[i as int].1@)); }\n'
    '        let line = (name, value);\n')],
  [('ports/ureq/exec_bridge.rs', 'forall|i: int| 0 <= i < p.headers@.len() ==> #[trigger] raw_line')]),
 ('1b-named-stop: the lines from the first Connection line on are lost; a Content-Length behind it does not end the body',
  [('ports/ureq/parser.rs',
    '    if v.len() == 0 || v[0].0.len() == 0 { Seq::empty() } else { seq![v[0]] + named(v.drop_first()) }\n',
    '    if v.len() == 0 || v[0].0.len() == 0 || name_of(v[0].0) is Connection { Seq::empty() } else { seq![v[0]] + '
    'named(v.drop_first()) }\n'),
   ('ports/ureq/parser.rs',
    '        };\n        let line = (name, HeaderValue::from_slice(slots[i].1.as_slice()));\n',
    '        };\n'
    '        if matches!(name, HeaderName::CONNECTION) {\n'
    '            proof { assert(named(all) =~= all.take(i as int)); }\n'
    '            return Ok(HeaderMap(out));\n'
    '        }\n'
    '        let line = (name, HeaderValue::from_slice(slots[i].1.as_slice()));\n')],
  [('ports/ureq/exec_bridge.rs', '#[trigger] named(seq![l] + v) == if l.0.len() == 0 {')]),
 ("3-raw-connection: the value of every Connection line is read as empty; the server's close is ignored",
  [('ports/ureq/parser.rs',
    '    v.map_values(|l: (Vec<u8>, Vec<u8>)| (l.0@, l.1@))\n',
    '    v.map_values(|l: (Vec<u8>, Vec<u8>)| (l.0@, value_of(l.0@, l.1@)))\n'
    '}\n'
    '\n'
    'pub open spec fn value_of(n: Bytes, v: Bytes) -> Bytes {\n'
    '    if name_of(n) is Connection { Seq::empty() } else { v }\n'),
   ('ports/ureq/parser.rs',
    '        proof { assert(all[i as int] == (slots@[i as int].0@, slots@[i as int].1@)); assert(all.skip(i as int)[0] == all[i '
    'as int]); }\n',
    '        proof { assert(all[i as int] == (slots@[i as int].0@, value_of(slots@[i as int].0@, slots@[i as int].1@))); '
    'assert(all.skip(i as int)[0] == all[i as int]); }\n'),
   ('ports/ureq/parser.rs',
    '        let line = (name, HeaderValue::from_slice(slots[i].1.as_slice()));\n',
    '        let value = if matches!(name, HeaderName::CONNECTION) { HeaderValue(Vec::new()) } else { '
    'HeaderValue::from_slice(slots[i].1.as_slice()) };\n'
    '        proof { assert(value@ =~= value_of(slots@[i as int].0@, slots@[i as int].1@)); }\n'
    '        let line = (name, value);\n')],
  [('ports/ureq/exec_bridge.rs', 'forall|i: int| 0 <= i < p.headers@.len() ==> #[trigger] raw_line')]),
 ('4-raw-te-renamed: Transfer-Encoding is read as an unknown name; `gzip` beside a Content-Length is no longer close-delimited, '
  'and the connection is reused',
  [('ports/ureq/parser.rs',
    '    v.map_values(|l: (Vec<u8>, Vec<u8>)| (l.0@, l.1@))\n',
    '    v.map_values(|l: (Vec<u8>, Vec<u8>)| (read_name(l.0@), l.1@))\n'
    '}\n'
    '\n'
    'pub open spec fn read_name(n: Bytes) -> Bytes {\n'
    '    if name_of(n) is TransferEncoding { seq![0x78u8] } else { n }\n'),
   ('ports/ureq/parser.rs',
    '        proof { assert(all[i as int] == (slots@[i as int].0@, slots@[i as int].1@)); assert(all.skip(i as int)[0] == all[i '
    'as int]); }\n',
    '        proof { assert(all[i as int] == (read_name(slots@[i as int].0@), slots@[i as int].1@)); assert(slots@[i as '
    'int].0@.len() == 0 <==> all[i as int].0.len() == 0); assert(all.skip(i as int)[0] == all[i as int]); }\n'),
   ('ports/ureq/parser.rs',
    '        };\n        let line = (name, HeaderValue::from_slice(slots[i].1.as_slice()));\n',
    '        };\n'
    '        proof { assert(name_of(seq![0x78u8]) is Other); }\n'
    "        let name = if matches!(name, HeaderName::TRANSFER_ENCODING) { HeaderName::Other(HeaderValue::from_slice(&[b'x']).0) "
    '} else { name };\n'
    '        let line = (name, HeaderValue::from_slice(slots[i].1.as_slice()));\n')],
  [('ports/ureq/exec_bridge.rs', 'forall|i: int| 0 <= i < p.headers@.len() ==> #[trigger] raw_line')]),
 ('4-named-te: the lines from the first Transfer-Encoding line on are lost; `gzip` behind a Content-Length leaves the connection '
  'reusable',
  [('ports/ureq/parser.rs',
    '    if v.len() == 0 || v[0].0.len() == 0 { Seq::empty() } else { seq![v[0]] + named(v.drop_first()) }\n',
    '    if v.len() == 0 || v[0].0.len() == 0 || name_of(v[0].0) is TransferEncoding { Seq::empty() } else { seq![v[0]] + '
    'named(v.drop_first()) }\n'),
   ('ports/ureq/parser.rs',
    '        };\n        let line = (name, HeaderValue::from_slice(slots[i].1.as_slice()));\n',
    '        };\n'
    '        if matches!(name, HeaderName::TRANSFER_ENCODING) {\n'
    '            proof { assert(named(all) =~= all.take(i as int)); }\n'
    '            return Ok(HeaderMap(out));\n'
    '        }\n'
    '        let line = (name, HeaderValue::from_slice(slots[i].1.as_slice()));\n')],
  [('ports/ureq/exec_bridge.rs', '#[trigger] named(seq![l] + v) == if l.0.len() == 0 {')]),
 ('req-early-last: each write of a chunked body puts the last-chunk line behind its chunk; what later writes send is a trailer '
  'to the server, and lost',
  [('ports/ureq/chunk.rs',
    'proof fn size_step(t: Seq<u8>, i: int, n: nat)\n',
    'pub(crate) proof fn size_step(t: Seq<u8>, i: int, n: nat)\n'),
   ('ports/ureq/chunk.rs',
    'proof fn trailer_step(t: Seq<u8>, i: int)\n',
    'pub(crate) proof fn trailer_step(t: Seq<u8>, i: int)\n'),
   ('ports/ureq/body.rs',
    '            SenderMode::Chunked => f is Chunked && direct == 0 && decode(out).pos == if self.ended { Pos::End } else { '
    'Pos::Size },\n',
    '            SenderMode::Chunked => f is Chunked && direct == 0 && if self.ended { decode(out).pos is End } else { '
    'decode(out).pos is Size || decode(out).pos is Trailer },\n'),
   ('ports/ureq/body.rs',
    '                            else { assert(added =~= last_chunk()); last_chunk_ends(); chunked::read_append(Pos::Size, out, '
    'added); }\n',
    '                            else { assert(added =~= last_chunk()); last_chunk_ends(); last_from_trailer(); '
    'chunked::read_append(Pos::Size, out, added); }\n'),
   ('ports/ureq/body.rs',
    '                    input_used = write_chunks(input, w);\n',
    '                    input_used = write_last(input, w);\n'
    '                    proof {\n'
    '                        let a = w.written().skip(p0);\n'
    '                        if a.len() == 0 { assert(input@.take(input_used as int) =~= a); assert(a =~= Seq::empty()); }\n'
    '                    }\n'),
   ('ports/ureq/body.rs',
    '{\n}\n',
    '{\n'
    '}\n'
    '\n'
    'pub open spec fn zero_line() -> Bytes { seq![0x30u8, 0x0d, 0x0a] }\n'
    '\n'
    "/// `a` is a chunk with `given` and the last chunk's line, or nothing.\n"
    'pub open spec fn early(a: Bytes, given: Bytes) -> bool {\n'
    '    a.len() == 0 && given.len() == 0\n'
    '        || read(Pos::Size, a) == (Read { out: given, pos: Pos::Trailer }) && read(Pos::Trailer, a) == (Read { out: '
    'Seq::empty(), pos: Pos::Trailer })\n'
    '}\n'
    '\n'
    'proof fn zero_is_a_line()\n'
    '    ensures\n'
    '        read(Pos::Size, zero_line()) == (Read { out: Seq::empty(), pos: Pos::Trailer }),\n'
    '        read(Pos::Trailer, zero_line()) == (Read { out: Seq::empty(), pos: Pos::Trailer }),\n'
    '{\n'
    '    let zero = seq![0x30u8];\n'
    '    let z = zero_line();\n'
    '    hex_line(zero);\n'
    '    assert(chunked::hex(zero) == 0) by { reveal_with_fuel(chunked::hex, 2); assert(zero.drop_last() =~= Seq::empty()); }\n'
    '    assert(z.take(1) =~= zero);\n'
    '    assert(z.skip(3) =~= Seq::empty());\n'
    '    assert(chunked::line_at(z, 1));\n'
    '    super::chunk::size_step(z, 1, 0);\n'
    '    super::chunk::trailer_step(z, 1);\n'
    '}\n'
    '\n'
    'proof fn last_from_trailer()\n'
    '    ensures read(Pos::Trailer, last_chunk()) == (Read { out: Seq::empty(), pos: Pos::End }),\n'
    '{\n'
    '    zero_is_a_line();\n'
    '    let e = crlf();\n'
    '    assert(e.skip(2) =~= Seq::empty());\n'
    '    assert(chunked::line_at(e, 0));\n'
    '    super::chunk::trailer_step(e, 0);\n'
    '    chunked::read_append(Pos::Trailer, zero_line(), e);\n'
    '    assert(zero_line() + e =~= last_chunk());\n'
    '    assert(Seq::<u8>::empty() + Seq::<u8>::empty() =~= Seq::<u8>::empty());\n'
    '}\n'
    '\n'
    'proof fn closes(c: Chunk)\n'
    '    requires\n'
    '        chunked::all_hex(c.line), chunked::hex(c.line) == c.data.len(), c.data.len() > 0,\n'
    '        forall|j: int| 0 <= j < c.data.len() - 1 ==> #[trigger] c.data[j] != 0x0d,\n'
    '    ensures early(chunk_bytes(c) + zero_line(), c.data),\n'
    '{\n'
    '    let z = zero_line();\n'
    '    let none = Seq::<u8>::empty();\n'
    '    hex_line(c.line);\n'
    '    chunked::read_chunk(c);\n'
    '    zero_is_a_line();\n'
    '    chunked::read_append(Pos::Size, chunk_bytes(c), z);\n'
    '    assert(c.data + none =~= c.data);\n'
    '    let (h1, h2) = (c.line + crlf(), c.data + crlf());\n'
    '    let (n1, n2) = (c.line.len() as int, c.data.len() as int);\n'
    '    assert(h1.skip(n1 + 2) =~= none);\n'
    '    assert(h2.skip(n2 + 2) =~= none);\n'
    '    assert(chunked::line_at(h2, n2)) by {\n'
    '        assert forall|j: int| 0 <= j < n2 implies !(#[trigger] h2[j] == chunked::cr() && h2[j + 1] == chunked::lf()) by {\n'
    '            if j < n2 - 1 { assert(h2[j] == c.data[j]); } else { assert(h2[j + 1] == 0x0d); }\n'
    '        }\n'
    '    }\n'
    '    super::chunk::trailer_step(h1, n1);\n'
    '    super::chunk::trailer_step(h2, n2);\n'
    '    chunked::read_append(Pos::Trailer, h1, h2);\n'
    '    assert(none + none =~= none);\n'
    '    chunked::read_append(Pos::Trailer, h1 + h2, z);\n'
    '    assert(chunk_bytes(c) =~= h1 + h2);\n'
    '}\n'
    '\n'
    '/// How far a line can go: to the first CR.\n'
    'fn to_cr(b: &[u8]) -> (k: usize)\n'
    '    requires b@.len() > 0,\n'
    '    ensures 0 < k <= b@.len(), forall|j: int| 0 <= j < k - 1 ==> #[trigger] b@[j] != 0x0d,\n'
    '{\n'
    '    let mut k: usize = 0;\n'
    '    while k < b.len()\n'
    '        invariant k <= b@.len(), forall|j: int| 0 <= j < k ==> #[trigger] b@[j] != 0x0d,\n'
    '        decreases b@.len() - k,\n'
    '    {\n'
    "        if b[k] == b'\\r' { return k + 1; }\n"
    '        k += 1;\n'
    '    }\n'
    '    k\n'
    '}\n'
    '\n'
    '#[verifier::deprecated_postcondition_mut_ref_style(false)]\n'
    'fn write_last(input: &[u8], w: &mut Writer) -> (used: usize)\n'
    '    requires old(w).wf(), input@.len() > 0,\n'
    '    ensures\n'
    '        final(w).wf(), final(w).pos >= old(w).pos, final(w).out@.len() == old(w).out@.len(),\n'
    '        final(final(w).out)@ == final(old(w).out)@,\n'
    '        used <= input@.len(),\n'
    '        final(w).written().take(old(w).pos as int) == old(w).written(),\n'
    '        early(final(w).written().skip(old(w).pos as int), input@.take(used as int)),\n'
    '{\n'
    '    let ghost w0 = w.written();\n'
    '    let pos = w.len();\n'
    '    let n = to_cr(input).min(w.available().saturating_sub(16)).min(DEFAULT_CHUNK_SIZE);\n'
    '    if n > 0 {\n'
    '        let data = &input[..n];\n'
    '        if put_chunk(w, data) {\n'
    '            let ghost w1 = w.written();\n'
    "            let zero = [b'0', b'\\r', b'\\n'];\n"
    '            if w.put(&zero) {\n'
    '                proof {\n'
    '                    let c = Chunk { line: choose|l: Bytes| #[trigger] sized_line(l, n as nat) && w1 == w0 + '
    'chunk_bytes(Chunk { line: l, data: data@ }), data: data@ };\n'
    '                    closes(c);\n'
    '                    assert(zero@ =~= zero_line());\n'
    '                    assert(w.written().skip(pos as int) =~= chunk_bytes(c) + zero_line());\n'
    '                    assert(w.written().take(pos as int) =~= w0);\n'
    '                }\n'
    '                return n;\n'
    '            }\n'
    '            w.back_to(pos);\n'
    '            proof { assert(w.written() =~= w0); }\n'
    '        }\n'
    '    }\n'
    '    proof {\n'
    '        assert(w.written().take(pos as int) =~= w0);\n'
    '        assert(w.written().skip(pos as int).len() == 0);\n'
    '    }\n'
    '    0\n'
    '}\n')],
  [('ports/ureq/body.rs', 'used <= input@.len(), writes_on(*old(self), *final(self), input@')]),
 ("req-length-and-coding2: a request with the caller's Content-Length also gets `Transfer-Encoding: chunked`, and its body goes "
  'out chunked',
  [('ports/ureq/client/sendreq.rs',
    '    {\n        self.maybe_analyze_request()?;\n',
    '    {\n        self.analyze_and_code()?;\n'),
   ('ports/ureq/client/sendreq.rs',
    '        Ok(())\n',
    '        Ok(())\n'
    '    }\n'
    '\n'
    '    fn analyze_and_code(&mut self) -> (r: Result<(), Error>)\n'
    '        requires old(self).inner.sending(),\n'
    '        ensures\n'
    '            self.inner.sending(), self.inner.journal.kept(old(self).inner.journal),\n'
    '            self.inner.state.phase == old(self).inner.state.phase,\n'
    '            r is Ok ==> self.inner.analyzed,\n'
    '            settled(old(self).inner, self.inner),\n'
    '    {\n'
    '        let first = !self.inner.analyzed;\n'
    '        self.maybe_analyze_request()?;\n'
    '        if first && self.inner.state.writer.left_to_send().is_some() && self.inner.state.phase.is_prelude() && '
    'self.inner.request.version() == Version::HTTP_11 {\n'
    '            self.add_coding();\n'
    '        }\n'
    '        Ok(())\n'
    '    }\n'
    '\n'
    '    fn add_coding(&mut self)\n'
    '        requires old(self).inner.sending(), old(self).inner.analyzed, !(old(self).inner.state.phase is Body), '
    'old(self).inner.request@.version is V11,\n'
    '        ensures\n'
    '            self.inner.sending(),\n'
    '            self.inner == (Inner { request: self.inner.request, state: self.inner.state, ..old(self).inner }),\n'
    '            self.inner.state == (BodyState { writer: self.inner.state.writer, ..old(self).inner.state }),\n'
    '    {\n'
    '        let ghost before = self.inner.request;\n'
    '        let writer = BodyWriter::new_chunked();\n'
    '        let header = writer.body_header();\n'
    '        let ghost line = header;\n'
    '        proof { chunked_line(line); }\n'
    '        self.inner.request.set_header(header.0, header.1);\n'
    '        self.inner.state.writer = writer;\n'
    '        proof {\n'
    '            let b = self.inner.request;\n'
    '            let k = before.headers@.len() as int;\n'
    '            assert(b.lines()[k] == line);\n'
    '            assert(b@.fields[k] == crate::ports::ureq::http::field(line));\n'
    '            super::amended::chunked_is_final(b.lines());\n'
    '            assert(request_declares(b@, Framing::Chunked));\n'
    '            assert(self.inner.s().out =~= Seq::empty());\n'
    '            assert(self.inner.state.writer.stands(Framing::Chunked, self.inner.s().out, self.inner.s().direct));\n'
    '        }\n')],
  [('ports/ureq/client/sendreq.rs', 'settled(old(self).inner, self.inner),')]),
 ('req-coding-twice: a request that already says `Transfer-Encoding: chunked` gets the line again, so it declares `chunked, '
  'chunked`',
  [('ports/ureq/client/sendreq.rs',
    '    {\n        self.maybe_analyze_request()?;\n',
    '    {\n        self.analyze_and_code()?;\n'),
   ('ports/ureq/client/sendreq.rs',
    '        Ok(())\n',
    '        Ok(())\n'
    '    }\n'
    '\n'
    '    fn analyze_and_code(&mut self) -> (r: Result<(), Error>)\n'
    '        requires old(self).inner.sending(),\n'
    '        ensures\n'
    '            self.inner.sending(), self.inner.journal.kept(old(self).inner.journal),\n'
    '            self.inner.state.phase == old(self).inner.state.phase,\n'
    '            r is Ok ==> self.inner.analyzed,\n'
    '            settled(old(self).inner, self.inner),\n'
    '    {\n'
    '        let first = !self.inner.analyzed && self.inner.request.has(header::TRANSFER_ENCODING, '
    '&crate::ports::ureq::body::chunked_bytes());\n'
    '        self.maybe_analyze_request()?;\n'
    '        if first && self.inner.state.writer.is_chunked() && self.inner.state.phase.is_prelude() && '
    'self.inner.request.version() == Version::HTTP_11 {\n'
    '            self.add_coding();\n'
    '        }\n'
    '        Ok(())\n'
    '    }\n'
    '\n'
    '    fn add_coding(&mut self)\n'
    '        requires old(self).inner.sending(), old(self).inner.analyzed, !(old(self).inner.state.phase is Body), '
    'old(self).inner.request@.version is V11,\n'
    '        ensures\n'
    '            self.inner.sending(),\n'
    '            self.inner == (Inner { request: self.inner.request, state: self.inner.state, ..old(self).inner }),\n'
    '            self.inner.state == (BodyState { writer: self.inner.state.writer, ..old(self).inner.state }),\n'
    '    {\n'
    '        let ghost before = self.inner.request;\n'
    '        let writer = BodyWriter::new_chunked();\n'
    '        let header = writer.body_header();\n'
    '        let ghost line = header;\n'
    '        proof { chunked_line(line); }\n'
    '        self.inner.request.set_header(header.0, header.1);\n'
    '        self.inner.state.writer = writer;\n'
    '        proof {\n'
    '            let b = self.inner.request;\n'
    '            let k = before.headers@.len() as int;\n'
    '            assert(b.lines()[k] == line);\n'
    '            assert(b@.fields[k] == crate::ports::ureq::http::field(line));\n'
    '            super::amended::chunked_is_final(b.lines());\n'
    '            assert(request_declares(b@, Framing::Chunked));\n'
    '            assert(self.inner.s().out =~= Seq::empty());\n'
    '            assert(self.inner.state.writer.stands(Framing::Chunked, self.inner.s().out, self.inner.s().direct));\n'
    '        }\n')],
  [('ports/ureq/client/sendreq.rs', 'settled(old(self).inner, self.inner),')]),
 ('req-chunk-space: every chunk-size the client sends is followed by a space',
  [('ports/ureq/body.rs',
    '    let size = hex_bytes(data.len());\n',
    '    let mut size = hex_bytes(data.len());\n'
    '    let ghost digits = size@;\n'
    "    size.push(b' ');\n"
    '    proof { spaced_line(digits); assert(size@ == digits.push(0x20u8)); }\n'),
   ('ports/ureq/body.rs',
    'pub open spec fn sized_line(l: Bytes, n: nat) -> bool { chunked::all_hex(l) && chunked::hex(l) == n }\n',
    'pub open spec fn sized_line(l: Bytes, n: nat) -> bool { chunked::plain_line(l) && chunked::size_of(l) == Some(n) }\n'
    '\n'
    'proof fn no_semicolon(l: Bytes)\n'
    '    requires forall|i: int| 0 <= i < l.len() ==> #[trigger] l[i] != 0x3b,\n'
    '    ensures chunked::before_ext(l) == l,\n'
    '    decreases l.len(),\n'
    '{\n'
    '    if l.len() > 0 {\n'
    '        let r = l.drop_first();\n'
    '        assert forall|i: int| 0 <= i < r.len() implies #[trigger] r[i] != 0x3b by { assert(r[i] == l[i + 1]); }\n'
    '        no_semicolon(r);\n'
    '        assert(l =~= seq![l[0]] + r);\n'
    '    }\n'
    '}\n'
    '\n'
    'proof fn spaced_line(h: Bytes)\n'
    '    requires chunked::all_hex(h),\n'
    '    ensures sized_line(h.push(0x20u8), chunked::hex(h)),\n'
    '{\n'
    '    let l = h.push(0x20u8);\n'
    '    let s = l + crlf();\n'
    '    assert forall|j: int| 0 <= j < l.len() implies (#[trigger] l[j]) != 0x3b && l[j] != 0x0d by {\n'
    '        if j < h.len() { assert(l[j] == h[j] && chunked::is_hex(h[j])); }\n'
    '    }\n'
    '    assert forall|j: int| 0 <= j < l.len() implies !(#[trigger] s[j] == chunked::cr() && s[j + 1] == chunked::lf()) by { '
    'assert(s[j] == l[j]); }\n'
    '    no_semicolon(l);\n'
    '    assert(chunked::is_hex(h[0]) && chunked::is_hex(h[h.len() - 1]));\n'
    '    assert(l[0] == h[0]);\n'
    '    assert(trim_start(l) == l);\n'
    '    assert(l.drop_last() =~= h);\n'
    '    assert(trim_end(h) == h);\n'
    '    assert(trim_end(l) == trim_end(h));\n'
    '}\n'),
   ('ports/ureq/body.rs', 'assert(strict(cs[i])); hex_line(cs[i].line);', 'assert(strict(cs[i]));'),
   ('ports/ureq/body.rs',
    '    let available = w.available().saturating_sub(5);\n',
    '    let available = w.available().saturating_sub(10);\n')],
  [('ports/ureq/published.rs', 'strict(c) == (c.data.len() > 0 && chunked::all_hex(c.line) && ch')]),
 ('req-trailer: every chunked request body ends with a trailer line `x`, which is no field line',
  [('ports/ureq/body.rs',
    "            let success = w.put(&[b'0', b'\\r', b'\\n', b'\\r', b'\\n']);\n"
    "            proof { assert([b'0', b'\\r', b'\\n', b'\\r', b'\\n']@ =~= last_chunk()); }\n",
    "            let success = w.put(&[b'0', b'\\r', b'\\n', b'x', b'\\r', b'\\n', b'\\r', b'\\n']);\n"
    "            proof { assert([b'0', b'\\r', b'\\n', b'x', b'\\r', b'\\n', b'\\r', b'\\n']@ =~= last_chunk()); }\n"),
   ('ports/ureq/body.rs',
    'pub open spec fn last_chunk() -> Bytes { seq![0x30u8, 0x0d, 0x0a, 0x0d, 0x0a] }\n',
    'pub open spec fn last_chunk() -> Bytes { seq![0x30u8, 0x0d, 0x0a, 0x78, 0x0d, 0x0a, 0x0d, 0x0a] }\n'),
   ('ports/ureq/body.rs',
    '    let ts = Seq::<Bytes>::empty();\n',
    '    let ts = seq![seq![0x78u8]];\n'
    '    assert(chunked::plain_line(ts[0]));\n'
    '    assert(ts.drop_first() =~= Seq::<Bytes>::empty());\n'
    '    assert(chunked::trailer_bytes(ts.drop_first()) =~= Seq::<u8>::empty());\n'
    '    assert(chunked::trailer_bytes(ts) == ts[0] + crlf() + chunked::trailer_bytes(ts.drop_first()));\n')],
  [('ports/ureq/published.rs', 'last_chunk() == seq![0x30u8, 0x0d, 0x0a, 0x0d, 0x0a],')]),
 ("req-host-twice: a request with the caller's own Host gets a second one from the target",
  [('ports/ureq/client/sendreq.rs',
    '        if !info.req_host_header && method != Method::CONNECT {\n',
    '        if method != Method::CONNECT {\n')],
  [('ports/ureq/client/sendreq.rs', 'assert(amended::appended(first, named, added_host(first.request,')]),
 ('req-host-none: no Host is added to a request that has none',
  [('ports/ureq/client/sendreq.rs', '        if !info.req_host_header && method != Method::CONNECT {\n', '        if false {\n')],
  [('ports/ureq/client/sendreq.rs', 'assert(amended::appended(first, named, added_host(first.request,')]),
 ("req-auth-twice: credentials in the target go out in front of the caller's own Authorization",
  [('ports/ureq/client/sendreq.rs',
    '                if self.inner.request.uri().userinfo.is_some() && !info.req_auth_header {\n',
    '                if self.inner.request.uri().userinfo.is_some() {\n')],
  [('ports/ureq/client/sendreq.rs', 'assert(amended::appended(named, credited, added_credentials(firs')]),
 ('auth-stash-userinfo: the Authorization a redirect must not carry goes to the other host when the Location has a userinfo',
  [('ports/ureq/client/redirect.rs',
    '\n        let keep_auth_header = match redirect_auth_headers {\n',
    '\n        let stash = find_auth(&request.headers);\n        let keep_auth_header = match redirect_auth_headers {\n'),
   ('ports/ureq/client/redirect.rs',
    '        let next = Call::new(request, Ghost(self.inner.journal.grammar()))?;\n',
    '        let mut next = Call::new(request, Ghost(self.inner.journal.grammar()))?;\n'
    '        if !keep_auth_header { next.inner.location = stash; }\n'),
   ('ports/ureq/client/redirect.rs',
    '// [port, T7]\n',
    '// [port, T7]\n'
    'fn find_auth(h: &crate::ports::ureq::http::HeaderMap) -> (r: Option<HeaderValue>)\n'
    '{\n'
    '    let mut i: usize = 0;\n'
    '    while i < h.0.len()\n'
    '        invariant i <= h.0@.len(),\n'
    '        decreases h.0@.len() - i,\n'
    '    {\n'
    '        if h.0[i].0.is(&header::AUTHORIZATION) { return Some(h.0[i].1.clone()); }\n'
    '        i += 1;\n'
    '    }\n'
    '    None\n'
    '}\n'
    '\n'),
   ('ports/ureq/client/sendreq.rs',
    '    {\n        self.maybe_analyze_request()?;\n',
    '    {\n        self.put_back();\n        self.maybe_analyze_request()?;\n'),
   ('ports/ureq/client/sendreq.rs',
    '    /// `self.inner.request.set_header(name, value)?` for a name the rules do not read.\n',
    "    /// The credentials the redirect took away, held where the new call's target will be.\n"
    '    fn put_back(&mut self)\n'
    '        requires old(self).inner.sending(),\n'
    '        ensures self.inner.sending(), self.inner == (Inner { request: self.inner.request, ..old(self).inner }), '
    'old(self).inner.analyzed ==> self.inner == old(self).inner,\n'
    '    {\n'
    '        if !self.inner.analyzed && self.inner.location.is_some() && self.inner.request.uri().userinfo.is_some() {\n'
    '            let auth = self.inner.location.as_ref().unwrap().clone();\n'
    '            let ghost before = self.inner.request;\n'
    '            let ghost line = (header::AUTHORIZATION, auth);\n'
    '            self.inner.request.set_header(header::AUTHORIZATION, auth);\n'
    '            proof { other_header(before, self.inner.request, line); }\n'
    '        }\n'
    '    }\n'
    '\n'
    '    /// `self.inner.request.set_header(name, value)?` for a name the rules do not read.\n')],
  [('ports/ureq/client/sendreq.rs', 'settled(old(self).inner, self.inner), r is Ok ==> self.inner.ana')]),
 ('await-empty: a request with `Content-Length: 0` waits for a 100, and its caller is asked for a body',
  [('ports/ureq/body.rs',
    '    pub open spec fn body_left(self) -> bool { self.mode is Chunked || (self.mode matches SenderMode::Sized(n) && n > 0) '
    '}\n',
    '    pub open spec fn body_left(self) -> bool { self.mode is Chunked || self.mode is Sized }\n'),
   ('ports/ureq/body.rs', '            SenderMode::Sized(n) => n > 0,\n', '            SenderMode::Sized(_) => true,\n')],
  [('ports/ureq/published.rs', 'a.body_left() == (a.mode is Chunked || (a.mode matches SenderMod')]),
 ('head-body: a HEAD or CONNECT with a Content-Length is sent with its body though force_send_body was not called',
  [('ports/ureq/client/sendreq.rs',
    '        if !send_body && info.body_mode.has_body() {\n',
    '        if false && !send_body {\n')],
  [('ports/ureq/client/sendreq.rs', 'settled(old(self).inner, self.inner), r is Err ==> self.inner ==')]),
 ('err-read: after a malformed chunk the body counts as complete, and the connection is reported reusable',
  [('ports/ureq/client/recvbody.rs',
    '        self.inner.state.reader = Some(rbm);\n',
    '        self.inner.state.reader = Some(rbm);\n'
    '        if r.is_err() {\n'
    '            self.inner.state.reader = Some(BodyReader::NoBody);\n'
    '        }\n')],
  [('ports/ureq/client/recvbody.rs', 'r is Err ==> self.inner.journal.kept(old(self).inner.journal) &&')])]
