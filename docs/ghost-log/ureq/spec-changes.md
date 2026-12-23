# ureq-proto: spec changes

Changes to the specification, the theorem or its views after the first proof, each with its reason.

| Change | Reason |
|---|---|
| `Outcome` records the caller's direct writes (`direct`, tied by `total`) | The model counted them, and nothing tied the count to the calls |
| `heads_fixed` and `records_fixed` added beside `views_fixed` | They pin `lift`, `name_of`, `Parsed::view`, `rx`, `tx` and `total`, which the theorem also reads |
| `Outcome` records `forced` and `cut_allowed`, and `agrees` ties them to the state | The `source: code` actions `Force` and `Cut` are the caller's choice, and nothing tied them to its calls: a port could record a force nobody asked for and give a HEAD response a body |
| `Refuse` carries the head it is based on; `refused` became `refusal`, and `Outcome.awaited` ties it to the stream | A port could take a 103 for the final answer and give up the upload (clause 2) |
| `persists` reads the request's version | A port could reuse a connection after a 1.0 request the server answers and closes (clause 3) |
| `heads_fixed` says exactly which spellings each name has | A name misspelled in the code and in `name_of` alike verified |
| `published.rs` added | Weaker contracts, stronger preconditions, or a driver that skips a call verified |
| The verdict is asked for again after `Redirect::proceed` | It could be lost there (clauses 3 and 4) |
| The lemmas at the end of `published.rs` say what each helper of the contracts means | A helper changed together with the code (`trusts`, `body_step`, `s()`) verified |
| `Table` replaced `FourOctets` as the parser that keeps the host contract. It knows any heads, says anything of them, and may fail | The host contract could be made to promise HTTP/1.1, no 101, no octets behind the head, or that all heads are the same, and the code to rely on it |
| `well_named`: a name that has a variant is never held as text | The client could add `connection: close`, or keep Authorization, under a name no rule reads (clause 3) |
| `Final` and `Cut` need `done_sending`, and `Await100::proceed` says which way a refusal leads | A 100 or a 103 could end the upload with no refusal on record (clause 2) |
| `Write` and `Direct` need `request_within`, and `result` has it | A sized request body could go past its Content-Length |
| `asked_for` ties `forced` and `cut_allowed` to the caller's calls | The driver could set them unasked |
| `leads_on`; the exact target and lines of the redirected call | The target could come from another line, and the caller's lines could be lost |
| `RecvResponse::proceed` ends the exchange only if the response is complete | A close-delimited body could be skipped (clause 1a) |
| `cut_ok` needs that no complete head is anywhere in the octets, and keeps every line but Connection. The octets are all the caller offered (`answered`) | A complete redirect could be taken as cut short, one octet before its end, and its body lost (clause 1); its other lines could be lost |
| `redirected`: the theorem says how each request of a chain follows from the one before | Only `as_new_call` said it |
| Every contract says the request is unchanged, and `settled` what writing the head may change | The client could forget the method or the scheme, and a redirect act on the wrong one |
| `asks` and `settled` say exactly which lines the client adds and with what values (`added`): a Host, the target's credentials and the coding of the body, each only if the caller gave none | Credentials removed for another host could be added again; a second Host, or a Transfer-Encoding beside a Content-Length, could go out, or no Host at all |
| `writes_on` says exactly what one write of the body sends: the octets given, or whole chunks with bare hex sizes, and `0 CRLF CRLF` once, for an empty input | Each write could end the chunked body, sizes could be followed by a space, and the end by a line that is no trailer field |
| `Host` states the contract of `HeadParser` again, and each is implemented by the other | The contract could be made to promise that a version comes with a status, and part of a 100 be taken for a 200 (clause 2) |
| `heads_fixed` spells out `raw_lines` and `named`; `bodies_fixed` and `additions_fixed` spell out the other helpers | Lines of the response could be lost or changed in the code and in these two functions alike (clauses 1, 3 and 4) |
| Every call says what it leaves as it was; a refusal clears the await flag; an error of `read` leaves the body unfinished; HEAD and CONNECT have a body only if it is forced | The caller could be told to wait after the answer had come, a HEAD could go out with a body, and a malformed body count as complete |
| `trusts` is stated as an equality, and `follows` keeps QUERY after a 301 or 302 (RFC 10008 §2.5) | Authorization could always be dropped; a QUERY could become a GET |
| Contracts for the body mode of a new call, the await flag, the choice of the next state, the end of a chunked body, and `chunks_fit` | A POST could go out without a body, an upload wait for a 100 nobody asked for, or a chunked body end after its first write |
| Contracts for `method`, `uri`, `version`, `headers`, `calculate_max_input` | Nothing was said of them |
| Contracts for `body_mode`, `is_ended_chunked`, `is_on_chunk_boundary`, `status`, the await flag, the choice of `Redirect` or `Cleanup`, the redirected method and headers, and the content a request body carries | The caller acts on these, and nothing was said of them |

Found by four rounds of a review that wrote wrong ports, except for the first three rows. Its cases are kept in
`scripts/ureq/wrong_ports.py`, and `negative_controls.py` runs them.

No guard was weakened, and no observed field was dropped.

## Wrong ports the proof does not reject

The first review wrote 39 wrong ports. These 11 verify, because the clauses do not speak of what they change:

| Wrong port | Rejected by |
|---|---|
| A malformed chunk, or a malformed head, reported as nothing there yet | `diff.sh` |
| Every response refused; a 103 refused | `diff.sh` |
| A connection closed that could be kept | `diff.sh` |
| `close_reason()` names the wrong reason | `diff.sh` |
| The octets of the request head without one of its lines, or counted as sent when they did not fit | `diff.sh` |
| The names of response fields no rule reads are lost | `diff.sh` |
| A driver that makes none of the caller's calls | Reading `exchange` and `step`; `published.rs` holds without them |

Each but the last was put in the port, and `diff.sh` failed on it.

## The end of the review

The rules of this work allow four rounds. The fourth still found gaps: 19 of its 21 wrong ports verified, and six of them
broke a clause. All are closed, but no further round has looked at the result, so more such gaps may exist.
