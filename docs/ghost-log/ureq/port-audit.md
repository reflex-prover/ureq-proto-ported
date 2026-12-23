# ureq-proto: port ledger

Source: [ureq-proto](https://github.com/algesten/ureq-proto/tree/057355afe496147a3132137199b001d640d132ce/src) at
057355af, under MIT OR Apache-2.0 (the licenses are copied into the port). The port keeps upstream's files and functions.

`scripts/ureq/port_diff.sh` reads both sides as tokens, removes from the port what Verus erases, and compares them
function by function. It fails on a difference that has no tag in the code or no row here, and on a row for no
difference. `scripts/ureq/diff.sh` runs both sides on 200,000 random exchanges and compares every result, every octet
written, every verdict on the connection and the kind of every error.

## Kinds of change

| Tag | Change | Why the behavior is the same |
|---|---|---|
| T1 | Fields and types made visible | Specifications name them |
| T2 | A mutable borrow split, or a `Copy` field taken out and put back | The same writes in the same order |
| T3 | Iterator chains, closures, ranges and slice patterns as loops, matches and comparisons | The same elements in the same order, with the same early exits |
| T4 | A byte or character string as an array of its octets | Verus does not relate a string literal to its octets |
| T5 | Extension traits as inherent methods, a macro expanded | Static dispatch either way |
| T6 | A type or trait of a library behind a small interface: `Writer` for `io::Cursor` and `io::Write`, `Reasons` for `ArrayVec<_, 6>`, `HeadParser` for httparse, `join` for the redirect target | `Writer::put` advances by all or nothing, as `try_write` does; octets past the reported length may differ. `Reasons::push` has to be shown to have room, where `ArrayVec` panics. The last two are host contracts |
| T7 | The types of `http` as plain data (http.rs): a header map is its list of lines, a method or header name an enum, a `Uri` its parts | The accessors return the same parts. `HeaderMap::remove` reorders names and the list does not; only the order of lines in a redirected request differs. Extension methods hold up to 8 octets, and schemes other than http and https are not represented |
| T8 | Error payloads and the text of close reasons dropped | Every variant is kept |
| T9 | Formatting and parsing by the standard library or `base64` written out | Verified against the grammar where the claim reads the result (chunk sizes, Content-Length); compared octet by octet by `diff.sh` otherwise |
| T10 | Logging, conversions to `HeaderName` and `HeaderValue`, and the server's close-delimited writer dropped | No effect on the client |
| T11 | An action recorded in the journal; `mut self` for it; `hide` in a proof | Erased |

## Fixes

| Fix | |
|---|---|
| F1 to F7, F9 | undisclosed |
| F8 | CONNECT with a URI that has no authority returns an error instead of panicking ([findings](findings.md)) |

## Changed functions and functions of the port alone

| Function | Tags | Note |
|---|---|---|
| `body.rs: chunked_bytes` | T4 | |
| `body.rs: decimal_bytes`, `body.rs: hex_bytes`, `body.rs: parse_content_length_value` | T9 | |
| `body.rs: parse_content_length` | T3 | |
| `body.rs: parse_content_length_line` | T3 | The inner loop of `parse_content_length`: the split at commas, element by element. |
| `body.rs: put_chunk` | T6 | The closure of `write_chunk`. |
| `body.rs: response_body_allowed` | T3, T7 | |
| `body.rs: trim_ows` | T3 | Slice patterns with `..` as index tests. |
| `body.rs: write_chunk` | F6, T6 | |
| `body.rs: write_chunks` | T3 | The empty `while write_chunk(..) {}` of `BodyWriter::write`. |
| `body.rs: BodyReader::header_defined` | F1, T7 | |
| `body.rs: BodyReader::read`, `body.rs: BodyWriter::consume_direct_write`, `body.rs: BodyWriter::has_body` | T10 | |
| `body.rs: BodyWriter::body_header` | T4, T7, T9 | |
| `body.rs: BodyWriter::finish` | T4, T6 | |
| `body.rs: BodyWriter::write` | T3, T6, T10 | |
| `chunk.rs: parse_chunk_size` | F4, T9 | |
| `chunk.rs: Dechunker::read_data` | T2 | |
| `chunk.rs: Dechunker::read_size` | F4, T3, T9 | |
| `close_reason.rs: Reasons::contains`, `close_reason.rs: Reasons::first`, `close_reason.rs: Reasons::is_empty`, `close_reason.rs: Reasons::new`, `close_reason.rs: Reasons::push` | T6 | |
| `ext.rs: compare_lowercase_ascii` | T3, T9 | |
| `ext.rs: contains` | T3, T7 | |
| `ext.rs: final_coding_is_chunked` | F1 | |
| `ext.rs: has` | F5, T3 | |
| `ext.rs: last_element` | F1 | Used by `final_coding_is_chunked`. |
| `ext.rs: line_has` | T3 | `value.split(',').any(..)`. |
| `ext.rs: Method::allow_request_body`, `ext.rs: Method::is_http10`, `ext.rs: Method::is_http11`, `ext.rs: Method::need_request_body`, `ext.rs: Method::verify_version` | T7 | |
| `parser.rs: build_headers` | T3 | The loop over the parsed lines, once for both parsers. |
| `parser.rs: status_code` | T7, T8 | |
| `parser.rs: try_parse_partial_response`, `parser.rs: try_parse_response` | T3, T6, T7, T8 | |
| `parser.rs: HeadParser::parse` | T6 | |
| `util.rs: find_crlf` | T3 | |
| `util.rs: Writer::available`, `util.rs: Writer::back_to`, `util.rs: Writer::len`, `util.rs: Writer::new`, `util.rs: Writer::put` | T6 | |
| `client/mod.rs: Call<Cleanup>::close_reason` | T8 | |
| `client/mod.rs: Call<S>::wrap` | T10 | |
| `client/prepare.rs: close_bytes`, `client/prepare.rs: continue_bytes`, `client/prepare.rs: keep_alive_bytes` | T4 | |
| `client/prepare.rs: Call<Prepare>::header` | T4, T7 | |
| `client/prepare.rs: Call<Prepare>::headers` | T7 | |
| `client/prepare.rs: Call<Prepare>::new` | T4, T6, T7, T11 | `..Default::default()` written out. |
| `client/sendreq.rs: basic_auth`, `client/sendreq.rs: sextet` | T9 | |
| `client/sendreq.rs: do_write_headers` | T3, T6, T9 | |
| `client/sendreq.rs: maybe_with_port` | T7, T9, T10 | |
| `client/sendreq.rs: try_write_prelude_part` | T2, T3, T6 | |
| `client/sendreq.rs: Call<SendRequest>::maybe_analyze_request` | F8, T3, T7, T9 | |
| `client/sendreq.rs: Call<SendRequest>::set_other` | T11 | `set_header` for Host and Authorization, with the proof that they declare no body. |
| `client/sendreq.rs: Call<SendRequest>::write` | T11 | Upstream returns the error of `try_write_prelude` with `?`; here the request is recorded first, if its head is out. On an error it is not. |
| `client/await100.rs: Call<Await100>::try_read_100` | T3, T6, T11 | |
| `client/sendbody.rs: Call<SendBody>::proceed` | T11 | |
| `client/sendbody.rs: Call<SendBody>::write` | T11 | `hide` keeps the proof small; nothing runs. |
| `client/recvresp.rs: Call<RecvResponse>::do_try_response` | F3, T3, T4, T6, T7, T10 | |
| `client/recvresp.rs: Call<RecvResponse>::try_response` | T3, T4, T6, T7 | Its second half is `note_response` and `take_response`, in the same order. |
| `client/recvresp.rs: Call<RecvResponse>::note_response` | F2, T3, T4 | From `try_response`: the status, the reasons to close and the Location. `close_reasons` is written out as `self.inner.close_reason`. |
| `client/recvresp.rs: Call<RecvResponse>::take_response` | T3, T11 | From `try_response`: calls `note_response` and records the response. |
| `client/recvbody.rs: Call<RecvBody>::proceed` | T11 | |
| `client/recvbody.rs: Call<RecvBody>::read` | T2, T11 | `BodyReader` is `Copy`: it is read out of the state, used, and put back, on errors too. |
| `client/redirect.rs: can_redirect_auth_header` | T7 | |
| `client/redirect.rs: same_bytes` | T9 | |
| `client/redirect.rs: Call<Redirect>::as_new_call` | T3, T6, T7, T8, F9 | The new URI comes from `join`, called at the point upstream computes it. |
| `client/redirect.rs: Call<Redirect>::close_reason` | T8 | |
| `client/amended.rs: append`, `client/amended.rs: decimal_text` | T9 | |
| `client/amended.rs: copy_key`, `client/amended.rs: default_port`, `client/amended.rs: AmendedRequest::method`, `client/amended.rs: AmendedRequest::new`, `client/amended.rs: AmendedRequest::uri`, `client/amended.rs: AmendedRequest::version` | T7 | |
| `client/amended.rs: AmendedRequest::absolute_form_origin`, `client/amended.rs: AmendedRequest::take_request` | T7, T9 | |
| `client/amended.rs: AmendedRequest::analyze` | F7, T3, T4, T7 | |
| `client/amended.rs: AmendedRequest::has` | T3, T7 | `headers().has(key, token)`. |
| `client/amended.rs: AmendedRequest::headers_get` | T3 | |
| `client/amended.rs: AmendedRequest::headers_len` | T3, T9 | |
| `client/amended.rs: AmendedRequest::line` | T3 | `all_headers().nth(index)`. |
| `client/amended.rs: AmendedRequest::prelude` | T7, T9 | Upstream returns the parts and `do_write_send_line` formats them; here the line is built and written whole. |
| `client/amended.rs: AmendedRequest::set_header` | T7, T10 | |
| `client/amended.rs: AmendedRequest::several` | T3 | `headers_get_all(key).count() > 1`. |

## Functions not ported

| Function | | Why |
|---|---|---|
| `body.rs: after_quoted_string`, `body.rs: is_token`, `body.rs: next_transfer_element`, `body.rs: request_transfer_encoding`, `body.rs: transfer_element_is_chunked`, `body.rs: valid_transfer_parameters`, `body.rs: BodyReader::for_request`, `body.rs: BodyReader::has_body`, `body.rs: BodyWriter::is_close_delimited`, `body.rs: BodyWriter::new_close_delimited`, `ext.rs: StatusCode::body_allowed`, `ext.rs: StatusCode::is_final`, `ext.rs: StatusCodeExt::body_allowed`, `ext.rs: StatusCodeExt::is_final`, `parser.rs: try_parse_request` | not ported | The server's half of the crate. |
| `body.rs: calculate_chunk_overhead`, `chunk.rs: Dechunker::left`, `util.rs: ArrayVec<T, N>::default`, `util.rs: ArrayVec<T, N>::deref`, `util.rs: ArrayVec<T, N>::deref_mut`, `util.rs: ArrayVec<T, N>::eq`, `util.rs: ArrayVec<T, N>::fmt`, `util.rs: ArrayVec<T, N>::from_fn`, `util.rs: ArrayVec<T, N>::into_iter`, `util.rs: ArrayVec<T, N>::push`, `util.rs: ArrayVec<T, N>::truncate`, `util.rs: ArrayVec<T, N>::try_push`, `util.rs: CapacityError<T>::element`, `util.rs: CapacityError<T>::fmt`, `client/mod.rs: Call<S>::inner`, `client/amended.rs: AmendedRequest::headers_vec` | not ported | Unused by the client, or used by tests only. `ArrayVec` is `Reasons` in close_reason.rs. |
| `ext.rs: HeaderIterExt::has`, `ext.rs: HeaderIterExt::has_expect_100`, `ext.rs: I::has`, `ext.rs: I::has_expect_100`, `ext.rs: MethodExt::allow_request_body`, `ext.rs: MethodExt::is_http10`, `ext.rs: MethodExt::is_http11`, `ext.rs: MethodExt::need_request_body`, `ext.rs: MethodExt::verify_version`, `ext.rs: StatusExt::is_redirect_retaining_status`, `util.rs: compare_lowercase_ascii` | not ported | Declarations of the extension traits, whose methods are inherent here, and `HeaderIterExt`, which is `ext::has`. `compare_lowercase_ascii` is in ext.rs. |
| `body.rs: BodyReader::fmt`, `close_reason.rs: CloseReason::explain`, `ext.rs: AuthorityExt::username`, `ext.rs: http::uri::Authority::username`, `util.rs: log_data`, `util.rs: Row::fmt`, `util.rs: Writer::drop`, `client/mod.rs: $n::name`, `client/mod.rs: Call<State>::fmt`, `client/mod.rs: Named::name`, `client/mod.rs: RequestPhase::fmt`, `client/amended.rs: AbsoluteFormOrigin::fmt`, `client/amended.rs: AmendedRequest::fmt`, `client/amended.rs: RequestTarget::fmt` | not ported | Debug output, logging and the text of a reason. |
| `ext.rs: AuthorityExt::password`, `ext.rs: AuthorityExt::userinfo`, `ext.rs: SchemeExt::default_port`, `ext.rs: http::uri::Authority::password`, `ext.rs: http::uri::Authority::userinfo`, `ext.rs: http::uri::Scheme::default_port` | not ported | `Uri` holds the user, the password and the port already taken apart (T7). |
| `util.rs: Writer::flush`, `util.rs: Writer::try_write`, `util.rs: Writer::write` | not ported | `io::Write` is `Writer::put` (T6). |
| `client/amended.rs: join`, `client/amended.rs: join_path`, `client/amended.rs: AmendedRequest::new_uri_from_location` | not ported | The target of a redirect is the host's (host-contract.md). |
| `client/sendreq.rs: Call<SendRequest>::headers_map` | not ported | Gives the caller the request's headers, for its log. |
| `client/sendreq.rs: do_write_send_line`, `client/amended.rs: AllHeaders<N, R>::next`, `client/amended.rs: AllHeaders<N, R>::nth`, `client/amended.rs: AmendedRequest::all_headers`, `client/amended.rs: AmendedRequest::headers`, `client/amended.rs: AmendedRequest::headers_get_all`, `client/amended.rs: AmendedRequest::original_request_headers` | not ported | Iterators over the header lines, written out where they are used (T3). `HeaderCasing`, which keeps the letter case of names, is not ported. |

The server module (`src/server/`) and `client/rawheaders.rs` are not ported.
