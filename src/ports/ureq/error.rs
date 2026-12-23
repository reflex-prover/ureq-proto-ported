// [port, T8] The `Error` enum without its text: payloads, `Display`, `From` and `std::error::Error` are dropped,
// and every variant is kept.
use vstd::prelude::*;

verus! {

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    BadHeader,
    UnsupportedVersion,
    MethodVersionMismatch,
    TooManyHostHeaders,
    TooManyContentLengthHeaders,
    BadHostHeader,
    BadAuthorizationHeader,
    BadContentLengthHeader,
    ConflictingBodyHeaders,
    BadTransferEncodingHeader,
    TransferEncodingInHttp10,
    UnsupportedTransferCoding,
    OutputOverflow,
    ChunkLenNotAscii,
    ChunkLenNotANumber,
    ChunkExpectedCrLf,
    BodyContentAfterFinish,
    BodyLargerThanContentLength,
    BodyNotAllowed,
    HttpParseFail,
    HttpParseTooManyHeaders,
    NoLocationHeader,
    BadLocationHeader,
    HeadersWith100,
    BodyIsChunked,
    BadReject100Status,
}

} // verus!
