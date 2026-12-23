use vstd::prelude::*;

verus! {

/// Reasons for closing an HTTP connection.
// [port, T8] `explain`, the text of a reason, is not ported
#[derive(Debug, Clone, Copy, PartialEq, Eq, Structural)]
pub enum CloseReason {
    /// Client sent `connection: close`.
    ClientConnectionClose,

    /// Server sent `connection: close`.
    ServerConnectionClose,

    /// HTTP/1.0 response did not opt in to persistent connections.
    Http10DefaultClose,

    /// When doing expect-100 the server sent _some other response_.
    Not100Continue,

    /// Protocol upgrade via 101 Switching Protocols.
    ProtocolSwitch,

    /// A successful CONNECT changed the connection into a tunnel.
    ConnectTunnel,

    /// Response body is close delimited.
    CloseDelimitedBody,

    /// Server responded before receiving the entire request body.
    UnreadRequestBody,
}

/// [port, T6] `ArrayVec<CloseReason, 6>` as a `Vec` that is never pushed past six: `push` on a full `ArrayVec`
/// panics, so each push has to show there is room.
pub struct Reasons(pub Vec<CloseReason>);

impl Reasons {
    pub open spec fn view(self) -> Seq<CloseReason> { self.0@ }

    // [port, T6]
    pub fn new() -> (r: Self)
        ensures r@.len() == 0,
    {
        Reasons(Vec::new())
    }

    // [port, T6]
    pub fn push(&mut self, value: CloseReason)
        requires old(self)@.len() < 6,
        ensures self@ == old(self)@.push(value),
    {
        self.0.push(value);
    }

    // [port, T6]
    pub fn contains(&self, value: &CloseReason) -> (r: bool)
        ensures r == self@.contains(*value),
    {
        let mut i: usize = 0;
        while i < self.0.len()
            invariant i <= self.0@.len(), forall|j: int| 0 <= j < i ==> #[trigger] self.0@[j] != *value,
            decreases self.0@.len() - i,
        {
            if self.0[i] == *value { return true; }
            i += 1;
        }
        false
    }

    // [port, T6]
    pub fn is_empty(&self) -> (r: bool)
        ensures r == (self@.len() == 0),
    {
        self.0.len() == 0
    }

    /// `first()`
    // [port, T6]
    pub fn first(&self) -> (r: Option<CloseReason>)
        ensures r is None == (self@.len() == 0),
    {
        if self.0.len() == 0 { None } else { Some(self.0[0]) }
    }
}

} // verus!
