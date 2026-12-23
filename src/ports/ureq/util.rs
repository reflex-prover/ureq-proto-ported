use vstd::prelude::*;
use crate::protocol::Http1::chunked::line_at;

verus! {

/// The first CR of `b` is at `i`, and LF follows it.
pub open spec fn first_cr_line(b: Seq<u8>, i: int) -> bool {
    &&& 0 <= i && i + 1 < b.len() && b[i] == b'\r' && b[i + 1] == b'\n'
    &&& forall|j: int| 0 <= j < i ==> #[trigger] b[j] != b'\r'
}

// [port, T3]
pub(crate) fn find_crlf(b: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> first_cr_line(b@, i as int) && line_at(b@, i as int),
        r is None ==> forall|i: int| !first_cr_line(b@, i),
{
    let cr = b.iter().position(|c: &u8| -> (e: bool) ensures e == (*c == b'\r') { *c == b'\r' })?;
    let maybe_lf = b.get(cr + 1)?;
    if *maybe_lf == b'\n' { Some(cr) } else { None }
}

// [port, T6] `io::Cursor<&mut [u8]>` as the slice and a position, and `io::Write` as `put`
pub struct Writer<'a> {
    pub out: &'a mut [u8],
    pub pos: usize,
}

impl<'a> Writer<'a> {
    pub open spec fn wf(&self) -> bool { self.pos <= self.out@.len() }
    pub open spec fn room(&self) -> int { self.out@.len() - self.pos }
    pub open spec fn written(&self) -> Seq<u8> { self.out@.take(self.pos as int) }

    // [port, T6]
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub(crate) fn new(output: &'a mut [u8]) -> (r: Writer<'a>)
        ensures r.wf(), r.pos == 0, r.written() == Seq::<u8>::empty(), r.out@ == old(output)@, final(r.out)@ == final(output)@,
    {
        proof { assert(output@.take(0) =~= Seq::empty()); }
        Self { out: output, pos: 0 }
    }

    // [port, T6]
    pub fn len(&self) -> (r: usize)
        ensures r == self.pos,
    {
        self.pos
    }

    // [port, T6]
    pub fn available(&self) -> (r: usize)
        requires self.wf(),
        ensures r == self.room(),
    {
        self.out.len() - self.len()
    }

    /// `try_write(|w| w.write_all(b))`: all of `b`, or nothing.
    // [port, T6]
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub(crate) fn put(&mut self, b: &[u8]) -> (success: bool)
        requires old(self).wf(),
        ensures
            final(self).wf(), final(self).out@.len() == old(self).out@.len(),
            final(final(self).out)@ == final(old(self).out)@,
            success == (b@.len() <= old(self).out@.len() - old(self).pos),
            final(self).pos == old(self).pos + if success { b@.len() } else { 0 },
            final(self).written() == if success { old(self).written() + b@ } else { old(self).written() },
    {
        if self.available() < b.len() {
            return false;
        }
        proof { assert(self.out.len() == self.out@.len()); }
        let end = self.pos + b.len();
        self.out[self.pos..end].copy_from_slice(b);
        self.pos = end;
        proof { assert(self.written() =~= old(self).written() + b@); }
        true
    }

    /// `self.0.set_position(pos)`: what `try_write` does when a later part does not fit.
    // [port, T6]
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub(crate) fn back_to(&mut self, pos: usize)
        requires old(self).wf(), pos <= old(self).pos,
        ensures
            final(self).wf(), final(self).pos == pos, final(self).out@ == old(self).out@,
            final(final(self).out)@ == final(old(self).out)@,
            final(self).written() == old(self).written().take(pos as int),
    {
        self.pos = pos;
        proof { assert(self.written() =~= old(self).written().take(pos as int)); }
    }
}

} // verus!
