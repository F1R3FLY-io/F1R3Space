//! The interval carrier.
//!
//! §12: the judgement is `P ⊨_β φ ⇒ ⟨m, M⟩`, read as `m = 1` implies
//! `P ⊨ φ`, `M = 0` implies `P ⊭ φ`, and `m < M` is unknown at this budget.
//!
//! Draft 0.1 adopted the pair to keep negation correct under fixpoint
//! alternation, having found that a single three-valued Kleene value gets a
//! least fixed point under negation under a greatest fixed point wrong.
//! Decision 10.4 makes the same carrier load-bearing for the *definition*:
//! ordered by information, every clause is monotone, negation included,
//! since swap-and-complement fixes `⟨0,1⟩`.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Verdict {
    pub must: bool,
    pub may: bool,
}

impl Verdict {
    pub const TRUE: Verdict = Verdict { must: true, may: true };
    pub const FALSE: Verdict = Verdict { must: false, may: false };
    /// The bottom of the information order: the iteration starts here.
    pub const UNKNOWN: Verdict = Verdict { must: false, may: true };

    pub fn of(b: bool) -> Verdict {
        Verdict { must: b, may: b }
    }
    pub fn is_definite(self) -> bool {
        self.must == self.may
    }
    pub fn is_unknown(self) -> bool {
        !self.must && self.may
    }
    /// Swap and complement. This is what keeps alternating fixpoints on the
    /// correct side, and it fixes `UNKNOWN`.
    pub fn not(self) -> Verdict {
        Verdict { must: !self.may, may: !self.must }
    }
    pub fn and(self, o: Verdict) -> Verdict {
        Verdict { must: self.must && o.must, may: self.may && o.may }
    }
    pub fn or(self, o: Verdict) -> Verdict {
        Verdict { must: self.must || o.must, may: self.may || o.may }
    }
    pub fn imp(self, o: Verdict) -> Verdict {
        self.not().or(o)
    }
    /// Information order: `self` is at least as informative as `o`.
    pub fn refines(self, o: Verdict) -> bool {
        (!o.must || self.must) && (o.may || !self.may)
    }
}
