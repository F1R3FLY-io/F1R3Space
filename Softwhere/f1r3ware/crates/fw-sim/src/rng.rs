//! A deterministic PRNG, std-only.
//!
//! Determinism is not a convenience here, it is what makes Obligations
//! `ob:clock` and `ob:jump` statements about *identical sequences* rather than
//! about distributions: two runs from one seed draw the same numbers in the
//! same order, so any difference in their state sequences is attributable to
//! the discipline rather than to sampling noise.

/// SplitMix64.
#[derive(Clone, Debug)]
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Rng {
        Rng(seed)
    }

    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// Uniform on `(0, 1)`. Strictly positive so that `ln` is finite, which
    /// the exponential holding time needs.
    pub fn unit(&mut self) -> f64 {
        let x = (self.next_u64() >> 11) as f64 * (1.0 / 9_007_199_254_740_992.0);
        if x <= 0.0 {
            f64::EPSILON
        } else {
            x
        }
    }
}
