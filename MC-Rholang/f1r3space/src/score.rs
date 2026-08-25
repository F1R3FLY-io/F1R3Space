//! The total order on terms.
//!
//! Mirrors `models/src/rust/rholang/sorter/score_tree.rs` in the F1R3FLY node,
//! deliberately: sharing the order means the node and the checker agree on
//! canonical forms wherever they overlap. See the semantics note, Finding 5.3.

use std::cmp::Ordering;

/// Absolute values assigned to term kinds. Values are chosen to coincide with
/// the node's `Score` constants where a corresponding constructor exists.
pub mod score {
    pub const ABSENT: i64 = 0;
    pub const PRIVATE: i64 = 5; // unforgeable atom
    pub const BOUND_VAR: i64 = 50; // receipt-bound name variable
    pub const NU_VAR: i64 = 60; // restriction-bound name
    pub const QUOTE: i64 = 203;
    pub const DROP: i64 = 250;
    pub const SEND: i64 = 300;
    pub const RECEIVE: i64 = 301;
    pub const NEW: i64 = 303;
    pub const PAR: i64 = 999;
}

/// A score tree. `Leaf` compares by value; `Node` compares elementwise, and a
/// `Leaf` is always less than a `Node`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ScoreTree {
    Leaf(i64),
    Node(Vec<ScoreTree>),
}

impl ScoreTree {
    pub fn leaf(v: i64) -> ScoreTree {
        ScoreTree::Leaf(v)
    }

    /// A node tagged with a kind constant followed by its children.
    pub fn tagged(tag: i64, mut children: Vec<ScoreTree>) -> ScoreTree {
        let mut v = vec![ScoreTree::Leaf(tag)];
        v.append(&mut children);
        ScoreTree::Node(v)
    }

    pub fn cmp_tree(a: &ScoreTree, b: &ScoreTree) -> Ordering {
        match (a, b) {
            (ScoreTree::Leaf(x), ScoreTree::Leaf(y)) => x.cmp(y),
            (ScoreTree::Leaf(_), ScoreTree::Node(_)) => Ordering::Less,
            (ScoreTree::Node(_), ScoreTree::Leaf(_)) => Ordering::Greater,
            (ScoreTree::Node(xs), ScoreTree::Node(ys)) => {
                let n = xs.len().min(ys.len());
                for i in 0..n {
                    let o = ScoreTree::cmp_tree(&xs[i], &ys[i]);
                    if o != Ordering::Equal {
                        return o;
                    }
                }
                xs.len().cmp(&ys.len())
            }
        }
    }
}

impl PartialOrd for ScoreTree {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ScoreTree {
    fn cmp(&self, other: &Self) -> Ordering {
        ScoreTree::cmp_tree(self, other)
    }
}
