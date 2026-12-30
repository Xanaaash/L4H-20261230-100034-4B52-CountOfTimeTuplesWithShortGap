import Mathlib

open scoped BigOperators

def levBadTuples (n r h : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 (n - 1)).powersetCard r).filter fun T =>
    ∃ a ∈ insert 0 (insert n T), ∃ b ∈ insert 0 (insert n T), a < b ∧ b - a < h

def wishpool_target_prop : Prop :=
  ∀ n r h : ℕ, 1 ≤ r →
    ((levBadTuples n r h).card : ℝ) ≤
      ((r : ℝ) + 1) * ∑ δ ∈ Finset.Icc 1 (h - 1),
        (if δ < n then (Nat.choose (n - δ - 1) (r - 1) : ℝ) else 0) ∧
    ((r : ℝ) + 1) * ∑ δ ∈ Finset.Icc 1 (h - 1),
        (if δ < n then (Nat.choose (n - δ - 1) (r - 1) : ℝ) else 0) ≤
      ((r : ℝ) + 1) * r * h * (n : ℝ) ^ (r - 1) / (Nat.factorial r : ℝ)
