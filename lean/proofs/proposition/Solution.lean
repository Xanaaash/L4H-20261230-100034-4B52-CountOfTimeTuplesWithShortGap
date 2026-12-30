import Target
import ShortGap

/- Weiming Kong, On Lev's conjecture on random partial sums in finite abelian groups.
   The union bound in the proof of Lemma 2 follows by compressing a short gap. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro n r h hr
  exact ⟨ShortGap.first n r h hr, ShortGap.second n r h hr⟩
