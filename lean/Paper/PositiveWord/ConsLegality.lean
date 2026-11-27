import Paper.PositiveWord

/-! # Positive-power words: ConsLegality

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.1, lines 53–58.
-/

namespace Hilbert16.PositiveWord

/-- The prefix legality of a cons word is input positivity and tail legality at the first
output. Source: definition of legal words, §1.1. Split the prefix index into zero/successor. -/
theorem legalOn_cons (s : PowerSegment) (W : PositiveWord) (K : Set ℝ) :
    LegalOn (s :: W) K ↔ K ⊆ Set.Ioi 0 ∧ W.LegalOn (s.eval '' K) := by
  constructor
  · intro h
    refine ⟨fun x hx ↦ h x hx 0 (by simp), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ k hk
    simpa [prefixEval, eval] using h x hx (k + 1) (by simpa using hk)
  · rintro ⟨hK, hW⟩ x hx k hk
    cases k with
    | zero => exact hK hx
    | succ k =>
      simpa [prefixEval, eval] using hW (s.eval x) ⟨x, hx, rfl⟩ k (by simpa using hk)


end Hilbert16.PositiveWord
