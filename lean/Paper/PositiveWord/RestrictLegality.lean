import Paper.PositiveWord

/-! # Positive-power words: RestrictLegality

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.1, lines 53–58.
-/

namespace Hilbert16.PositiveWord

/-- Restricting a legal tube preserves every prefix inequality. Source: §1.1. -/
theorem LegalOn.mono {W : PositiveWord} {K J : Set ℝ} (h : W.LegalOn K)
    (hJK : J ⊆ K) : W.LegalOn J := fun x hx ↦ h x (hJK hx)


end Hilbert16.PositiveWord
