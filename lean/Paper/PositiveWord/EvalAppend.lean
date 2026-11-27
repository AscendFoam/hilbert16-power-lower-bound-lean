import Paper.PositiveWord

/-! # Positive-power words: EvalAppend

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.1, lines 53–58.
-/

namespace Hilbert16.PositiveWord

/-- Traversal concatenation evaluates the first block before the second, by `foldl_append`.
Source: source §1.1, definition of the word composite. -/
theorem eval_append (W Z : PositiveWord) (x : ℝ) :
    (W ++ Z).eval x = Z.eval (W.eval x) := by
  simp [eval, List.foldl_append]


end Hilbert16.PositiveWord
