import Paper.Certificate.Replay.Values.Definitions
import Paper.Certificate.Replay.Values.Row172RightLowerBound
import Paper.Certificate.Replay.Values.Row172RightReflectedUpperBound

/-!
# Right positive numerator reserve for bracket 172

Source: `literature/source/verify_template.py:17-81,99-112,119-125` and
`literature/source/hilbert16_367_roots.json:2223-2232`, zero-based `roots[172]`.
DAG node: `R02_ValueNumeratorRow172RightPositiveReserve`.

The inclusive `2 * scale` raw-numerator reserve is an agent-written sufficient condition
for the source's strict rounded sign test, not a quoted numerical claim of the paper.
This module states the algebraic assembly of two original-input arithmetic bounds.
-/

namespace Hilbert16.Certificate.Replay.Values

/-- The original right endpoint of bracket 172 has a positive raw-numerator reserve.

Source: `literature/source/verify_template.py:17-81,99-112,119-125`, with the original
parameters and all 49 pairs in `literature/source/hilbert16_367_roots.json`. The reserve
strengthening and its integer-separator decomposition belong to this formalization.

Proof. Set `k = ⟨172, by decide⟩ : Fin 183`, `S = scale = 2^960`, and
`U = TemplateProgram.rightInterval k`. The right raw endpoint is
`(75594349576781660415379197, -82)`, so `U` is the singleton with value
`75594349576781660415379197 * 2^878` in both coordinates. Retain the existing
endpoint-swapping `IntervalProgram.neg`, all 49 rounded value-mode summands at each
input, and all four final corner products defining `lower` and `upper`.

Let `C` denote the identical literal integer separator in the two dependency nodes
`R02_ValueNumeratorRow172RightLowerBound` and
`R02_ValueNumeratorRow172RightReflectedUpperBound`. The first unconditional bound gives
`C + 2*S ≤ lower U`; the second gives `upper (IntervalProgram.neg U) ≤ C`.
Subtraction monotonicity therefore gives
`(C + 2*S) - C ≤ lower U - upper (IntervalProgram.neg U)`.
Cancel `C` on the left to obtain exactly the stated `2*S` reserve. This cancellation
is valid for every integer separator, without positivity or strict-inequality assumptions.
This is the complete assembly proof relative to those two DAG dependencies; their
original-input numerical proofs remain open.

The statement includes equality at the reserve threshold, has no certificate or orientation
hypothesis, and subtracts the reflected maximum. It uses the right endpoint of zero-based
row 172, not its left endpoint or row 173. No final division by `scale`, replacement
evaluator, or external program output is substituted for the original numerator expressions.
-/
theorem row172_right_positive_reserve :
    2 * scale ≤ lower (TemplateProgram.rightInterval ⟨172, by decide⟩) -
      upper (IntervalProgram.neg (TemplateProgram.rightInterval ⟨172, by decide⟩)) := by
  simpa only [add_sub_cancel_left] using
    sub_le_sub row172_right_lower_bound row172_right_reflected_upper_bound

end Hilbert16.Certificate.Replay.Values
