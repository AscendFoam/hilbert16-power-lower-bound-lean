import Paper.Certificate.IntervalProgram

/-!
# Checked finite traces of template evaluation

Source: `literature/source/verify_template.py`, lines 99–108 (`evaluate_f`), as implemented
by `Paper.Certificate.TemplateProgram.evalF`; DAG node `D_R02_TemplateEvaluationTrace`.
The proof-carrying record organization is agent-written.

All inputs and the evaluation mode are parameters of the record type. Its stored intervals
are linked by equalities for the unchanged `IntervalProgram` operations, retaining the
source's multiplication association and increasing-index accumulation. The terminal
accumulator is `prefix (Fin.last N)`. The final rounded multiplication by `outer` is checked
separately by consumers; no output comparison or analytic enclosure is asserted here.

For `N = 0`, the term functions have empty domain and the sole prefix entry is fixed by
`initial_eq`. Both outer exponential fields remain required. Defining this record type
does not construct a trace or assert any equality for proposed certificate data.
-/

namespace Hilbert16.Certificate

/-- A finite template evaluation trace with every local operation explicitly certified.
Source: `literature/source/verify_template.py`, lines 99–108, and the unchanged
`TemplateProgram.evalF`. Value mode uses `G` and `weighted i`; derivative mode uses
`mul G A` and `mul (weighted i) (sub A (scaled i))`. The parameters fix all inputs;
the nine equality fields certify the stored results without a separate validity predicate. -/
structure TemplateEvaluationTrace (N : ℕ) (A G : ScaledInterval)
    (C B : Fin N → ScaledInterval) (Z : ScaledInterval) (derivative : Bool) where
  /-- Stored exponential of the input interval (source line 100). -/
  expZ : ScaledInterval
  /-- Stored argument of the final exponential (source line 108). -/
  outerArg : ScaledInterval
  /-- Stored final exponential factor (source line 108). -/
  outer : ScaledInterval
  /-- Products of exponential parameters with `expZ` (source line 103). -/
  scaled : Fin N → ScaledInterval
  /-- Exponentials of the negated scaled arguments (source line 104). -/
  decay : Fin N → ScaledInterval
  /-- Coefficient-weighted decay intervals (source line 104). -/
  weighted : Fin N → ScaledInterval
  /-- Terms after the optional derivative factor (source lines 105–106). -/
  summand : Fin N → ScaledInterval
  /-- Accumulator before any term and after each successive term (source lines 101–107). -/
  «prefix» : Fin (N + 1) → ScaledInterval
  /-- Check the input exponential (source line 100). -/
  expZ_eq : IntervalProgram.expInterval Z = expZ
  /-- Check each scaled argument with its original parameter (source line 103). -/
  scaled_eq : ∀ i : Fin N, IntervalProgram.mul (B i) expZ = scaled i
  /-- Check each decay exponential at the negated scaled argument (source line 104). -/
  decay_eq : ∀ i : Fin N, IntervalProgram.expInterval (IntervalProgram.neg (scaled i)) = decay i
  /-- Check the first rounded product of each term (source line 104). -/
  weighted_eq : ∀ i : Fin N, IntervalProgram.mul (C i) (decay i) = weighted i
  /-- Check the optional second rounded product, preserving association (source lines 105–106). -/
  summand_eq : ∀ i : Fin N,
    (if derivative then IntervalProgram.mul (weighted i) (IntervalProgram.sub A (scaled i))
      else weighted i) = summand i
  /-- Check the mode-specific initializer (source line 101). -/
  initial_eq : (if derivative then IntervalProgram.mul G A else G) = «prefix» (0 : Fin (N + 1))
  /-- Check each consecutive accumulator transition (source line 107). -/
  step_eq : ∀ i : Fin N,
    IntervalProgram.add («prefix» i.castSucc) (summand i) = «prefix» i.succ
  /-- Check the outer argument with the same input `Z` (source line 108). -/
  outerArg_eq : IntervalProgram.mul A Z = outerArg
  /-- Check the outer exponential (source line 108). -/
  outer_eq : IntervalProgram.expInterval outerArg = outer

end Hilbert16.Certificate
