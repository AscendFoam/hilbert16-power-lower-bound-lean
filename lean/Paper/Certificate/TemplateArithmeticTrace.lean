import Paper.Certificate.ArithmeticReplayEvidence

/-!
# Arithmetic evidence for a finite template trace

Source: `literature/source/verify_template.py`, lines 99–108 (`evaluate_f`), and
`coord/changes/r02-derivative-margin-certificate-plan.md`, decomposition steps 1–6
and 8. DAG node: `D_R02_TemplateArithmeticTrace`.

This agent-written record retains the eight data components of
`TemplateEvaluationTrace`, replacing its multiplication and exponential equalities
with `ArithmeticReplay` evidence for the same inputs and outputs. All inputs and
the mode are parameters. Only the selected mode requires its derivative products
or value-mode equalities. The term order and the association of rounded products
are exactly those of the original `TemplateProgram.evalF`.

For `N = 0`, the term maps are empty and the sole prefix entry is the initializer;
input-exponential and outer-operation evidence is still required. The terminal
accumulator is `prefix (Fin.last N)`. Its final rounded product with `outer` is
external to this record, as required by the derivative endpoint certificate.
This definition chooses no inhabitant and asserts no candidate-output equality;
the lift to `TemplateEvaluationTrace` is a separate node.
-/

namespace Hilbert16.Certificate

/-- A template trace with finite arithmetic evidence for every expensive operation.
Source: `D_R02_TemplateArithmeticTrace.data_fields` and `.evidence_fields`, refining
`verify_template.py`, lines 99–108. Value mode starts at `G` and adds `weighted i`;
derivative mode starts at `mul G A` and adds `mul (weighted i) (sub A (scaled i))`.
Explicit negation and subtraction coordinates preserve endpoint reversal. -/
structure TemplateArithmeticTrace (N : ℕ) (A G : ScaledInterval)
    (C B : Fin N → ScaledInterval) (Z : ScaledInterval) (derivative : Bool) where
  /-- Exponential of the input interval (source line 100). -/
  expZ : ScaledInterval
  /-- Argument of the final exponential factor (source line 108). -/
  outerArg : ScaledInterval
  /-- Final exponential factor (source line 108). -/
  outer : ScaledInterval
  /-- Products of each exponential parameter with `expZ` (source line 103). -/
  scaled : Fin N → ScaledInterval
  /-- Exponentials of the negated scaled arguments (source line 104). -/
  decay : Fin N → ScaledInterval
  /-- First rounded products, weighting each decay by its coefficient (source line 104). -/
  weighted : Fin N → ScaledInterval
  /-- Terms after the optional derivative product (source lines 105–106). -/
  summand : Fin N → ScaledInterval
  /-- Initial accumulator and all successive partial sums (source lines 101–107). -/
  «prefix» : Fin (N + 1) → ScaledInterval
  /-- Arithmetic evidence for the input exponential (source line 100). -/
  expZ_ev : ArithmeticReplay (.expInterval Z expZ)
  /-- Evidence for each scaled argument at its fixed input parameter (source line 103). -/
  scaled_ev : ∀ i : Fin N, ArithmeticReplay (.mul (B i) expZ (scaled i))
  /-- Evidence for decay, with negation swapping both endpoints (source line 104). -/
  decay_ev : ∀ i : Fin N,
    ArithmeticReplay (.expInterval (-(scaled i).2, -(scaled i).1) (decay i))
  /-- Evidence for the first rounded product in each term (source line 104). -/
  weighted_ev : ∀ i : Fin N, ArithmeticReplay (.mul (C i) (decay i) (weighted i))
  /-- In derivative mode, multiply the already rounded weight by the subtracted interval.
  Source: lines 105–106; the lower subtraction endpoint uses the upper scaled endpoint. -/
  summand_true : derivative = true → ∀ i : Fin N,
    ArithmeticReplay (.mul (weighted i) (A.1 - (scaled i).2, A.2 - (scaled i).1) (summand i))
  /-- In value mode, use the weighted term directly (source lines 104–107). -/
  summand_false : derivative = false → ∀ i : Fin N, weighted i = summand i
  /-- Derivative mode requires the rounded product of `G` and `A` (source line 101). -/
  initial_true : derivative = true → ArithmeticReplay (.mul G A («prefix» 0))
  /-- Value mode starts at `G` without multiplication (source line 101). -/
  initial_false : derivative = false → G = «prefix» 0
  /-- Every adjacent prefix pair is linked by endpointwise addition (source line 107). -/
  step_eq : ∀ i : Fin N,
    ((«prefix» i.castSucc).1 + (summand i).1,
      («prefix» i.castSucc).2 + (summand i).2) = «prefix» i.succ
  /-- Evidence for the outer argument using the original input `Z` (source line 108). -/
  outerArg_ev : ArithmeticReplay (.mul A Z outerArg)
  /-- Evidence for the final exponential factor (source line 108). -/
  outer_ev : ArithmeticReplay (.expInterval outerArg outer)

end Hilbert16.Certificate
