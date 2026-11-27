import Paper.Certificate.TemplateArithmeticTrace
import Paper.Certificate.TemplateEvaluationTrace
import Paper.Certificate.ArithmeticReplaySoundness

/-!
# Lifting arithmetic evidence to an unchanged evaluation trace

Source: `coord/changes/r02-derivative-margin-certificate-plan.md`, decomposition
steps 1–6 and 8; `literature/source/verify_template.py`, lines 17–81 and 99–108.
DAG node: `R02_TemplateArithmeticTraceLift`.

This agent-written structural bridge retains every stored interval, term map and
prefix position while interpreting the arithmetic evidence using the original
`IntervalProgram` operations. It introduces no candidate data, analytic enclosure
or assumption that a numerical check succeeds. The single named theorem is a
stage-2 proof placeholder; its proof dependency is `R02_ArithmeticReplaySoundness`.
-/

namespace Hilbert16.Certificate

/-- Every arithmetic trace lifts to an evaluation trace with all eight data fields unchanged.

Source: `coord/changes/r02-derivative-margin-certificate-plan.md`, decomposition
steps 1–6 and 8, and `literature/source/verify_template.py`, lines 17–81 and 99–108.
This is the agent-written record construction of DAG node `R02_TemplateArithmeticTraceLift`.

Proof. Fix all inputs, the mode and the arithmetic trace `a`. Construct the evaluation
trace `t` by copying `expZ`, `outerArg`, `outer`, the four term functions `scaled`,
`decay`, `weighted`, `summand`, and the whole function `prefix` from `a`.

Apply `R02_ArithmeticReplaySoundness` to `a.expZ_ev`, each `a.scaled_ev i`, each
`a.decay_ev i`, and each `a.weighted_ev i`. Interpreting the respective requests gives
the four equality families `expZ_eq`, `scaled_eq`, `decay_eq`, and `weighted_eq`.
For the decay family, unfold `IntervalProgram.neg`: its endpoints are exactly the
stored reflected pair `(-(a.scaled i).2, -(a.scaled i).1)`.

Split on the fixed Boolean mode. In true mode, apply the same soundness theorem to
`a.summand_true rfl i` and `a.initial_true rfl`. Unfold `IntervalProgram.sub`, `add`
and `neg`, and rewrite integer subtraction as addition of the negative. This turns
the explicit pair `(A.1 - (a.scaled i).2, A.2 - (a.scaled i).1)` into the original
interval subtraction, supplying `summand_eq`; the initializer gives `initial_eq`.
In false mode, `a.summand_false rfl i` and `a.initial_false rfl` supply these equalities
directly after reducing the mode tests. No multiplication evidence from an inactive
branch is needed, and the association of rounded products is unchanged.

For every `i : Fin N`, unfold `IntervalProgram.add` and use `a.step_eq i` for the
adjacent prefix equality. Apply replay soundness to `a.outerArg_ev` and `a.outer_ev`
to obtain `outerArg_eq` and `outer_eq`. These are all nine equality families needed
by `TemplateEvaluationTrace`. Choose this record as the existential witness. Each
of the eight displayed data equalities is reflexivity, including equality of each
whole term function and of the entire prefix function.

For `N = 0`, the term maps have empty domain and the sole prefix entry is still
fixed by the mode-specific initializer; both outer-operation equalities remain.
For positive `N`, the transitions at `i.castSucc` and `i.succ` retain the first and
last terms, with terminal index `Fin.last N`. No endpoint order, positivity,
analytic hypothesis, final rounded product, evaluator-output link or fixed-candidate
theorem is required. The proof of arithmetic replay soundness is a separate DAG
obligation, not an additional hypothesis of this statement.
-/
theorem templateArithmeticTrace_lift (N : ℕ) (A G : ScaledInterval)
    (C B : Fin N → ScaledInterval) (Z : ScaledInterval) (derivative : Bool)
    (a : TemplateArithmeticTrace N A G C B Z derivative) :
    ∃ t : TemplateEvaluationTrace N A G C B Z derivative,
      t.expZ = a.expZ ∧
      t.outerArg = a.outerArg ∧
      t.outer = a.outer ∧
      t.scaled = a.scaled ∧
      t.decay = a.decay ∧
      t.weighted = a.weighted ∧
      t.summand = a.summand ∧
      t.prefix = a.prefix := by
  let t : TemplateEvaluationTrace N A G C B Z derivative := {
    expZ := a.expZ
    outerArg := a.outerArg
    outer := a.outer
    scaled := a.scaled
    decay := a.decay
    weighted := a.weighted
    summand := a.summand
    «prefix» := a.prefix
    expZ_eq := arithmeticReplay_sound a.expZ_ev
    scaled_eq := fun i ↦ arithmeticReplay_sound (a.scaled_ev i)
    decay_eq := fun i ↦ arithmeticReplay_sound (a.decay_ev i)
    weighted_eq := fun i ↦ arithmeticReplay_sound (a.weighted_ev i)
    summand_eq := by
      intro i
      cases derivative with
      | false => exact a.summand_false rfl i
      | true =>
          change IntervalProgram.mul (a.weighted i) (IntervalProgram.sub A (a.scaled i)) = _
          simpa only [ArithmeticReplayRequest.Holds, IntervalProgram.sub, IntervalProgram.add,
            IntervalProgram.neg, sub_eq_add_neg] using
            arithmeticReplay_sound (a.summand_true rfl i)
    initial_eq := by
      cases derivative with
      | false => exact a.initial_false rfl
      | true => exact arithmeticReplay_sound (a.initial_true rfl)
    step_eq := a.step_eq
    outerArg_eq := arithmeticReplay_sound a.outerArg_ev
    outer_eq := arithmeticReplay_sound a.outer_ev }
  exact ⟨t, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Hilbert16.Certificate
