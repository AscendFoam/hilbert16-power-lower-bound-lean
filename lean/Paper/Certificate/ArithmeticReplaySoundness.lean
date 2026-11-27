import Paper.Certificate.ArithmeticReplayEvidence
import Paper.Certificate.Replay.Shared

/-!
# Soundness of finite arithmetic replay evidence

Source: `coord/changes/r02-derivative-margin-certificate-plan.md`, mathematical decomposition
steps 1–6 and 8; `literature/source/verify_template.py`, lines 17–81 and 99–125.
DAG node: `R02_ArithmeticReplaySoundness`.

The agent-written evidence syntax describes exact equalities of the unchanged integer
`IntervalProgram`. This module states its interpretation theorem, retaining all eight request
tags and all eleven evidence constructors. The proof uses the existing kernel replay lemmas
in `Replay.Shared`. Analytic enclosure and construction of the fixed finite certificate are
separate obligations.
-/

namespace Hilbert16.Certificate

/-- Every finite arithmetic derivation proves its requested original-program equality.

Source: `R02_ArithmeticReplaySoundness`, following the arithmetic decomposition in
`coord/changes/r02-derivative-margin-certificate-plan.md`, steps 1–6 and 8, and the original
operations in `literature/source/verify_template.py`, lines 17–81 and 99–125.

Proof: use structural induction on `e`, with motive `ArithmeticReplayRequest.Holds` at its
request index. The generated induction principle supplies pointwise hypotheses for all
recursive fields, including the finite transition maps and the guarded reciprocal.

For `floor`, substitute the stored denominator equality and apply `Replay.Shared.divCert`
to the product, remainder and strict remainder-bound proofs. For `ceiling`, the child gives
`(-n) / d = -q`; negating this equality and cancelling the double negation gives the required
`ceilDiv n d = q`. For `mul`, apply `Replay.Shared.mulCert` to the stored minimum and maximum
equalities and the two child quotient equalities. For `square` and `reciprocal`, their two
child equalities give precisely `Replay.Shared.squareCert` and `Replay.Shared.reciprocalCert`.
No order condition on an interval is needed for any of these integer-program equalities.

For `taylorHalted`, convert the stored `s.termHi ≤ 1` proof to its true decision and apply
`Replay.Shared.stepHalted`. For `taylorActive`, `1 < s.termHi` gives the false decision;
the two child equalities and the two stored sum equalities satisfy `Replay.Shared.stepActive`
after destructuring the state. The increment uses the stored counter `s.k`, not the slot index.
For `expZero`, substitute `x = 0` and unfold the first branch of `expAt`. For `expCutoff`,
convert the nonzero and inclusive cutoff proofs to their decision equalities and apply
`Replay.Shared.cutoffCert`.

For `expReduced`, first induct on `j ≤ 48` to identify `taylorIterate a d j` with
`st ⟨j, by omega⟩`. At zero use the stored initial equality in reverse. At each successor
use the child hypothesis at `⟨j, by omega⟩ : Fin 48` and `Replay.Shared.iterateSucc`.
Thus the final state is `st (Fin.last 48)`; `Replay.Shared.reducedCert` and the stored tail
equality give `reducedTaylorInterval a d = X`, including exactly one upper tail unit.
If `x < 0`, the guarded child gives `reciprocal X = Y`; otherwise `0 ≤ x` and the stored
implication give `Y = X`. Hence the original sign-dependent choice equals `Y` in both cases.
Induct similarly on `j ≤ r` using `square_initial_eq` and `Replay.Shared.squareSucc` to
identify `squareIterate j Y` with `sq ⟨j, by omega⟩`. At `j = r`, `square_final_eq`
gives output `O`; this induction also includes `r = 0`, with no square transitions.
Unfold `reductionSteps` and `reductionDenominator` and use the stored size and denominator
equalities. These, the magnitude equality, the two failed outer tests, the reduced Taylor
equality, the sign choice and the final squaring equality give `expAt x = O` by
`Replay.Shared.expCert`.

Finally, for `expInterval`, apply `Replay.Shared.intervalCert` to the two child equalities.
If the input endpoints coincide, both outputs equal the same `expAt` value, so their equality
also verifies the singleton branch. This exhausts the eleven constructors and proves the
claim for every request without assuming that a particular request has evidence. -/
theorem arithmeticReplay_sound {r : ArithmeticReplayRequest} (e : ArithmeticReplay r) :
    ArithmeticReplayRequest.Holds r := by
  induction e with
  | floor n d q m D rem hd hm hn hr =>
      subst d
      exact Replay.Shared.divCert n q m D rem hm hn hr
  | ceiling n d q _ ih =>
      simpa only [ArithmeticReplayRequest.Holds, IntervalProgram.ceilDiv, neg_neg] using
        congrArg Neg.neg ih
  | mul X Y O m M hm hM _ _ ihl ihh =>
      exact Replay.Shared.mulCert X Y m M O.1 O.2 hm hM ihl ihh
  | square X O _ _ ihl ihh =>
      exact Replay.Shared.squareCert X.1 X.2 O.1 O.2 ihl ihh
  | reciprocal X O _ _ ihl ihh =>
      exact Replay.Shared.reciprocalCert X.1 X.2 O.1 O.2 ihl ihh
  | taylorHalted a d s h =>
      exact Replay.Shared.stepHalted a d s (decide_eq_true h)
  | taylorActive a d s p q lo hi hactive hlo hhi _ _ ihl ihh =>
      cases s with
      | mk k termLo termHi oldLo oldHi =>
          exact Replay.Shared.stepActive a k d termLo termHi oldLo oldHi p q lo hi
            (decide_eq_false (not_le_of_gt hactive)) ihl ihh hlo hhi
  | expZero x hx =>
      subst x
      exact ite_eq_left rfl
  | expCutoff x hz hc =>
      exact Replay.Shared.cutoffCert x (decide_eq_false hz) (decide_eq_true hc)
  | expReduced x d a r st X Y O sq hz hc ha hr hd hst htail hnonneg hsq0 hsqf
      _ _ _ iht ihneg ihs =>
      have ht : ∀ j : Fin 49, IntervalProgram.taylorIterate a d j.val = st j := by
        intro j
        induction j using Fin.induction with
        | zero => exact hst.symm
        | succ j ih =>
            exact Replay.Shared.iterateSucc a d j.val (st j.castSucc) (st j.succ)
              ih (iht j)
      have hX : IntervalProgram.reducedTaylorInterval a d = X := by
        rw [htail]
        exact Replay.Shared.reducedCert a d (st (Fin.last 48)) _ _
          (ht (Fin.last 48)) rfl rfl
      have hY : (if x < 0 then IntervalProgram.reciprocal X else X) = Y := by
        by_cases hx : x < 0
        · exact Replay.Shared.negativeCert x X Y (decide_eq_true hx) (ihneg hx)
        · rw [ite_eq_right hx]
          exact (hnonneg (le_of_not_gt hx)).symm
      have hs : ∀ j : Fin (r + 1), IntervalProgram.squareIterate j.val Y = sq j := by
        intro j
        induction j using Fin.induction with
        | zero => exact hsq0.symm
        | succ j ih =>
            exact Replay.Shared.squareSucc j.val Y (sq j.castSucc) (sq j.succ)
              ih (ihs j)
      have hden : IntervalProgram.reductionDenominator a = d := by
        change scale * (2 : ℤ) ^ (Nat.size a - (bits - 20)) = d
        rw [hr]
        exact hd
      exact Replay.Shared.expCert x a r d X Y O (decide_eq_false hz) (decide_eq_false hc)
        ha hr hden hX hY ((hs (Fin.last r)).trans hsqf)
  | expInterval X L H _ _ ihl ihh =>
      exact Replay.Shared.intervalCert X.1 X.2 L H ihl ihh

end Hilbert16.Certificate
