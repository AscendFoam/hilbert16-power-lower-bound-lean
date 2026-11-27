import Paper.Certificate.TemplateProgram
import Paper.Certificate.Replay.Values.Coverage
import Paper.Certificate.Replay.Values.Row000
import Paper.Certificate.Replay.Values.Row001
import Paper.Certificate.Replay.Values.Rows002182

/-!
# Endpoint value numerator reserves

Source: `literature/source/verify_template.py`, four-corner multiplication at lines 43–45,
value evaluation at lines 99–112 and endpoint sign tests at lines 122–125. The fixed inputs
are in `literature/source/hilbert16_367_roots.json`.
DAG node: `R02_BracketValueNumeratorMargins`.

The reserve of twice the scale is an agent-written sufficient strengthening of the source's
strict sign tests. All inner rounded operations are retained. Only the final directed
divisions are omitted; their remainders are handled by `R02_BracketValueResidueMargins`.
The proof is postponed to stage 3. Rows 0 and 1 and the coverage/fidelity lemmas are already
proved; the independent obligation `R02_ValueNumeratorRows002182` remains open.
-/

namespace Hilbert16.Certificate

open TemplateProgram

/-- At each fixed bracket, the raw value numerators have opposite endpoint reserves of
twice the scale, in one of the two possible orientations.

Source: `literature/source/verify_template.py`, lines 43–45, 99–112 and 122–125;
fixed input: `literature/source/hilbert16_367_roots.json`.
DAG node: `R02_BracketValueNumeratorMargins`. The `2*S` reserve is an agent-written
strengthening, not an inequality quoted from the source.

Proof in four steps.

1. Fix k in Fin 183. By `Replay.Values.margins_iff_original k`, the displayed local-let
formula is equivalent to `Replay.Values.Margins k`. This is definitional equality: the
accumulator starts at G, each summand keeps both original rounded multiplications and
the reflected input uses `IntervalProgram.neg`, which reverses the endpoints. The
minimum and maximum each use all four corner products in their original association.

2. For k.val < 2, natural-number arithmetic gives k.val = 0 or k.val = 1. Fin extensionality
identifies k with that literal index. Apply the existing `Replay.Values.row000` or
`Replay.Values.row001` certificate, respectively. These establish the first and second
disjuncts from the original witness, including all four inputs and all 49 summands;
`Replay.Values.first_two` performs this case split. No orientation is inferred from parity.

3. Otherwise 2 <= k.val, so apply the independent unconditional theorem obligation
`R02_ValueNumeratorRows002182` at k. That obligation covers exactly indices 2 through 182
and must certify their original integer computations: decode the witness inputs, replay
each guarded exponential and rounded multiplication, sum the 49 terms with G, compute
the four extrema, and check one of the two integer reserve alternatives for each row.
Its finite certificates are still to be supplied. No acceptance, real-sign, output-table
or enclosure premise is added to this theorem.

4. `Replay.Values.all_of_remaining` combines the two certified rows with the theorem
from step 3, exhausting Fin 183. Apply `(Replay.Values.margins_iff_original k).mp` to
recover exactly the displayed formula, and universally quantify k. The only unfinished
input to this assembly is the remaining-row obligation; downstream residue margins,
derivative margins and real-root results are not used.

Edge cases: both 0 and 182 are included, and 2 is the first remaining index. The lower
difference subtracts the reflected maximum, while the upper difference subtracts the
reflected minimum. Equality at either `2*S` reserve is allowed. At symbolic S=4,
unreflected/reflected singleton numerators 8/0 at U and 0/8 at L attain the first branch
at equality; swapping L and U attains the second. A reserve of only S is insufficient:
numerators 5 and 1 differ by 4, but rounding down the first and up the second gives
4-4=0. Conversely numerators 4 and 0 give a strictly positive rounded difference without
the stronger reserve 8. These symbolic checks are not evaluations of the fixed witness.
No input ordering or factor positivity is needed to state the four-corner extrema.
This named theorem is the module's only proof placeholder.
-/
theorem bracket_value_numerator_margins :
    ∀ k : Fin 183,
      let S : ℤ := scale
      let A := aInterval
      let G := gammaInterval
      let C := coefficientInterval
      let B := exponentInterval
      let L := leftInterval k
      let U := rightInterval k
      let e : ScaledInterval → ScaledInterval := fun Z ↦ IntervalProgram.expInterval Z
      let t : ScaledInterval → Fin 49 → ScaledInterval := fun Z i ↦
        IntervalProgram.mul (B i) (e Z)
      let q : ScaledInterval → Fin 49 → ScaledInterval := fun Z i ↦
        IntervalProgram.mul (C i) (IntervalProgram.expInterval (IntervalProgram.neg (t Z i)))
      let T : ScaledInterval → ScaledInterval := fun Z ↦
        (G.1 + (List.ofFn (fun i : Fin 49 ↦ (q Z i).1)).sum,
         G.2 + (List.ofFn (fun i : Fin 49 ↦ (q Z i).2)).sum)
      let V : ScaledInterval → ScaledInterval := fun Z ↦
        IntervalProgram.expInterval (IntervalProgram.mul A Z)
      let p00 : ScaledInterval → ℤ := fun Z ↦ (T Z).1 * (V Z).1
      let p01 : ScaledInterval → ℤ := fun Z ↦ (T Z).1 * (V Z).2
      let p10 : ScaledInterval → ℤ := fun Z ↦ (T Z).2 * (V Z).1
      let p11 : ScaledInterval → ℤ := fun Z ↦ (T Z).2 * (V Z).2
      let m : ScaledInterval → ℤ := fun Z ↦ min (min (p00 Z) (p01 Z)) (min (p10 Z) (p11 Z))
      let M : ScaledInterval → ℤ := fun Z ↦ max (max (p00 Z) (p01 Z)) (max (p10 Z) (p11 Z))
      (2 * S ≤ m U - M (IntervalProgram.neg U) ∧
        M L - m (IntervalProgram.neg L) ≤ -(2 * S)) ∨
      (2 * S ≤ m L - M (IntervalProgram.neg L) ∧
        M U - m (IntervalProgram.neg U) ≤ -(2 * S)) := by
  intro k
  exact (Replay.Values.margins_iff_original k).mp
    (Replay.Values.all_of_remaining Replay.Values.row000 Replay.Values.row001
      Replay.Values.rows002182 k)

end Hilbert16.Certificate
