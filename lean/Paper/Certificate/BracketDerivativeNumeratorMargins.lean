import Paper.Certificate.TemplateProgram
import Paper.Certificate.DerivativeEndpointCandidateLink
import Paper.Certificate.DerivativeCandidateReserve

/-!
# Whole-bracket derivative numerator reserves

Source: `literature/source/verify_template.py`, four-corner multiplication at lines 43–45,
template evaluation at lines 99–112 and the whole-hull derivative/right-sign test at
lines 123–125. The fixed inputs are in `literature/source/hilbert16_367_roots.json`.
DAG node: `R02_BracketDerivativeNumeratorMargins`.

The reserve of twice the scale is an agent-written sufficient strengthening of the source's
strict sign test. All inner rounded operations, the full reflected hull and the actual
right-endpoint selector remain in the statement. The terminal derivative divisions and
their remainders are handled separately by `R02_BracketDerivativeResidueMargins`.

The proof is postponed to stage 3. The exact original-output link and the literal candidate
reserve are separate unconditional obligations, not assumptions added to this theorem.
-/

namespace Hilbert16.Certificate

open TemplateProgram

/-- The original derivative corner numerators have a reserve of twice the scale in the
orientation selected by the original right-endpoint value outputs.

Source: `literature/source/verify_template.py`, lines 43–45, 99–112 and 123–125;
fixed input: `literature/source/hilbert16_367_roots.json`.
DAG node: `R02_BracketDerivativeNumeratorMargins`. The reserve is an agent-written
strengthening, whose proof uses the proposed data described in
`coord/changes/r02-derivative-margin-certificate-plan.md` only through the two separately
proved child theorems below. External checker success and observed bit lengths are not
proof premises.

Proof in four steps, preserving every local expression in the statement.

1. Fix k in Fin 183. Apply `R02_DerivativeEndpointCandidateLink` at this same index.
Writing its candidate row as (p, (q, (TW, (VW, (TN, VN))))), it gives
P.1 = p, Q.2 = q, T W = TW, V W = VW, T Wminus = TN and V Wminus = VN.
This child must prove these exact equalities from the original witness lookups and
integer program. In particular, T starts at mul G A, each derivative term keeps its
two rounded multiplications in the displayed association, and Wminus reflects the
whole hull. None of these equalities is an extra hypothesis of this theorem.

2. Substitute the six equalities. The selector Q.2 < P.1 becomes q < p. Each of the
four products for W becomes the corresponding product of a coordinate of TW with
a coordinate of VW; those for Wminus use TN and VN. Congruence of min and max gives
m W = mn(TW,VW), m Wminus = mn(TN,VN), M W = mx(TW,VW) and
M Wminus = mx(TN,VN), where mn and mx are exactly the nested four-corner extrema
in `R02_DerivativeCandidateReserve`. This step uses equality substitution only:
it needs no endpoint ordering, positivity, multiplication reassociation or distribution.

3. Apply `R02_DerivativeCandidateReserve` at k. If Q.2 < P.1, the transported
selector is q < p and that child's positive branch gives
2*S <= mn(TW,VW) + mn(TN,VN). Rewrite by step 2 to obtain the positive conclusion.
Otherwise q < p is false, and the child's other branch gives
mx(TW,VW) + mx(TN,VN) <= -(2*S). Rewrite to obtain the negative conclusion.
The child is an unconditional finite integer theorem; its arithmetic still requires
its own proof, independently of the original-output link.

4. These cases exhaust the original selector at arbitrary k, proving the stated
if-expression for every Fin 183. Both children remain open obligations. No downstream
residue-margin, alignment, acceptance or analytic enclosure theorem is used.

Edge cases: all 183 indices, including 0 and 182, are quantified. Equality Q.2 = P.1
takes the else branch. Equality at either reserve threshold is allowed. All four
products remain even when factors are negative or endpoints unordered. The threshold
is 2*S, not 2*S*S, since each final division contributes a remainder below S.
The reserve is stronger than mere corrected sign: at S=4 lower numerators 4 and 0
have positive corrected sum 4 but do not reach 2*S, and upper numerators -4 and 0
give the analogous negative example. These symbolic examples do not change the
fixed witness or its scale. This named theorem is the module's only proof placeholder.
-/
theorem bracket_derivative_numerator_margins :
    ∀ k : Fin 183,
      let S : ℤ := scale
      let A := aInterval
      let G := gammaInterval
      let C := coefficientInterval
      let B := exponentInterval
      let I := IntervalProgram.mul G A
      let L := leftInterval k
      let U := rightInterval k
      let W : ScaledInterval := (L.1, U.2)
      let Wminus := IntervalProgram.neg W
      let P := evalF 49 A G C B U false
      let Q := evalF 49 A G C B (IntervalProgram.neg U) false
      let e : ScaledInterval → ScaledInterval := fun Z ↦ IntervalProgram.expInterval Z
      let t : ScaledInterval → Fin 49 → ScaledInterval := fun Z i ↦
        IntervalProgram.mul (B i) (e Z)
      let q : ScaledInterval → Fin 49 → ScaledInterval := fun Z i ↦
        IntervalProgram.mul
          (IntervalProgram.mul (C i) (IntervalProgram.expInterval (IntervalProgram.neg (t Z i))))
          (IntervalProgram.sub A (t Z i))
      let T : ScaledInterval → ScaledInterval := fun Z ↦
        (I.1 + (List.ofFn (fun i : Fin 49 ↦ (q Z i).1)).sum,
         I.2 + (List.ofFn (fun i : Fin 49 ↦ (q Z i).2)).sum)
      let V : ScaledInterval → ScaledInterval := fun Z ↦
        IntervalProgram.expInterval (IntervalProgram.mul A Z)
      let a : ScaledInterval → ℤ := fun Z ↦ (T Z).1 * (V Z).1
      let b : ScaledInterval → ℤ := fun Z ↦ (T Z).1 * (V Z).2
      let d : ScaledInterval → ℤ := fun Z ↦ (T Z).2 * (V Z).1
      let eprod : ScaledInterval → ℤ := fun Z ↦ (T Z).2 * (V Z).2
      let m : ScaledInterval → ℤ := fun Z ↦ min (min (a Z) (b Z)) (min (d Z) (eprod Z))
      let M : ScaledInterval → ℤ := fun Z ↦ max (max (a Z) (b Z)) (max (d Z) (eprod Z))
      if Q.2 < P.1 then 2 * S ≤ m W + m Wminus else M W + M Wminus ≤ -(2 * S) := by
  intro k S A G C B I L U W Wminus P Q e t q T V a b d eprod m M
  set_option maxRecDepth 2048 in
    obtain ⟨hP, hQ, hTW, hVW, hTN, hVN⟩ := derivative_endpoint_candidate_link k
    change P.1 = _ at hP
    change Q.2 = _ at hQ
    change T W = _ at hTW
    change V W = _ at hVW
    change T Wminus = _ at hTN
    change V Wminus = _ at hVN
    simp only [m, M, a, b, d, eprod, hP, hQ, hTW, hVW, hTN, hVN]
    exact derivative_candidate_reserve k

end Hilbert16.Certificate
