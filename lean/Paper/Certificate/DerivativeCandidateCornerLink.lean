import Paper.Certificate.DerivativeEndpointCandidates
import Paper.Certificate.DerivativeCornerCandidates
import Paper.Certificate.DerivativeCandidateEndpointOrder
import Paper.Certificate.DerivativeCandidateSelectedProducts

/-!
# Exact corner extrema of the derivative endpoint candidates

Source: `coord/changes/r02-derivative-margin-certificate-plan.md`, the embedded
`profile_certificate.py` evaluate/rows loop at lines 298–328, especially the four products
and their extrema at lines 308–311. The original multiplication formula is in
`literature/source/verify_template.py`, lines 43–45.
DAG node: `R02_DerivativeCandidateCornerLink`.

The two existing literal functions specify the endpoint candidates and the proposed raw
extrema. This theorem states their exact arithmetic connection before division by scale.
It contains no assertion that the candidates are original program outputs and no reserve
or successful-check assumption. The proof is postponed to stage 3.
-/

namespace Hilbert16.Certificate

/-- The four nested corner extrema of the literal endpoint candidates equal their
corresponding raw integer candidates.

Source: `coord/changes/r02-derivative-margin-certificate-plan.md`, embedded evaluate/rows
loop at lines 298–328. Exact data: `D_R02_DerivativeEndpointCandidates` and
`D_R02_DerivativeCornerCandidates`. The four-corner expression is the one in
`literature/source/verify_template.py`, lines 43–45.
DAG node: `R02_DerivativeCandidateCornerLink`.

Proof in six steps. The two fixed arithmetic children remain separate unconditional
obligations; they are not additional hypotheses of this theorem.

1. Fix k in Fin 183. Apply `R02_DerivativeCandidateEndpointOrder` to obtain
TW.1 <= TW.2, TN.1 <= TN.2, 0 <= VW.1 <= VW.2 and 0 <= VN.1 <= VN.2.
Read each chained inequality as its two components. By transitivity both outer upper
endpoints are nonnegative. No sign of either derivative accumulator is assumed.

2. For arbitrary integers x <= y and 0 <= u <= v, set
a = x*u, b = x*v, c = y*u and d = y*v. Multiplication by nonnegative u and v gives
a <= c and b <= d. Monotonicity of min and max in both arguments gives
min a b <= min c d and max a b <= max c d. Therefore
min (min a b) (min c d) = min a b and max (max a b) (max c d) = max c d,
using min_eq_left and max_eq_right. All four corners have been accounted for.

3. If 0 <= x, multiplication of u <= v by x gives a <= b, so min a b = x*u.
Otherwise x < 0, hence x <= 0, and multiplication reverses order: b <= a, so
min a b = x*v. Thus the generic lower extreme is
if 0 <= x then x*u else x*v. At x = 0 both products are zero.

4. Independently, if 0 <= y, multiplication of u <= v by y gives c <= d,
so max c d = y*v. Otherwise multiplication by y <= 0 gives d <= c and
max c d = y*u. The generic upper extreme is therefore
if 0 <= y then y*v else y*u. The upper sign test uses y rather than x.

5. Apply steps 2–4 to (x,y) = TW, (u,v) = VW, then to (x,y) = TN, (u,v) = VN,
using the conditions from step 1. The four resulting selected-product expressions
are exactly those in `R02_DerivativeCandidateSelectedProducts` at k. Apply that
child and compose equalities to get mn TW VW = ellW, mx TW VW = uW,
mn TN VN = ellN and mx TN VN = uN, where the corner candidate tuple is
((ellW,uW),(ellN,uN)). The child must prove each literal product equality itself.

6. Assemble these four equalities and quantify over arbitrary k : Fin 183.
The conclusion retains the original nested min/max expressions. No right-endpoint
selector, reserve, original-output link, real enclosure or downstream acceptance
theorem enters this proof.

Edge cases: all 183 indices, including 0 and 182, are included. Both extrema on both
sides are required irrespective of any reserve branch. The generic reduction handles
zero, ties, negative accumulators and accumulators straddling zero. For example,
X = (-3,-1), Y = (2,4) has extrema -12,-2, whereas X = (-2,3), Y = (0,4)
has extrema -8,12. Endpoint ordering and nonnegative outer factors must come from
the unconditional order child; they are not assumed in this statement. The candidate
extrema are raw products, not rounded interval endpoints, and there is no division
by scale. A rounded product equality alone would not identify these raw integers.
This named theorem is the module's only proof placeholder.
-/
theorem derivative_candidate_corner_link :
    ∀ k : Fin 183,
      let mn : ScaledInterval → ScaledInterval → ℤ := fun X Y ↦
        min (min (X.1 * Y.1) (X.1 * Y.2)) (min (X.2 * Y.1) (X.2 * Y.2))
      let mx : ScaledInterval → ScaledInterval → ℤ := fun X Y ↦
        max (max (X.1 * Y.1) (X.1 * Y.2)) (max (X.2 * Y.1) (X.2 * Y.2))
      let row := derivativeEndpointCandidates k
      let TW := row.2.2.1
      let VW := row.2.2.2.1
      let TN := row.2.2.2.2.1
      let VN := row.2.2.2.2.2
      let corners := derivativeCornerCandidates k
      mn TW VW = corners.1.1 ∧ mx TW VW = corners.1.2 ∧
        mn TN VN = corners.2.1 ∧ mx TN VN = corners.2.2 := by
  intro k
  dsimp only
  obtain ⟨hTW, hTN, hVW0, hVW, hVN0, hVN⟩ := derivative_candidate_endpoint_order k
  obtain ⟨hWlo, hWhi, hNlo, hNhi⟩ := derivative_candidate_selected_products k
  have hWleft := mul_le_mul_of_nonneg_right hTW hVW0
  have hWright := mul_le_mul_of_nonneg_right hTW (hVW0.trans hVW)
  have hNleft := mul_le_mul_of_nonneg_right hTN hVN0
  have hNright := mul_le_mul_of_nonneg_right hTN (hVN0.trans hVN)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ hWlo
    rw [min_eq_left (min_le_min hWleft hWright)]
    split_ifs with hx
    · exact min_eq_left (mul_le_mul_of_nonneg_left hVW hx)
    · exact min_eq_right (mul_le_mul_of_nonpos_left hVW (le_of_not_ge hx))
  · refine Eq.trans ?_ hWhi
    rw [max_eq_right (max_le_max hWleft hWright)]
    split_ifs with hx
    · exact max_eq_right (mul_le_mul_of_nonneg_left hVW hx)
    · exact max_eq_left (mul_le_mul_of_nonpos_left hVW (le_of_not_ge hx))
  · refine Eq.trans ?_ hNlo
    rw [min_eq_left (min_le_min hNleft hNright)]
    split_ifs with hx
    · exact min_eq_left (mul_le_mul_of_nonneg_left hVN hx)
    · exact min_eq_right (mul_le_mul_of_nonpos_left hVN (le_of_not_ge hx))
  · refine Eq.trans ?_ hNhi
    rw [max_eq_right (max_le_max hNleft hNright)]
    split_ifs with hx
    · exact max_eq_right (mul_le_mul_of_nonneg_left hVN hx)
    · exact max_eq_left (mul_le_mul_of_nonpos_left hVN (le_of_not_ge hx))

end Hilbert16.Certificate
