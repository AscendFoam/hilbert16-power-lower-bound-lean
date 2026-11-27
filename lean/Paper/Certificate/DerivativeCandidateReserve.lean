import Paper.Certificate.DerivativeEndpointCandidates
import Paper.Certificate.DerivativeCandidateCornerLink
import Paper.Certificate.DerivativeCornerReserve

/-!
# Raw numerator reserves for the literal derivative candidates

Source: `coord/changes/r02-derivative-margin-certificate-plan.md`, the candidate totals
and outer exponentials in its embedded `profile_certificate.py` evaluate/rows loop.
The exact candidate literals are defined by `D_R02_DerivativeEndpointCandidates`.
DAG node: `R02_DerivativeCandidateReserve`.

The twice-scale reserve is an agent-written strengthening beyond the report's strict
residue-sign assertions. This module states the fixed arithmetic obligation on the
candidate tuples. Equality of those tuples to the original program outputs is a separate
obligation, `R02_DerivativeEndpointCandidateLink`.

The proof is postponed to stage 3. Its exact corner identities and additive reserve
are the two separate unconditional children named in the theorem's proof below.
-/

namespace Hilbert16.Certificate

/-- The literal candidate corner products have a reserve of twice the scale in the
orientation selected by the candidate right-endpoint value coordinates.

Source: `coord/changes/r02-derivative-margin-certificate-plan.md`, sections
"本地数据计算及计数口径" and "证书的数学分解", and its embedded evaluate/rows loop.
The candidate function is specified by `D_R02_DerivativeEndpointCandidates`.
DAG node: `R02_DerivativeCandidateReserve`.

Proof in five steps, with all candidate data kept independent of program correctness.

1. Fix k in Fin 183 and destructure its endpoint candidate tuple as
(p, (q, (TW, (VW, (TN, VN))))). In the proof only, also write the tuple from
`D_R02_DerivativeCornerCandidates` at this same index as ((ellW,uW),(ellN,uN)).
These are total literal data functions. Their definitions assert neither endpoint
order nor any sign, reserve or equality to an original program output.

2. Apply `R02_DerivativeCandidateCornerLink` at k to obtain
mn TW VW = ellW, mx TW VW = uW, mn TN VN = ellN and mx TN VN = uN.
The child's extrema have exactly the four products and nested min/max displayed
here. These exact arithmetic equalities must be proved independently of the reserve.

3. Suppose q < p. The positive branch of `R02_DerivativeCornerReserve` at the same
k gives 2*S <= ellW + ellN. Substitute the first and third equalities from step 2
to obtain 2*S <= mn TW VW + mn TN VN. This uses congruence of integer addition
and substitution into the weak inequality, with no orderedness or sign premise.

4. Suppose q < p is false. The other branch of the same child gives
uW + uN <= -(2*S). Substitute the second and fourth equalities from step 2 to
obtain mx TW VW + mx TN VN <= -(2*S). The case q = p is included in this branch.
No additional lower-bound conclusion or assumption is required.

5. These two cases prove the original if-expression at arbitrary k. Quantify over
all Fin 183. Both child theorems are unconditional open obligations, not hypotheses
of this parent. The auxiliary corner table appears only in the proof; the public
statement uses the original endpoint candidates and the local mn/mx expressions.

Edge cases: include indices 0 and 182, compare the actual p/q candidate coordinates,
and keep weak inequalities at both reserve thresholds. All four products of both
pairs are retained for negative factors, unordered endpoints and tied extrema.
The threshold is 2*S, not 2*S*S. Corrected residue sign alone is insufficient:
at S=4 lower numerators 4 and 0 have positive corrected sum but sum less than 2*S.
Observed bit lengths, data hashes and external checker success are not premises.
This named theorem is the module's only proof placeholder.
-/
theorem derivative_candidate_reserve :
    ∀ k : Fin 183,
      let S : ℤ := scale
      let mn : ScaledInterval → ScaledInterval → ℤ := fun X Y ↦
        min (min (X.1 * Y.1) (X.1 * Y.2)) (min (X.2 * Y.1) (X.2 * Y.2))
      let mx : ScaledInterval → ScaledInterval → ℤ := fun X Y ↦
        max (max (X.1 * Y.1) (X.1 * Y.2)) (max (X.2 * Y.1) (X.2 * Y.2))
      let row := derivativeEndpointCandidates k
      let p := row.1
      let q := row.2.1
      let TW := row.2.2.1
      let VW := row.2.2.2.1
      let TN := row.2.2.2.2.1
      let VN := row.2.2.2.2.2
      if q < p then 2 * S ≤ mn TW VW + mn TN VN else mx TW VW + mx TN VN ≤ -(2 * S) := by
  intro k
  obtain ⟨hminW, hmaxW, hminN, hmaxN⟩ := derivative_candidate_corner_link k
  dsimp only at hminW hmaxW hminN hmaxN ⊢
  rw [hminW, hmaxW, hminN, hmaxN]
  exact derivative_corner_reserve k

end Hilbert16.Certificate
