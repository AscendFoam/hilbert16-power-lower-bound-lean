import Paper.Certificate.TemplateEvaluationTrace
import Paper.Certificate.TemplateProgram
import Paper.Certificate.DerivativeEndpointCandidates
import Paper.Certificate.DerivativeEndpointArithmeticCertificate
import Paper.Certificate.TemplateArithmeticTraceLift

/-!
# Closed template traces for the derivative endpoint candidates

Source: `coord/changes/r02-derivative-margin-certificate-plan.md`, certificate decomposition
steps 1–6 and 8, and the embedded `profile_certificate.py` evaluation and row construction;
original algorithm: `literature/source/verify_template.py`, lines 17–81 and 99–125.
DAG node: `R02_DerivativeEndpointTraceCertificate`.

The theorem requires four checked records for each original bracket: value mode at its
right endpoint and reflection, and derivative mode at its whole hull and reflection.
It binds their terminal data to `derivativeEndpointCandidates`, retaining the two
value-mode final rounded products. The records already contain all local operation proofs.
The candidate table and the external preparation report do not establish this theorem.
-/

namespace Hilbert16.Certificate

open TemplateProgram

/-- Every candidate row has four checked traces and the specified terminal equalities.

Source: `coord/changes/r02-derivative-margin-certificate-plan.md`, certificate decomposition
steps 1–6 and 8 and the embedded evaluation/row loop; original algorithm
`literature/source/verify_template.py`, lines 17–81 and 99–125. The fixed inputs are those
of `TemplateProgram`, and the proposed terminal values are those of
`D_R02_DerivativeEndpointCandidates`. This is an agent-written finite certificate claim;
the preparation report supplies proposed values, not this proof.

Proof in five steps, as recorded in `R02_DerivativeEndpointTraceCertificate`.

1. Fix k and the original A,G,C,B,U,W and candidate row. Apply the unconditional child
`R02_DerivativeEndpointArithmeticCertificate`. It supplies arithmetic records P0,Q0,J0,K0,
the intervals OP,OQ, two Nonempty witnesses of final product evidence, and six equations
for the selected value coordinates and derivative prefixes/outer factors. Its explicit
reflected pairs (-U.2,-U.1) and (-W.2,-W.1) equal the original interval negations by
definition. This complete finite arithmetic construction is a separate open obligation,
not a certificate-validity assumption added to the theorem.

2. Apply `R02_TemplateArithmeticTraceLift` to each arithmetic record. Obtain checked
records P,Q,J,K of exactly the four types below, with every data field preserved. In
particular, retain each whole-prefix-function equality and outer equality. Applying the
prefix equality at Fin.last 49 gives equality of the corresponding terminal prefixes.
No new numeric outputs are chosen in this step.

3. Eliminate the two Nonempty evidence wrappers while proving this proposition. Apply
`R02_ArithmeticReplaySoundness` to each resulting multiplication evidence term. This gives
mul (P0.prefix (Fin.last 49)) P0.outer = OP and the analogous equation for Q0 and OQ.
Substitute the prefix and outer equalities from step 2 to get the first two equations
below for P and Q. Every replay leaf is a checked arithmetic identity or comparison;
external generator success does not supply such a proof.

4. Choose P,Q,J,K,OP,OQ as the existential witnesses. The equalities OP.1 = p and
OQ.2 = q already come from step 1. Compose J's terminal-prefix and outer equalities
from step 2 with J0's equations from step 1 to obtain TW and VW. Do the same for K
and K0 to obtain TN and VN. Conjoin these six equalities with the two final-product
equalities from step 3, in the displayed order.

5. Since k was arbitrary, quantify over Fin 183. No candidate-link, evalF-sum soundness,
reserve, residue-margin, alignment, acceptance or analytic enclosure result is used.
All three child results must be established to complete this proof; the finite arithmetic
certificate remains independently necessary.

Edge cases: all indices 0 through 182 are included with no default record. The two value
records use U and its endpoint-swapping reflection in false mode, whereas the derivative
records use the entire W and its reflection in true mode. Thus each record type enforces
its original initializer, all 49 indexed terms and all 50 prefix positions. The last
prefix has index Fin.last 49, not the last coefficient index Fin.last 48. Both coordinates
of OP and OQ are constrained by their final rounded products, even though only OP.1 and
OQ.2 are matched to candidate scalars. No final derivative multiplication or remainder is
required. No sign, endpoint order, enclosure or successful-check premise is introduced.
This named theorem is the module's only proof placeholder.
-/
theorem derivative_endpoint_trace_certificate :
    ∀ k : Fin 183,
      let A := aInterval
      let G := gammaInterval
      let C := coefficientInterval
      let B := exponentInterval
      let U := rightInterval k
      let W : ScaledInterval := ((leftInterval k).1, U.2)
      let (p, (q, (TW, (VW, (TN, VN))))) := derivativeEndpointCandidates k
      ∃ (P : TemplateEvaluationTrace 49 A G C B U false)
        (Q : TemplateEvaluationTrace 49 A G C B (IntervalProgram.neg U) false)
        (J : TemplateEvaluationTrace 49 A G C B W true)
        (K : TemplateEvaluationTrace 49 A G C B (IntervalProgram.neg W) true)
        (OP OQ : ScaledInterval),
        IntervalProgram.mul (P.prefix (Fin.last 49)) P.outer = OP ∧
        IntervalProgram.mul (Q.prefix (Fin.last 49)) Q.outer = OQ ∧
        OP.1 = p ∧ OQ.2 = q ∧
        J.prefix (Fin.last 49) = TW ∧ J.outer = VW ∧
        K.prefix (Fin.last 49) = TN ∧ K.outer = VN := by
  intro k
  obtain ⟨P₀, Q₀, J₀, K₀, OP, OQ, ⟨hP⟩, ⟨hQ⟩, hp, hq, hTW, hVW, hTN, hVN⟩ :=
    derivative_endpoint_arithmetic_certificate k
  obtain ⟨P, _, _, hPo, _, _, _, _, hPp⟩ :=
    templateArithmeticTrace_lift 49 _ _ _ _ _ false P₀
  obtain ⟨Q, _, _, hQo, _, _, _, _, hQp⟩ :=
    templateArithmeticTrace_lift 49 _ _ _ _ _ false Q₀
  obtain ⟨J, _, _, hJo, _, _, _, _, hJp⟩ :=
    templateArithmeticTrace_lift 49 _ _ _ _ _ true J₀
  obtain ⟨K, _, _, hKo, _, _, _, _, hKp⟩ :=
    templateArithmeticTrace_lift 49 _ _ _ _ _ true K₀
  refine ⟨P, Q, J, K, OP, OQ, ?_, ?_, hp, hq, ?_, ?_, ?_, ?_⟩
  · rw [hPp, hPo]
    exact arithmeticReplay_sound hP
  · rw [hQp, hQo]
    exact arithmeticReplay_sound hQ
  · exact (congrFun hJp (Fin.last 49)).trans hTW
  · exact hJo.trans hVW
  · exact (congrFun hKp (Fin.last 49)).trans hTN
  · exact hKo.trans hVN

end Hilbert16.Certificate
