import Paper.Certificate.TemplateProgram
import Paper.Certificate.DerivativeEndpointCandidates
import Paper.Certificate.TemplateEvaluationTraceSoundness
import Paper.Certificate.DerivativeEndpointTraceCertificate

/-!
# Exact derivative endpoint candidate link

Source: `coord/changes/r02-derivative-margin-certificate-plan.md`, sections
"本地数据计算及计数口径" and "证书的数学分解", steps 5–8, including the embedded
`profile_certificate.py` evaluation and row construction. The original algorithm is
`literature/source/verify_template.py`, lines 99–112 and 123–125.
DAG node: `R02_DerivativeEndpointCandidateLink`.

This module states exact equalities between the original integer evaluator and the
literal candidate table. The value-mode outputs use the right endpoint and its reflection;
the derivative accumulators and outer exponentials use the whole hull and its reflection.
The candidate data are agent-generated proposals. Their exact-output link requires its own
proof, independently of the candidate reserve inequalities and analytic enclosure results.
-/

namespace Hilbert16.Certificate

open TemplateProgram

/-- All ten candidate coordinates agree with the specified original integer computations.

Source: `coord/changes/r02-derivative-margin-certificate-plan.md`, the evaluation/row loop
and certificate decomposition steps 5–8; original algorithm
`literature/source/verify_template.py`, lines 99–112 and 123–125. The literal data are
specified by `D_R02_DerivativeEndpointCandidates`. This agent-written equality claim is
not a theorem supplied by the paper or by the external numerical report.

Proof in five steps, as recorded in `R02_DerivativeEndpointCandidateLink`.

1. Fix k in Fin 183. Apply the unconditional child
`R02_DerivativeEndpointTraceCertificate` at this exact index and the original A,G,C,B.
It supplies value-mode records P,Q at U and neg U, derivative-mode records J,K at W
and Wminus, and interval outputs OP,OQ. Every record certifies the input exponential,
each of the 49 original rounded summands, its mode-specific initializer, all successive
accumulator prefixes, and the outer exponential. Its eight terminal equations identify
the value-mode final products with OP,OQ, the two selected coordinates with p,q, and
the derivative final prefixes and outer values with TW,VW,TN,VN. This child remains a
separate finite arithmetic obligation; its conclusion is not a hypothesis here.

2. Apply `R02_TemplateEvaluationTraceSoundness` to P and Q in false mode. It identifies
each original evalF with the rounded product of that record's final prefix and outer
value. The two certified terminal products therefore give Pk = OP and Qk = OQ.
Project coordinate 1 of the first equality and coordinate 2 of the second, and use
OP.1 = p and OQ.2 = q to obtain the first two conclusions.

3. Apply the same soundness theorem to J in true mode at W. Its initializer is
I = mul G A, and its summand is exactly q W i below. Its prefix formula is therefore
J.prefix (Fin.last 49) = T W. Reverse this equality and compose it with the child's
J.prefix (Fin.last 49) = TW. Similarly, reverse the soundness equality J.outer = V W
and compose it with J.outer = VW. This gives T W = TW and V W = VW, without trying
to recover a prefix by inverting a rounded multiplication.

4. Apply step 3 to K at Wminus, the full endpoint-swapping reflection of W. The same
initializer and original rounded operations give T Wminus = TN and V Wminus = VN.

5. Conjoin the two scalar and four interval equalities in the displayed order and
quantify over k. No downstream reserve, residue-margin, alignment, acceptance or
analytic enclosure theorem is used. The generic soundness proof and complete finite
trace certificate must both be established before this proof is complete.

Edge cases: the quantifier includes indices 0 and 182; no row is a default. Both value
outputs retain their original final multiplication and use U, not the whole hull. Each
derivative accumulator starts at mul G A, keeps both rounded products in their original
association, and sums both coordinates. V uses the original rounded mul A Z as its
exponential input. Interval negation swaps the endpoints. No order, sign, successful
check or numerical reserve assumption is imposed, and no final derivative multiplication
or residue is part of these six equalities. This is the module's only proof placeholder.
-/
theorem derivative_endpoint_candidate_link :
    ∀ k : Fin 183,
      let A := aInterval
      let G := gammaInterval
      let C := coefficientInterval
      let B := exponentInterval
      let I := IntervalProgram.mul G A
      let Lk := leftInterval k
      let U := rightInterval k
      let W : ScaledInterval := (Lk.1, U.2)
      let Wminus := IntervalProgram.neg W
      let Pk := evalF 49 A G C B U false
      let Qk := evalF 49 A G C B (IntervalProgram.neg U) false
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
      let (p, (qHigh, (TW, (VW, (TN, VN))))) := derivativeEndpointCandidates k
      Pk.1 = p ∧ Qk.2 = qHigh ∧ T W = TW ∧ V W = VW ∧
        T Wminus = TN ∧ V Wminus = VN := by
  intro k
  dsimp only
  obtain ⟨P, Q, J, K, OP, OQ, hP, hQ, hp, hq, hTW, hVW, hTN, hVN⟩ :=
    derivative_endpoint_trace_certificate k
  have sP := templateEvaluationTrace_sound 49 aInterval gammaInterval
    coefficientInterval exponentInterval (rightInterval k) false P
  have sQ := templateEvaluationTrace_sound 49 aInterval gammaInterval
    coefficientInterval exponentInterval (IntervalProgram.neg (rightInterval k)) false Q
  have sJ := templateEvaluationTrace_sound 49 aInterval gammaInterval
    coefficientInterval exponentInterval ((leftInterval k).1, (rightInterval k).2) true J
  have sK := templateEvaluationTrace_sound 49 aInterval gammaInterval
    coefficientInterval exponentInterval
    (IntervalProgram.neg ((leftInterval k).1, (rightInterval k).2)) true K
  exact ⟨(congrArg Prod.fst (sP.2.2.trans hP)).trans hp,
    (congrArg Prod.snd (sQ.2.2.trans hQ)).trans hq,
    sJ.1.symm.trans hTW, sJ.2.1.symm.trans hVW,
    sK.1.symm.trans hTN, sK.2.1.symm.trans hVN⟩

end Hilbert16.Certificate
