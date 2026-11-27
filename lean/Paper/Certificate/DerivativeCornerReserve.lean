import Paper.Certificate.DerivativeEndpointCandidates
import Paper.Certificate.DerivativeCornerCandidates
import Paper.Certificate.DirectedDivision
import Paper.Certificate.DerivativeDecimalSeparation

/-!
# Additive reserves for the literal derivative corner candidates

Source: `coord/changes/r02-derivative-margin-certificate-plan.md`, the prepared selector
operands `P.out[0]`, `Q.out[1]` and raw extrema `J.m`, `J.M`, `K.m`, `K.M` in the embedded
evaluate/rows loop. The exact literals are specified by `D_R02_DerivativeEndpointCandidates`
and `D_R02_DerivativeCornerCandidates`. DAG node: `R02_DerivativeCornerReserve`.

The reserve of twice the fixed scale is an agent-written strengthening beyond the report's
strict residue-sign assertion. This is an unconditional finite arithmetic statement about
the two existing literal tables. Their connection to the original evaluator and the exact
corner-product identities are separate obligations.

The proof is postponed to stage 3. It uses the proved signed directed-division facts and
the open finite decimal-separation obligation described in the theorem's proof below.
-/

namespace Hilbert16.Certificate

/-- The two literal corner candidates have the selected additive reserve of twice the scale.

Source: `coord/changes/r02-derivative-margin-certificate-plan.md`, sections
"本地数据计算及计数口径" and "证书的数学分解", and its embedded evaluate/rows loop.
The exact operands are the two existing candidate tables. The sufficient reserve and the
following decimal-bound reduction are agent-written. DAG node: `R02_DerivativeCornerReserve`.

Proof in six steps.

1. Fix k in Fin 183. Write its selector operands as p,q and its raw corner candidates as
((ellW,uW),(ellN,uN)). In the proof only put A=10^240 and B=10^550 in the integers, both
strictly positive. Set P=p/A, Q=q/A, LW=ellW/B, LN=ellN/B, UW=-((-uW)/B), UN=-((-uN)/B).
Every quotient is signed Euclidean division. These are local abbreviations for the fixed
data, with no assumption of endpoint order, sign or correctness of the proposed extrema.

2. The original S=2^960 equals 8^320 and hence is at most 10^320. Therefore
2*S <= 2*10^320 <= 10*10^320 = 10^321 <= 10^550 = B. These comparisons use positivity,
8 <= 10, 2 <= 10 and monotonicity of natural powers; they need no large-power evaluation.
The last comparison also follows by multiplying 10^321 by 10^229 >= 1.

3. Use `R01_DirectedDivision`, namely `IntervalProgram.directedDivision_correct.monotone`
at A>0. If Q<P but p<=q, monotonicity would give P<=Q, a contradiction. Thus Q<P implies
the actual selector q<p. Similarly P<Q implies p<q and therefore not(q<p).

4. The lower threshold from `R01_DirectedDivision` at n and B, with integer threshold
k=n/B, gives (n/B)*B<=n by reflexivity. Apply it to ellW and ellN and add to obtain
B*(LW+LN)<=ellW+ellN. The upper threshold at k=ceilDiv n B gives n<=ceilDiv n B*B.
Unfold the existing ceilDiv formula -((-n)/B), apply it to uW and uN, and add to obtain
uW+uN<=B*(UW+UN). Signed numerators and exact divisibility are covered by these thresholds.

5. The unconditional child `R02_DerivativeDecimalSeparation` at k gives the disjunction
(Q<P and 1<=LW+LN) or (P<Q and UW+UN<=-1). In the first alternative, step 3 gives q<p.
Multiply the coarse sum inequality by B>0 and combine steps 2 and 4 to obtain
2*S<=B<=B*(LW+LN)<=ellW+ellN. This proves the selected positive branch.

6. In the second alternative, step 3 gives not(q<p). Steps 4 and 5 give
uW+uN<=B*(UW+UN)<=-B, and negating step 2 gives -B<=-(2*S). This proves the else branch.
The alternatives exhaust the child disjunction. Assemble the if-expression and quantify
over arbitrary k. The child is a separate open theorem, not an additional hypothesis here.

Edge cases: q=p selects the else branch; both reserve thresholds are weak inequalities.
The stronger child must independently exclude equal coarse selectors for these fixed data.
Both signed summands and all 183 indices, including 0 and 182, are retained. Raw corner
numerators are not divided by scale in the statement. The auxiliary denominators A and B
occur only in the proof. Strict residue sign, observed bit lengths, source hashes and an
external checker's success are not premises. This named theorem is the only placeholder.
-/
theorem derivative_corner_reserve :
    ∀ k : Fin 183,
      let S : ℤ := scale
      let endpoints := derivativeEndpointCandidates k
      let p := endpoints.1
      let q := endpoints.2.1
      let corners := derivativeCornerCandidates k
      let ellW := corners.1.1
      let uW := corners.1.2
      let ellN := corners.2.1
      let uN := corners.2.2
      if q < p then 2 * S ≤ ellW + ellN else uW + uN ≤ -(2 * S) := by
  let A : ℤ := 10 ^ 240
  let B : ℤ := 10 ^ 550
  have hA : 0 < A := pow_pos (by decide) _
  have hB : 0 < B := pow_pos (by decide) _
  have hscale : 2 * scale ≤ B := by
    calc
      2 * scale = (2 : ℤ) * 8 ^ 320 := by
        change (2 : ℤ) * 2 ^ (3 * 320) = 2 * 8 ^ 320
        rw [pow_mul, show (2 : ℤ) ^ 3 = 8 from by decide]
      _ ≤ 2 * (10 : ℤ) ^ 320 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by decide) (by decide) 320) (by decide)
      _ ≤ 10 * (10 : ℤ) ^ 320 :=
        mul_le_mul_of_nonneg_right (by decide) (pow_nonneg (by decide) 320)
      _ = (10 : ℤ) ^ 321 := (pow_succ' (10 : ℤ) 320).symm
      _ ≤ B := pow_le_pow_right₀ (by decide) (by decide)
  have hd := IntervalProgram.directedDivision_correct
  have hmono := (hd.monotone A hA).1
  have hlower (n : ℤ) : n / B * B ≤ n :=
    (hd.thresholds n B (n / B) hB).1.mp le_rfl
  have hupper (n : ℤ) : n ≤ -((-n) / B) * B :=
    (hd.thresholds n B (IntervalProgram.ceilDiv n B) hB).2.mp le_rfl
  intro k
  let endpoints := derivativeEndpointCandidates k
  let p := endpoints.1
  let q := endpoints.2.1
  let corners := derivativeCornerCandidates k
  let ellW := corners.1.1
  let uW := corners.1.2
  let ellN := corners.2.1
  let uN := corners.2.2
  change if q < p then 2 * scale ≤ ellW + ellN else uW + uN ≤ -(2 * scale)
  have hsep :
      (q / A < p / A ∧ 1 ≤ ellW / B + ellN / B) ∨
        (p / A < q / A ∧ -((-uW) / B) + -((-uN) / B) ≤ -1) :=
    derivative_decimal_separation k
  rcases hsep with ⟨hsel, hmargin⟩ | ⟨hsel, hmargin⟩
  · have hqp : q < p := lt_of_not_ge (fun h ↦ (not_le_of_gt hsel) (hmono h))
    rw [ite_eq_left hqp]
    calc
      2 * scale ≤ B := hscale
      _ ≤ (ellW / B + ellN / B) * B := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hmargin hB.le
      _ = ellW / B * B + ellN / B * B := add_mul _ _ _
      _ ≤ ellW + ellN := add_le_add (hlower ellW) (hlower ellN)
  · have hpq : p < q := lt_of_not_ge (fun h ↦ (not_le_of_gt hsel) (hmono h))
    rw [ite_eq_right (not_lt_of_ge hpq.le)]
    calc
      uW + uN ≤ -((-uW) / B) * B + -((-uN) / B) * B :=
        add_le_add (hupper uW) (hupper uN)
      _ = (-((-uW) / B) + -((-uN) / B)) * B := (add_mul _ _ _).symm
      _ ≤ -B := by
        simpa only [neg_one_mul] using mul_le_mul_of_nonneg_right hmargin hB.le
      _ ≤ -(2 * scale) := neg_le_neg hscale

end Hilbert16.Certificate
