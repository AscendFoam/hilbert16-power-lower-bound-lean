import Paper.Certificate.Replay.Values.Definitions
import Paper.Certificate.Replay.Shared
import Paper.Certificate.Replay.Values.Row172LeftExactEvaluation
import Paper.Certificate.Replay.Values.Row172LeftReflectedExactEvaluation

/-!
# Left corner 01 numerator reserves for bracket 172

Source: `literature/source/verify_template.py:17-81,99-112,119-125` and
`literature/source/hilbert16_367_roots.json:2223-2232`, zero-based `roots[172]`.
DAG node: `R02_ValueNumeratorRow172LeftCorner01Reserve`.

This scalar component of the sufficient raw-numerator reserve serves the finite certificate
step of Theorem 3 (source TeX section 4.1, lines 384-408). It uses the independent 960-bit
witness, not the unavailable original attachment. The four comparisons strengthen the
source's rounded sign test and are internal obligations of this formalization.

Only existing value-mode expressions are specialized. All 49 pairs, both endpoint choices
of each computed interval, and every internal rounding operation remain unchanged.
-/

namespace Hilbert16.Certificate.Replay.Values

open IntervalProgram TemplateProgram

/-- The original left corner `total.1 * outer.2` has a `2 * scale` reserve against all
four reflected corners at zero-based bracket 172.

Source: `literature/source/verify_template.py:17-81,99-112,119-125` and the independent
witness `literature/source/hilbert16_367_roots.json:2223-2232`. The reserve is an
agent-written sufficient condition, not a numerical assertion quoted from the paper.

Proof. The complete literal witnesses referred to below are the `arithmetic_evidence`
field of `dag/nodes/R02_ValueNumeratorRow172LeftCorner01Reserve.json`. They specify
integer witnesses to be verified, not hypotheses or an external acceptance oracle.

1. Fix k=172 in Fin 183 and S=2^960. Unfold leftInterval at this literal index and the existing
WitnessData.bracketRaw lookup: its first raw endpoint is (75594349576781660415379196,-82). Since
-82+960=878>=0, dyadic gives
L=(75594349576781660415379196*2^878,75594349576781660415379196*2^878). Negation gives
N=(-L.2,-L.1). Decode aRaw=(3619630669166631734475479811931096,-108) to a singleton with endpoint
3619630669166631734475479811931096*2^852 and gammaRaw=(1,-360) to (2^600,2^600). For each of the
49 entries in arithmetic_evidence.input.pairs_raw, decode (m,e) as (m*2^(e+960),m*2^(e+960)); all
e+960 are nonnegative. Literal lookup agrees with the complete existing WitnessData arrays. The
table entries are numerals for these inputs, not substitutes for the original definitions.

2. The finite table arithmetic_evidence, with the coordinate convention in its semantics field, is
part of this proof. Its division records give actual quotient and remainder witnesses. For any
positive denominator d, the two elementary checks n=q*d+r and 0<=r<d identify the floor quotient
uniquely. For an upward record h, check -n=(-h)*d+r and 0<=r<d, so ceilDiv n d=h by negating the
floor quotient. Apply Shared.divCert and Shared.ceilCert. This rule also covers negative
numerators; truncation toward zero is never used. Every numerical equality and bound below is to
be checked as integer arithmetic, not assumed because the generator ran.

3. For each record in arithmetic_evidence.exps, link x to the exp_interval input endpoint
referring to that record. If branch=zero, x=0 and the output is (S,S). If branch=cutoff, the
stored nonnegative cutoff_slack equals -960*S-x, x is nonzero, and the inclusive cutoff gives
output (0,1) by cutoffCert. Retain the upper unit. Otherwise x!=0 and x>-960*S, magnitude=abs(x),
and 2^(size-1)<=magnitude<2^size with size>0, so Nat.size magnitude=size. Thus r=max(0,size-940)
and d=S*2^r are exactly the program reductionSteps and reductionDenominator. These finite checks
cover every used input.

4. For each non-cutoff, nonzero exp record start at state (0,S,S,S,S). Row j of updates, numbered
from 1, stores [p_j,q_j,u_j,v_j]. Check the previous termHi>1, d*j>0,
p_(j-1)*magnitude=p_j*(d*j)+u_j, -(q_(j-1)*magnitude)=(-q_j)*(d*j)+v_j, and 0<=u_j,v_j<d*j. Step 2
identifies both directed quotients. Add p_j and q_j to the preceding sums; this gives the j-th
state by stepActive. Induction using iterateSucc proves each intermediate state, with sums
S+sum_{t=1}^j p_t and S+sum_{t=1}^j q_t. The listed final_state is exactly the last such state,
and its termHi<=1. For the remaining halted_updates=48-k iterations use stepHalted, retaining k
and all four integer fields. reducedCert adds precisely one unit to the upper sum, yielding the
stored reduced interval. All 48 guarded updates are accounted for.

5. For negative x, apply Step 2 to the reciprocal record: with reduced=(l,h), check S^2=L*h+u and
-S^2=(-H)*l+v, where 0<=u<h and 0<=v<l and both l,h>0. reciprocalCert gives (L,H) before any
squaring. For positive x the before_squares pair equals reduced. At each of the r square rows,
from previous pair (a,b) and stored [l,h,u,v], check a^2=l*S+u and -b^2=(-h)*S+v, with both
remainders in [0,S). Apply squareCert and compose by squareSucc. The final pair is output. The
branch guards, reduction equalities, Taylor certificate, reciprocal choice and square iteration
are now all inputs to expCert; hence each expAt equality is derived over the unchanged program.

6. For every exp_interval object, its two endpoint_ids index exps at exactly its input endpoints.
Apply intervalCert to the two point equalities of Steps 3-5. If input is singleton both references
coincide, but its output can still have unequal endpoints. For every muls record, calculate the
four products X.1*Y.1, X.1*Y.2, X.2*Y.1, X.2*Y.2; its min and max equal the original nested
extrema. Check min=output.1*S+remainders.1 and -max=(-output.2)*S+remainders.2 with
0<=remainders.1,remainders.2<S. Step 2 and mulCert establish each unchanged rounded
multiplication. All interval objects are connected to original expressions in Step 7.

7. For each of the left and reflected records take Z=L or N. exp_Z.input is Z, so Step 6
establishes E=expInterval Z. For each i=0,...,48, exponent_mul_id points to the multiplication
with X=dyadic(pairRaw i).2 and Y=E. inner_exp.input equals swap-and-negate of that multiplication
output; coefficient_mul_id points to multiplication with X=dyadic(pairRaw i).1 and
Y=inner_exp.output. Therefore terms[i].output equals the existing term Z i, by the exact
association mul(coefficientInterval i, expInterval(neg(mul(exponentInterval i,expInterval Z)))).
No derivative factor is inserted. partial_sums[0] is gammaInterval and partial_sums[i+1] is
componentwise partial_sums[i]+terms[i].output. The 49 additions give total Z after expanding both
List.ofFn sums. outer_mul_id has inputs aInterval and Z, and outer_exp.input is its output, giving
outer Z. This proves total L=T, outer L=V, total N=R, outer N=W with the exact terminal numerals
in arithmetic_evidence. Every one of the 98 terms and its original parameter index is retained.

8. Multiply the exact endpoints just obtained. The table terminal.p01 equals T.1*V.2, and
terminal.q00_q01_q10_q11 lists R.1*W.1, R.1*W.2, R.2*W.1, R.2*W.2 in that order. For each
j=0,1,2,3 the corresponding explicit integer D_j in terminal.q_minus_p01_minus_margin satisfies
q_j=p01+2*S+D_j by integer multiplication and addition. Each D_j is strictly positive (its
complete decimal expansion is supplied); hence p01+2*S<=q_j. Introduce the four inequalities as
the stated conjunction and substitute the exact evaluation identities of Step 7. There is no final
directed division and the reserve is exactly 2*S.

The finite input is exactly the original left singleton, not the right endpoint. Singleton
inputs do not identify the two output endpoints. The inclusive cutoff contributes `(0, 1)`;
its upper unit is retained even where a summand's lower endpoint is zero. The conclusion
includes equality at `2 * scale` and makes no endpoint-order, orientation, certificate,
or analytic enclosure assumption. All four reflected corners occur separately. Stage 3
must supply the checked integer proof terms for the above finite computation.
-/
theorem row172_left_corner_01_reserve :
    let k : Fin 183 := ⟨172, by decide⟩
    let S : ℤ := scale
    let L := leftInterval k
    let N := neg L
    let T := total L
    let V := outer L
    let R := total N
    let W := outer N
    (T.1 * V.2 + 2 * S ≤ R.1 * W.1) ∧
    (T.1 * V.2 + 2 * S ≤ R.1 * W.2) ∧
    (T.1 * V.2 + 2 * S ≤ R.2 * W.1) ∧
    (T.1 * V.2 + 2 * S ≤ R.2 * W.2) := by
  dsimp only
  rw [row172_left_exact_evaluation.1, row172_left_exact_evaluation.2,
    row172_left_reflected_exact_evaluation.1, row172_left_reflected_exact_evaluation.2]
  set_option exponentiation.threshold 2048 in
    norm_num [scale, bits]

end Hilbert16.Certificate.Replay.Values
