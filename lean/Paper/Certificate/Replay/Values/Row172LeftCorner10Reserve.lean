import Paper.Certificate.Replay.Values.Definitions
import Paper.Certificate.Replay.Shared
import Paper.Certificate.Replay.Values.Row172LeftExactEvaluation
import Paper.Certificate.Replay.Values.Row172LeftReflectedExactEvaluation

/-!
# Left corner 10 numerator reserve at bracket 172

Source: `literature/source/verify_template.py:17-81,99-112,119-125` and
`literature/source/hilbert16_367_roots.json:2223-2232`, zero-based `roots[172]`.
DAG node: `R02_ValueNumeratorRow172LeftCorner10Reserve`.

This component serves `row172_left_reserve`: together with the other three left corners,
it bounds the maximum original product against the minimum reflected product. The source
step is Theorem 3's finite simple-root certificate, TeX lines 384-406. As specified in
`coord/PROOF_ROUTE.md` section 4, the inputs are the independent 960-bit replacement witness.
The raw `2 * scale` reserve is an internal sufficient condition for the rounded sign test.
-/

namespace Hilbert16.Certificate.Replay.Values

/-- The original upper-lower left product has reserve `2 * scale` against all reflected corners.

Source: `literature/source/verify_template.py:17-81,99-112,119-125`, with `a`, `gamma`,
all 49 pairs and `roots[172]` from `literature/source/hilbert16_367_roots.json`.
The full decimal witnesses for the following proof are in the `arithmetic_certificate`
field of `dag/nodes/R02_ValueNumeratorRow172LeftCorner10Reserve.json`. Those integers
specify identities to check in Lean; external execution is not a hypothesis.

Proof.
1. Fix k in Fin 183 with value 172. The literal 173rd bracketRaw entry has left endpoint
(75594349576781660415379196,-82). Since 960-82=878, the original decoder yields L=(l,l),
l=75594349576781660415379196*2^878. Original neg gives N=(-l,-l). Decode
aRaw=(3619630669166631734475479811931096,-108) to A=(a,a) with
a=3619630669166631734475479811931096*2^852, and gammaRaw=(1,-360) to G=(2^600,2^600). Read all 49
pairRaw entries in their original order. arithmetic_certificate.input lists each raw pair and its
decoded C[i],B[i]; every shifted exponent is nonnegative and the displayed decoded endpoints equal
m*2^(e+960). These literal equalities link the certificate to the original definitions; source
hashes only identify files and are not mathematical premises.

2. Use the witness conventions in arithmetic_certificate.schema. Every integer is written in
decimal without approximation. For each recorded directed division, check the displayed
multiplication/addition identity and remainder bounds. For floor, n=l*d+u with 0<=u<d proves n/d=l
by Shared.divCert. For ceiling, -n=(-h)*d+v with 0<=v<d proves ceilDiv n d=h by Shared.ceilCert.
Denominators are positive concrete integers. Thus negative numerators use Euclidean floor
division. The listed remainders witness every internal rounded division in the subsequent steps;
no final product division is introduced.

3. For every scalar record in arithmetic_certificate.exp_records, inspect x=0 before the inclusive
x<=-960*S cutoff. Zero returns (S,S); cutoff returns (0,1) by cutoffCert. For a remaining record,
check x!=0, x>-960*S, a=abs(x), 2^(size-1)<=a<2^size, r=max(0,size-940), and denominator=S*2^r.
The size bounds determine Nat.size a by Nat.size_le and Nat.lt_size. Starting at (0,S,S,S,S), each
active_steps row gives both updated term quotients and both signed remainders. Apply step 2 and
stepActive, adding the displayed new terms to the sums. The active guard is old termHi>1. The
recorded final_state has termHi<=1; all halted_steps retain the entire state by stepHalted. The
number of active and halted steps sums to exactly 48. Compose them with iterateSucc and add
precisely one upper unit via reducedCert. The supplied tuples and their exact recurrence equations
specify every intermediate state, including the repeated halted states.

4. For each negative non-cutoff record, verify the reciprocal equations in schema with its
displayed output and remainders, using the positive reduced endpoints as denominators. Apply
reciprocalCert before any directed square, then negativeCert. Positive records retain the reduced
interval by positiveCert. Check each squares row using step 2 on the previous lower and upper
endpoint squares, with denominator S. Compose exactly r squareCert instances by squareSucc.
expCert then gives expAt x=record.output. Cutoff outputs keep the upper endpoint 1. For each
interval record, use its exp_ids to link the two scalar inputs and their actual outputs;
intervalCert proves its listed output, including the singleton case. All exp outputs were also
compared locally with the original verifier while loop, whose active count reaches termHi<=1
within the recorded 48 steps; this comparison is diagnostic, not a proof assumption.

5. Each multiplication record lists both input pairs, the nested minimum and maximum of their four
raw products, the output pair and two signed remainders. Verify its four products and extrema as
in schema, then its two division identities by step 2. Shared.mulCert gives precisely the original
rounded mul output. This rule applies also to negative a*Z in the reflected outer exponent and
retains all four corners, without an endpoint-order assumption.

6. Apply steps 3-4 to each side.exp_Z. For each of the 49 side.terms entries i, exponent_mul_id in
step 5 has operands B[i] and exp_Z.output. Its swapped negation is exactly inner_exp.input; step 4
supplies inner_exp.output. coefficient_mul_id has operands C[i] and that output, and step 5 gives
the listed term. Unfold Values.term to obtain the 49 original term equalities for each of L,N. All
associations and intermediate rounding are retained. The cutoff terms still contribute their
actual rounded upper endpoints after coefficient multiplication.

7. The side.terms.partial_total values are the exact successive endpoint sums, starting at G and
adding each listed term in increasing index order. Expand both List.ofFn sums over Fin 49,
substitute step 6, and check these addition equalities. This gives total L=T and total N=R with
the explicit decimal pairs in arithmetic_certificate.terminal. No sum introduces rounding. This is
value mode: gamma is the initial value and there is no derivative factor.

8. For each side, outer_mul_id has operands A and the original side.Z. Step 5 gives its rounded
product; side.outer_exp has precisely that pair as input. Steps 3-4 and the original outer
definition give outer L=V and outer N=W, with the explicit decimal pairs in
arithmetic_certificate.terminal. Thus all six endpoint operands needed for the four comparisons,
and also the unused endpoints, have equations linked to the original inputs.

9. The terminal table explicitly records p=T.2*V.1 and q=[R.1*W.1,R.1*W.2,R.2*W.1,R.2*W.2]. Check
each raw integer multiplication. Its four residual entries satisfy the exact equations
q[j]=p+2*S+residual[j]. The displayed positive bounds are 2^1796<=residual[j]<2^1797 for EACH
j=0,1,2,3. These are literal integer comparisons, separately checked; no minimum-corner or
positivity shortcut is assumed. In particular residual[j]>=0, hence p+2*S<=q[j] for every j.
Substituting steps 7-8 and introducing the four conjuncts proves the original statement
unconditionally. The arithmetic calculation has been executed; its numeral equations are the proof
obligations for subsequent kernel replay, not a hypothesis asserting external success.

Corner 10 selects `.2` from `total` and `.1` from `outer`. Its original input is singleton,
but rounded output intervals need not be. The reflection swaps and negates endpoints.
All 49 coefficient terms, including cutoff upper units, remain in both totals. The reserve
is `2*S`, allows equality, and precedes the final directed division. The statement has no
positivity, endpoint-order, analytic-enclosure or certificate-acceptance hypothesis.
-/
theorem row172_left_corner_10_reserve :
    let k : Fin 183 := ⟨172, by decide⟩
    let S : ℤ := scale
    let L := TemplateProgram.leftInterval k
    let N := IntervalProgram.neg L
    let T := total L
    let V := outer L
    let R := total N
    let W := outer N
    (T.2 * V.1 + 2 * S ≤ R.1 * W.1) ∧
    (T.2 * V.1 + 2 * S ≤ R.1 * W.2) ∧
    (T.2 * V.1 + 2 * S ≤ R.2 * W.1) ∧
    (T.2 * V.1 + 2 * S ≤ R.2 * W.2) := by
  dsimp only
  rw [row172_left_exact_evaluation.1, row172_left_exact_evaluation.2,
    row172_left_reflected_exact_evaluation.1, row172_left_reflected_exact_evaluation.2]
  set_option exponentiation.threshold 2048 in
    norm_num [scale, bits]

end Hilbert16.Certificate.Replay.Values
