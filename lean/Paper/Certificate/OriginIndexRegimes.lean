import Paper.Certificate.ScaledInterval
import Paper.Certificate.WitnessData

/-!
# Origin index regimes of the fixed independent witness

Source: `literature/source/hilbert16_367_roots.json`, fields `a` and all 49 `pairs`;
cutoff and derivative-factor branches in `literature/source/verify_template.py`,
lines 48–53 and 99–108. DAG node: `R02_OriginIndexRegimes`.

The existing `WitnessData` table and `scale` are used without modification.
This module states the unconditional integer comparisons needed to select the
origin exponential cutoff and derivative-factor branches. All powers have natural
exponents. The independent witness provenance is in `coord/PROOF_ROUTE.md`.
Stage 2 leaves one named proof placeholder, with the full elementary proof below.
-/

namespace Hilbert16.Certificate

/-- The fixed raw exponent parameters have the required origin index regimes.

Source: `literature/source/hilbert16_367_roots.json`, `a` and `pairs`, transcribed
in `Paper.Certificate.WitnessData`; `literature/source/verify_template.py`,
precision at line 12, cutoff at lines 51–53, and derivative factor at line 106.
DAG node: `R02_OriginIndexRegimes`.

Proof. Keep S, M, a0 and b exactly as in the statement. All quantities are integers,
except the finite indices and the natural exponents. The following elementary proof
uses the complete original table, with no successful-evaluation or order premise.

1. Use the original finite array and the exact scale, exhausting all 49 indices.

Unfold bits=960 and scale=(2:Z)^bits, so S=2^960. The literal aRaw gives
M=3619630669166631734475479811931096. For arbitrary i:Fin 49 let (n_i,f_i)=(WitnessData.pairRaw i).2
and k_i=(f_i+960).toNat. The bounded array lookup has exactly the cases i.val=0,...,48. This
exhaustion follows by repeatedly separating zero from a successor; Fin 0 is empty because no natural
number is less than zero. The original row for i occurs at WitnessData.lean line 35+i.val. All
following finite inspections refer to that row itself. They do not sort the values, assume the array
is ordered, or use the coefficient alpha in place of the second dyadic b.

2. Read the complete exponent list and establish the natural exponent ranges used in each block.

The complete list of f_i in source order is displayed immediately below. Compare each signed literal
at its original index. Every f_i lies in [-134,-83], so f_i+960 lies in [826,877] and is positive.
Int.toNat therefore returns the same nonnegative integer, with no truncation; hence 826<=k_i<=877.
At indices 0–17, f_i>=-101 and k_i>=859. At index 18, f_i=-102 and k_i=858. At indices 19–48,
f_i<=-103 and k_i<=857. At indices 0–23, f_i>=-107 and k_i>=853. At index 24, f_i=-108 and k_i=852.
At indices 25–48, f_i<=-110 and k_i<=850. Each block bound follows by comparing every literal in
that block, rather than inferring later values from its first value. In particular the skipped
exponent -109 and the last exponent -134 are included correctly. These calculations add 960 as an
integer before converting to Nat.

The 49 signed exponents, in original order, are:
-83, -84, -86, -87, -88, -89, -90, -91, -92, -93, -94, -95, -96, -97, -98, -99, -100, -101, -102,
-103, -104, -105, -106, -107, -108, -110, -111, -112, -113, -114, -115, -116, -117, -118, -119,
-120, -121, -122, -123, -124, -125, -126, -127, -128, -129, -130, -131, -132, -134.

3. Prove common strict bounds 2^111<n_i<2^112 and 2^111<M<2^112 by decimal place value.

Each n_i is a positive 34-digit decimal numeral. Its first three digits p_i are displayed
exhaustively below. Every such prefix lies between 262 and 516, as comparison of the 49 three-digit
integers shows. Put T=10^31 locally. Reading the remaining 31 digits as an integer s_i gives
n_i=p_i*T+s_i with 0<=s_i<T. The suffix bound follows by induction over the digits: appending a
digit d with 0<=d<=9 maps 0<=s<10^r to 0<=10*s+d<10^(r+1). Thus 262*T<=n_i<517*T at every row. The
same bounds hold for M, whose 34-digit numeral has prefix 361. Repeated squaring and pow_add give
2^111=2596148429267413814265248164610048 and 2^112=5192296858534827628530496329220096. One explicit
exponent decomposition is 111=64+32+8+4+2+1; compute the powers at 1,2,4,8,16,32,64 by successive
squaring, multiply the selected factors, and double once for exponent 112. Decimal comparison gives
2^111<262*T and 517*T<2^112. Transitivity proves both claimed strict bounds. The prefix list is
explanatory source transcription, not a new witness definition or an assumed inequality table.

The 49 three-digit mantissa prefixes, in original order, are:
270, 262, 509, 494, 480, 466, 452, 439, 426, 413, 401, 389, 378, 367, 356, 346, 335, 326, 316, 307,
298, 289, 280, 272, 264, 513, 498, 483, 469, 455, 442, 429, 416, 404, 392, 381, 370, 359, 348, 338,
328, 318, 309, 300, 291, 282, 274, 266, 516.

4. Establish the two exceptional mantissa comparisons at indices 18 and 24.

At index 18, n_18=3164573617238469792662667466732373, which has prefix 316. Hence n_18<317*T.
Repeated squaring (110=64+32+8+4+2) gives 2^110=1298074214633706907132624082305024 and
3*2^110=3894222643901120721397872246915072. Decimal comparison gives 317*T<3*2^110, so n_18<3*2^110.
At index 24, n_24=2646183724156355585771294940952526 has prefix 264. Therefore n_24<265*T<361*T<=M,
so n_24<M. Both arguments concern the original literal entries; comparing mantissas is used only
where the ensuing proof explicitly accounts for the powers multiplying them.

5. Supply positive-power arithmetic and strict positivity of every b_i.

For every natural r, 2^r>0: at r=0 the value is 1, and at a successor it is 2^r*2, a product of
positive integers. Also 2^(r+s)=2^r*2^s, proved by induction on s from the same recurrence. If r<=s,
write s=r+t; then 2^t>=1 by induction, and hence 2^r<=2^s. Thus multiplying either a strict or a
weak inequality by any 2^r preserves its direction. Step 3 yields n_i>0 and M>0. Consequently
b_i=n_i*2^k_i>0, S=2^960>0, and a0=M*2^852>0. These facts justify every subsequent multiplication;
no integer division or real power is involved.

6. Prove the cutoff classification at index 18.

If i.val<18, step 2 gives k_i>=859 and step 3 gives n_i>2^111. By step 5,
b_i>2^(111+k_i)>=2^970=1024*S>960*S. Weakening only this proved strict inequality yields the
assigned 960*S<=b_i. If i.val=18, steps 2 and 4 give
b_i=n_18*2^858<3*2^110*2^858=3*2^968=768*S<960*S. If 19<=i.val, steps 2 and 3 give
b_i<2^(112+k_i)<=2^969=512*S<960*S. The numeric identities use 970=960+10, 968=960+8 and 969=960+9,
with 2^10=1024, 3*2^8=768 and 2^9=512. The last comparisons multiply 960<1024, 768<960 or 512<960 by
positive S. If the test i.val<18 is false, natural order gives either i.val=18 or 19<=i.val, so the
last two cases cover exactly the else branch.

7. Prove the derivative-factor classification at index 24.

Step 3 and positivity of 2^852 give 2^963<a0<2^964. If i.val<24 then k_i>=853 by step 2, so
b_i>2^(111+k_i)>=2^964>a0. If i.val=24 then k_i=852 and n_i<M by step 4, so
b_i=n_i*2^852<M*2^852=a0. If 25<=i.val then k_i<=850 and n_i<2^112, whence
b_i<2^(112+k_i)<=2^962<2^963<a0. Here 2^962<2^963 follows from 2^963=2*2^962 and positivity. The
false branch of i.val<24 is exhausted by equality to 24 and the range 25–48. Thus both assigned
comparisons are strict and no entry satisfies b_i=a0.

8. Assemble exactly the original unconditional universal conjunction.

Fix arbitrary i:Fin 49. Take b_i>0 from step 5. Split the first conditional by i.val<18 and use step
6 in its corresponding branch. Split the second conditional by i.val<24 and use step 7. Conjoin
these three conclusions and universally quantify i. Every local bound was derived from the existing
raw literals and elementary integer reasoning. The result has the original S,M,a0,b_i and original
natural power exponents, no new hypothesis, and exactly the specified weak cutoff and strict
active/sign inequalities. It does not evaluate expAt or any interval, sum, or acceptance test.

Edge cases: indices are zero-based. Both sides of 17/18 and 23/24, as well as 0 and
48, are included. The cutoff conclusion retains its non-strict inequality; the
active cutoff and both comparisons with a0 are strict. The sign conclusion rules
out a zero derivative factor. The index-18 bound requires its separate mantissa
comparison, and index 24 requires n_24 < M because its scale exponent equals 852.
The last raw exponent -134 is shifted to 826 before conversion to Nat. Gaps in
the raw exponents, including -85, -109 and -133, are not filled by an assumed
progression. Bare mantissas are never compared as substitutes for differently
scaled values. No interval exponential, acceptance result or real root is used.
This theorem is the module's only proof placeholder.
-/
theorem origin_index_regimes :
    let S : ℤ := scale
    let M : ℤ := WitnessData.aRaw.1
    let a0 : ℤ := M * (2 : ℤ) ^ (852 : ℕ)
    let b : Fin 49 → ℤ := fun i ↦
      (WitnessData.pairRaw i).2.1 *
        (2 : ℤ) ^ ((WitnessData.pairRaw i).2.2 + 960).toNat
    ∀ i : Fin 49,
      0 < b i ∧
        (if i.val < 18 then 960 * S ≤ b i else b i < 960 * S) ∧
        (if i.val < 24 then a0 < b i else b i < a0) := by
  set_option maxRecDepth 4096 in
  set_option exponentiation.threshold 1024 in
    decide

end Hilbert16.Certificate
