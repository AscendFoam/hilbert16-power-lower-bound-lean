import Paper.Certificate.DerivativeEndpointCandidates
import Paper.Certificate.DerivativeCornerCandidates

/-!
# Magnitudes of the selected derivative candidate products

Source: `coord/changes/r02-derivative-margin-certificate-plan.md`, embedded `evaluate`,
lines 298–311, and `literature/source/verify_template.py`, lines 43–45. The independent
certificate implements the finite interval calculation in the source paper, Section 4.1,
lines 387–404. This magnitude reduction is an auxiliary arithmetic step, not a quoted
theorem of that paper. DAG node: `R02_DerivativeCandidateProductMagnitudes`.

The two existing literal functions are the only data inputs. Each original integer
endpoint sign independently selects a natural-number magnitude product. These are raw
products before division by the interval scale. The signed-product reconstruction and
the candidate-to-program links are separate obligations.
-/

namespace Hilbert16.Certificate

/-- All four selected magnitude products agree with the original corner magnitudes.

Source: `coord/changes/r02-derivative-margin-certificate-plan.md`, `evaluate`, lines 298–311,
and `literature/source/verify_template.py`, lines 43–45. The literal inputs are the existing
definitions from `D_R02_DerivativeEndpointCandidates` and `D_R02_DerivativeCornerCandidates`.
DAG node: `R02_DerivativeCandidateProductMagnitudes`.

Complete natural-language proof, using the exact numeral worksheets in that node's
`arithmetic_evidence.rows`. Each row is indexed by the original index, and its four
`products` entries are in conjunct order. These worksheets are arithmetic proof text;
they introduce no mathematical input, correctness assumption or trusted evaluator.

1. Fix k : Fin 183 and set j = k.val. Unfold both original literal array lookups at j.
The endpoint tuple is (p,(q,(TW,(VW,(TN,VN))))) and the corner tuple is
((ellW,uW),(ellN,uN)). In particular TW=row.2.2.1, VW=row.2.2.2.1,
TN=row.2.2.2.2.1, VN=row.2.2.2.2.2. The four worksheet records at index j bind their
`t_literal`, `v_literal` and `corner_literal` to these exact original coordinates.
Their `t_projection`, `v_projection` and `corner_projection` specify those bindings.

2. Resolve each test 0 <= t independently on its original signed decimal literal.
An unsigned canonical numeral with a nonzero first digit is positive: appending a
digit e in [0,9] replaces n by 10*n+e and preserves positivity. A leading minus
therefore gives a negative integer. For a lower endpoint take the lower V endpoint
when t >= 0, otherwise the upper; for an upper endpoint take the upper V endpoint
when t >= 0, otherwise the lower. Thus the four (t,v,c) triples are respectively
(TW.1, selected VW, ellW), (TW.2, selected VW, uW),
(TN.1, selected VN, ellN), (TN.2, selected VN, uN).
The original records contain 324 nonnegative and 408 negative tests, with no zero t.
For each triple put a=natAbs(t), b=natAbs(v), c0=natAbs(c). Removing the leading
minus, if present, gives these natural magnitudes. No sign information about c is used.

3. Set B=1000000000. Read `a_digits`, `b_digits` and `output_digits` as the
least-significant-first blocks of nine decimal digits of a, b and c0. If their first
two lengths are m,n, put N=m+n and pad the output with high zero blocks to length N.
The exact positional identities are a=sum_i a_i*B^i, b=sum_i b_i*B^i,
c0=sum_h d_h*B^h, with every digit between 0 and B-1. To justify them, appending
nine decimal digits with value d changes x to B*x+d, by nine applications of the
decimal rule x -> 10*x+e. Induction over the blocks gives the displayed expansions.

4. For every h from 0 through N-1, the worksheet's `column_sums[h]` is the exact
natural numeral S_h=sum_{i+j=h} a_i*b_j, where 0 <= i < m and 0 <= j < n.
These finite small-factor multiplication and addition identities are recorded by the
two operand lists and the full column-sum list; no column is omitted. Expanding the
two positional sums by distributivity and grouping each pair (i,j) by i+j gives
a*b=sum_h S_h*B^h. The last column has no pairs since i+j <= N-2, so S_(N-1)=0.

5. Read q_h from `carries[h]`, which has length N+1. Every record supplies the exact
identities q_0=q_N=0 and S_h+q_h=d_h+B*q_(h+1) for each 0 <= h < N.
The d_h are the original candidate's digits from step 3, not digits defined by the
product. All q_h are nonnegative and all d_h lie in [0,B). The recorded identity
therefore exhibits the Euclidean quotient and remainder of S_h+q_h: it gives
B*q_(h+1) <= S_h+q_h < B*(q_(h+1)+1). These exact natural numeral comparisons
and equalities are the full carry calculation, with the terminal zero carry included.
The complete worksheets cover 47564 columns and 752942 small digit products.

6. Multiply the h-th carry identity by B^h and sum for h < N. This gives
sum_h S_h*B^h + sum_h q_h*B^h =
sum_h d_h*B^h + sum_h q_(h+1)*B^(h+1).
The carry sums on the two sides coincide: q_0=q_N=0 and both remaining sums run
over indices 1 through N-1. Cancel that common natural sum. Steps 3 and 4 then
give a*b=c0, hence natAbs(t)*natAbs(v)=natAbs(c) for the original triple.

7. Restore the original conditional V factor using its own test from step 2, and
apply steps 3–6 to each of the four triples. Conjoin the four equations in their
displayed order. There is exactly one worksheet row for each j=0,...,182, so this
argument exhausts Fin 183, including both boundary indices, and proves all 732
products. The kernel implementation must check these equations against the original
lookups, either directly or by composing checked positional and carry identities.

8. All equalities concern raw magnitudes. The source interval multiplication subsequently
takes the minimum and maximum signed products and rounds down/up after division by
2^960. None of those later operations occurs here. The radix quotients in step 5
only express exact multiplication and do not alter the interval rounding rules.

Edge cases: zero uses the nonnegative branch and makes the product zero, requiring
the corresponding candidate magnitude to vanish. The two endpoint tests remain
independent even for a pair straddling zero. Negative upper endpoints select the lower
V endpoint, while negative lower endpoints select the upper V endpoint. `Int.natAbs`
retains negative magnitudes, unlike `Int.toNat`. Equal magnitudes alone do not imply
signed equality (for instance -2, 3, 6), so no sign conclusion is asserted. Neither
p nor q, endpoint order, positivity, program output, nor a reserve is a hypothesis.
This named theorem is the module's only postponed proof.
-/
theorem derivative_candidate_product_magnitudes :
    ∀ k : Fin 183,
      let row := derivativeEndpointCandidates k
      let TW := row.2.2.1
      let VW := row.2.2.2.1
      let TN := row.2.2.2.2.1
      let VN := row.2.2.2.2.2
      let corners := derivativeCornerCandidates k
      Int.natAbs TW.1 * (if 0 ≤ TW.1 then Int.natAbs VW.1 else Int.natAbs VW.2) =
          Int.natAbs corners.1.1 ∧
        Int.natAbs TW.2 * (if 0 ≤ TW.2 then Int.natAbs VW.2 else Int.natAbs VW.1) =
          Int.natAbs corners.1.2 ∧
        Int.natAbs TN.1 * (if 0 ≤ TN.1 then Int.natAbs VN.1 else Int.natAbs VN.2) =
          Int.natAbs corners.2.1 ∧
        Int.natAbs TN.2 * (if 0 ≤ TN.2 then Int.natAbs VN.2 else Int.natAbs VN.1) =
          Int.natAbs corners.2.2 := by
  set_option maxRecDepth 4096 in
  set_option maxHeartbeats 0 in
  decide

end Hilbert16.Certificate
