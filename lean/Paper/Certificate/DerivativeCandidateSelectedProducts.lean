import Paper.Certificate.DerivativeEndpointCandidates
import Paper.Certificate.DerivativeCornerCandidates

/-!
# Exact selected products of the derivative endpoint candidates

Source: `coord/changes/r02-derivative-margin-certificate-plan.md`, embedded evaluate
function, lines 298–311; the raw four-corner multiplication is in
`literature/source/verify_template.py`, lines 43–45.
DAG node: `R02_DerivativeCandidateSelectedProducts`.

The existing literal functions are the sole data inputs. Each of the four endpoint signs
selects its own exact integer product, before any scaling or rounding. The selection is
an elementary order reduction used by the corner-link theorem; no execution of the source
program, endpoint-order hypothesis, reserve, or candidate-correctness hypothesis is used.
-/

namespace Hilbert16.Certificate

/-- The four independently sign-selected products equal the four raw corner candidates.

Source: `coord/changes/r02-derivative-margin-certificate-plan.md`, evaluate, lines 298–311,
and `literature/source/verify_template.py`, lines 43–45. The exact literal data are
`D_R02_DerivativeEndpointCandidates` and `D_R02_DerivativeCornerCandidates`.
DAG node: `R02_DerivativeCandidateSelectedProducts`.

Proof in seven steps, following the node's signed-magnitude reduction.

1. Fix k in Fin 183 and unfold the two literal array entries at k.val. The endpoint tuple
is (p,(q,(TW,(VW,(TN,VN))))) and the corner tuple is ((ellW,uW),(ellN,uN)). The node's
complete lexical sign audit covers each index from 0 through 182 and matches every token
to these original definitions. No substitute data table enters the statement or proof.

2. Check the signs directly on these original literals, by finite elimination of k.
Every VW and VN endpoint is a canonical unsigned decimal token beginning with a nonzero
digit. Its value is positive: the initial digit is positive, and appending a digit d
replaces n by 10*n+d, which remains positive for 0 <= d <= 9. A leading minus sign gives
a negative integer. Each of (TW.1,ellW), (TW.2,uW), (TN.1,ellN), (TN.2,uN) has matching
signs, as recorded for every row in the node's lexical audit. Thus all four outer
endpoints are positive, and each endpoint and its corresponding corner are either both
positive or both negative. These facts must be certified against the original literals;
the audit is proof documentation, not a trusted Boolean or an extra assumption.

3. Apply the unconditional child `R02_DerivativeCandidateProductMagnitudes` at k.
It gives the four natural-number magnitude products with precisely these four independent
sign tests. For each corresponding tuple (x,a,b,c), its equality reads
natAbs x * (if 0 <= x then natAbs a else natAbs b) = natAbs c.
This child owns all 732 natural-number multiplication equalities; the sign audit alone
does not establish them.

4. If 0 <= x, the sign agreement from step 2 gives 0 <= c. The equality in step 3
reduces to natAbs x * natAbs a = natAbs c. Cast it to integers. Casting preserves
multiplication, and the cast of natAbs z equals z for nonnegative z. Since a is positive,
this gives x*a=c, which is the selected signed product in this branch.

5. Otherwise x < 0, and sign agreement gives c < 0. The magnitude equality is
natAbs x * natAbs b = natAbs c. For negative integers x,c, their values are the negatives
of the casts of their magnitudes; b is the cast of its magnitude since it is positive.
Consequently x*b = (-cast (natAbs x))*cast (natAbs b)
= -cast (natAbs x * natAbs b) = -cast (natAbs c) = c.
This is exactly the selected product in the negative branch.

6. Apply steps 4–5 separately to (x,a,b,c) equal to
(TW.1,VW.1,VW.2,ellW), (TW.2,VW.2,VW.1,uW),
(TN.1,VN.1,VN.2,ellN), and (TN.2,VN.2,VN.1,uN).
For each tuple, step 2 supplies its own signs and positivity, and step 3 supplies the
corresponding magnitude equality. The upper selections deliberately swap the two outer
endpoints relative to the lower selections. No lower sign determines an upper branch.

7. Conjoin the resulting four signed equalities and quantify over k. The argument uses
neither p nor q, no comparison q < p, no min/max expression, and no rounding or division.

Edge cases: zero belongs to the nonnegative branch and both possible products then vanish;
the magnitude equality forces c=0. The fixed literals happen to have no zero endpoints.
If an accumulator straddles zero, its two tests independently select the upper outer
endpoint. If both endpoints are negative, the lower product uses the upper outer endpoint
and the upper product uses the lower outer endpoint. Both sides and all 183 rows are
required regardless of any reserve branch. Magnitude equality alone is insufficient:
x=-2, a=b=3, c=6 satisfies the magnitude equation but not x*b=c; step 2 supplies the
essential sign agreement. This theorem is the module's only proof placeholder.
-/
theorem derivative_candidate_selected_products :
    ∀ k : Fin 183,
      let row := derivativeEndpointCandidates k
      let TW := row.2.2.1
      let VW := row.2.2.2.1
      let TN := row.2.2.2.2.1
      let VN := row.2.2.2.2.2
      let corners := derivativeCornerCandidates k
      (if 0 ≤ TW.1 then TW.1 * VW.1 else TW.1 * VW.2) = corners.1.1 ∧
        (if 0 ≤ TW.2 then TW.2 * VW.2 else TW.2 * VW.1) = corners.1.2 ∧
        (if 0 ≤ TN.1 then TN.1 * VN.1 else TN.1 * VN.2) = corners.2.1 ∧
        (if 0 ≤ TN.2 then TN.2 * VN.2 else TN.2 * VN.1) = corners.2.2 := by
  -- Check all four original signed products at every index directly in the kernel.
  set_option maxRecDepth 4096 in
    decide

end Hilbert16.Certificate
