import Paper.Certificate.TemplateArithmeticTrace
import Paper.Certificate.TemplateProgram
import Paper.Certificate.DerivativeEndpointCandidates
import Paper.Certificate.ArithmeticReplay.Assembly

/-!
# Arithmetic certificate for all derivative endpoint candidates

Source: `literature/source/verify_template.py`, lines 17–81 and 99–125;
`coord/changes/r02-derivative-margin-certificate-plan.md`, decomposition steps 1–6 and 8;
DAG node `R02_DerivativeEndpointArithmeticCertificate`, proof and `arithmetic_evidence`.
This is the finite arithmetic part of the independent 960-bit witness for Theorem 3
in the source manuscript, Section 4, lines 387–403, as required by `coord/PROOF_ROUTE.md`.

The fixed candidate table is connected to four arithmetic evidence records for each of
183 brackets. Each record retains the original inputs and rounded operation order.
The two final value products also require evidence; derivative traces stop at their
accumulators and outer factors. The separate trace-lifting and replay-soundness theorems
turn this certificate into the existing evaluation-trace certificate. No such downstream
result is used here, and no analytic enclosure or successful-check premise is introduced.
-/

namespace Hilbert16.Certificate

open TemplateProgram

/-- Every original candidate row has complete finite arithmetic evidence.

Source: `verify_template.py`, lines 17–81 and 99–125, and the nine-step finite construction
in `R02_DerivativeEndpointArithmeticCertificate`. The node contains all 183 exact quotient
tables under `arithmetic_evidence.rows`, with the original input links under
`arithmetic_evidence.original_inputs`. Its `encoding` specifies signed hexadecimal integers,
packed pairs, and earlier-record deltas. The embedded `arithmetic_data.py` provides
`read_entry` and `delta_decode` to expose a row without rerunning the interval evaluator.
These stored integers are witnesses to be checked; neither decoding nor an external audit
is a proof premise. All arithmetic identities below remain to be verified in Lean at stage 3.

Complete natural-language proof:

1. Fix S=2^960. Use the original 466 dyadic pairs: aRaw, gammaRaw, both coordinates of each
pairRaw i (i=0,...,48), and both bracketRaw k (k=0,...,182). The literal-input table is
arithmetic_evidence.original_inputs, with exactly the same array order as WitnessData and the
source JSON. Every shift j=e+960 lies between 580 and 1139. Hence the fixed dyadic decode is
precisely (m*2^j,m*2^j); there is no rounded-decoding branch in these fixed inputs. This supplies
A,G,C i,B i,L k,U k and the literal equalities to every original lookup. For row k put
W=(L.1,U.2). Its four traces, in order, have inputs U,(-U.2,-U.1),W,(-W.2,-W.1) and modes
false,false,true,true. No root list or coefficient list is reordered. The 1830 terminal literals
in the original candidate definition are compared coordinate by coordinate, not through a
downstream correctness theorem.

2. Take the concrete finite tables in arithmetic_evidence.rows, using the fully specified lossless
encoding below. Hex strings denote signed integers, and a packed pair [l,w] denotes (l,l+w).
Decode earlier-record deltas by addition, never by evaluation of expAt or evalF. Each row
explicitly contains all expAt requests, all 48 Taylor slot entries of every reduced request,
reciprocal and square outputs, and the four template traces with 49 terms and all 50 prefixes
(initial plus one after every term). Request references are row-local integer indices; their full
signed input equality is checked at each use. No hash, compression decoder, generator, or external
success proposition is a mathematical premise: they only store or expose the listed finite
integers. The elementary identities in the following steps are the proof leaves.

3. For each lower division specified below, let n,D,q be its actual input numerator, positive
denominator, and stored output, and put m=q*D and rho=n-m. For every one of these entries the
exact integer calculation gives 0<=rho<D. Thus D is a natural, m=q*(D:Int), and (rho:Int)+m=n;
Nat.blt rho D=true. These are exactly the four premises of ArithmeticReplay.floor. For an upper
division with stored q use numerator -n and stored quotient -q: m=(-q)*D and rho=(-n)-m=-n+q*D,
again 0<=rho<D. Apply floor and then ceiling. This includes signed numerators; no truncation
toward zero or n mod D is substituted for the upper residual. Across the actual table there are
3,865,226 such floor leaves, of which 1,932,613 are inside ceiling constructors. The table stores
every quotient; the products and residuals are the explicit formulas just given, so no unknown
quotient or remainder is left to choose.

4. For each recorded mul input X,Y and output O form
c00=X.1*Y.1,c01=X.1*Y.2,c10=X.2*Y.1,c11=X.2*Y.2. Set m=min(min c00 c01)(min c10 c11) and M=max(max
c00 c01)(max c10 c11). These are exact integer products and nested min/max identities;
equivalently each selected m/M is one corner and bounds all four. The recorded O satisfies the two
explicit terminal comparisons 0<=m-O.1*S<S and 0<=-M+O.2*S<S. Step 3 supplies the two division
constructors and hence ArithmeticReplay.mul. For square X O use n=X.1^2,D=S,q=O.1 and
n=X.2^2,D=S,q=O.2. For reciprocal X O use n=S^2,D=X.2,q=O.1 and n=S^2,D=X.1,q=O.2. Their recorded
quotients satisfy the same directed residual comparisons. Every reciprocal input here has
0<X.1<=X.2, established from its concrete Taylor sums, so both natural denominators are positive.
There are 91,134 mul, 473,491 square, and 34,518 reciprocal instances. No derivative terminal
product is needed or included.

5. For each reduced exp record use its literal signed input x and stored ell,r. Here x!=0 and x>
-960*S. Put a=|x|; the exact binary comparisons are 2^(ell-1)<=a<2^ell, with ell>0. By Nat.size_le
the upper comparison gives Nat.size a<=ell; the lower comparison excludes Nat.size a<=ell-1, so
Nat.size a=ell. Therefore the stored r=max(0,ell-940) is precisely the frozen natural subtraction
Nat.size a-(bits-20), and d=S*2^r is the required positive denominator. Define st(0)=(0,S,S,S,S).
At each slot j=0,...,47, null in the table means termHi<=1 and st(j+1)=st(j), with the entire
state retained. Otherwise the table gives (p,q), termHi>1, k1=st(j).k+1, and the two residual
comparisons are 0<=st(j).termLo*a-p*d*k1<d*k1 and 0<=-st(j).termHi*a+q*d*k1<d*k1. By step 3 these
give the two required divisions. Define st(j+1)=(k1,p,q,st(j).lo+p,st(j).hi+q). This proves every
taylorActive or taylorHalted constructor premise and every prefix sum identity. All 1,333,470
active and 358,530 halted slots are explicitly represented. No loop-termination theorem is
assumed; the observed 18–41 active updates do not replace the 48-slot construction.

6. Put X=(st(48).lo,st(48).hi+1), preserving exactly one upper tail unit. If x<0, let Y be the
recorded reciprocal and apply step 4 before any squaring; otherwise Y=X. Define sq(0)=Y and
sq(j+1) as the j-th stored square output for j=0,...,r-1. Step 4 gives every square constructor
and the final result O=sq(r); when r=0 this is simply Y and there are no square premises. The
equalities to the initial/final square positions and all conditional sign fields are immediate
from this construction (the inapplicable implication has a false antecedent). This constructs
expReduced for all 35,250 non-cutoff records. For each of the 20,016 cutoff records, its stored x
is nonzero and x<=-960*S, so expCutoff gives O=(0,1); the boundary is inclusive. There are no zero
inputs in this table, but the zero rule would give (S,S) before the cutoff test. Each expInterval
reference pair points to records whose inputs are exactly the required lower/upper endpoints.
Apply ArithmeticReplay.expInterval to their two evidence terms and return
(lowerResult.1,upperResult.2). A singleton reuses the identical input request, and still supplies
both constructor fields. This covers all 37,332 interval-exponential occurrences without using an
unchecked expAt equality.

7. For each of the four fixed (Z,mode) pairs in each row, fill expZ with its referenced interval
result. For each original index i=0,...,48, the recorded scaled interval is a mul of B i and this
same expZ, decay is the interval exponential at (-scaled.2,-scaled.1), and weighted is mul (C i)
decay. Their evidence is supplied by steps 4 and 6 with the full parent inputs. Value mode sets
summand=weighted and prefix(0)=G. Derivative mode sets summand=mul weighted
(A.1-scaled.2,A.2-scaled.1), and prefix(0)=mul G A; the extra products use step 4. For both modes
the table explicitly gives prefix(i+1)=(prefix(i).1+summand(i).1,prefix(i).2+summand(i).2),
retaining all 35,868 additions. Fill outerArg with the recorded mul A Z and outer with its
interval exponential. This supplies all fields of TemplateArithmeticTrace, including the
mode-dependent implications (the other mode is contradictory). The rounded multiplication
association is exactly scaled, decay, weighted, optional derivative factor; it is never
reassociated or distributed. This constructs the concrete P,Q,J,K for every row.

8. Use the recorded terminal intervals of P and Q as OP,OQ. Step 4 applied to their
prefix(49),outer supplies the two actual ArithmeticReplay.mul terms (366 products in total); wrap
each in Nonempty. The six exact terminal comparisons are OP.1-p=0, OQ.2-q=0,
J.prefix(49)-TW=(0,0), J.outer-VW=(0,0), K.prefix(49)-TN=(0,0), K.outer-VN=(0,0), using
coordinatewise subtraction for interval pairs. In each row arithmetic_evidence.rows decodes
candidate_coordinates in exactly this order: p,q,TW.1,TW.2,VW.1,VW.2,TN.1,TN.2,VN.1,VN.2. These
are the actual obtained integers, and each equals the corresponding unchanged original candidate
literal. Thus all 1,098 field equalities (1,830 scalar equalities) hold. Both unprojected
coordinates of OP/OQ are still constrained by their complete product evidence. No sign or reserve
assertion is used.

9. The row indices in the stored table are exactly 0,1,...,182, with no default or missing branch.
Given k:Fin 183, choose its row by k.val, use the six witnesses P,Q,J,K,OP,OQ just constructed,
and combine the two Nonempty terms and the six field equalities from step 8 into the original
eight-part conjunction. Finite case enumeration closes the unconditional universal assertion.
Every proof leaf is an elementary integer identity, order comparison, finite lookup or the stated
Nat.size specialization; there is no premise asserting that a program or checker succeeds.

Edge cases: negation swaps endpoints; the two value inputs are U and (-U.2,-U.1),
whereas the derivative inputs are the entire hull W and (-W.2,-W.1). False mode has
initializer G; true mode requires mul G A. The terminal prefix is Fin.last 49 : Fin 50,
retaining every one of the 49 terms. A halted Taylor step at termHi = 1 retains the
entire state, and r = 0 retains the initial square value. Zero precedes the inclusive
negative cutoff. For n = -1 and denominator 4, floor is -1 with remainder 3, and ceiling
is 0 by applying floor to -n. A zero denominator cannot satisfy the floor remainder bound.
Both coordinates of OP and OQ are constrained by their product evidence. Only the stated
six projections are compared to candidates; no final derivative product, sign or reserve
hypothesis is added. The finite index covers both k = 0 and k = 182 with no default case.

The following named theorem is the sole stage-2 proof placeholder in this module.
-/
theorem derivative_endpoint_arithmetic_certificate :
    ∀ k : Fin 183,
      let A := aInterval
      let G := gammaInterval
      let C := coefficientInterval
      let B := exponentInterval
      let U := rightInterval k
      let W : ScaledInterval := ((leftInterval k).1, U.2)
      let (p, (q, (TW, (VW, (TN, VN))))) := derivativeEndpointCandidates k
      ∃ (P : TemplateArithmeticTrace 49 A G C B U false)
        (Q : TemplateArithmeticTrace 49 A G C B (-U.2, -U.1) false)
        (J : TemplateArithmeticTrace 49 A G C B W true)
        (K : TemplateArithmeticTrace 49 A G C B (-W.2, -W.1) true)
        (OP OQ : ScaledInterval),
        Nonempty (ArithmeticReplay (.mul (P.prefix (Fin.last 49)) P.outer OP)) ∧
        Nonempty (ArithmeticReplay (.mul (Q.prefix (Fin.last 49)) Q.outer OQ)) ∧
        OP.1 = p ∧ OQ.2 = q ∧
        J.prefix (Fin.last 49) = TW ∧ J.outer = VW ∧
        K.prefix (Fin.last 49) = TN ∧ K.outer = VN := by
  exact ArithmeticRows.all

end Hilbert16.Certificate
