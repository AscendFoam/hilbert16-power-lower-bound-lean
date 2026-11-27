import Paper.Certificate.IntervalProgram

/-!
# Finite arithmetic evidence for the original interval program

Source: `coord/changes/r02-derivative-margin-certificate-plan.md`, mathematical
decomposition steps 1–6 and 8; `literature/source/verify_template.py`, lines 17–81
and 99–125. DAG node: `D_R02_ArithmeticReplayEvidence`.

This agent-written syntax records the inputs and proposed outputs of the existing
integer operations. `ArithmeticReplayRequest.Holds` interprets each request using
the unchanged `IntervalProgram`; `ArithmeticReplay` records only scalar arithmetic
proofs and evidence for smaller requests. In particular, a Boolean comparison is
accompanied by a proof that it equals `true`.

The eleven constructors retain both directed quotients, all 48 guarded Taylor
updates, the one-unit upper tail allowance, and reciprocal before squaring.
The family need not be inhabited for every request. Its general soundness theorem
belongs to `R02_ArithmeticReplaySoundness`; this definition asserts neither analytic
enclosure nor the existence of the full finite template certificate.
-/

namespace Hilbert16.Certificate

/-- A request for an exact equality of an original integer interval operation.
Source: `D_R02_ArithmeticReplayEvidence.requests_and_meaning`, following
`literature/source/verify_template.py`, lines 17–81. Every input and output is
part of the request, so evidence cannot silently substitute another operation. -/
inductive ArithmeticReplayRequest : Type where
  /-- Signed Euclidean division (source line 18 and the lower quotients). -/
  | floor (n d q : ℤ)
  /-- Upward division, implemented by negating the downward quotient of `-n`. -/
  | ceiling (n d q : ℤ)
  /-- Four-corner multiplication with outward rounding (source lines 43–45). -/
  | mul (X Y O : ScaledInterval)
  /-- Directed squaring (source lines 73–74). -/
  | square (X O : ScaledInterval)
  /-- Directed reciprocal (source lines 71–72). -/
  | reciprocal (X O : ScaledInterval)
  /-- One guarded update of the original Taylor state (source lines 60–67). -/
  | taylor (a : ℕ) (d : ℤ) (s t : IntervalProgram.TaylorState)
  /-- The original point exponential, including zero and cutoff branches. -/
  | expAt (x : ℤ) (O : ScaledInterval)
  /-- The original interval exponential, including singleton inputs. -/
  | expInterval (X O : ScaledInterval)

/-- Exact interpretation of the eight requests using the original total operations.
Source: `D_R02_ArithmeticReplayEvidence.requests_and_meaning` and
`literature/source/verify_template.py`, lines 17–81. These are integer equalities;
they impose no analytic domain assumptions or endpoint order. -/
def ArithmeticReplayRequest.Holds : ArithmeticReplayRequest → Prop
  | .floor n d q => n / d = q
  | .ceiling n d q => IntervalProgram.ceilDiv n d = q
  | .mul X Y O => IntervalProgram.mul X Y = O
  | .square X O => IntervalProgram.square X = O
  | .reciprocal X O => IntervalProgram.reciprocal X = O
  | .taylor a d s t => IntervalProgram.taylorStep a d s = t
  | .expAt x O => IntervalProgram.expAt x = O
  | .expInterval X O => IntervalProgram.expInterval X = O

/-- Finite derivations exposing the arithmetic premises of each replayed operation.
Source: the eleven rules in `D_R02_ArithmeticReplayEvidence.inference_rules`,
derived from the decomposition in `coord/changes/r02-derivative-margin-certificate-plan.md`.

Each constructor stores ordinary data, proofs of its scalar conditions, and the
specified child derivations. Recursive fields are strictly positive, including
the finite maps and the conditional reciprocal. There is no constructor accepting
an arbitrary `Holds` proof or an unchecked evaluator result. -/
inductive ArithmeticReplay : ArithmeticReplayRequest → Type where
  /-- Euclidean quotient witnessed by a nonnegative remainder smaller than `D`.
  The remainder bound also excludes `D = 0`; source division convention: line 18. -/
  | floor (n d q m : ℤ) (D r : ℕ)
      (denominator_eq : d = (D : ℤ))
      (product_eq : q * (D : ℤ) = m)
      (remainder_eq : (r : ℤ) + m = n)
      (remainder_lt : Nat.blt r D = true) :
      ArithmeticReplay (.floor n d q)
  /-- Upward division replays the downward quotient of the negative numerator.
  Source: `verify_template.py`, lines 17–18. -/
  | ceiling (n d q : ℤ)
      (negative_floor : ArithmeticReplay (.floor (-n) d (-q))) :
      ArithmeticReplay (.ceiling n d q)
  /-- Four corner products and two independently directed quotients.
  Source: `verify_template.py`, lines 43–45. -/
  | mul (X Y O : ScaledInterval) (m M : ℤ)
      (minimum_eq : min (min (X.1 * Y.1) (X.1 * Y.2))
        (min (X.2 * Y.1) (X.2 * Y.2)) = m)
      (maximum_eq : max (max (X.1 * Y.1) (X.1 * Y.2))
        (max (X.2 * Y.1) (X.2 * Y.2)) = M)
      (lower : ArithmeticReplay (.floor m scale O.1))
      (upper : ArithmeticReplay (.ceiling M scale O.2)) :
      ArithmeticReplay (.mul X Y O)
  /-- Two directed quotients for the original square formula.
  Source: `verify_template.py`, lines 73–74. -/
  | square (X O : ScaledInterval)
      (lower : ArithmeticReplay (.floor (X.1 ^ 2) scale O.1))
      (upper : ArithmeticReplay (.ceiling (X.2 ^ 2) scale O.2)) :
      ArithmeticReplay (.square X O)
  /-- Reciprocal uses the upper input as lower denominator and conversely.
  Source: `verify_template.py`, lines 71–72. -/
  | reciprocal (X O : ScaledInterval)
      (lower : ArithmeticReplay (.floor (scale ^ 2) X.2 O.1))
      (upper : ArithmeticReplay (.ceiling (scale ^ 2) X.1 O.2)) :
      ArithmeticReplay (.reciprocal X O)
  /-- A halted update keeps the entire state, including at `termHi = 1`.
  Source: the guard in `verify_template.py`, line 62; the 48-step totalization
  in `IntervalProgram.taylorStep`. -/
  | taylorHalted (a : ℕ) (d : ℤ) (s : IntervalProgram.TaylorState)
      (halted : s.termHi ≤ 1) :
      ArithmeticReplay (.taylor a d s s)
  /-- An active update advances the stored counter and adds the two new terms.
  Source: `verify_template.py`, lines 63–67. -/
  | taylorActive (a : ℕ) (d : ℤ) (s : IntervalProgram.TaylorState)
      (p q lo hi : ℤ)
      (active : 1 < s.termHi)
      (lower_sum_eq : s.lo + p = lo)
      (upper_sum_eq : s.hi + q = hi)
      (lower : ArithmeticReplay
        (.floor (s.termLo * (a : ℤ)) (d * ((s.k + 1 : ℕ) : ℤ)) p))
      (upper : ArithmeticReplay
        (.ceiling (s.termHi * (a : ℤ)) (d * ((s.k + 1 : ℕ) : ℤ)) q)) :
      ArithmeticReplay (.taylor a d s ⟨s.k + 1, p, q, lo, hi⟩)
  /-- Zero is tested before the cutoff; source lines 50–51. -/
  | expZero (x : ℤ) (zero_eq : x = 0) :
      ArithmeticReplay (.expAt x (scale, scale))
  /-- The negative cutoff includes its boundary; source lines 52–54. -/
  | expCutoff (x : ℤ) (nonzero : x ≠ 0)
      (cutoff : x ≤ -(bits : ℤ) * scale) :
      ArithmeticReplay (.expAt x (0, 1))
  /-- Non-cutoff replay with 49 Taylor states, then the sign choice, then `r` squares.
  Source: `verify_template.py`, lines 56–75, and the 48-update totalization in
  `IntervalProgram`. `Fin (r + 1)` retains the initial state even when `r = 0`.
  All halted Taylor slots remain present. -/
  | expReduced (x d : ℤ) (a r : ℕ)
      (st : Fin 49 → IntervalProgram.TaylorState)
      (X Y O : ScaledInterval) (sq : Fin (r + 1) → ScaledInterval)
      (nonzero : x ≠ 0)
      (above_cutoff : ¬ x ≤ -(bits : ℤ) * scale)
      (magnitude_eq : x.natAbs = a)
      (steps_eq : Nat.size a - (bits - 20) = r)
      (denominator_eq : scale * (2 : ℤ) ^ r = d)
      (initial_eq : st 0 = ⟨0, scale, scale, scale, scale⟩)
      (tail_eq : X = ((st (Fin.last 48)).lo, (st (Fin.last 48)).hi + 1))
      (nonnegative_eq : 0 ≤ x → Y = X)
      (square_initial_eq : sq 0 = Y)
      (square_final_eq : sq (Fin.last r) = O)
      (taylor_steps : ∀ j : Fin 48,
        ArithmeticReplay (.taylor a d (st j.castSucc) (st j.succ)))
      (negative_reciprocal : x < 0 → ArithmeticReplay (.reciprocal X Y))
      (square_steps : ∀ j : Fin r,
        ArithmeticReplay (.square (sq j.castSucc) (sq j.succ))) :
      ArithmeticReplay (.expAt x O)
  /-- Replay both endpoints; for a singleton their equal inputs force equal outputs
  once soundness is proved. Source: `verify_template.py`, lines 78–81. -/
  | expInterval (X L H : ScaledInterval)
      (lower : ArithmeticReplay (.expAt X.1 L))
      (upper : ArithmeticReplay (.expAt X.2 H)) :
      ArithmeticReplay (.expInterval X (L.1, H.2))

end Hilbert16.Certificate
