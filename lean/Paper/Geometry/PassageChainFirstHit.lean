import Paper.Analysis.SmoothODEDependence
import Paper.Analysis.FinitePassageComposition
import Paper.Analysis.FinitePassageGluing
import Paper.Analysis.SmoothFlightReconstructionOn
import Paper.Analysis.NormalizeSmoothFlight
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.ODE.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Topology.Maps.Basic

/-!
# First return from a finite chain of actual passages

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–280;
`coord/PROOF_ROUTE.md`, Section 2, items 4–5. Node: `G11C_PassageChainFirstHit`.

This is the generic gluing step for the paper's forward corner and edge passages.
It applies to finite-dimensional real state spaces, in particular the existing
`Hilbert16Target.Plane`. All trajectories use one fixed field, smooth on its open state domain.
Sections and transition maps are total functions with properties only on their stated domains.
Only indices at most `N` for sections and less than `N` for passages are relevant.
No new section, trajectory, return-map, or admissibility structure is defined here.
-/

open Set
open scoped ContDiff

namespace Hilbert16

/-- A finite compatible chain with no intermediate section hits gives its first positive return.

Source: §2.4, lines 269–280 of `literature/source/Hilbert16_PowerLowerBound_Proof.tex`,
with the corrected forward corner convention of `coord/PROOF_ROUTE.md`, Section 2.
The argument fills the source's omitted gluing and local smoothness step.

The local `p` is the scalar prefix recursion, `T` its finite cumulative clock, and `D` the
exact domain where every required incoming coordinate belongs to its passage domain.
Embedding on the interval and linear independence of section tangent and field encode
smooth embedded transverse sections. The final parametrization agrees with the initial
one only on their common interval; total extensions need not coincide.

The supplied `α` may be selected arbitrarily. The output `γ` agrees with every closed piece,
including its seams. The first-return assertion avoids the entire image `σ 0 '' J 0`.
The output coordinate need not lie in `D`, and need not be the initial coordinate.

The local physical-time map `P` solves the original ODE on `W ×ˢ L`. The normalized map `η`
is smooth on the explicitly open preimage `Ω`, containing `W ×ˢ [0,1]`; its time derivative
has the factor `T N x`. No regularity at a separatrix input or global completeness is claimed.

Proof (the nine steps of the DAG node; all use the same field):

1. Build the exact open admissible domains and prefixes. Start with E_0=J_0 and p_0(x)=x. For
i=0,...,N-1 define E_(i+1)={x in E_i : p_i(x) in V_i}, and on E_(i+1) set p_(i+1)(x)=H_i(p_i(x)).
Inductively E_i is open in R, p_i is smooth on E_i and takes values in J_i. Indeed p_i is
continuous on its open domain, so the displayed inverse image of the open V_i is open; its image
lies in the domain of H_i, which checks the composition lemma hypothesis. The domains are nested,
E_1=V_0, and D=E_N is exactly the domain in the statement. Restrict all p_i to D. Then p_i(x)
belongs to V_i for i<N, and R=p_N is smooth and has values in J_N=J_0. In particular no condition
R(x) in D was used.

2. Define the clock without assuming smoothness of any path selection. On D put d_i=h_i composed
with p_i, T_0=0 and T_j=sum_(i<j) d_i. The image conditions from step 1 allow composition with
each h_i. Thus all d_i, T_j and Theta=T_N are smooth by composition and elementary finite-sum
closure. For every x in D, d_i(x)>0, so T_0(x)<...<T_N(x). The finite sum is a real number and
Theta(x)>0 since N>=1. This calculation depends only on the supplied maps and times, not on a
parametrically regular choice of alpha.

3. Paste the individual closed trajectories continuously. Fix x in D. On each closed interval
[T_i(x),T_(i+1)(x)] define b_x(t)=alpha_(i,p_i(x))(t-T_i(x)). At a common endpoint T_(i+1), the
left value is sigma_(i+1)(H_i(p_i(x)))=sigma_(i+1)(p_(i+1)(x)), equal to the initial value of the
next piece. Thus the finite definitions agree on all overlaps and define b_x on [0,Theta(x)]. Each
piece is continuous, including its endpoints, as an actual closed trajectory. Finite pasting gives
continuity on the whole interval: away from seams use the single piece, and at a seam both
one-sided limits equal the common endpoint. Its image is in U. Its endpoints are sigma_0(x) and
sigma_N(p_N(x))=sigma_0(R(x)). On the open interior of any piece the translated curve satisfies
b_x prime=X(b_x), because the field is autonomous and the translation has derivative one. Total
extensions of b_x outside its closed flight, if needed for Lean function types, are irrelevant.

4. Prove the ODE at each seam by local uniqueness. Fix an interior seam c=T_j(x), 0<j<N, and
z=b_x(c). Specialize G09D to the given state space E, a dummy real parameter p, the open domain
Omega={(p,t,y):y in U}, and F(p,t,y)=X(y). Smoothness of F follows by composing X with the state
projection on its
exact preimage of U. Apply G09D to the singleton reference interval [c,c], with constant reference
value z and initial time c. Its continuity and graph hypotheses hold, and its interior ODE
hypothesis is vacuous; the stated G09D theorem expressly permits equal endpoints. It gives a
smooth local solution phi through z on (c-epsilon,c+epsilon), with comparison uniqueness for
order-connected closed intervals containing c. Choose
0<delta<min(epsilon,c-T_(j-1)(x),T_(j+1)(x)-c). Compare phi with the translated left piece on
[c-delta,c], taking c as its final initial-data time, and with the translated right piece on
[c,c+delta], taking c as its first initial-data time. Both comparisons use only continuity on the
closed interval, the ODE on its interior, membership in U and equality at c, precisely the G09D
comparison hypotheses. Hence b_x=phi throughout [c-delta,c+delta]. Its ordinary derivative at c
exists and equals X(z). This proves the ODE on all of (0,Theta(x)), with no derivative matching
assumption on the selected alpha witnesses.

5. Exclude every earlier section hit, including all seams. Let 0<t<Theta(x). The strictly
increasing finite clock list places t either in some (T_i,T_(i+1)) or at some T_j with 0<j<N. In
the first case the piece parameter satisfies 0<t-T_i<d_i, so its supplied interior avoidance
implies b_x(t) not in Sigma. In the second case b_x(T_j)=sigma_j(p_j(x)) and p_j(x) belongs to
V_j; the separate intermediate-section hypothesis sigma_j(V_j) intersect Sigma empty excludes this
hit. The final value is in Sigma by step 3, and Theta>0 by step 2. Thus Theta is the least
positive time on this flight at which the trajectory hits the whole Sigma, not merely a smaller
subset of starting coordinates. This assertion does not require R(x)=x and does not assert
periodicity.

6. Construct one common physical-time solution near a reference chain. Fix x_0 in D and put
theta_0=Theta(x_0)>0. Steps 3 and 4 provide a continuous reference trajectory b_(x_0) on
[0,theta_0], with the ordinary ODE on its interior and image in U. Apply G09D with the same Omega
and F as in step 4, reference interval [0,theta_0] and initial time 0. Obtain epsilon>0, an open
initial-data neighborhood W of (0,0,sigma_0(x_0)), and a smooth solution map Phi on W times J,
where J=(-epsilon,theta_0+epsilon). The map d(x)=(0,0,sigma_0(x)) is smooth on J_0. Intersect D
with its inverse image of W and with the open condition Theta(x)<theta_0+epsilon/2. These sets
contain x_0, so choose an open interval V about x_0 within their intersection. For every x in V,
[0,Theta(x)] is contained in J. The composition P(x,t)=Phi(d(x),t) is jointly smooth on V times J,
has initial value sigma_0(x), takes values in U and solves the original X-ODE in physical time.

7. Identify every selected nearby concatenation with that smooth solution. For each x in V, use
the comparison clause of the single solution map from step 6 on I=[0,Theta(x)], with initial datum
d(x) and comparison curve b_x. This interval is order connected, contains 0 and is contained in J.
Steps 3 and 4 supply continuity, the ODE on its interior and image membership in U, and
b_x(0)=sigma_0(x). Uniqueness yields b_x(t)=P(x,t) for every t in the entire closed flight,
including both endpoints and all moving seams. In particular each pasted flight is the restriction
of an actual smooth solution on the open time interval J. If the stage-2 encoding uses
IsIntegralCurveOn, restrict the ordinary time derivative of P to the closed flight and transfer it
by this equality; this also supplies the within derivatives at 0 and Theta(x). No smoothness of
the originally selected witnesses as a function of x has been assumed or differentiated.

8. Obtain the claimed normalized smoothness on an explicitly open domain. Set O={(x,u): x in V and
u*Theta(x) in J}. Continuity of (x,u) mapped to u*Theta(x) makes O open, and it contains V times
[0,1] since [0,Theta(x)] is contained in J. The map (x,u) mapped to (x,u*Theta(x)) is smooth by
the elementary product rule and smoothness of Theta, and it takes O into V times J. Compose it
with P to obtain Gamma(x,u)=P(x,u*Theta(x)), jointly smooth on O. On the closed normalized strip
it equals b_x(u*Theta(x)) by step 7, including the moving seams. This gives an extension on an
open neighborhood of each point of the claimed cylinder. The normalized time equation is partial_u
Gamma=Theta(x)*X(Gamma), while P satisfies the unscaled physical-time ODE. Conversely, since
Theta>0, the substitution u=t/Theta(x) recovers the local physical-time representation. Nothing is
claimed at an input on the boundary of D or beyond the resulting local time domain.

9. Handle the degenerate admissible-domain and single-passage cases. If D is empty, the
open-domain and smoothness assertions are vacuous and there is no reference point for steps 6-8.
If N=1, step 4 and the seam case of step 5 have no indices; the single actual flight, its positive
duration and its interior avoidance provide all of steps 3-5 directly. These exhaust the allowed
edge cases; N=0 is excluded by the original statement.
-/
theorem passageChainFirstHit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set E) (hU : IsOpen U) (X : E → E) (hX : ContDiffOn ℝ ∞ X U)
    (N : ℕ) (hN : 0 < N)
    (J : ℕ → Set ℝ) (σ : ℕ → ℝ → E)
    (hJopen : ∀ i ≤ N, IsOpen (J i))
    (hJinterval : ∀ i ≤ N, OrdConnected (J i))
    (hσ : ∀ i ≤ N, ContDiffOn ℝ ∞ (σ i) (J i))
    (hσU : ∀ i ≤ N, MapsTo (σ i) (J i) U)
    (hembed : ∀ i ≤ N, Topology.IsEmbedding (fun x : J i ↦ σ i x))
    (htransverse : ∀ i ≤ N, ∀ x ∈ J i,
      LinearIndependent ℝ (fun k : Fin 2 ↦ if k = 0 then deriv (σ i) x else X (σ i x)))
    (hJcycle : J N = J 0) (hσcycle : EqOn (σ N) (σ 0) (J 0))
    (V : ℕ → Set ℝ) (H h : ℕ → ℝ → ℝ)
    (hVopen : ∀ i < N, IsOpen (V i))
    (hVsub : ∀ i < N, V i ⊆ J i)
    (hH : ∀ i < N, ContDiffOn ℝ ∞ (H i) (V i))
    (hHmaps : ∀ i < N, MapsTo (H i) (V i) (J (i + 1)))
    (hh : ∀ i < N, ContDiffOn ℝ ∞ (h i) (V i))
    (hhpos : ∀ i < N, ∀ x ∈ V i, 0 < h i x)
    (α : ℕ → ℝ → ℝ → E)
    (hαode : ∀ i < N, ∀ x ∈ V i,
      IsIntegralCurveOn (α i x) (fun _ ↦ X) (Icc 0 (h i x)))
    (hαU : ∀ i < N, ∀ x ∈ V i, MapsTo (α i x) (Icc 0 (h i x)) U)
    (hαstart : ∀ i < N, ∀ x ∈ V i, α i x 0 = σ i x)
    (hαend : ∀ i < N, ∀ x ∈ V i, α i x (h i x) = σ (i + 1) (H i x))
    (hαavoid : ∀ i < N, ∀ x ∈ V i, ∀ t ∈ Ioo 0 (h i x),
      α i x t ∉ σ 0 '' J 0)
    (hseams : ∀ i, 0 < i → i < N → Disjoint (σ i '' V i) (σ 0 '' J 0)) :
    let p : ℕ → ℝ → ℝ := fun i x ↦ Nat.rec x (fun j y ↦ H j y) i
    let T : ℕ → ℝ → ℝ := fun j x ↦ ∑ i ∈ Finset.range j, h i (p i x)
    let D : Set ℝ := {x | ∀ i < N, p i x ∈ V i}
    IsOpen D ∧
      ContDiffOn ℝ ∞ (p N) D ∧ MapsTo (p N) D (J 0) ∧
      ContDiffOn ℝ ∞ (T N) D ∧ (∀ x ∈ D, 0 < T N x) ∧
      ∃ γ : ℝ → ℝ → E,
        (∀ x ∈ D,
          IsIntegralCurveOn (γ x) (fun _ ↦ X) (Icc 0 (T N x)) ∧
          MapsTo (γ x) (Icc 0 (T N x)) U ∧
          γ x 0 = σ 0 x ∧ γ x (T N x) = σ 0 (p N x) ∧
          (∀ i < N, ∀ s ∈ Icc 0 (h i (p i x)),
            γ x (T i x + s) = α i (p i x) s) ∧
          (∀ t ∈ Ioo 0 (T N x), γ x t ∉ σ 0 '' J 0)) ∧
        ∀ x₀ ∈ D, ∃ (W L : Set ℝ) (P : ℝ → ℝ → E),
          IsOpen W ∧ OrdConnected W ∧ x₀ ∈ W ∧ W ⊆ D ∧
          IsOpen L ∧ OrdConnected L ∧
          (∀ x ∈ W, Icc 0 (T N x) ⊆ L) ∧
          ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ P z.1 z.2) (W ×ˢ L) ∧
          (∀ x ∈ W, ∀ t ∈ L,
            P x t ∈ U ∧ HasDerivAt (P x) (X (P x t)) t) ∧
          (∀ x ∈ W, ∀ t ∈ Icc 0 (T N x), P x t = γ x t) ∧
          (let Ω : Set (ℝ × ℝ) := {z | z.1 ∈ W ∧ z.2 * T N z.1 ∈ L}
           let η : ℝ → ℝ → E := fun x u ↦ P x (u * T N x)
           IsOpen Ω ∧ W ×ˢ Icc 0 1 ⊆ Ω ∧
             ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ η z.1 z.2) Ω ∧
             (∀ x ∈ W, ∀ u ∈ Icc 0 1, η x u = γ x (u * T N x)) ∧
             (∀ z ∈ Ω,
               HasDerivAt (η z.1) ((T N z.1) • X (η z.1 z.2)) z.2)) := by
  classical
  -- The supplied passages already contain the geometric information needed for gluing.
  let p : ℕ → ℝ → ℝ := fun i x ↦ Nat.rec x (fun j y ↦ H j y) i
  let T : ℕ → ℝ → ℝ := fun j x ↦ ∑ i ∈ Finset.range j, h i (p i x)
  let D : Set ℝ := {x | ∀ i < N, p i x ∈ V i}
  obtain ⟨hD, hDJ, hp, hpJ, hT, hTpos⟩ :=
    finitePassageComposition N hN J V H h hVopen hVsub hH hHmaps hh hhpos
  have hpJ₀ : MapsTo (p N) D (J 0) := by simpa only [hJcycle] using hpJ
  have hpaths (x : ℝ) (hx : x ∈ D) : ∃ γ : ℝ → E,
      IsIntegralCurveOn γ (fun _ ↦ X) (Icc 0 (T N x)) ∧
      MapsTo γ (Icc 0 (T N x)) U ∧
      γ 0 = σ 0 x ∧ γ (T N x) = σ 0 (p N x) ∧
      (∀ i < N, ∀ t ∈ Icc 0 (h i (p i x)), γ (T i x + t) = α i (p i x) t) ∧
      (∀ t ∈ Ioo 0 (T N x), γ t ∉ σ 0 '' J 0) := by
    obtain ⟨γ, hode, hmaps, hstart, hend, hpieces, havoid⟩ :=
      finitePassageGluing X U (σ 0 '' J 0) N hN
        (fun i ↦ h i (p i x)) (fun i ↦ σ i (p i x)) (fun i ↦ α i (p i x))
        (fun i hi ↦ hhpos i hi _ (hx i hi))
        (fun i hi ↦ hαode i hi _ (hx i hi))
        (fun i hi ↦ hαU i hi _ (hx i hi))
        (fun i hi ↦ hαstart i hi _ (hx i hi))
        (fun i hi ↦ hαend i hi _ (hx i hi))
        (fun i hi ↦ hαavoid i hi _ (hx i hi))
        (fun i hi hin ↦ Set.disjoint_left.mp (hseams i hi hin)
          (mem_image_of_mem _ (hx i hin)))
    exact ⟨γ, hode, hmaps, hstart,
      hend.trans (hσcycle (hpJ₀ hx)), hpieces, havoid⟩
  let γ : ℝ → ℝ → E := fun x ↦ if hx : x ∈ D then (hpaths x hx).choose else fun _ ↦ 0
  have hγ (x : ℝ) (hx : x ∈ D) :
      IsIntegralCurveOn (γ x) (fun _ ↦ X) (Icc 0 (T N x)) ∧
      MapsTo (γ x) (Icc 0 (T N x)) U ∧
      γ x 0 = σ 0 x ∧ γ x (T N x) = σ 0 (p N x) ∧
      (∀ i < N, ∀ t ∈ Icc 0 (h i (p i x)), γ x (T i x + t) = α i (p i x) t) ∧
      (∀ t ∈ Ioo 0 (T N x), γ x t ∉ σ 0 '' J 0) := by
    simpa only [γ, dite_eq_left hx] using (hpaths x hx).choose_spec
  refine ⟨hD, hp, hpJ₀, hT, hTpos, γ, hγ, ?_⟩
  intro x₀ hx₀
  obtain ⟨W, L, P, hW, hWconn, hxW, hWD, hL, hLconn, hstrip, hP, hPode, hagree⟩ :=
    smoothFlightReconstructionOn U hU X hX D hD (σ 0) ((hσ 0 (by omega)).mono hDJ)
      (T N) hT.continuousOn hTpos γ (fun x hx ↦ (hγ x hx).1)
      (fun x hx ↦ (hγ x hx).2.1) (fun x hx ↦ (hγ x hx).2.2.1) x₀ hx₀
  obtain ⟨hΩ, hunit, hη, hηode⟩ := normalizeSmoothFlight X W L hW hL
    (T N) (hT.mono hWD) (fun x hx ↦ hTpos x (hWD hx)) P hstrip hP
    (fun x hx t ht ↦ (hPode x hx t ht).2)
  refine ⟨W, L, P, hW, hWconn, hxW, hWD, hL, hLconn, hstrip, hP, hPode,
    hagree, hΩ, hunit, hη, ?_, hηode⟩
  intro x hx u hu
  apply hagree x hx
  have hpos := (hTpos x (hWD hx)).le
  exact ⟨mul_nonneg hu.1 hpos, by nlinarith [hu.2]⟩

end Hilbert16
