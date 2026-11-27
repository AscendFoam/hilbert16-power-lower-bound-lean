import Paper.Certificate.Replay.Derivative.Row000Reserve
import Paper.Certificate.Replay.Values.Row000

/-!
# Exact remaining obligations for derivative numerator margins

The full 183-index margin is still open. Bracket zero is proved including its original right-value selector.
The remaining indices are an explicit premise below.
The definitional equivalence checks the entire fixed DAG statement, including the
whole-hull reflection, multiplication association, initializer and reserve scale.
-/
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
namespace Hilbert16.Certificate.Replay.Derivative
open TemplateProgram

/-- The actual right-endpoint selector; it is not an external sign table. -/
def RightPositive (k : Fin 183) : Prop :=
  (evalF 49 aInterval gammaInterval coefficientInterval exponentInterval
    (IntervalProgram.neg (rightInterval k)) false).2 <
  (evalF 49 aInterval gammaInterval coefficientInterval exponentInterval
    (rightInterval k) false).1

/-- The replay proposition is definitionally the original numerator-margin statement. -/
theorem margin_iff_original (k : Fin 183) : Margin k ↔
      let S : ℤ := scale
      let A := aInterval
      let G := gammaInterval
      let C := coefficientInterval
      let B := exponentInterval
      let I := IntervalProgram.mul G A
      let L := leftInterval k
      let U := rightInterval k
      let W : ScaledInterval := (L.1, U.2)
      let Wminus := IntervalProgram.neg W
      let P := evalF 49 A G C B U false
      let Q := evalF 49 A G C B (IntervalProgram.neg U) false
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
      let a : ScaledInterval → ℤ := fun Z ↦ (T Z).1 * (V Z).1
      let b : ScaledInterval → ℤ := fun Z ↦ (T Z).1 * (V Z).2
      let d : ScaledInterval → ℤ := fun Z ↦ (T Z).2 * (V Z).1
      let eprod : ScaledInterval → ℤ := fun Z ↦ (T Z).2 * (V Z).2
      let m : ScaledInterval → ℤ := fun Z ↦ min (min (a Z) (b Z)) (min (d Z) (eprod Z))
      let M : ScaledInterval → ℤ := fun Z ↦ max (max (a Z) (b Z)) (max (d Z) (eprod Z))
      if Q.2 < P.1 then 2 * S ≤ m W + m Wminus else M W + M Wminus ≤ -(2 * S) := Iff.rfl

/-- Exact additive folding; no rounded multiplication is moved across a sum. -/
theorem fold_pair {α : Type} (q : α → ScaledInterval) (l : List α) (X : ScaledInterval) :
    l.foldl (fun s i ↦ IntervalProgram.add s (q i)) X =
    (X.1 + (l.map fun i ↦ (q i).1).sum, X.2 + (l.map fun i ↦ (q i).2).sum) := by
  induction l generalizing X with
  | nil => simp [IntervalProgram.add]
  | cons i l ih =>
    rw [List.foldl_cons, ih]
    simp only [List.map_cons, List.sum_cons, IntervalProgram.add, Int.add_assoc]

/-- Connect the original value-mode evaluator to the landed value certificates. -/
theorem value_sum (Z : ScaledInterval) :
    evalF 49 aInterval gammaInterval coefficientInterval exponentInterval Z false =
    IntervalProgram.mul (Values.total Z) (Values.outer Z) := by
  unfold evalF
  simp only [Bool.false_eq_true, ite_false, fold_pair, List.map_ofFn]
  rfl

/-- Bracket zero's only remaining obligation is its actual original value selector. -/
theorem row000_of_selector (h : RightPositive ⟨0, by decide⟩) : Margin ⟨0, by decide⟩ := by
  dsimp only [Margin]
  dsimp only [RightPositive] at h
  rw [ite_eq_left h]
  exact row000_reserve

/-- The actual original right-value selector for bracket zero. -/
theorem rightPositive_zero : RightPositive ⟨0, by decide⟩ := by
  unfold RightPositive
  rw [value_sum, value_sum, Values.row000U.total_eq, Values.row000U.outer_eq,
    Values.row000V.total_eq, Values.row000V.outer_eq]
  have hp : IntervalProgram.mul (3511476788483525047249053420906999856035036159936142870987376796800191432384369512725348605715851240743752267211524511660523161203319911534903192329593843931765444569169928167714843427602953719441814015958357912534374721586760092828646115276214772360359420520817783274097355803866902981961, 3511476788483525047249053420906999856035036159936142870987376796800191432384369512725348605715851240743752267211524511660523161203319911534903192329593843931765444569169928167714843427602953719441814018338506591584122972078877796030671832127820638950046760869393089444489576758905670456029) (26702791348103077966144379319386635147751296810791844389017785373320746840075040540042650313487786201046610634723980648612275938350084927904687773339990598706136677155882638525692473872432691837656884544005929777337024438877252154237598404040909949590014718816238478347726602173217920994296, 26702791348103077966144379319386635147751296810791844389017785373320746840075040540042650313487786201046610634723980648612275938350084927904687773339990598706136677155882638525692473872432691837656884544005929777337024438877252154237598404040909949590014718816238478347726602173218133582307) = (9621673749752504912525605355414715662950162490064070464375470971366506719818015957836110660295861306020191214608166210847079530234171567937246608518780324676547654724224100644686232224671167948648481885153548998637015946093877212522092371758332003888665856023940178115795701187613212835264, 9621673749752504912525605355414715662950162490064070464375470971366506719818015957836110660295861306020191214608166210847079530234171567937246608518780324676547654724224100644686232224671167948648481891675310481107515349943658910597470813865328630532157949161957947513344646012349640117416) := mul_sound _ _ _ (by decide)
  have hq : IntervalProgram.mul (26364009026144463813897666462160127884879419890759786885439720554305002076808300489370763970651740107739816859202690827991867299735526894139866037633143723768837754362664663328081506743072463233499490280739336311188931730538470321695678453977644264091310540542412060766300711151137097711947, 26364009026144463813897666462160127884879419890759786885439720554305002076808300489370763970651740107739816859202690827991867299735526894139866037633143723768837754362664663328081506743072463233499490283119484990238679981030588024897704170829250130680997880890987366936692932106177208823400) (3556599905332958163997516561874700832740035123809327530640342902355780134345596272065353441168640954060041315759421527793575569764275230428969785951727643793339576657742093207901950218605407197180795267960849020690693143965107836487128980888535462516385485213284625759313802654736619142836, 3556599905332958163997516561874700832740035123809327530640342902355780134345596272065353441168640954060041315759421527793575569764275230428969785951727643793339576657742093207901950218605407197180795267960849020690693143965107836487128980888535462516385485213284625759313802654736648230341) = (9621673749752504912525605355414715661035002800420907916498008404806009284327009449844814938561552041814385377908901208356479247196315349668065487544378314970065301028090421994056883224970028298949067062176316070600268218241251637631693700456473988737500445821628696706037614430960908101188, 9621673749752504912525605355414715661035002800420907916498008404806009284327009449844814938561552041814385377908901208356479247196315349668065487544378314970065301028090421994056883224970028298949067063044962946081563789687496667587281449154731849225039452428604065956464776743763898675242) := mul_sound _ _ _ (by decide)
  rw [hp, hq]
  decide

/-- Complete original numerator margin for index zero, including its original selector. -/
theorem row000 : Margin ⟨0, by decide⟩ := row000_of_selector rightPositive_zero

/-- Exhaustive elimination of Fin 183; the remaining 182 indices stay explicit. -/
theorem all_of_tail
    (tail : ∀ k : Fin 183, k.val ≠ 0 → Margin k) : ∀ k : Fin 183, Margin k := by
  intro k
  by_cases hk : k.val = 0
  · have he : k = ⟨0, by decide⟩ := Fin.ext hk
    rw [he]
    exact row000
  · exact tail k hk

#print axioms margin_iff_original
#print axioms row000_of_selector
#print axioms rightPositive_zero
#print axioms row000
#print axioms all_of_tail
end Hilbert16.Certificate.Replay.Derivative
