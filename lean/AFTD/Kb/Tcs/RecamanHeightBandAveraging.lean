import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# recaman_height_band_averaging

Topic: combinatorics   Node: b434929b67f7

Provenance: helper lemma. OP-2872, arXiv:2612.03291 §7. Count the integer translates of a fixed height band containing each step.

If every integer translate of a band of width k satisfies the local witnessed-rise bound with one extra descent level at each end, then in every walk k times the number of witnessed rises is at most k+2 times the number of descents.
-/

namespace RecamanBandDoubleCounting
theorem sum_fibers {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (B : Finset β) (F : α → Finset β) (k : Nat)
    (sub : ∀ i ∈ S,F i ⊆ B) (size : ∀ i ∈ S,(F i).card=k) :
    (∑ b ∈ B,(S.filter (fun i => b ∈ F i)).card)=k*S.card := by
  classical
  calc
    _ = ∑ b ∈ B, ∑ i ∈ S, if b ∈ F i then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      simp [Finset.sum_boole]
    _ = ∑ i ∈ S, ∑ b ∈ B, if b ∈ F i then 1 else 0 := Finset.sum_comm
    _ = ∑ _i ∈ S,k := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_boole]
      have eq : B.filter (fun b => b ∈ F i)=F i := by
        ext b; simp only [Finset.mem_filter]; exact ⟨And.right,fun hb => ⟨sub i hi hb,hb⟩⟩
      rw [eq,size i hi]
      rfl
    _ = _ := by simp [Nat.mul_comm]

theorem average {α : Type*} [DecidableEq α] (W D : Finset α) (h : α → Int) (k : Nat)
    (bands : ∀ b : Int, (W.filter (fun t => b+1 ≤ h t ∧ h t ≤ b+k)).card  ≤ 
      (D.filter (fun t => b ≤ h t ∧ h t ≤ b+k+1)).card) : k*W.card ≤ (k+2)*D.card := by
  classical
  let I:=fun i => Finset.Icc (h i-k) (h i-1)
  let J:=fun i => Finset.Icc (h i-k-1) (h i)
  let B:=W.biUnion I ∪ D.biUnion J
  have sw:=sum_fibers W B I k (by
    intro i hi b hb; exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,hi,hb⟩)) (by
    intro i _; dsimp [I]; rw [Int.card_Icc]; omega)
  have sd:=sum_fibers D B J (k+2) (by
    intro i hi b hb; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,hb⟩)) (by
    intro i _; dsimp [J]; rw [Int.card_Icc]; omega)
  rw [←sw,←sd]
  apply Finset.sum_le_sum
  intro b _
  have left : W.filter (fun i => b ∈ I i)=W.filter (fun i => b+1 ≤ h i ∧ h i ≤ b+k) := by
    ext i; simp only [I,Finset.mem_filter,Finset.mem_Icc]; apply and_congr_right; intro _; omega
  have right : D.filter (fun i => b ∈ J i)=D.filter (fun i => b ≤ h i ∧ h i ≤ b+k+1) := by
    ext i; simp only [J,Finset.mem_filter,Finset.mem_Icc]; apply and_congr_right; intro _; omega
  rw [left,right]; exact bands b
end RecamanBandDoubleCounting

theorem recaman_height_band_averaging (k : Nat)
    (bands : ∀ (N : Nat) (u : Fin (N+1) → Int), finite_walk N u → ∀ b : Int,
      ((finite_walk_witnessed_up_steps u).filter (fun t => b+1 ≤ u t.castSucc ∧ u t.castSucc ≤ b+k)).card ≤
      ((finite_walk_down_steps u).filter (fun t => b ≤ u t.castSucc ∧ u t.castSucc ≤ b+k+1)).card)
    (N : Nat) (u : Fin (N+1) → Int) (hu : finite_walk N u) :
    k*(finite_walk_witnessed_up_steps u).card ≤ (k+2)*(finite_walk_down_steps u).card := by
  exact RecamanBandDoubleCounting.average _ _ (fun t : Fin N => u t.castSucc) k (bands N u hu)
