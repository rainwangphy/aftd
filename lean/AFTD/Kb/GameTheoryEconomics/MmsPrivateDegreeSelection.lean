import AFTD.Prelude

/-!
# mms_private_degree_selection

Topic: fair_division   Node: 0a6ebb345a84

Provenance: helper lemma. Helper for the private advance choice problem mms_private_many_contact_reserve, OP-4106 IN-2739. See state/campaigns/subadditive_half_mms/session10.md.

On finite types of players and labels with decidable equality give each player x a Boolean color and a set S x of labels. Write u,v for the sizes of the two color classes, k for the total number of players and m for the number of labels. For a natural number C assume uv + kC < 2m. Then there exist a label a, a color b and a set M of players containing every player of color b incident to a, such that every player x in M has strictly more than C plus the number of opposite-color players outside M labels in S x.
-/

set_option maxHeartbeats 1200000
namespace MmsRareSlots
open Finset
open scoped Classical
noncomputable section
variable {ι β : Type} [DecidableEq ι] [DecidableEq β] [Fintype ι] [Fintype β]
def part (c : ι → Bool) (U : Finset ι) (b : Bool) := U.filter fun x => c x = b
def touched (c : ι → Bool) (S : ι → Finset β) (U : Finset ι) (b : Bool) :=
  (part c U b).biUnion S
def budget (c : ι → Bool) (S : ι → Finset β) (C : ℕ) (U : Finset ι) :=
  (touched c S U false).card + (touched c S U true).card ≤
    (part c U false).card * (part c U true).card + U.card * C

lemma enlarge (c : ι → Bool) (S : ι → Finset β) (C : ℕ) (U : Finset ι)
    (v : budget c S C U) (x) (m : x ∉ U)
    (k : (S x).card ≤ (U.filter fun y => c y ≠ c x).card + C) :
    budget c S C (insert x U) := by
  have n (b : Bool) : x ∉ part c U b := fun h => m (mem_filter.mp h).1
  have eq (b : Bool) : part c (insert x U) b =
      if c x = b then insert x (part c U b) else part c U b := by
    simp only [part,filter_insert]
  have enter (b) (h : c x = b) :
      touched c S (insert x U) b = S x ∪ touched c S U b := by
    rw [touched,eq b,if_pos h,biUnion_insert]
    rfl
  have keep (b) (h : c x ≠ b) :
      touched c S (insert x U) b = touched c S U b := by
    rw [touched,eq b,if_neg h]
    rfl
  unfold budget at v ⊢
  rw [card_insert_of_notMem m,add_mul,one_mul]
  cases z : c x
  · have e : U.filter (fun y => c y ≠ c x) = part c U true := by
      ext y
      simp [part,z]
    rw [e] at k
    have l := card_union_le (S x) (touched c S U false)
    rw [enter false z,keep true (by simp [z]),eq false,eq true,z,if_pos rfl,
      if_neg (by decide : false ≠ true),card_insert_of_notMem (n false),add_mul,one_mul]
    omega
  have e : U.filter (fun y => c y ≠ c x) = part c U false := by
    ext y
    simp [part,z]
  rw [e] at k
  have l := card_union_le (S x) (touched c S U true)
  rw [keep false (by simp [z]),enter true z,eq false,eq true,z,
    if_neg (by decide : true ≠ false),if_pos rfl,card_insert_of_notMem (n true),mul_add,mul_one]
  omega
end
end MmsRareSlots

theorem mms_private_degree_selection {ι β : Type} [Fintype ι] [Fintype β]
    [DecidableEq ι] [DecidableEq β] (c : ι → Bool) (S : ι → Finset β) (C : ℕ) :
    (Finset.univ.filter fun x => c x = false).card *
      (Finset.univ.filter fun x => c x = true).card + Fintype.card ι * C < 2 * Fintype.card β →
    ∃ (a : β) (b : Bool) (M : Finset ι),
      (∀ x, c x = b → a ∈ S x → x ∈ M) ∧
      ∀ x ∈ M, ((Finset.univ \ M).filter fun y => c y ≠ c x).card + C < (S x).card := by
  classical
  intro high
  let T := Finset.univ.filter (MmsRareSlots.budget c S C)
  have empty : ∅ ∈ T := by
    simp [T,MmsRareSlots.budget,MmsRareSlots.touched,MmsRareSlots.part]
  obtain ⟨U,h,top⟩ := Finset.exists_max_image T Finset.card ⟨∅,empty⟩
  have ok := (Finset.mem_filter.mp h).2
  have avail : ∃ a b, a ∉ MmsRareSlots.touched c S U b := by
    by_contra no
    have all (b) : MmsRareSlots.touched c S U b = Finset.univ :=
      Finset.eq_univ_of_forall fun a => Classical.byContradiction fun n => no ⟨a,b,n⟩
    have sub (b) : MmsRareSlots.part c U b ⊆ MmsRareSlots.part c Finset.univ b :=
      Finset.filter_subset_filter _ (Finset.subset_univ _)
    have l := Nat.mul_le_mul (Finset.card_le_card (sub false)) (Finset.card_le_card (sub true))
    have r := Nat.mul_le_mul_right C (Finset.card_le_univ U)
    unfold MmsRareSlots.budget at ok
    rw [all,all,Finset.card_univ,← two_mul] at ok
    exact high.not_ge (ok.trans (Nat.add_le_add l r))
  obtain ⟨a,b,k⟩ := avail
  refine ⟨a,b,Finset.univ \ U,?_,?_⟩
  · intro x e v
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun m => k
      (Finset.mem_biUnion.mpr ⟨x,Finset.mem_filter.mpr ⟨m,e⟩,v⟩)⟩
  intro x m
  have n := (Finset.mem_sdiff.mp m).2
  rw [Finset.sdiff_sdiff_self_left,Finset.univ_inter]
  by_contra! small
  have t := top (insert x U) (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,MmsRareSlots.enlarge c S C U ok x n small⟩)
  rw [Finset.card_insert_of_notMem n] at t
  omega
