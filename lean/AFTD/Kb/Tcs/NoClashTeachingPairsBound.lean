import AFTD.Prelude
import AFTD.Kb.Tcs.NoClashTeachingFiveLeTwentyFive
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.C

/-!
# no_clash_teaching_pairs_bound

Topic: learning   Node: af2269bfc9ce

Provenance: original. Related work: OP-3800, motivated by arXiv:2612.23478 Lemma 39 and Theorem 2, and arXiv:2612.21318 Proposition 2. These give lower bounds via teaching. Pad each teaching set to size two. Count pairs of a word and a five-set containing its teaching set in both orders, applying the sharp bound of 25 on each five-set. See arXiv:2205.02792 Open Problem 2.

For binary words H on n coordinates, a no-clash teaching map T assigns each word at most p coordinates, such that any two words differ somewhere on the union of their assigned sets. When p=2 and n≥5, twice the size of H is at most five times the number of pairs of coordinates.
-/

open Finset
namespace FiveTeach
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X]
lemma puncture (H : Set (X → Bool)) (T : (X → Bool) → Finset X)
    (ht : ∀ h ∈ H, (T h).card ≤ 2)
    (hn : ∀ g ∈ H, ∀ h ∈ H, g ≠ h → ∃ x, (x ∈ T g ∨ x ∈ T h) ∧ g x ≠ h x)
    (U : Finset X) (size : U.card=5) :
    (H.toFinset.filter fun g => T g ⊆ U).card ≤ 25 := by
  let F := H.toFinset.filter (fun g => T g ⊆ U)
  let K := U.restrict '' (F : Set (X → Bool))
  have f (g) (m : g∈F) : g∈H ∧ T g ⊆ U := by
    obtain ⟨a,b⟩ := mem_filter.mp m
    exact ⟨Set.mem_toFinset.mp a,b⟩
  have u (g) (i : g∈F) (h) (j : h∈F) (ne : g≠h) :
      ∃ x : U, (x.val∈T g ∨ x.val∈T h) ∧ U.restrict g x ≠ U.restrict h x := by
    obtain ⟨x,v,d⟩ := hn _ (f g i).1 _ (f h j).1 ne
    exact ⟨⟨x,v.elim (@(f _ i).2 _) (@(f _ j).2 _)⟩,v,d⟩
  have inj : Set.InjOn U.restrict (F : Set (X → Bool)) := by
    intro g i h j he
    by_contra ne
    obtain ⟨x,_,v⟩ := u g i h j ne
    exact v (congrFun he x)
  have sel (g : U → Bool) : ∃ h : X → Bool, g∈K → h∈F ∧ U.restrict h=g := by
    by_cases m : g∈K
    · obtain ⟨h,k,e⟩ := m
      exact ⟨h,fun _ => ⟨k,e⟩⟩
    exact ⟨fun _ => false,fun e => (m e).elim⟩
  choose W w using sel
  let D := fun g : U → Bool => U.attach.filter (fun x => x.val∈T (W g))
  have c : K.ncard ≤ 25 := by
    refine no_clash_teaching_five_le_twenty_five (X:=↥U) (by simpa using size) K D ?_ ?_
    · intro g i
      refine le_trans ?_ (ht _ (f _ (w _ i).1).1)
      refine card_le_card_of_injOn Subtype.val (fun x hx => ?_) (fun _ _ _ _ e => Subtype.ext e)
      exact (mem_filter.mp hx).2
    intro g i h j ne
    obtain ⟨a,b⟩ := w g i
    obtain ⟨c,d⟩ := w h j
    have v : W g ≠ W h := fun e => ne (b.symm.trans ((congrArg U.restrict e).trans d))
    obtain ⟨x,y,z⟩ := u _ a _ c v
    rw [b,d] at z
    exact ⟨x,by simpa [D] using y,z⟩
  rwa [show K.ncard = F.card from (Set.ncard_image_of_injOn inj).trans (Set.ncard_coe_finset F)] at c
end
end FiveTeach

theorem no_clash_teaching_pairs_bound {X : Type*} [Fintype X] (H : Set (X → Bool))
    (T : (X → Bool) → Finset X) (n : 5 ≤ Fintype.card X)
    (ht : ∀ h ∈ H, (T h).card ≤ 2)
    (hn : ∀ g ∈ H, ∀ h ∈ H, g ≠ h → ∃ x, (x ∈ T g ∨ x ∈ T h) ∧ g x ≠ h x) :
    2*H.ncard ≤ 5*(Fintype.card X).choose 2 := by
  classical
  have key (h : X → Bool) : ∃ A : Finset X,h∈H → T h⊆A ∧ A.card=2 := by
    by_cases m : h∈H
    · obtain ⟨A,s,_,z⟩ := exists_subsuperset_card_eq (subset_univ _) (ht _ m)
        (by rw [card_univ];omega)
      exact ⟨A,fun _ => ⟨s,z⟩⟩
    exact ⟨∅,fun e => (m e).elim⟩
  choose V v using key
  let L := (univ : Finset X).powersetCard 5
  have b : H.ncard * (Fintype.card X-2).choose 3 ≤ (Fintype.card X).choose 5 * 25 := by
    calc
      _ = ∑ h∈H.toFinset, ∑ U∈L, if V h ⊆ U then 1 else 0 := by
        conv_lhs => rw [←Set.coe_toFinset H,Set.ncard_coe_finset,←smul_eq_mul,←sum_const]
        refine sum_congr rfl ?_
        intro h m
        have a := (v h (Set.mem_toFinset.mp m)).2
        rw [←card_filter,card_filter_powersetCard_subset _ _ _ (subset_univ _) (by omega),
          card_univ,a]
      _ = ∑ U∈L, ∑ h∈H.toFinset, if V h ⊆ U then 1 else 0 := sum_comm
      _ ≤ ∑ _U∈L, (25:ℕ) := by
        apply sum_le_sum
        intro U m
        rw [←card_filter]
        refine (card_le_card ?_).trans (FiveTeach.puncture H T ht hn U (mem_powersetCard.mp m).2)
        intro h a
        obtain ⟨l,r⟩ := mem_filter.mp a
        exact mem_filter.mpr ⟨l,(v _ (Set.mem_toFinset.mp l)).1.trans r⟩
      _ = _ := by rw [sum_const,smul_eq_mul];simp [L]
  have h := Nat.choose_mul (n:=Fintype.card X) (show 2 ≤ 5 by decide)
  have q : 0 < (Fintype.card X-2).choose 3 := Nat.choose_pos (by omega)
  apply le_of_mul_le_mul_right _ q
  rw [show (5:ℕ).choose 2=10 by decide,show (5:ℕ)-2=3 by decide] at h
  linarith only [h,b]
