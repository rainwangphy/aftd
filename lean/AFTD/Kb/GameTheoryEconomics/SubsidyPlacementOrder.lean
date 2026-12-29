import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsidyPlacementLines

/-!
# subsidy_placement_order

Topic: fair_division   Node: 9210b02457cd

Provenance: helper lemma. OP-4525, IN-3117. Counting placements with common increments for the one-dollar question of arXiv:2612.40813, Section 6. Motivated by the five-partner median bound and experiments 89323 and 89325.

Let D and S be disjoint subsets of the n positions, with D nonempty. Suppose |D| times (n minus |D| minus |S|) is at most n minus |D| plus one. For a permutation p give a real value F(p,a) to each image label a, depending on the restriction of p to D. Whenever i belongs to D and k does not, swapping the images of i and k lowers the value at the old label p(k) by at most one. Some permutation has the following property. Each value at an image outside the images of D and S is at most every value at the images of D plus one, and at most every value at the images of S.
-/

set_option maxHeartbeats 1600000
open Finset SubsidyPlacement

theorem subsidy_placement_order {n : ℕ} (D S : Finset (Fin n))
    (hD : D.Nonempty) (hDS : Disjoint D S)
    (hd : D.card * (Dᶜ.card - S.card) ≤ Dᶜ.card + 1)
    (F : Equiv.Perm (Fin n) → Fin n → ℝ)
    (hc : ∀ u v : Equiv.Perm (Fin n), (∀ j ∈ D, u j = v j) → F u = F v)
    (hm : ∀ (u : Equiv.Perm (Fin n)) i, i ∈ D → ∀ k ∈ Dᶜ,
      F u (u k) ≤ F ((Equiv.swap i k).trans u) (u k) + 1) :
    ∃ v : Equiv.Perm (Fin n), ∀ x ∉ D ∪ S, ∀ j ∈ D ∪ S,
      F v (v x) ≤ F v (v j) + if j ∈ D then 1 else 0 := by
  classical
  let M := fun (u : P n) i => F u (u i)
  choose f hf ho using fun u => exists_min_image D (M u) hD
  have hs : S.card ≤ Dᶜ.card := card_le_card fun k hk =>
    mem_compl.mpr fun hk' => disjoint_left.mp hDS hk' hk
  obtain ⟨u,i,hi,bound⟩ := subsidy_placement_lines D S.card M f hf hs hd
    (by
      intro p q he j hj
      unfold M
      rw [hc p q he,he j hj])
  let V := univ.filter (fun q : P n => ∀ j ∈ D, u j = q j)
  have ne : V.Nonempty := ⟨u,mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩⟩
  obtain ⟨v,hv,top⟩ := exists_max_image V (fun q => ∑ k ∈ S, F u (q k)) ne
  have same := (mem_filter.mp hv).2
  have high (x : Fin n) (hx : x ∉ D ∪ S) (j : Fin n) (hj : j ∈ S) :
      F u (v x) ≤ F u (v j) := by
    have nj : j ∉ D := fun h => disjoint_left.mp hDS h hj
    have nx : x ∉ D := fun h => hx (mem_union_left _ h)
    have sx : x ∉ S := fun h => hx (mem_union_right _ h)
    have hv' : turn v j x ∈ V := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro k hk
      have neq : k ≠ j := by rintro rfl; exact nj hk
      have ne' : k ≠ x := by rintro rfl; exact nx hk
      simpa only [turn, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne neq ne'] using same k hk
    have e : ∑ k ∈ S.erase j, F u (turn v j x k) = ∑ k ∈ S.erase j, F u (v k) := by
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨a,b⟩ := mem_erase.mp hk
      have ne' : k ≠ x := by rintro rfl; exact sx b
      simp only [turn,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne a ne']
    have t : (∑ k ∈ S, F u (turn v j x k)) ≤ ∑ k ∈ S, F u (v k) := top _ hv'
    rw [← sum_erase_add _ _ hj, ← sum_erase_add S (fun k => F u (v k)) hj,e] at t
    simpa [turn] using (le_of_add_le_add_left t)
  refine ⟨v,?_⟩
  intro x hx j hj
  rw [← hc u v same]
  split
  · rename_i jD
    rw [← same j jD]
    by_contra! hbad
    let a := fun k => u.symm (v k)
    have inj : Function.Injective a := u.symm.injective.comp v.injective
    have sub : (insert x S).image a ⊆
        (Dᶜ.filter fun k => M u (f u) < M ((Equiv.swap i k).trans u) i) := by
      intro k hk
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hk
      have nt : t ∉ D := by
        rcases mem_insert.mp ht with h|h
        · subst t; exact fun h => hx (mem_union_left _ h)
        · exact fun e => disjoint_left.mp hDS e h
      have nd : a t ∈ Dᶜ := by
        refine mem_compl.mpr fun e => nt ?_
        have eq := same (a t) e
        have val : u (a t) = v t := u.apply_symm_apply _
        have et : t = a t := v.injective (val.symm.trans eq)
        exact et.symm ▸ e
      have high' : F u (v x) ≤ F u (v t) := by
        rcases mem_insert.mp ht with h|h
        · rw [h]
        · exact high x hx t h
      refine mem_filter.mpr ⟨nd,?_⟩
      have m := hm u i hi (a t) nd
      have sm : M u (f u) ≤ F u (u j) := ho u j jD
      have et : u (a t) = v t := u.apply_symm_apply _
      change M u (f u) < F ((Equiv.swap i (a t)).trans u) (((Equiv.swap i (a t)).trans u) i)
      rw [Equiv.trans_apply, Equiv.swap_apply_left,et]
      rw [et] at m
      linarith only [m,sm,hbad,high']
    have no : x ∉ S := fun h => hx (mem_union_right _ h)
    have out := (card_le_card sub).trans bound
    rw [card_image_of_injective _ inj, card_insert_of_notMem no] at out
    omega
  · rename_i nj
    simpa using high x hx j ((mem_union.mp hj).resolve_left nj)
