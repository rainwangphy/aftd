import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# balanced_chain_homogeneous

Topic: combinatorics   Node: a653018457f9

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, on the size question in Section 7 of arXiv:2612.39219.

For every finite nonempty palette, tuple length k and requested size b, sufficiently large finite linearly ordered sets have the following property. Any coloring of k-tuples is constant on all increasing k-tuples of a subset of size at least b.
-/

open Finset in
theorem balanced_chain_homogeneous (k b : ℕ) (β : Type) [Fintype β] [Nonempty β] :
    ∃ N : ℕ, ∀ {α : Type} [LinearOrder α] (U : Finset α), N ≤ U.card →
      ∀ c : (Fin k → α) → β, ∃ V ⊆ U, b ≤ V.card ∧ ∃ z : β,
        ∀ g : Fin k → α, StrictMono g → (∀ i, g i ∈ V) → c g = z := by
  classical
  induction k generalizing b with
  | zero =>
    refine ⟨b,?_⟩
    intro α _ U hu c
    refine ⟨U,Subset.rfl,hu,c Fin.elim0,?_⟩
    intro g _ _
    exact congrArg c (Subsingleton.elim _ _)
  | succ k ih =>
    have heads (a : ℕ) :
        ∃ N : ℕ, ∀ {α : Type} [LinearOrder α] (U : Finset α), N ≤ U.card →
          ∀ c : (Fin (k+1) → α) → β, ∃ V ⊆ U, a ≤ V.card ∧ ∃ z : α → β,
            ∀ g : Fin (k+1) → α, StrictMono g → (∀ i, g i ∈ V) → c g = z (g 0) := by
      induction a with
      | zero =>
        refine ⟨0,?_⟩
        intro α _ U hu c
        exact ⟨∅,empty_subset _,le_rfl,fun _ => Classical.arbitrary β,
          fun g _ h => (notMem_empty _ (h 0)).elim⟩
      | succ a ind =>
        obtain ⟨A,hA⟩ := ind
        obtain ⟨M,hM⟩ := ih A
        refine ⟨M+1,?_⟩
        intro α _ U hu c
        have ne := card_pos.mp (show 0 < U.card by omega)
        let x := U.min' ne
        have xu : x ∈ U := min'_mem _ _
        have big : M ≤ (U.erase x).card := by rw [card_erase_of_mem xu]; omega
        obtain ⟨T,sub,tc,w,flat⟩ := hM (U.erase x) big (fun f => c (Fin.cons x f))
        obtain ⟨V,vs,vc,z,hz⟩ := hA T tc c
        have le (y : α) (hy : y ∈ V) : x < y := by
          obtain ⟨ne',mem⟩ := mem_erase.mp (sub (vs hy))
          exact lt_of_le_of_ne (min'_le _ _ mem) (Ne.symm ne')
        have no : x ∉ V := fun hx => lt_irrefl _ (le x hx)
        refine ⟨insert x V,insert_subset xu (vs.trans (sub.trans (erase_subset _ _))),
          by rw [card_insert_of_notMem no]; omega,fun y => if y = x then w else z y,?_⟩
        intro g hg mem
        dsimp only
        by_cases e : g 0 = x
        · rw [if_pos e]
          have cons : Fin.cons x (Fin.tail g) = g := by rw [← e,Fin.cons_self_tail]
          have mt : StrictMono (Fin.tail g) := fun _ _ lt => hg (Fin.succ_lt_succ_iff.mpr lt)
          have subg (i : Fin k) : Fin.tail g i ∈ T := by
            have ne' : g i.succ ≠ x := by rw [← e]; exact ne_of_gt (hg (Fin.succ_pos i))
            exact vs ((mem_insert.mp (mem i.succ)).resolve_left ne')
          have h := flat (Fin.tail g) mt subg
          change c (Fin.cons x (Fin.tail g)) = w at h
          rw [cons] at h
          exact h
        · rw [if_neg e]
          apply hz g hg
          have lt := le _ ((mem_insert.mp (mem 0)).resolve_left e)
          intro i
          exact (mem_insert.mp (mem i)).resolve_left
            (ne_of_gt (lt.trans_le (hg.monotone (Fin.zero_le _))))
    obtain ⟨N,hN⟩ := heads (Fintype.card β * b)
    refine ⟨N,?_⟩
    intro α _ U hu c
    obtain ⟨V,vs,vc,z,hz⟩ := hN U hu c
    obtain ⟨d,_,dc⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (fun i (_ : i ∈ V) => mem_univ (z i)) univ_nonempty
      (show (univ : Finset β).card * b ≤ V.card by rwa [card_univ])
    refine ⟨_,(filter_subset _ _).trans vs,dc,d,?_⟩
    intro g hg hm
    exact (hz g hg (fun i => (mem_filter.mp (hm i)).1)).trans (mem_filter.mp (hm 0)).2
