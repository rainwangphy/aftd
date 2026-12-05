import AFTD.Prelude
import AFTD.Kb.Tcs.SpineBlockWidthCriterion
import AFTD.Kb.Tcs.TerminalBlockInventoryReconstruction
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# spine_symbol_from_record

Topic: graphs   Node: 9d2ed2b9d395

Provenance: helper lemma. Auxiliary argument for fixed-core reconstruction, arXiv:2612.02091v1, Corollary 4.6 and Theorem G.4.

On a retained endpoint order of equal-size terminal groups containing at least two terminals each, the changes in terminal hull mass at consecutive block boundaries give the group total. Removing the first terminal in a nonfinal block, or taking the final singleton in the final block, reveals the mass at one specified terminal of that group.
-/

open Finset

def spine_active_sites {n : ℕ} (e : Equiv.Perm (Fin n)) (k : Fin n) : Finset (Fin n) :=
  univ.filter fun i => k ≤ e.symm i

theorem spine_block_suffix_product {n : ℕ} {T : Type*} [Fintype T]
    (e : Equiv.Perm (Fin n)) (s : Fin n → Equiv.Perm T) (k : Fin n) :
    spine_block_suffix (terminal_block_permutation e s) k = spine_active_sites e k ×ˢ univ := by
  classical
  ext z
  constructor
  · intro h
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,mem_univ _⟩
  · intro h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_product.mp h).1).2⟩

theorem spine_active_interval {n : ℕ} {T : Type*} [Fintype T] [Nonempty T]
    (e : Equiv.Perm (Fin n)) (s : Fin n → Equiv.Perm T) (he : e ∈ path_peel_orders n) (k : Fin n) :
    spine_terminal_interval (spine_block_suffix (terminal_block_permutation e s) k) = spine_active_sites e k := by
  classical
  let p := terminal_block_permutation e s
  let j : T := Classical.choice inferInstance
  have h := (terminal_block_convex_iff_order e s).mpr he
  ext i
  constructor
  · intro hi
    obtain ⟨u,hu,v,hv,hl,hr⟩ := (mem_spine_terminal_interval _ _).mp hi
    have hh := h k u v (i,j) (mem_filter.mp hu).2 (mem_filter.mp hv).2 hl hr
    exact mem_filter.mpr ⟨mem_univ _,hh⟩
  · intro hi
    exact spine_interval_contains _ (u := (i,j)) (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)

theorem spine_drop_one_terminal_interval {n : ℕ} {T : Type*} [Fintype T] [DecidableEq T] [Nontrivial T]
    (H : Finset (Fin n)) (a : Fin n × T) :
    spine_terminal_interval ((H ×ˢ (univ : Finset T)).erase a) = spine_terminal_interval (H ×ˢ (univ : Finset T)) := by
  ext i
  rw [mem_spine_terminal_interval,mem_spine_terminal_interval]
  constructor
  · rintro ⟨u,hu,v,hv,hl,hr⟩
    exact ⟨u,(mem_erase.mp hu).2,v,(mem_erase.mp hv).2,hl,hr⟩
  · rintro ⟨u,hu,v,hv,hl,hr⟩
    obtain ⟨j,hj⟩ := exists_ne a.2
    have keep (x : Fin n × T) (hx : x∈H ×ˢ (univ : Finset T)) :
        (x.1,j) ∈ (H ×ˢ (univ : Finset T)).erase a :=
      mem_erase.mpr ⟨fun h => hj (congrArg Prod.snd h),mem_product.mpr ⟨(mem_product.mp hx).1,mem_univ _⟩⟩
    exact ⟨(u.1,j),keep u hu,(v.1,j),keep v hv,hl,hr⟩

noncomputable def spine_subset_mass {n : ℕ} {T : Type*} (h : Fin n → ℕ)
    (a : Fin n → T → ℕ) (U : Finset (Fin n × T)) : ℕ :=
  (∑ z ∈ U, a z.1 z.2) + if 2 ≤ U.card then ∑ i ∈ spine_terminal_interval U, h i else 0

def spine_inventory_symbol {n : ℕ} {T : Type*} [Fintype T] (h : Fin n → ℕ)
    (a : Fin n → T → ℕ) (i : Fin n) (j : T) : ℕ × ℕ := (h i + ∑ k, a i k, a i j)

noncomputable def spine_terminal_observed {n : ℕ} {T : Type*} [Fintype T] [DecidableEq T]
    (h : Fin n → ℕ) (a : Fin n → T → ℕ) (first last : T) (p : Equiv.Perm (Fin n × T))
    (i : Fin n) : ℕ × ℕ × ℕ × ℕ :=
  let U := spine_block_suffix p i
  let z := p.symm (i,first)
  let l := p.symm (i,last)
  ((spine_terminal_interval U).card, spine_subset_mass h a U, spine_subset_mass h a (U.erase z),
    if i.val+1=n then a l.1 l.2 else 0)

def spine_read_symbol {n : ℕ} (r : Fin n → ℕ × ℕ × ℕ × ℕ) (i : Fin n) : ℕ × ℕ :=
  (if hi : i.val+1<n then (r i).2.1 - (r ⟨i.val+1,hi⟩).2.1 else (r i).2.1,
   if i.val+1<n then (r i).2.1 - (r i).2.2.1 else (r i).2.2.2)

theorem spine_hull_mass_of_block {n : ℕ} {T : Type*} [Fintype T] [Nontrivial T]
    (h : Fin n → ℕ) (a : Fin n → T → ℕ) (e : Equiv.Perm (Fin n))
    (s : Fin n → Equiv.Perm T) (he : e ∈ path_peel_orders n) (k : Fin n) :
    spine_subset_mass h a (spine_block_suffix (terminal_block_permutation e s) k) =
      ∑ j ∈ spine_active_sites e k, (h j + ∑ z, a j z) := by
  have ht : 2 ≤ Fintype.card T := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hk : 1 ≤ n-k.val := by omega
  have hs : 2 ≤ (spine_block_suffix (terminal_block_permutation e s) k).card := by
    rw [spine_block_suffix_card]
    exact (show 2=1*2 by decide) ▸ Nat.mul_le_mul hk ht
  rw [spine_subset_mass,if_pos hs,spine_active_interval e s he k,spine_block_suffix_product,sum_product,
    sum_add_distrib,add_comm]

theorem spine_group_mass_difference {n : ℕ} (e : Equiv.Perm (Fin n)) (f : Fin n → ℕ) (i : Fin n) :
    (if hi : i.val+1<n then (∑ j ∈ spine_active_sites e i, f j) -
        (∑ j ∈ spine_active_sites e (⟨i.val+1,hi⟩ : Fin n), f j)
      else ∑ j ∈ spine_active_sites e i, f j) = f (e i) := by
  classical
  have hm : e i ∈ spine_active_sites e i := by simp [spine_active_sites]
  split
  next hi =>
    have hh : spine_active_sites e (⟨i.val+1,hi⟩ : Fin n) = (spine_active_sites e i).erase (e i) := by
      ext j
      simp only [spine_active_sites,mem_filter,mem_univ,true_and,mem_erase]
      have hh' : j=e i ↔ (e.symm j).val=i.val := by
        constructor
        · rintro rfl; simp
        · intro hj
          simpa using congrArg e (Fin.ext hj)
      change i.val+1 ≤ (e.symm j).val ↔ j ≠ e i ∧ i.val ≤ (e.symm j).val
      omega
    rw [hh]
    have := sum_erase_add (s := spine_active_sites e i) f hm
    omega
  next hi =>
    have hh : spine_active_sites e i = {e i} := by
      ext j
      simp only [spine_active_sites,mem_filter,mem_univ,true_and,mem_singleton]
      constructor
      · intro hj
        have hval : (e.symm j).val=i.val := by have := (e.symm j).isLt; omega
        simpa using congrArg e (Fin.ext hval)
      · rintro rfl; simp
    simp [hh]

theorem spine_observed_single_mass {n : ℕ} {T : Type*} [Fintype T] [DecidableEq T] [Nontrivial T]
    (h : Fin n → ℕ) (a : Fin n → T → ℕ) (e : Equiv.Perm (Fin n)) (s : Fin n → Equiv.Perm T)
    (i : Fin n) (j : T) (hi : i.val+1<n) :
    let U := spine_block_suffix (terminal_block_permutation e s) i
    spine_subset_mass h a U - spine_subset_mass h a (U.erase (e i,s i j)) = a (e i) (s i j) := by
  classical
  let U := spine_block_suffix (terminal_block_permutation e s) i
  let z := (e i,s i j)
  have hz : z∈U := mem_filter.mpr ⟨mem_univ _,by simp [z,terminal_block_time]⟩
  have hk : 2 ≤ n-i.val := by omega
  have ht : 2 ≤ Fintype.card T := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hc : 4 ≤ U.card := by
    dsimp only [U]
    rw [spine_block_suffix_card]
    exact Nat.mul_le_mul hk ht
  have hce := card_erase_of_mem hz
  have he : 2 ≤ (U.erase z).card := by omega
  have H : spine_terminal_interval (U.erase z) = spine_terminal_interval U := by
    dsimp only [U]
    rw [spine_block_suffix_product]
    exact spine_drop_one_terminal_interval _ _
  change spine_subset_mass h a U - spine_subset_mass h a (U.erase z) = _
  simp only [spine_subset_mass,if_pos he,if_pos (show 2 ≤ U.card by omega),H]
  have hh := sum_erase_add (s := U) (fun x : Fin n × T => a x.1 x.2) hz
  change (∑ x ∈ U.erase z, a x.1 x.2) + a (e i) (s i j) = _ at hh
  omega

open Finset in
theorem spine_symbol_from_record {n : ℕ} {T : Type*} [Fintype T] [DecidableEq T] [Nontrivial T]
    (h : Fin n → ℕ) (a : Fin n → T → ℕ) (first last : T)
    (e : Equiv.Perm (Fin n)) (s : Fin n → Equiv.Perm T) (he : e ∈ path_peel_orders n) (i : Fin n) :
    spine_read_symbol (spine_terminal_observed h a first last (terminal_block_permutation e s)) i =
      spine_inventory_symbol h a (e i) (s i (if i.val+1<n then first else last)) := by
  unfold spine_read_symbol spine_terminal_observed spine_inventory_symbol
  simp only [terminal_block_draw]
  apply Prod.ext
  · simp only [spine_hull_mass_of_block h a e s he]
    exact spine_group_mass_difference e _ i
  · by_cases hi : i.val+1<n
    · simp only [if_pos hi]
      exact spine_observed_single_mass h a e s i first hi
    · have hh : i.val+1=n := by omega
      simp [hi,hh]
