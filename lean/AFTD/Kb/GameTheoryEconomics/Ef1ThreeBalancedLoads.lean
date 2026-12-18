import AFTD.Prelude
import AFTD.Kb.Tcs.G

/-!
# ef1_three_balanced_loads

Topic: fair_division   Node: 736aad550ff2

Provenance: helper lemma. OP-3600, arXiv:2612.18859 Section 3. Three candidate repairs, experiment 66417.

Assign goods with nonnegative values to three bins with given initial real loads. Each bin takes at most the ceiling of one third of the goods. For any ordered pair of bins the final load difference either does not exceed the initial difference or is bounded by the value of one good assigned to the higher bin. The equality of sums holds for every test function, so every good is assigned exactly once.
-/

namespace RepairPartition
open Finset

private theorem opposite (a b : Fin 3 → ℝ) :
    ∃ p : Equiv.Perm (Fin 3), ∀ i j, a i < a j → b (p j) ≤ b (p i) := by
  obtain ⟨p,_,hp⟩ := univ.exists_min_image
    (fun p : Equiv.Perm (Fin 3) => ∑ i, a i * b (p i)) univ_nonempty
  refine ⟨p,fun i j hi => ?_⟩
  by_contra! hj
  have hn : j ≠ i := by rintro rfl; exact lt_irrefl _ hi
  have h := hp ((Equiv.swap i j).trans p) (mem_univ _)
  have hj' : j ∈ univ.erase i := by simp [hn]
  simp only [Equiv.trans_apply] at h
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ _ hj', ← add_sum_erase _ _ hj'] at h
  have he : ∀ k ∈ (univ.erase i).erase j, Equiv.swap i j k = k := by
    intro k hk
    simp only [mem_erase, mem_univ, and_true] at hk
    exact Equiv.swap_apply_of_ne_of_ne hk.2 hk.1
  have eq : (∑ k ∈ (univ.erase i).erase j, a k * b (p (Equiv.swap i j k))) =
      ∑ k ∈ (univ.erase i).erase j, a k * b (p k) :=
    sum_congr rfl fun k hk => by rw [he k hk]
  rw [eq, Equiv.swap_apply_left, Equiv.swap_apply_right] at h
  linarith only [h, mul_pos (sub_pos.mpr hi) (sub_pos.mpr hj)]

variable {m : ℕ}
private theorem chunk (U : Finset (Fin m)) (hc : U.card ≤ 3)
    (v : Fin m → ℝ) (a : Fin 3 → ℝ) :
    ∃ P : Fin 3 → Finset (Fin m), (∀ i, P i ⊆ U) ∧
      (∀ f : Fin m → ℝ, ∑ i, ∑ x ∈ P i, f x = ∑ x ∈ U, f x) ∧
      (∀ i, (P i).card ≤ 1) ∧
      ∀ i j, a i < a j → ∑ x ∈ P j, v x ≤ ∑ x ∈ P i, v x := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥U ≤ Fintype.card (Fin 3) by simpa using hc)
  let g (x : Fin m) := if hx : x ∈ U then e ⟨x,hx⟩ else 0
  let B (i : Fin 3) := U.filter (fun x => g x = i)
  obtain ⟨p,hp⟩ := opposite a (fun i => ∑ x ∈ B i, v x)
  refine ⟨fun i => B (p i),fun i => filter_subset _ _,?_,?_,hp⟩
  · intro f
    exact (Equiv.sum_comp p (fun i => ∑ x ∈ B i, f x)).trans (sum_fiberwise U g f)
  · intro i
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    have t := hx'.trans hy'.symm
    simp only [g, dif_pos hx, dif_pos hy] at t
    exact congrArg Subtype.val (e.injective t)

end RepairPartition

theorem ef1_three_balanced_loads {m : ℕ} (U : Finset (Fin m))
    (v : Fin m → ℝ) (hv : ∀ x, 0 ≤ v x) (a : Fin 3 → ℝ) :
    ∃ P : Fin 3 → Finset (Fin m), (∀ i, P i ⊆ U) ∧
      (∀ f : Fin m → ℝ, ∑ i, ∑ x ∈ P i, f x = ∑ x ∈ U, f x) ∧
      (∀ i, 3 * (P i).card ≤ U.card + 2) ∧
      ∀ i j, let d := (a j + ∑ x ∈ P j, v x) - (a i + ∑ x ∈ P i, v x)
             d ≤ a j - a i ∨ ∃ x ∈ P j, d ≤ v x := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hu : U = ∅
    · subst U
      exact ⟨fun _ => ∅,by simp,by simp,by simp,by simp⟩
    obtain ⟨C,hc,ce⟩ := Finset.exists_subset_card_eq (min_le_right 3 U.card)
    have cp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hu)
    have cn : C.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨P,ps,po,pc,pd⟩ := ih (U \ C) (Finset.sdiff_ssubset hc cn)
    let b := fun i => a i + ∑ x ∈ P i, v x
    obtain ⟨B,bs,bo,bc,bd⟩ := RepairPartition.chunk C (by omega) v b
    have dis (i j) : Disjoint (P i) (B j) :=
      Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp (ps i hx)).2 (bs j hy)
    have e (f : Fin m → ℝ) (i) : ∑ x ∈ P i ∪ B i, f x =
        (∑ x ∈ P i, f x) + ∑ x ∈ B i, f x := Finset.sum_union (dis i i)
    refine ⟨fun i => P i ∪ B i,?_,?_,?_,?_⟩
    · exact fun i => Finset.union_subset ((ps i).trans Finset.sdiff_subset)
        ((bs i).trans hc)
    · intro f
      simp only [e, Finset.sum_add_distrib, po, bo]
      exact Finset.sum_sdiff hc
    · intro i
      rw [Finset.card_union_of_disjoint (dis i i)]
      have h₁ := pc i
      rw [Finset.card_sdiff_of_subset hc] at h₁
      have h₂ := bc i
      omega
    · intro i j
      dsimp only
      rw [e, e]
      by_cases h : b i < b j
      · have h' := bd i j h
        rcases pd i j with hp | ⟨x,hx,hp⟩
        · left
          linarith
        · exact Or.inr ⟨x,Finset.mem_union_left _ hx,by linarith⟩
      · have hb := le_of_not_gt h
        dsimp [b] at hb
        have hi : 0 ≤ ∑ x ∈ B i, v x := Finset.sum_nonneg fun x _ => hv x
        by_cases he : B j = ∅
        · rw [he,Finset.sum_empty]
          rcases pd i j with hp | ⟨x,hx,hp⟩
          · left
            linarith
          · exact Or.inr ⟨x,Finset.mem_union_left _ hx,by linarith⟩
        · obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
          have ex : ∑ y ∈ B j, v y = v x := by
            apply Finset.sum_eq_single_of_mem x hx
            exact fun y hy hn => (hn (Finset.card_le_one.mp (bc j) _ hy _ hx)).elim
          exact Or.inr ⟨x,Finset.mem_union_right _ hx,by linarith⟩
