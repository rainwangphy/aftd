import AFTD.Prelude

/-!
# balanced_core_exterior_obstruction

Topic: fair_division   Node: f7b51b488d3a

Provenance: helper lemma. IN-3290, OP-3985, Balanced Fair Division, arXiv:2612.29275 §7. See campaign note efficiency.md. Experiment 90462 on the extension test in balanced_triple_core_single_bad.

Given n at least two, k at least one and n disjoint cores of size k from m indexed items, score a nonempty set by the least index it contains and the empty set by zero. There are different core indices i and j and a set of (n−1)k−1 items in the union of the cores outside core j such that for each of these items every k-element subset of its union with core j has a strictly higher score than core i.
-/

open Finset
namespace Exterior3290
variable {m : ℕ}

noncomputable def worst (S : Finset (Fin m)) : ℝ :=
  if h : S.Nonempty then ((S.min' h).val : ℝ) else 0

lemma value {X : Finset (Fin m)} {z : Fin m} (mem : z ∈ X) (low : ∀ y ∈ X, z ≤ y) :
    worst X = z.val := by
  have h : X.Nonempty := ⟨z,mem⟩
  have eq : X.min' h = z := le_antisymm (X.min'_le z mem) (low _ (X.min'_mem h))
  simp [worst,h,eq]

lemma bound {X : Finset (Fin m)} {z : Fin m} (h : X.Nonempty) (low : ∀ y ∈ X, z < y) :
    (z.val : ℝ) < worst X := by
  have a : z.val < (X.min' h).val := low _ (X.min'_mem h)
  rw [worst,dif_pos h]
  exact_mod_cast a
end Exterior3290

open Exterior3290

theorem balanced_core_exterior_obstruction {n m k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (C : Fin n → Finset (Fin m))
    (card : ∀ i, (C i).card = k) (sep : ∀ i j, i ≠ j → Disjoint (C i) (C j)) :
    ∃ i j : Fin n, i ≠ j ∧
      ∃ D ⊆ univ.biUnion C, D.card = (n-1)*k-1 ∧
        ∀ d ∈ D, d ∉ C j ∧ ∀ Y ⊆ insert d (C j), Y.card = k →
          worst (C i) < worst Y := by
  let O := univ.biUnion C
  have sz : O.card = n*k := by
    unfold O
    rw [card_biUnion (fun i _ j _ ij => sep i j ij)]
    simp [card]
  have non : O.Nonempty := card_pos.mp (by rw [sz]; exact Nat.mul_pos (by omega) hk)
  let z := O.min' non
  obtain ⟨i,_,zi⟩ := mem_biUnion.mp (O.min'_mem non)
  have sub (j) : C j ⊆ O := fun _ h => mem_biUnion.mpr ⟨j,mem_univ _,h⟩
  have vn : worst (C i) = z.val := value zi (fun y hy => O.min'_le y (sub i hy))
  obtain ⟨j,ij⟩ : ∃ j : Fin n, i ≠ j := by
    by_cases h : i = ⟨0,by omega⟩
    · exact ⟨⟨1,by omega⟩,by subst i; simp⟩
    exact ⟨⟨0,by omega⟩,h⟩
  have zj : z ∉ C j := fun h => disjoint_left.mp (sep i j ij) zi h
  let D := (O \ C j).erase z
  refine ⟨i,j,ij,D,(erase_subset _ _).trans sdiff_subset,?_,?_⟩
  · have h : z ∈ O \ C j := mem_sdiff.mpr ⟨O.min'_mem non,zj⟩
    unfold D
    rw [card_erase_of_mem h,card_sdiff_of_subset (sub j),sz,card,Nat.sub_mul,one_mul]
  intro d hd
  obtain ⟨dz,ds⟩ := mem_erase.mp hd
  obtain ⟨mem,off⟩ := mem_sdiff.mp ds
  refine ⟨off,?_⟩
  intro Y ys len
  rw [vn]
  apply Exterior3290.bound (card_pos.mp (by omega))
  intro y hy
  rcases mem_insert.mp (ys hy) with eq | h
  · subst y
    exact lt_of_le_of_ne (O.min'_le d mem) (Ne.symm dz)
  exact lt_of_le_of_ne (O.min'_le y (sub j h)) (fun e => zj (e.symm ▸ h))
