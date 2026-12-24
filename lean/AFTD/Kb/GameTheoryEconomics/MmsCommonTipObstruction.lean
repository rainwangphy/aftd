import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_common_tip_obstruction

Topic: fair_division   Node: 7dc04c63de25

Provenance: helper lemma. OP-4106, session 6 on subadditive_half_mms. Experiment 76702, state/campaigns/subadditive_half_mms/private.md. Compare arXiv:2612.31277 §4 and arXiv:2506.20317 Theorem 11.

For every positive natural n, on goods of type Option (Fin 3 × Fin n) there are three finite classes with monotone self-dual predicates, each with a winning subset disjoint from the other classes, and n pairwise disjoint tests. For every test and every pair of allocations in which the three predicates win on pairwise disjoint sets in each allocation, the two occupied unions have a common good in that test.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace MmsPrivate
open Finset

abbrev Star (n : ℕ) := Option (Fin 3 × Fin n)
variable {n : ℕ}
def leaf (i : Fin 3) (j : Fin n) : Star n := some (i,j)
def row (n : ℕ) (i : Fin 3) : Finset (Star n) := univ.image (leaf i)
def tipSupport (n : ℕ) (i : Fin 3) : Finset (Star n) := insert none (row n i)
def cut (j : Fin n) : Finset (Star n) := univ.image fun i => leaf i j
def tip (i : Fin 3) (S : Finset (Star n)) :=
  (none ∈ S ∧ ∃ j, leaf i j ∈ S) ∨ ∀ j, leaf i j ∈ S

lemma tip_dual (hn : 0 < n) (i : Fin 3) : mms_self_dual (tipSupport n i) (tip i) := by
  constructor
  · intro S T s
    rintro (⟨a,j,b⟩|h)
    · exact Or.inl ⟨s a,j,s b⟩
    exact Or.inr (fun j => s (h j))
  intro S
  have m (j : Fin n) : leaf i j ∈ tipSupport n i :=
    mem_insert_of_mem (mem_image_of_mem (leaf i) (mem_univ _))
  have yes : none ∈ tipSupport n i := mem_insert_self _ _
  have use := m ⟨0,hn⟩
  simp only [tip,mem_sdiff,m,yes,mem_insert_self,true_and]
  have nz : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  by_cases h : none ∈ S <;> simp [h] <;> grind

lemma two (A : Fin 3 → Finset (Star n)) (ok : ∀ i, tip i (A i))
    (dis : Pairwise fun i l => Disjoint (A i) (A l)) :
    ∃ i, ∀ l, l ≠ i → ∀ j, leaf l j ∈ A l := by
  by_cases h : ∃ i, none ∈ A i
  · obtain ⟨i,x⟩ := h
    exact ⟨i,fun l ne => (ok l).resolve_left fun u => disjoint_left.mp (dis ne) u.1 x⟩
  exact ⟨0,fun l _ => (ok l).resolve_left fun u => h ⟨l,u.1⟩⟩
end MmsPrivate

open MmsPrivate Finset

theorem mms_common_tip_obstruction (n : ℕ) (hn : 0 < n) :
    ∃ (C P : Fin 3 → Finset (Option (Fin 3 × Fin n)))
      (W : Fin 3 → Finset (Option (Fin 3 × Fin n)) → Prop)
      (D : Fin n → Finset (Option (Fin 3 × Fin n))),
      (∀ i, mms_self_dual (C i) (W i)) ∧
      (∀ i, P i ⊆ C i) ∧ (∀ i, W i (P i)) ∧
      (Pairwise fun i j => Disjoint (P i) (C j)) ∧
      (Pairwise fun i j => Disjoint (D i) (D j)) ∧
      ∀ (j : Fin n) (S T : Fin 3 → Finset (Option (Fin 3 × Fin n))),
        (∀ i, W i (S i) ∧ W i (T i)) →
        (Pairwise fun i l => Disjoint (S i) (S l)) →
        (Pairwise fun i l => Disjoint (T i) (T l)) →
        ¬ Disjoint ((Finset.univ.biUnion S) ∩ D j) (Finset.univ.biUnion T) := by
  refine ⟨tipSupport n,row n,tip,cut,tip_dual hn,fun i => subset_insert _ _,
    fun i => Or.inr (fun j => mem_image_of_mem _ (mem_univ j)),?_,?_,?_⟩
  · intro i l ne
    apply disjoint_left.mpr
    intro a x y
    obtain ⟨j,_,rfl⟩ := mem_image.mp x
    simpa [leaf,tipSupport,row,ne,ne.symm] using y
  · intro i l ne
    apply disjoint_left.mpr
    intro a x y
    obtain ⟨j,_,rfl⟩ := mem_image.mp x
    simpa [leaf,cut,ne,ne.symm] using y
  intro j S T w ds dt d
  obtain ⟨i,a⟩ := two S (fun l => (w l).1) ds
  obtain ⟨l,b⟩ := two T (fun l => (w l).2) dt
  have other : ∀ x y : Fin 3, ∃ u, u ≠ x ∧ u ≠ y := by decide
  obtain ⟨u,x,y⟩ := other i l
  have hit : leaf u j ∈ cut j := mem_image_of_mem (fun v => leaf v j) (mem_univ u)
  exact disjoint_left.mp d (mem_inter.mpr ⟨mem_biUnion.mpr ⟨u,mem_univ _,a u x j⟩,hit⟩)
    (mem_biUnion.mpr ⟨u,mem_univ _,b u y j⟩)
