import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsMarkedPairEdgeBound
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_seven_movable_pairs

Topic: fair_division   Node: 9c715d74adf5

Provenance: helper lemma. OP-4106, IN-2838, session 1 of subadditive_half_mms_five. Compare arXiv:2502.05141 Lemma 3 and arXiv:2612.31277 §4. A supply of pairs for label-dependent tests, without the additional requirement to avoid an occupied pool.

Two rows have five pairwise disjoint classes each with monotone self-dual rules. Take any three lists of five internally disjoint marks each. There are at least seven pairs of labels from the two rows such that for every list at least two different marks can each be avoided by disjoint winning subsets of the chosen classes. The winning subsets may depend on the list and the mark.
-/

namespace MmsMarkedPool
open Finset
variable {α : Type} [DecidableEq α]

def Can (A B : Fin 5 → Finset α) (X Y : Fin 5 → Finset α → Prop)
    (D : Fin 5 → Finset α) (i j : Fin 5) : Prop :=
  ∃ a b, a ≠ b ∧
    ∀ k, k = a ∨ k = b → ∃ S T, S ⊆ A i ∧ T ⊆ B j ∧ X i S ∧ Y j T ∧
        Disjoint S T ∧ Disjoint S (D k) ∧ Disjoint T (D k)

theorem six {A B D : Fin 5 → Finset α} {X Y : Fin 5 → Finset α → Prop}
    (a : Pairwise fun i j => Disjoint (A i) (A j))
    (b : Pairwise fun i j => Disjoint (B i) (B j))
    (d : Pairwise fun i j => Disjoint (D i) (D j))
    (c : ∀ i, mms_self_dual (A i) (X i)) (e : ∀ j, mms_self_dual (B j) (Y j)) :
    ∃ s : Fin 5 → Finset (Fin 5), (∑ i, (s i).card) ≤ 6 ∧
      ∀ i j, j ∉ s i → Can A B X Y D i j := by
  classical
  let s (i) := univ.filter fun j => ¬ Can A B X Y D i j
  refine ⟨s,?_,by simp [s]⟩
  suffices h : 3 * (∑ i, (s i).card) ≤ 2 * (Fintype.card (Fin 5) + Fintype.card (Fin 5)) by
    simp only [Fintype.card_fin] at h
    omega
  apply mms_marked_pair_edge_bound A B D X Y s a b d c e
  intro i j ij
  let H := fun k => ∃ S T, S ⊆ A i ∧ T ⊆ B j ∧ X i S ∧ Y j T ∧
        Disjoint S T ∧ Disjoint S (D k) ∧ Disjoint T (D k)
  have loc {k S T} (x : X i S) (y : Y j T) (st : Disjoint S T)
      (sd : Disjoint S (D k)) (td : Disjoint T (D k)) : H k :=
    ⟨_,_,inter_subset_left,inter_subset_left,(mms_self_dual_local (c i) _).mpr x,
      (mms_self_dual_local (e j) _).mpr y,st.mono inter_subset_right inter_subset_right,
      sd.mono_left inter_subset_right,td.mono_left inter_subset_right⟩
  by_cases h : ∃ k, H k
  · obtain ⟨m,w⟩ := h
    refine ⟨m,?_⟩
    intro k ne S T x y st sd td
    apply (mem_filter.mp ij).2
    exact ⟨k,m,ne,fun l v => by
      rcases v with rfl|rfl
      · exact loc x y st sd td
      · exact w⟩
  exact ⟨0,fun k _ _ _ x y st sd td => h ⟨k,loc x y st sd td⟩⟩
end MmsMarkedPool

open MmsMarkedPool Finset

theorem mms_seven_movable_pairs {α : Type} [DecidableEq α]
    {A B : Fin 5 → Finset α} {X Y : Fin 5 → Finset α → Prop}
    {C : Fin 3 → Fin 5 → Finset α}
    (a : Pairwise fun i j => Disjoint (A i) (A j))
    (b : Pairwise fun i j => Disjoint (B i) (B j))
    (d : ∀ k, Pairwise fun i j => Disjoint (C k i) (C k j))
    (c : ∀ i, mms_self_dual (A i) (X i)) (e : ∀ j, mms_self_dual (B j) (Y j)) :
    ∃ t : Fin 5 → Finset (Fin 5), 7 ≤ (∑ i, (t i).card) ∧
      ∀ i, ∀ j ∈ t i, ∀ k, Can A B X Y (C k) i j := by
  classical
  choose s h g using fun k => six a b (d k) c e
  let t (i) := univ \ (s 0 i ∪ (s 1 i ∪ s 2 i))
  refine ⟨t,?_,?_⟩
  · have p : ∑ _i : Fin 5, (5 : ℕ) ≤
        ∑ i, ((t i).card + (s 0 i).card + (s 1 i).card + (s 2 i).card) := by
      apply sum_le_sum
      intro i _
      have w := card_union_le (s 0 i) (s 1 i ∪ s 2 i)
      have u := card_union_le (s 1 i) (s 2 i)
      simp only [t,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      omega
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_add_distrib] at p
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    omega
  · intro i j ij k
    have u := (mem_sdiff.mp ij).2
    simp only [mem_union,not_or] at u
    apply g k i j
    fin_cases k
    · exact u.1
    · exact u.2.1
    · exact u.2.2
