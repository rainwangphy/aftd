import AFTD.Prelude

/-!
# cake_adjacent_uniform_compensation

Topic: fair_division   Node: 217d83b7f672

Provenance: helper lemma. Helper for bounded_envy_free_two_intervals. Apply the alias method from A Linear Algorithm for Generating Random Numbers with a Given Distribution, IEEE Transactions on Software Engineering 17 (1991), 972–975, to residual intervals with a common valuation. Experiment 74030.

Let α be a finite type with decidable equality, x nonnegative real amounts indexed by α, and t a nonnegative real with sum x = card α times t. There exist f from α to α and amounts y between zero and t such that for every j the amount x j equals y j plus the sum of t - y i over all i satisfying f i = j. Thus each recipient can take y i adjacent to its primary and the balance from a single supply.
-/

namespace CakeAdjacent
open Finset

lemma fill {α : Type} [DecidableEq α] (t : ℝ) (ht : 0 ≤ t)
    (s : Finset α) (x : α → ℝ) (hn : ∀ j ∈ s, 0 ≤ x j)
    (hs : ∑ j ∈ s, x j = (s.card:ℝ)*t) :
    ∃ (f : α → α) (y : α → ℝ), (∀ i ∈ s, f i ∈ s ∧ 0 ≤ y i ∧ y i ≤ t) ∧
    ∀ j ∈ s, x j = y j + ∑ i ∈ s, if f i = j then t-y i else 0 := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    by_cases eq : ∀ i ∈ s, x i=t
    · refine ⟨id,fun _ => t,fun i hi => ⟨hi,ht,le_rfl⟩,?_⟩
      intro j hj
      simp [eq j hj]
    have someLow : ∃ i ∈ s, x i < t := by
      by_contra! he
      apply eq
      have h : ∑ i ∈ s, (x i-t) = 0 := by rw [sum_sub_distrib,hs,sum_const,nsmul_eq_mul,sub_self]
      exact fun i hi => sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
        (fun j hj => sub_nonneg.mpr (he j hj))).mp h i hi)
    have someHigh : ∃ i ∈ s, t < x i := by
      by_contra! he
      apply eq
      have h : ∑ i ∈ s, (t-x i) = 0 := by rw [sum_sub_distrib,hs,sum_const,nsmul_eq_mul,sub_self]
      exact fun i hi => (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
        (fun j hj => sub_nonneg.mpr (he j hj))).mp h i hi)).symm
    obtain ⟨a,ha,la⟩ := someLow
    obtain ⟨b,hb,lb⟩ := someHigh
    have ne : b ≠ a := by intro h; subst b; linarith
    have hb' := mem_erase.mpr ⟨ne,hb⟩
    let z (j : α) := x j - if b=j then t-x a else 0
    have pos : ∀ j ∈ s.erase a, 0 ≤ z j := by
      intro j hj
      unfold z
      split
      · rename_i h
        rw [←h]
        linarith [hn a ha]
      simpa using hn j (mem_of_mem_erase hj)
    have tot : ∑ j ∈ s.erase a, z j = ((s.erase a).card:ℝ)*t := by
      have h : ((s.erase a).card:ℝ)+1 = s.card := by exact_mod_cast card_erase_add_one ha
      have u : (∑ j ∈ s.erase a, x j) + x a = (s.card:ℝ)*t := (sum_erase_add _ _ ha).trans hs
      simp only [z,sum_sub_distrib,sum_ite_eq,if_pos hb']
      linarith [congrArg (fun a : ℝ => a*t) h]
    obtain ⟨f,y,fy,hy⟩ := ih (s.erase a) (erase_ssubset ha) z pos tot
    let F (i : α) := if i=a then b else f i
    let Y (i : α) := if i=a then x a else y i
    refine ⟨F,Y,?_,?_⟩
    · intro i hi
      by_cases e : i=a
      · simp [F,Y,e,hb,hn a ha,la.le]
      obtain ⟨g,p,q⟩ := fy i (mem_erase.mpr ⟨e,hi⟩)
      simpa only [F,Y,if_neg e] using And.intro (mem_of_mem_erase g) (And.intro p q)
    intro j hj
    have h : (∑ i ∈ s.erase a, if F i = j then t-Y i else 0) =
        ∑ i ∈ s.erase a, if f i = j then t-y i else 0 := by
      apply sum_congr rfl
      intro i hi
      simp [F,Y,(mem_erase.mp hi).1]
    rw [←sum_erase_add _ _ ha,h]
    by_cases e : j=a
    · subst j
      have zero : (∑ i ∈ s.erase a, if f i = a then t-y i else 0) = 0 := by
        apply sum_eq_zero
        intro i hi
        rw [if_neg (mem_erase.mp (fy i hi).1).1]
      simp [F,Y,zero,ne]
    have g := hy j (mem_erase.mpr ⟨e,hj⟩)
    simp only [F,Y,if_neg e,if_true]
    unfold z at g
    linarith only [g]
end CakeAdjacent

theorem cake_adjacent_uniform_compensation {α : Type} [Fintype α] [DecidableEq α]
    (x : α → ℝ) (hn : ∀ i, 0 ≤ x i) (t : ℝ) (ht : 0 ≤ t)
    (hs : ∑ i, x i = (Fintype.card α : ℝ)*t) :
    ∃ (f : α → α) (y : α → ℝ), (∀ i, 0 ≤ y i ∧ y i ≤ t) ∧
      ∀ j, x j = y j + ∑ i, if f i = j then t-y i else 0 := by
  obtain ⟨f,y,h,u⟩ := CakeAdjacent.fill t ht Finset.univ x (fun i _ => hn i) (by simpa using hs)
  exact ⟨f,y,fun i => (h i (Finset.mem_univ _)).2,fun j => u j (Finset.mem_univ _)⟩
