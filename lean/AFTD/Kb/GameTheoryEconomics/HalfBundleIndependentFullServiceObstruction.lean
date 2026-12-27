import AFTD.Prelude

/-!
# half_bundle_independent_full_service_obstruction

Topic: fair_division   Node: f209f794e3ed

Provenance: original. Related work: OP-4146, the two exceptional menus reduction. Experiment 82796 tests independent draws. The source paper arXiv:2612.31277 gives a share guarantee.

On the goods Fin 3 there exist two request functions S,T indexed by Fin 4 with values in finite sets of goods, two natural-number functions u,v indexed by Fin 4 giving a separate threshold u(i) to each S(i) and v(j) to each T(j), and real vectors x and f on the goods. For every good e, 0 ≤ x(e) ≤ 1/2 and 0 ≤ f(e) ≤ 1, and both the sum of x and its dot product with f are one. For every e, summing 1/4 over indices i with e in S(i) gives at most 1/4, and the same holds for T. For every i and all sets A,B covering S(i), at least one of the two cardinalities |A|,|B| is at least u(i). Separately for every j and all A,B covering T(j), at least one cardinality is at least v(j). For every i,j there exist disjoint A contained in S(i) and B contained in T(j) with |A| ≥ u(i) and |B| ≥ v(j). Nevertheless, for all arrays A(i,j),B(i,j) of sets of goods, even without containment, and all optional goods y(i,j), if the grants at each pair are disjoint, have cardinalities at least u(i),v(j) respectively, and no good in their union is the optional selection, the sum of the sixteen selected prices f(y(i,j)), counting absent selections as zero, divided by sixteen plus one sixth is strictly below the dot product of x and f.
-/

open scoped Classical
set_option maxHeartbeats 2400000
open Finset
set_option maxHeartbeats 1100000

theorem half_bundle_independent_full_service_obstruction :
    ∃ (S T : Fin 4 → Finset (Fin 3)) (u v : Fin 4 → ℕ) (x f : Fin 3 → ℝ),
      (∀ e, 0 ≤ x e ∧ x e ≤ 1/2 ∧ 0 ≤ f e ∧ f e ≤ 1) ∧
      (∑ e, x e) = 1 ∧ (∑ e, x e * f e) = 1 ∧
      (∀ e, (∑ i, if e ∈ S i then (1/4 : ℝ) else 0) ≤ 1/4) ∧
      (∀ e, (∑ i, if e ∈ T i then (1/4 : ℝ) else 0) ≤ 1/4) ∧
      (∀ i (A B : Finset (Fin 3)), S i ⊆ A ∪ B → u i ≤ A.card ∨ u i ≤ B.card) ∧
      (∀ j (A B : Finset (Fin 3)), T j ⊆ A ∪ B → v j ≤ A.card ∨ v j ≤ B.card) ∧
      (∀ i j, ∃ A ⊆ S i, ∃ B ⊆ T j, Disjoint A B ∧ u i ≤ A.card ∧ v j ≤ B.card) ∧
      ∀ (A B : Fin 4 → Fin 4 → Finset (Fin 3)) (y : Fin 4 → Fin 4 → Option (Fin 3)),
        (∀ i j, Disjoint (A i j) (B i j)) →
        (∀ i j, u i ≤ (A i j).card ∧ v j ≤ (B i j).card) →
        (∀ i j e, e ∈ A i j ∪ B i j → y i j ≠ some e) →
        (∑ i, ∑ j, (y i j).elim 0 f) / 16 + (1/6 : ℝ) < ∑ e, x e * f e := by
  let S : Fin 4 → Finset (Fin 3) := ![{0}, {1}, {2}, ∅]
  let T : Fin 4 → Finset (Fin 3) := ![univ, ∅, ∅, ∅]
  let u : Fin 4 → ℕ := ![1, 1, 1, 0]
  let v : Fin 4 → ℕ := ![2, 0, 0, 0]
  let f : Fin 3 → ℝ := ![0, 1, 1]
  let x : Fin 3 → ℝ := ![0, 1/2, 1/2]
  have hf (e) : 0 ≤ x e ∧ x e ≤ 1/2 ∧ 0 ≤ f e ∧ f e ≤ 1 := by
    fin_cases e <;> norm_num [x,f]
  have he : ∑ e, x e * f e = 1 := by norm_num [Fin.sum_univ_succ,x,f]
  refine ⟨S,T,u,v,x,f,hf,by norm_num [Fin.sum_univ_succ,x],he,?_,?_,?_,?_,?_,?_⟩
  · intro e
    fin_cases e <;> norm_num [Fin.sum_univ_succ,S,Fin.ext_iff]
  · intro e
    norm_num [Fin.sum_univ_succ,T]
  · intro i A B h
    have ht : (S i).card = u i := by fin_cases i <;> simp [S,u]
    have hi : u i ≤ 1 := by fin_cases i <;> simp [u]
    have hh := (card_le_card h).trans (card_union_le A B)
    omega
  · intro j A B h
    have ht : v j = 0 ∨ ((T j).card = 3 ∧ v j = 2) := by
      fin_cases j <;> simp [T,v]
    have hh := (card_le_card h).trans (card_union_le A B)
    omega
  · intro i j
    refine ⟨S i, Subset.refl _, T j \ S i, sdiff_subset, disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 hx), ?_, ?_⟩
    · fin_cases i <;> simp [S,u]
    fin_cases i <;> fin_cases j <;> decide
  intro A B y hd hu hy
  have hbound (i j) : (y i j).elim 0 f ≤ if i ≠ 3 ∧ j = 0 then (0:ℝ) else 1 := by
    split
    · rename_i h
      obtain ⟨hi,hj⟩ := h
      subst j
      have h1 : u i = 1 := by fin_cases i <;> simp [u] at hi ⊢
      have h2 : v 0 = 2 := rfl
      have h3 : A i 0 ∪ B i 0 = univ := by
        apply eq_univ_of_card
        rw [card_union_of_disjoint (hd i 0)]
        have hh := hu i 0
        have hm := card_le_univ (A i 0 ∪ B i 0)
        rw [card_union_of_disjoint (hd i 0)] at hm
        simp only [Fintype.card_fin]
        simp only [Fintype.card_fin] at hm
        omega
      cases he' : y i 0 with
      | none => exact le_rfl
      | some e => exact (hy i 0 e (by rw [h3]; exact mem_univ _) he').elim
    cases y i j with
    | none => exact zero_le_one
    | some e => exact (hf e).2.2.2
  have h := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => hbound i j))
  have hr : (∑ i : Fin 4, ∑ j : Fin 4, if i ≠ 3 ∧ j = 0 then (0:ℝ) else 1) = 13 := by
    have hh : (∑ i : Fin 4, ∑ j : Fin 4, if i ≠ 3 ∧ j = 0 then (0:ℕ) else 1) = 13 := by decide
    exact_mod_cast hh
  linarith only [h,he,hr]
