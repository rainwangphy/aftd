import AFTD.Prelude

/-!
# lollipop_edge_density_parameter

Topic: graphs   Node: 8826d194ea92

Provenance: helper lemma. Directed hitting times and distance layers for OP-2435, arXiv:2611.34295, section 3.

For every feasible connected-graph edge count there is a clique order p between 1 and n with binom(p,2)+n−p≤m≤binom(p,2)+n. Choose the largest order with feasible lollipop edge count.
-/

open Finset

theorem lollipop_edge_density_parameter (n m : ℕ) (hn : 1 ≤ n) (hlo : n ≤ m+1) (hhi : m ≤ n.choose 2) :
    ∃ p, 1 ≤ p ∧ p ≤ n ∧ p.choose 2+(n-p) ≤ m ∧ m ≤ p.choose 2+n := by
  let S := (Finset.Icc 1 n).filter fun p => p.choose 2+(n-p) ≤ m
  have h1 : 1 ∈ S := by simp [S,hn]; omega
  let p := S.max' ⟨1,h1⟩
  have hmem : p ∈ S := Finset.max'_mem _ _
  obtain ⟨hi,hl⟩ := mem_filter.mp hmem
  obtain ⟨hp,hpn⟩ := mem_Icc.mp hi
  refine ⟨p,hp,hpn,hl,?_⟩
  by_cases he : p=n
  · rw [he]; omega
  · have hnmem : p+1 ∉ S := fun h => by have hle : p+1 ≤ p := Finset.le_max' _ _ h; omega
    have hnot : ¬ ((p+1).choose 2+(n-(p+1)) ≤ m) :=
      fun h => hnmem (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h⟩)
    rw [Nat.choose_succ_succ, Nat.choose_one_right] at hnot
    change ¬ (p + p.choose 2 + (n-(p+1)) ≤ m) at hnot
    have hsub := Nat.sub_add_cancel (show p+1 ≤ n by omega)
    omega
