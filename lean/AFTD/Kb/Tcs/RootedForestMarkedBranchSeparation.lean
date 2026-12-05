import AFTD.Prelude

/-!
# rooted_forest_marked_branch_separation

Topic: graphs   Node: 66016c5f7fd0

Provenance: helper lemma. Auxiliary observable and obstruction analysis for OP-2803. For rooted branch polynomials, arXiv:2302.08394v3, Theorem 9 and Proposition 11.

Suppose Q_i are distinct prime branch factors over a field, none divides the edge variable, and each marked response D_i has smaller degree than Q_i. If the root term times the full product plus the sum of X times each D_i times the other factors vanishes, the root term and every D_i vanish.
-/

open Finset Polynomial

/- Distinct branch types enter separately after removing the common factors from
repeated copies. A marked response strictly below the incoming branch degree cannot
be hidden by responses from other types. -/

open Finset SimpleGraph in
theorem rooted_forest_marked_branch_separation {F I : Type*} [Field F] [DecidableEq I]
    (s : Finset I) (Q D : I → F[X]) (c : F[X])
    (hprime : ∀ i ∈ s, Prime (Q i))
    (hdist : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Q i ∣ Q j)
    (hX : ∀ i ∈ s, ¬ Q i ∣ X)
    (hdeg : ∀ i ∈ s, (D i).natDegree < (Q i).natDegree)
    (h : c * (∏ i ∈ s, Q i) +
      ∑ i ∈ s, (X * D i) * ∏ j ∈ s.erase i, Q j = 0) :
    c = 0 ∧ ∀ i ∈ s, D i = 0 := by
  classical
  let R : I → F[X] := fun i => (X * D i) * ∏ j ∈ s.erase i, Q j
  have hd (i : I) (hi : i ∈ s) : D i = 0 := by
    have hrest : Q i ∣ ∑ j ∈ s.erase i, R j := by
      apply dvd_sum
      intro j hj
      exact dvd_mul_of_dvd_right (dvd_prod_of_mem Q (mem_erase.mpr
        ⟨(ne_of_mem_erase hj).symm, hi⟩)) _
    have hbase : Q i ∣ c * (∏ j ∈ s, Q j) :=
      dvd_mul_of_dvd_right (dvd_prod_of_mem Q hi) _
    have hall : Q i ∣ c * (∏ j ∈ s, Q j) + ∑ j ∈ s, R j := h ▸ dvd_zero _
    have hr : Q i ∣ R i := by
      have hs := (dvd_add_right hbase).mp hall
      rw [← add_sum_erase _ _ hi] at hs
      exact (dvd_add_left hrest).mp hs
    have notprod : ¬ Q i ∣ ∏ j ∈ s.erase i, Q j := by
      intro hp
      obtain ⟨j,hj,hij⟩ := (hprime i hi).exists_mem_finset_dvd hp
      exact hdist i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm hij
    have hxd := ((hprime i hi).dvd_mul.mp hr).resolve_right notprod
    have hdi := ((hprime i hi).dvd_mul.mp hxd).resolve_left (hX i hi)
    by_contra hn
    exact (not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdi hn)) (hdeg i hi)
  refine ⟨?_,hd⟩
  have hz : (∑ i ∈ s, (X * D i) * ∏ j ∈ s.erase i, Q j) = 0 :=
    sum_eq_zero fun i hi => by rw [hd i hi]; simp
  rw [hz,add_zero] at h
  exact (mul_eq_zero.mp h).resolve_right (prod_ne_zero_iff.mpr fun i hi => (hprime i hi).ne_zero)
