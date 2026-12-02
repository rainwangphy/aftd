import AFTD.Prelude

/-!
# finite_equal_margins_permutation_through_entry

Topic: graphs   Node: 4fcd672cbd9c

Provenance: helper lemma. Independent routing argument for Conjecture 4.5 of arXiv:2611.06275, OP-1169.

A nonnegative integral square matrix with constant row and column sums admits a supported permutation using any specified positive entry.
-/

open Finset

theorem finite_equal_margins_permutation_through_entry {V : Type*} [Fintype V] [DecidableEq V]
    (s : ℕ) (M : V → V → ℕ) (row : ∀ i, ∑ j, M i j=s) (col : ∀ j, ∑ i, M i j=s)
    (u v : V) (uv : 0<M u v) :
    ∃ π : Equiv.Perm V, π u=v ∧ ∀ i, 0<M i (π i) := by
  classical
  induction s generalizing M with
  | zero =>
    have ub := single_le_sum (f:=M u) (fun i _ => Nat.zero_le _) (mem_univ v)
    rw [row] at ub; omega
  | succ s ih =>
    let f (i : V) := univ.filter fun j => 0<M i j
    have rows (i) : ∑ j∈f i, M i j=s+1 := by
      rw [←row i]; apply sum_subset (filter_subset _ _)
      intro j _ miss; simpa [f] using miss
    have hall (T : Finset V) : T.card≤(T.biUnion f).card := by
      have lhs : (∑ i∈T,∑ j∈f i,M i j)=T.card*(s+1) := by simp [rows]
      have rhs : (∑ i,∑ j∈T.biUnion f,M i j)=(T.biUnion f).card*(s+1) := by
        rw [sum_comm]; simp [col]
      have mul : T.card*(s+1)≤(T.biUnion f).card*(s+1) := by
        rw [←lhs,←rhs]
        calc
          _ ≤ ∑ i∈T,∑ j∈T.biUnion f,M i j := by
            apply sum_le_sum; intro i hi
            exact sum_le_sum_of_subset (subset_biUnion_of_mem f hi)
          _ ≤ _ := sum_le_univ_sum_of_nonneg (by simp)
      exact Nat.le_of_mul_le_mul_right mul (by omega)
    obtain ⟨g,gi,gm⟩ := (all_card_le_biUnion_card_iff_exists_injective f).mp hall
    let π := Equiv.ofBijective g ((Finite.injective_iff_bijective).mp gi)
    have pos (i) : 0<M i (π i) := (mem_filter.mp (gm i)).2
    by_cases hits : π u=v
    · exact ⟨π,hits,pos⟩
    let N (i j : V) := M i j-(if π i=j then 1 else 0)
    have split (i j : V) : N i j+(if π i=j then 1 else 0)=M i j := by
      by_cases eq : π i=j
      · have h := pos i; rw [eq] at h; simp [N,eq]; omega
      · simp [N,eq]
    have r (i) : ∑ j,N i j=s := by
      have z := sum_congr (s₁:=univ) rfl (fun j _ => split i j)
      rw [sum_add_distrib,row] at z
      simpa using z
    have c (j) : ∑ i,N i j=s := by
      have z := sum_congr (s₁:=univ) rfl (fun i _ => split i j)
      rw [sum_add_distrib,col] at z
      simp only [←Equiv.eq_symm_apply] at z
      simpa using z
    obtain ⟨ρ,hρ,hr⟩ := ih N r c (by simpa [N,hits] using uv)
    exact ⟨ρ,hρ,fun i => (hr i).trans_le (Nat.sub_le _ _)⟩
