import AFTD.Prelude
import AFTD.Kb.Tcs.TreeHittingTimeIndex

/-!
# tree_hitting_time_index_distance_sum

Topic: graphs   Node: d0520ce52ecb

Provenance: helper lemma. Independent proof for the path-maximality problem OP-2436. Prior complete tree extremality result is Theorem 3 of https://doi.org/10.5281/zenodo.24574394 .

Twice the tree hitting-time index formula equals the order minus one times the total transmission plus the ordered sum of all absolute transmission differences.
-/

namespace TreeIndexDistance

private theorem double_sum {V : Type*} [Fintype V] (f : Sym2 V → ℤ)
    (hd : ∀ v, f s(v,v) = 0) : 2*(∑ e, f e) = ∑ u : V, ∑ v : V, f s(u,v) := by
  classical
  let q : V × V → Sym2 V := fun z => s(z.1,z.2)
  have fiber (e : Sym2 V) :
      2*f e = ∑ t ∈ (Finset.univ : Finset (V × V)).filter (fun t => q t = e), f (q t) := by
    induction e using Sym2.ind with
    | h a b =>
      have hs : (Finset.univ : Finset (V×V)).filter (fun t => q t = s(a,b)) = {(a,b),(b,a)} := by
        ext ⟨i,j⟩
        simp [q,Sym2.eq_iff,Prod.ext_iff]
      rw [hs]
      by_cases hab : a=b
      · subst b; simp [q,hd]
      · simp [q,hab,Ne.symm hab,Sym2.eq_swap,two_mul]
  rw [Finset.mul_sum]
  simp_rw [fiber]
  rw [Finset.sum_fiberwise_eq_sum_filter]
  simp [q,Fintype.sum_prod_type]

end TreeIndexDistance

theorem tree_hitting_time_index_distance_sum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    let tr (v : V) := ∑ u : V, (G.dist u v : ℤ)
    2*tree_hitting_time_index G =
      ((Fintype.card V:ℤ)-1)*(∑ u, tr u) + ∑ u : V, ∑ v : V, |tr u-tr v| := by
  classical
  let n : ℤ := Fintype.card V
  let tr (v : V) := ∑ u : V, (G.dist u v : ℤ)
  let H (u v : V) := (n-1)*(G.dist u v : ℤ) + (tr v-tr u)
  let f : Sym2 V → ℤ := Sym2.lift ⟨fun u v => max (H u v) (H v u), fun _ _ => max_comm _ _⟩
  have defn : tree_hitting_time_index G = ∑ e, f e := by
    unfold tree_hitting_time_index
    simp only [Finset.sum_sub_distrib]
    rfl
  have eval (u v : V) : f s(u,v) = (n-1)*(G.dist u v : ℤ) + |tr u-tr v| := by
    simp only [f,Sym2.lift_mk,H]
    rw [G.dist_comm (v := v) (u := u)]
    rcases le_total (tr u) (tr v) with h | h
    · rw [abs_of_nonpos (by omega),max_eq_left (by omega)]; ring
    · rw [abs_of_nonneg (by omega),max_eq_right (by omega)] <;> ring
  have hd (u : V) : f s(u,u)=0 := by simp [eval]
  change 2*tree_hitting_time_index G = (n-1)*(∑ u, tr u) + _
  rw [defn,TreeIndexDistance.double_sum f hd]
  simp_rw [eval]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  congr 2
  exact Finset.sum_comm
