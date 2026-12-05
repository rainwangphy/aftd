import AFTD.Prelude

/-!
# graph_dense_vertex_set_has_diameter_two_majority

Topic: graphs   Node: c64a62b98ffa

Provenance: helper lemma. Near-extremal graph structure for OP-2435, arXiv:2611.34295, section 3, and the fixed-size distance comparison in https://arxiv.org/html/2411.13439v1, section 4.

A vertex set C missing M ordered off-diagonal edges has a subset of pairwise graph distance at most two after removing at most 2(M+|C|)/|C| vertices when C is nonempty. Any two retained vertices have a common neighbor in C.
-/

open Finset

theorem graph_dense_vertex_set_has_diameter_two_majority {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    ∃ B ⊆ C, C.card*B.card ≤ 2*((∑ x∈C,∑ y∈C,if x≠y ∧ ¬G.Adj x y then 1 else 0)+C.card) ∧
      ∀ x∈C\B, ∀ y∈C\B, G.dist x y ≤ 2 := by
  classical
  let A := fun x y : V => if ¬G.Adj x y then (1:ℕ) else 0
  let N := fun x => ∑ y∈C,A x y
  let B := C.filter fun x => C.card ≤ 2*N x
  have hBC : B ⊆ C := filter_subset _ _
  have term (x y : V) : A x y=(if x≠y ∧ ¬G.Adj x y then 1 else 0)+(if y=x then 1 else 0) := by
    by_cases he : y=x
    · subst y; simp [A]
    · by_cases h : G.Adj x y <;> simp [A,h,he,Ne.symm he]
  have hN (x : V) (hx : x∈C) : N x=(∑ y∈C, if x≠y ∧ ¬G.Adj x y then 1 else 0)+1 := by
    simp only [N,term,sum_add_distrib,Finset.sum_ite_eq',hx,if_true]
  have hb := sum_le_sum (s := B) (fun x hx => (mem_filter.mp hx).2)
  have hsub := sum_le_sum_of_subset_of_nonneg (f := N) hBC (by intros; omega)
  have htot := sum_congr (show C=C from rfl) hN
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,← Finset.mul_sum] at hb
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at htot
  refine ⟨B,hBC,?_,?_⟩
  · calc
      C.card*B.card = B.card*C.card := Nat.mul_comm _ _
      _ ≤ 2*(∑ x∈B,N x) := hb
      _ ≤ 2*(∑ x∈C,N x) := Nat.mul_le_mul_left 2 hsub
      _ = _ := congrArg (fun z : ℕ => 2*z) htot
  intro x hx y hy
  have tx := mem_sdiff.mp hx
  have ty := mem_sdiff.mp hy
  have hx' : 2*N x < C.card := by
    by_contra! h
    exact tx.2 (mem_filter.mpr ⟨tx.1,h⟩)
  have hy' : 2*N y < C.card := by
    by_contra! h
    exact ty.2 (mem_filter.mpr ⟨ty.1,h⟩)
  have common : ∃ z∈C,G.Adj x z ∧ G.Adj y z := by
    by_contra! hn
    have hrow (z : V) (hz : z∈C) : 1 ≤ A x z+A y z := by
      by_cases ha : G.Adj x z
      · have hb := hn z hz ha; simp [A,ha,hb]
      · simp [A,ha]
    have hh := sum_le_sum (s := C) hrow
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,sum_add_distrib] at hh
    change C.card ≤ N x+N y at hh
    omega
  obtain ⟨z,_,hxz,hyz⟩ := common
  exact G.dist_le (SimpleGraph.Walk.cons hxz (SimpleGraph.Walk.cons hyz.symm SimpleGraph.Walk.nil))
