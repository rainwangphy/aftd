import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkMeanHitNonnegative
import AFTD.Kb.Tcs.SimpleWalkMeanHitDirichletRec
import AFTD.Kb.Tcs.SimpleWalkMeanHit

/-!
# simple_walk_mean_hit_edge_drop_le

Topic: graphs   Node: cbaf09aa729b

Provenance: helper lemma. Directed hitting-time analysis for OP-2435, arXiv:2611.34295.

The drop in the hitting time to a fixed target across an edge is at most twice the number of edges.
-/

open Finset

private lemma hitBound_antisym_cut {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (A : V → V → ℚ) (hA : ∀ x y, A x y = -A y x) :
    (∑ x ∈ S, ∑ y : V, A x y) = ∑ x ∈ S, ∑ y ∈ Sᶜ, A x y := by
  have hz : (∑ x ∈ S, ∑ y ∈ S, A x y) = 0 := by
    have hswap : (∑ x ∈ S, ∑ y ∈ S, A x y) =
        -(∑ x ∈ S, ∑ y ∈ S, A x y) := by
      calc
        _ = ∑ y ∈ S, ∑ x ∈ S, A x y := Finset.sum_comm
        _ = ∑ y ∈ S, ∑ x ∈ S, -A y x := by
          apply Finset.sum_congr rfl
          intro y hy
          apply Finset.sum_congr rfl
          intro x hx
          exact hA x y
        _ = _ := by simp only [Finset.sum_neg_distrib]
    linarith
  calc
    _ = ∑ x ∈ S, ((∑ y ∈ S, A x y)+(∑ y ∈ Sᶜ, A x y)) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact (S.sum_add_sum_compl (A x)).symm
    _ = _ := by rw [Finset.sum_add_distrib, hz, zero_add]

private lemma hitBound_laplacian_cut_flux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (h : V → ℚ) :
    (∑ x ∈ S, ((G.degree x : ℚ)*h x - ∑ y ∈ G.neighborFinset x, h y)) =
      ∑ x ∈ S, ∑ y ∈ Sᶜ, if G.Adj x y then h x-h y else 0 := by
  let A (x y : V) : ℚ := if G.Adj x y then h x-h y else 0
  have hA : ∀ x y, A x y = -A y x := by
    intro x y
    dsimp [A]
    by_cases hxy : G.Adj x y
    · have hyx : G.Adj y x := hxy.symm
      simp [hxy,hyx]
    · have hyx : ¬G.Adj y x := fun h' => hxy h'.symm
      simp [hxy,hyx]
  have hrow (x : V) : (G.degree x : ℚ)*h x - ∑ y ∈ G.neighborFinset x, h y =
      ∑ y : V, A x y := by
    dsimp [A]
    rw [G.degree_eq_sum_if_adj, Finset.sum_mul, G.neighborFinset_eq_filter,
      Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y hy
    by_cases hxy : G.Adj x y <;> simp [hxy]
  calc
    _ = ∑ x ∈ S, ∑ y : V, A x y := by simp_rw [hrow]
    _ = ∑ x ∈ S, ∑ y ∈ Sᶜ, A x y := hitBound_antisym_cut S A hA
    _ = _ := by rfl

theorem simple_walk_mean_hit_edge_drop_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (t x y : V) (hxy : G.Adj x y) :
    simple_walk_mean_hit G x t - simple_walk_mean_hit G y t ≤ 2*(G.edgeFinset.card : ℚ) := by
  classical
  let H := fun v => simple_walk_mean_hit G v t
  change H x - H y ≤ _
  by_cases hle : H x ≤ H y
  · exact (sub_nonpos.mpr hle).trans (by positivity)
  have hylt : H y < H x := lt_of_not_ge hle
  let S := univ.filter fun v => H x ≤ H v
  have hx : x ∈ S := by simp [S]
  have hy : y ∈ Sᶜ := Finset.mem_compl.mpr (by simpa [S] using hylt.not_ge)
  have hrec := simple_walk_mean_hit_dirichlet_rec G t hc
  have hpos : 0 < H x := lt_of_le_of_lt (simple_walk_mean_hit_nonnegative G hc y t) hylt
  have ht : t ∉ S := by simp [S,H,hrec.1,hpos.not_ge]
  let A := fun v w => if G.Adj v w then H v-H w else 0
  have hnon (v) (hv : v ∈ S) (w) (hw : w ∈ Sᶜ) : 0 ≤ A v w := by
    have h₁ : H x ≤ H v := (mem_filter.mp hv).2
    have h₂ : H w < H x := lt_of_not_ge (fun h => (mem_compl.mp hw) (mem_filter.mpr ⟨mem_univ _,h⟩))
    dsimp only [A]; split_ifs <;> linarith only [h₁,h₂]
  have hcut : (∑ v ∈ S, (G.degree v : ℚ)) = ∑ v ∈ S, ∑ w ∈ Sᶜ, A v w := by
    calc
      _ = ∑ v ∈ S, ((G.degree v : ℚ)*H v-∑ w ∈ G.neighborFinset v, H w) := by
        apply Finset.sum_congr rfl
        intro v hv
        exact (hrec.2 v (fun he => ht (he ▸ hv))).symm
      _ = _ := hitBound_laplacian_cut_flux G S H
  have htotal : (∑ v : V, (G.degree v : ℚ)) = 2*(G.edgeFinset.card : ℚ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  calc
    H x-H y = A x y := by simp [A,hxy]
    _ ≤ ∑ w ∈ Sᶜ, A x w := Finset.single_le_sum (fun w hw => hnon x hx w hw) hy
    _ ≤ ∑ v ∈ S, ∑ w ∈ Sᶜ, A v w :=
      Finset.single_le_sum (fun v hv => Finset.sum_nonneg (hnon v hv)) hx
    _ = _ := hcut.symm
    _ ≤ ∑ v : V, (G.degree v : ℚ) := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ S) (by intros; positivity)
    _ = _ := htotal
