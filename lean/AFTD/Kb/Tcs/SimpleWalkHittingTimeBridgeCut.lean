import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.SimpleWalkMeanHitDirichletRec

/-!
# simple_walk_hitting_time_bridge_cut

Topic: graphs   Node: cf4c0d2ec30c

Provenance: helper lemma. Bridge-cut identity for the random-walk hitting-time route toward OP-2435, arXiv:2611.34295.

In a connected finite graph, suppose the only edge crossing from a vertex set S to its complement joins u in S to v outside. The expected hitting time of v from u equals the sum of the degrees of all vertices in S.
-/

open Finset

private lemma hs_antisym_cut {V : Type*} [Fintype V] [DecidableEq V]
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

private lemma hs_laplacian_cut_flux {V : Type*} [Fintype V] [DecidableEq V]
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
    _ = ∑ x ∈ S, ∑ y ∈ Sᶜ, A x y := hs_antisym_cut S A hA
    _ = _ := by rfl

theorem simple_walk_hitting_time_bridge_cut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (u v : V)
    (hc : G.Connected) (hu : u ∈ S) (hv : v ∉ S) (huv : G.Adj u v)
    (hcut : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y → x = u ∧ y = v) :
    simple_walk_mean_hit G u v = ∑ x ∈ S, (G.degree x : ℚ) := by
  let H : V → ℚ := fun x => simple_walk_mean_hit G x v
  have hrec := simple_walk_mean_hit_dirichlet_rec G v hc
  have hflux : (∑ x ∈ S, ∑ y ∈ Sᶜ, if G.Adj x y then H x-H y else 0) = H u-H v := by
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single v]
      · simp [huv]
      · intro y hy hyv
        by_cases hxy : G.Adj u y
        · have hyv' := (hcut u hu y (Finset.mem_compl.mp hy) hxy).2
          exact False.elim (hyv hyv')
        · simp [hxy]
      · intro hvnot
        exact False.elim (hvnot (Finset.mem_compl.mpr hv))
    · intro x hx hxu
      apply Finset.sum_eq_zero
      intro y hy
      by_cases hxy : G.Adj x y
      · have hxu' := (hcut x hx y (Finset.mem_compl.mp hy) hxy).1
        exact False.elim (hxu hxu')
      · simp [hxy]
    · intro hunot
      exact False.elim (hunot hu)
  have hsum : (∑ x ∈ S, (G.degree x : ℚ)) =
      ∑ x ∈ S, ∑ y ∈ Sᶜ, if G.Adj x y then H x-H y else 0 := by
    calc
      _ = ∑ x ∈ S, ((G.degree x : ℚ)*H x-∑ y ∈ G.neighborFinset x, H y) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hxv : x ≠ v := by intro he; subst x; exact hv hx
        exact (hrec.2 x hxv).symm
      _ = _ := hs_laplacian_cut_flux G S H
  rw [hflux] at hsum
  have hvzero : H v = 0 := hrec.1
  rw [hvzero, sub_zero] at hsum
  exact hsum.symm
