import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkMeanHit

/-!
# simple_walk_mean_hit_iso

Topic: graphs   Node: eedf1a511355

Provenance: helper lemma. step towards lollipop_maximizes_hitting_time_index

If e : G ≃g G' is an isomorphism of finite simple graphs then for all vertices u, t of G, simple_walk_mean_hit G u t = simple_walk_mean_hit G' (e u) (e t).
-/

open Matrix Finset

/-- An isomorphism of finite simple graphs preserves mean hitting times, pointwise. -/
theorem simple_walk_mean_hit_iso {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (G' : SimpleGraph W) (e : G ≃g G') (u t : V) :
    simple_walk_mean_hit G u t = simple_walk_mean_hit G' (e u) (e t) := by
  classical
  let M : Matrix V V ℚ := fun i j =>
    if i = t then (if i = j then 1 else 0)
    else if i = j then (G.degree i : ℚ) else if G.Adj i j then -1 else 0
  let M' : Matrix W W ℚ := fun i j =>
    if i = e t then (if i = j then 1 else 0)
    else if i = j then (G'.degree i : ℚ) else if G'.Adj i j then -1 else 0
  let d : V → ℚ := fun i => if i = t then 0 else (G.degree i : ℚ)
  let d' : W → ℚ := fun i => if i = e t then 0 else (G'.degree i : ℚ)
  have hdeg (x : V) : G'.degree (e x) = G.degree x := by
    calc
      _ = Fintype.card (G'.neighborSet (e x)) := (G'.card_neighborSet_eq_degree (e x)).symm
      _ = Fintype.card (G.neighborSet x) := (Fintype.card_congr (e.mapNeighborSet x)).symm
      _ = _ := G.card_neighborSet_eq_degree x
  have hM : M' = Matrix.reindex e.toEquiv e.toEquiv M := by
    ext a b
    obtain ⟨x,rfl⟩ := e.toEquiv.surjective a
    obtain ⟨y,rfl⟩ := e.toEquiv.surjective b
    change M' (e x) (e y) = M (e.symm (e x)) (e.symm (e y))
    simp [M, M', hdeg, e.injective.eq_iff, e.map_rel_iff]
  have hd (x : V) : d' (e x) = d x := by
    simp [d, d', hdeg, e.injective.eq_iff]
  change (M⁻¹.mulVec d) u = (M'⁻¹.mulVec d') (e u)
  rw [hM, Matrix.inv_reindex]
  change (∑ x : V, M⁻¹ u x*d x) =
    ∑ y : W, (Matrix.reindex e.toEquiv e.toEquiv M⁻¹) (e u) y*d' y
  rw [← e.toEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro x hx
  change M⁻¹ u x*d x = M⁻¹ (e.symm (e u)) (e.symm (e x))*d' (e x)
  simp only [RelIso.symm_apply_apply, hd]
