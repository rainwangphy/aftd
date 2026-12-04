import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkMeanHitEqOfLaplacian
import AFTD.Kb.Tcs.SimpleWalkCutVertexAdditivityBoth
import AFTD.Kb.Tcs.SimpleWalkMeanHitDirichletRec
import AFTD.Kb.Tcs.TreeAttachPendantPathGeometry
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# simple_walk_pendant_intermediate_additive

Topic: graphs   Node: 635ecc41be97

Provenance: helper lemma. Rooted pendant-path hitting-time reductions toward OP-2435, arXiv:2611.34295.

For vertices at depths i+1 and j+1 of a pendant path with i≤j, directed hitting times between the root and the farther vertex add through the nearer vertex.
-/

theorem simple_walk_pendant_intermediate_additive
    {V : Type*} [Fintype V] (q : ℕ) (G : SimpleGraph V) (r : V) (i j : Fin q)
    (hc : G.Connected) (hij : i.val ≤ j.val) :
    let H := simple_walk_mean_hit (tree_attach_pendant_path q G r)
    H (.inr r) (.inl j) = H (.inr r) (.inl i) + H (.inl i) (.inl j) ∧
    H (.inl j) (.inr r) = H (.inl j) (.inl i) + H (.inl i) (.inr r) := by
  classical
  let A := tree_attach_pendant_path q G r
  let H := simple_walk_mean_hit A
  have hA : A.Connected := (tree_attach_pendant_path_geometry q G hc r).1
  by_cases heq : i = j
  · subst j
    have hz : H (.inl i) (.inl i) = 0 := (simple_walk_mean_hit_dirichlet_rec A (.inl i) hA).1
    change H (.inr r) (.inl i) = H (.inr r) (.inl i) + H (.inl i) (.inl i) ∧
      H (.inl i) (.inr r) = H (.inl i) (.inl i) + H (.inl i) (.inr r)
    simp [hz]
  · have hlt : i.val < j.val := by
      have hne : i.val ≠ j.val := fun h => heq (Fin.ext h)
      omega
    let S : Finset (Fin q ⊕ V) := Finset.univ.filter (fun z => match z with
      | .inl k => k.val ≤ i.val
      | .inr _ => True)
    have hri : (Sum.inl i : Fin q ⊕ V) ∈ S := by simp [S]
    have hur : (Sum.inr r : Fin q ⊕ V) ∈ S := by simp [S]
    have hvj : (Sum.inl j : Fin q ⊕ V) ∉ S := by simp [S]; omega
    have hcut : ∀ x ∈ S, x ≠ (Sum.inl i : Fin q ⊕ V) → ∀ y ∉ S, ¬ A.Adj x y := by
      intro x hx hxne y hy hxy
      rcases x with k | x
      · have hk : k.val ≤ i.val := by simpa [S] using hx
        have hkne : k ≠ i := by simpa using hxne
        have hklt : k.val < i.val := by
          have hnv : k.val ≠ i.val := fun h => hkne (Fin.ext h)
          omega
        rcases y with l | y
        · have hl : i.val < l.val := by simpa [S] using hy
          change k.val+1=l.val ∨ l.val+1=k.val at hxy
          omega
        · have : (Sum.inr y : Fin q ⊕ V) ∈ S := by simp [S]
          exact hy this
      · rcases y with l | y
        · have hl : i.val < l.val := by simpa [S] using hy
          change l.val=0 ∧ x=r at hxy
          omega
        · have : (Sum.inr y : Fin q ⊕ V) ∈ S := by simp [S]
          exact hy this
    exact simple_walk_cut_vertex_additivity_both A S (.inl i) (.inr r) (.inl j) hA hri hur hvj hcut
