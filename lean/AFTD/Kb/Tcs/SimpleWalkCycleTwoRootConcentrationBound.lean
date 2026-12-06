import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkCycleMeanHitQuadratic
import AFTD.Kb.Tcs.SimpleWalkSymmetricCoreTwoRootConcentrationBound
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex

/-!
# simple_walk_cycle_two_root_concentration_bound

Topic: graphs   Node: 219666c6842d

Provenance: helper lemma. AFTD fixed-order and fixed-girth unicyclic extremum question OP-3056, motivated by arXiv:2611.34295, Section 3. The criterion concerns the sum of the larger directed hit over all vertex pairs.

For every cycle circumference g≥3, arbitrary roots r,s and arm lengths 1≤a≤b, the index at separate roots is at most its value when both arms attach at s plus ab(3g+2b)d(g−d)/g, with d the cyclic residue between r and s.
-/

open SimpleGraph

theorem simple_walk_cycle_two_root_concentration_bound (k a b : ℕ) (r s : Fin (k+3)) (ha : 1≤a) (hab : a≤b) :
    let G := cycleGraph (k+3)
    simple_walk_hitting_time_index (tree_attach_pendant_path a (tree_attach_pendant_path b G s) (.inr r)) ≤
      simple_walk_hitting_time_index (tree_attach_pendant_path a (tree_attach_pendant_path b G s) (.inr s)) +
      (a:ℚ)*b*CycleHit.R k r s*(3*((k:ℚ)+3)+2*b) := by
  let G := cycleGraph (k+3)
  have hm : 0<G.edgeFinset.card := by dsimp [G]; rw [CycleHit.edge_count]; omega
  have hh (x y : Fin (k+3)) : simple_walk_mean_hit G x y = (G.edgeFinset.card:ℚ)*CycleHit.R k x y := by
    dsimp [G]; rw [CycleHit.edge_count,Nat.cast_add,Nat.cast_ofNat]; exact simple_walk_cycle_mean_hit_quadratic k x y
  let e : Equiv.Perm (Fin (k+3)) := Equiv.addRight (r-s)
  have he (x) : CycleHit.R k (e x) r=CycleHit.R k x s := by
    dsimp only [CycleHit.R]
    have eqn : e x-r=x-s := by change x+(r-s)-r=x-s; abel
    rw [eqn]
  have h := simple_walk_symmetric_core_two_root_concentration_bound G cycleGraph_connected hm (CycleHit.R k) (fun x y => CycleHit.symm _ _ _)
    (CycleHit.diag k) (fun x y => (CycleHit.radius k x y).1) hh r s e he a b ha hab
  dsimp only [G] at h
  rw [CycleHit.edge_count] at h; push_cast at h
  dsimp only; linarith only [h]
