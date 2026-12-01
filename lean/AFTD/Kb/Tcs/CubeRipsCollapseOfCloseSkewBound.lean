import AFTD.Prelude
import AFTD.Kb.Tcs.HammingCloseSkewSystem
import AFTD.Kb.Tcs.FiniteFaceElementaryCollapse
import AFTD.Kb.Tcs.CubeRipsFaces
import AFTD.Kb.Tcs.CubeRipsInducedCollapseOfCloseSkewBound

/-!
# cube_rips_collapse_of_close_skew_bound

Topic: combinatorics   Node: e3b7c8464b7d

Provenance: helper lemma. https://arxiv.org/html/2611.20820v1, Lemma 5.1 and Theorem 1.2

If every close-skew system in the binary n-cube at radius r has at most 2^r pairs, then its Rips face family collapses to the empty family through elementary collapses with face size at most 2^r.
-/

theorem cube_rips_collapse_of_close_skew_bound (n r : ℕ) (hr : 1 ≤ r) (hn : r < n) (hBound : ∀ (k : ℕ) (v w : Fin k → Fin n → Bool), hamming_close_skew_system r v w → k ≤ 2 ^ r) : Relation.ReflTransGen (finite_face_elementary_collapse (2 ^ r)) (cube_rips_faces n r) ∅ := by
  have h := cube_rips_induced_collapse_of_close_skew_bound n r (2^r) Finset.univ
    (fun k v w _ hs => hBound k v w hs)
  simpa using h
