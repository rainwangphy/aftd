import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkMeanHitDirichletRec
import AFTD.Kb.Tcs.SimpleWalkMeanHitEqOfLaplacian
import AFTD.Kb.Tcs.SimpleWalkMeanHit

/-!
# simple_walk_cut_vertex_additivity

Topic: graphs   Node: 9ebcece6423c

Provenance: helper lemma. Cut-vertex hitting-time additivity toward OP-2435, arXiv:2611.34295.

When every edge from S to its complement is incident to r in S, the hitting time from u in S to v outside S equals H(u,r)+H(r,v).
-/

theorem simple_walk_cut_vertex_additivity {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) (r u v : V) (hc : G.Connected)
    (hr : r ∈ S) (hu : u ∈ S) (hv : v ∉ S)
    (hcut : ∀ x ∈ S, x ≠ r → ∀ y ∉ S, ¬ G.Adj x y) :
    simple_walk_mean_hit G u v = simple_walk_mean_hit G u r + simple_walk_mean_hit G r v := by
  classical
  let H := simple_walk_mean_hit G
  let c : ℚ := H r v
  let D : V → ℚ := fun z => if z ∈ S then H z v-c else H z r
  have hroot := simple_walk_mean_hit_dirichlet_rec G r hc
  have htarget := simple_walk_mean_hit_dirichlet_rec G v hc
  have ht : D r = 0 := by simp [D,hr,c]
  have hrec : ∀ z : V, z ≠ r →
      (G.degree z : ℚ)*D z - ∑ y ∈ G.neighborFinset z, D y = (G.degree z : ℚ) := by
    intro z hzr
    by_cases hz : z ∈ S
    · have hzv : z ≠ v := by intro he; subst z; exact hv hz
      have hnb : ∀ y ∈ G.neighborFinset z, D y = H y v-c := by
        intro y hy
        have hadj : G.Adj z y := by simpa only [SimpleGraph.mem_neighborFinset] using hy
        have hys : y ∈ S := by
          by_contra hn
          exact (hcut z hz hzr y hn) hadj
        simp [D,hys]
      have hsum : (∑ y ∈ G.neighborFinset z, D y) =
          (∑ y ∈ G.neighborFinset z, H y v) - (G.degree z : ℚ)*c := by
        calc
          _ = ∑ y ∈ G.neighborFinset z, (H y v-c) := Finset.sum_congr rfl hnb
          _ = _ := by
            simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
              SimpleGraph.card_neighborFinset_eq_degree]
      have hact := htarget.2 z hzv
      have hDz : D z = H z v-c := by simp [D,hz]
      rw [hDz,hsum]
      linarith
    · have hnb : ∀ y ∈ G.neighborFinset z, D y = H y r := by
        intro y hy
        have hadj : G.Adj z y := by simpa only [SimpleGraph.mem_neighborFinset] using hy
        by_cases hys : y ∈ S
        · have hyr : y = r := by
            by_contra hn
            exact (hcut y hys hn z hz) hadj.symm
          subst y
          have hrr : H r r = 0 := hroot.1
          simp [D,hr,c,hrr]
        · simp [D,hys]
      have hsum : (∑ y ∈ G.neighborFinset z, D y) =
          ∑ y ∈ G.neighborFinset z, H y r := Finset.sum_congr rfl hnb
      have hact := hroot.2 z hzr
      have hDz : D z = H z r := by simp [D,hz]
      rw [hDz,hsum]
      exact hact
  have h := simple_walk_mean_hit_eq_of_laplacian G r D hc ht hrec u
  change H u r = D u at h
  have huD : D u = H u v-c := by simp [D,hu]
  change H u v = H u r+c
  linarith
