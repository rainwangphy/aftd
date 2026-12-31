import AFTD.Prelude
import AFTD.Kb.Tcs.HypercubeGraph
import AFTD.Kb.GameTheoryEconomics.LinkstonesHypercubeThreeSecondPlayerWin

/-!
# hypercube_graph_degree

Topic: graphs   Node: 6e4ab3e04635

Provenance: helper lemma. arXiv:2612.44476

For every natural number q and every vertex v in {0,1}^q, the degree of v in the hypercube graph hypercube_graph q is equal to q.
-/

def hypercube_graph_degree_flip_coord {q : ℕ} (v : Fin q → Bool) (i : Fin q) : Fin q → Bool :=
  Function.update v i (!v i)

theorem hypercube_graph_degree_flip_coord_injective {q : ℕ} (v : Fin q → Bool) :
    Function.Injective (hypercube_graph_degree_flip_coord v) := by
  intro i j h
  by_contra hij
  have h_at_i : hypercube_graph_degree_flip_coord v i i = hypercube_graph_degree_flip_coord v j i :=
    congrFun h i
  dsimp [hypercube_graph_degree_flip_coord] at h_at_i
  rw [Function.update_self, Function.update_of_ne hij] at h_at_i
  revert h_at_i
  cases v i <;> decide

theorem hypercube_graph_degree_hammingDist_flip_coord (q : ℕ) (v : Fin q → Bool) (i : Fin q) :
    hammingDist v (hypercube_graph_degree_flip_coord v i) = 1 := by
  dsimp [hammingDist, hypercube_graph_degree_flip_coord]
  have : (Finset.filter (fun j => v j ≠ Function.update v i (!v i) j) Finset.univ) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      by_contra hj
      rw [Function.update_of_ne hj] at h
      exact h rfl
    · rintro rfl
      rw [Function.update_self]
      cases v j <;> decide
  rw [this, Finset.card_singleton]

theorem hypercube_graph_degree_exists_flip_coord {q : ℕ} (v w : Fin q → Bool)
    (h : hammingDist v w = 1) : ∃ i : Fin q, w = hypercube_graph_degree_flip_coord v i := by
  dsimp [hammingDist] at h
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
  use i
  funext j
  dsimp [hypercube_graph_degree_flip_coord]
  by_cases hij : j = i
  · rw [hij, Function.update_self]
    have hmem : i ∈ Finset.filter (fun k => v k ≠ w k) Finset.univ := by
      rw [hi]
      exact Finset.mem_singleton_self i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    revert hmem
    cases v i <;> cases w i <;> decide
  · rw [Function.update_of_ne hij]
    have hnotmem : j ∉ Finset.filter (fun k => v k ≠ w k) Finset.univ := by
      rw [hi]
      simp [hij]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotmem
    exact hnotmem.symm

theorem hypercube_graph_degree_neighborFinset_eq_image (q : ℕ) (v : Fin q → Bool) :
    (hypercube_graph q).neighborFinset v = Finset.image (hypercube_graph_degree_flip_coord v) Finset.univ := by
  ext w
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
  dsimp [hypercube_graph]
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := hypercube_graph_degree_exists_flip_coord v w h
    exact ⟨i, Finset.mem_univ i, rfl⟩
  · rintro ⟨i, _, rfl⟩
    exact hypercube_graph_degree_hammingDist_flip_coord q v i

/-- Every vertex in the q-dimensional hypercube graph has degree q. -/
theorem hypercube_graph_degree (q : ℕ) (v : Fin q → Bool) :
    (hypercube_graph q).degree v = q := by
  change ((hypercube_graph q).neighborFinset v).card = q
  rw [hypercube_graph_degree_neighborFinset_eq_image]
  rw [Finset.card_image_of_injective _ (hypercube_graph_degree_flip_coord_injective v)]
  simp
