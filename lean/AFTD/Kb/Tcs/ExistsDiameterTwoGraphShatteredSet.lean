import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphShatteredByThreeColorings
import AFTD.Kb.Tcs.CategoricalTrianglePowerEdiamLeTwo
import AFTD.Kb.Tcs.CategoricalTrianglePower

/-!
# exists_diameter_two_graph_shattered_set

Topic: graphs   Node: 259f31db1b05

Provenance: formalization of a published result. Source: arXiv:2612.30951, '3-Colorability of Graphs of Diameter 2 in Quasi-Polynomial Time via PAC List Learning', Theorem 4.1

For every positive integer k, there exists a simple graph G on a finite vertex set V of cardinality at most 3^(3^k) such that G has extended diameter at most 2 and there exists a subset X of V of cardinality k that is shattered by the proper 3-colorings of G.
-/

/-- There exists a graph of diameter at most 2 with at most 3^(3^k) vertices and a shattered set of size k. -/
theorem exists_diameter_two_graph_shattered_set (k : ℕ) (hk : 0 < k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Fintype.card V ≤ 3 ^ (3 ^ k) ∧
      G.ediam ≤ 2 ∧
      ∃ X : Set V, X.ncard = k ∧ simple_graph_shattered_by_three_colorings G X := by
  let V := (Fin k → Fin 3) → Fin 3
  let G : SimpleGraph V := categorical_triangle_power k
  let u : Fin k → V := fun i f => f i
  let X : Set V := Set.range u
  have hu : Function.Injective u := by
    intro i j hij
    by_contra hne
    let f : Fin k → Fin 3 := fun x => if x = i then 0 else 1
    have hi : f i = 0 := by simp [f]
    have hji : j ≠ i := fun h => hne h.symm
    have hj : f j = 1 := by simp [f, hji]
    have h := congrFun hij f
    simp only [u] at h
    rw [hi, hj] at h
    exact absurd h (by decide)
  have hXcard : X.ncard = k := by
    have : X = u '' (Set.univ : Set (Fin k)) := by
      ext x; simp [X]
    rw [this, Set.ncard_image_of_injective _ hu, Set.ncard_univ]
    simp
  refine ⟨V, inferInstance, G, ?_, ?_, X, hXcard, ?_⟩
  · simp [V, Fintype.card_pi, Fintype.card_fin]
  · exact categorical_triangle_power_ediam_le_two k
  · intro b
    let β : Fin k → Fin 3 := fun i => b ⟨u i, Set.mem_range_self i⟩
    refine ⟨SimpleGraph.Coloring.mk (fun (w : V) => w β) ?_, ?_⟩
    · intro v w hvw
      exact hvw.2 β
    · intro x
      rcases hx : x.2 with ⟨i, hi⟩
      have hxy : x = ⟨u i, Set.mem_range_self i⟩ := Subtype.ext hi.symm
      rw [hxy]
      change (u i) β = b ⟨u i, Set.mem_range_self i⟩
      simp [u, β]
