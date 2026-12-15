import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsFactorable
import AFTD.Kb.Tcs.NoConnectedUniqueMaxDegreeCardTwo
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.M

/-!
# factorable_connected_unique_max_degree_exists

Topic: graphs   Node: 0180213b0078

Provenance: formalization of a published result. Source: arXiv:2612.17585, after Lemma 2

Open Problem OP-3577: there exists a connected finite simple undirected graph G on at least 2 vertices whose real adjacency matrix is the product of the real adjacency matrices of two simple graphs H and K on the same vertex set, such that G has a unique vertex of maximum degree.
-/

def factorable_connected_unique_max_degree_exists_hAdj (u v : Fin 12) : Bool :=
  decide ((u.val, v.val) ∈ ([(0, 7), (7, 0), (0, 10), (10, 0), (1, 3), (3, 1), (1, 5), (5, 1), (2, 11), (11, 2), (4, 8), (8, 4), (6, 8), (8, 6), (9, 11), (11, 9)] : List (ℕ × ℕ)))

def factorable_connected_unique_max_degree_exists_kAdj (u v : Fin 12) : Bool :=
  decide ((u.val, v.val) ∈ ([(0, 1), (1, 0), (0, 8), (8, 0), (0, 11), (11, 0), (1, 11), (11, 1), (2, 3), (3, 2), (2, 7), (7, 2), (3, 7), (7, 3), (4, 10), (10, 4), (5, 9), (9, 5), (5, 10), (10, 5), (6, 7), (7, 6), (9, 10), (10, 9)] : List (ℕ × ℕ)))

def factorable_connected_unique_max_degree_exists_gAdj (u v : Fin 12) : Bool :=
  decide ((u.val, v.val) ∈ ([(0, 2), (2, 0), (0, 3), (3, 0), (0, 4), (4, 0), (0, 5), (5, 0), (0, 6), (6, 0), (0, 9), (9, 0), (1, 2), (2, 1), (1, 7), (7, 1), (1, 9), (9, 1), (1, 10), (10, 1), (3, 11), (11, 3), (5, 11), (11, 5), (7, 8), (8, 7), (7, 11), (11, 7), (8, 10), (10, 8), (10, 11), (11, 10)] : List (ℕ × ℕ)))

def factorable_connected_unique_max_degree_exists_H : SimpleGraph (Fin 12) where
  Adj u v := factorable_connected_unique_max_degree_exists_hAdj u v = true
  symm := ⟨by intro u v; revert u v; decide⟩
  loopless := ⟨by intro u; revert u; decide⟩

def factorable_connected_unique_max_degree_exists_K : SimpleGraph (Fin 12) where
  Adj u v := factorable_connected_unique_max_degree_exists_kAdj u v = true
  symm := ⟨by intro u v; revert u v; decide⟩
  loopless := ⟨by intro u; revert u; decide⟩

def factorable_connected_unique_max_degree_exists_G : SimpleGraph (Fin 12) where
  Adj u v := factorable_connected_unique_max_degree_exists_gAdj u v = true
  symm := ⟨by intro u v; revert u v; decide⟩
  loopless := ⟨by intro u; revert u; decide⟩

instance : DecidableRel factorable_connected_unique_max_degree_exists_H.Adj :=
  fun u v => by dsimp [factorable_connected_unique_max_degree_exists_H]; infer_instance
instance : DecidableRel factorable_connected_unique_max_degree_exists_K.Adj :=
  fun u v => by dsimp [factorable_connected_unique_max_degree_exists_K]; infer_instance
instance : DecidableRel factorable_connected_unique_max_degree_exists_G.Adj :=
  fun u v => by dsimp [factorable_connected_unique_max_degree_exists_G]; infer_instance

theorem factorable_connected_unique_max_degree_exists_adjMatrix_nat_to_real
    (Γ : SimpleGraph (Fin 12)) [DecidableRel Γ.Adj] :
    Γ.adjMatrix ℝ = (Γ.adjMatrix ℕ).map (Nat.castRingHom ℝ) := by
  ext i j
  rw [Matrix.map_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

theorem factorable_connected_unique_max_degree_exists_factor_nat_to_real
    (Γ H' K' : SimpleGraph (Fin 12)) [DecidableRel Γ.Adj] [DecidableRel H'.Adj] [DecidableRel K'.Adj]
    (h : Γ.adjMatrix ℕ = H'.adjMatrix ℕ * K'.adjMatrix ℕ) :
    Γ.adjMatrix ℝ = H'.adjMatrix ℝ * K'.adjMatrix ℝ := by
  rw [factorable_connected_unique_max_degree_exists_adjMatrix_nat_to_real Γ,
      factorable_connected_unique_max_degree_exists_adjMatrix_nat_to_real H',
      factorable_connected_unique_max_degree_exists_adjMatrix_nat_to_real K']
  rw [h]
  exact Matrix.map_mul (f := Nat.castRingHom ℝ) (L := H'.adjMatrix ℕ) (M := K'.adjMatrix ℕ)

def factorable_connected_unique_max_degree_exists_deg_vec : Fin 12 → ℕ :=
  ![6, 4, 2, 2, 1, 2, 1, 3, 2, 2, 3, 4]

lemma factorable_connected_unique_max_degree_exists_deg_eq (v : Fin 12) :
    factorable_connected_unique_max_degree_exists_G.degree v =
    factorable_connected_unique_max_degree_exists_deg_vec v := by
  fin_cases v <;> decide

lemma factorable_connected_unique_max_degree_exists_deg_vec_max (v : Fin 12) :
    factorable_connected_unique_max_degree_exists_deg_vec v ≤
    factorable_connected_unique_max_degree_exists_deg_vec 0 := by
  fin_cases v <;> decide

lemma factorable_connected_unique_max_degree_exists_deg_vec_eq_zero (v : Fin 12)
    (h : factorable_connected_unique_max_degree_exists_deg_vec 0 ≤
         factorable_connected_unique_max_degree_exists_deg_vec v) :
    v = 0 := by
  revert h
  fin_cases v <;> decide

theorem factorable_connected_unique_max_degree_exists_g_unique_max_deg :
    ∃! v : Fin 12, ∀ u : Fin 12,
      factorable_connected_unique_max_degree_exists_G.degree u ≤
      factorable_connected_unique_max_degree_exists_G.degree v := by
  use 0
  refine ⟨?_, ?_⟩
  · intro u
    rw [factorable_connected_unique_max_degree_exists_deg_eq u,
        factorable_connected_unique_max_degree_exists_deg_eq 0]
    exact factorable_connected_unique_max_degree_exists_deg_vec_max u
  · intro y hy
    have h : factorable_connected_unique_max_degree_exists_deg_vec 0 ≤
             factorable_connected_unique_max_degree_exists_deg_vec y := by
      have := hy 0
      rwa [factorable_connected_unique_max_degree_exists_deg_eq 0,
           factorable_connected_unique_max_degree_exists_deg_eq y] at this
    exact factorable_connected_unique_max_degree_exists_deg_vec_eq_zero y h

theorem factorable_connected_unique_max_degree_exists_g_connected :
    factorable_connected_unique_max_degree_exists_G.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  use 0
  intro w
  have r02 : factorable_connected_unique_max_degree_exists_G.Reachable 0 2 :=
    SimpleGraph.Adj.reachable (by decide)
  have r03 : factorable_connected_unique_max_degree_exists_G.Reachable 0 3 :=
    SimpleGraph.Adj.reachable (by decide)
  have r01 : factorable_connected_unique_max_degree_exists_G.Reachable 0 1 :=
    r02.trans (SimpleGraph.Adj.reachable (by decide))
  have r07 : factorable_connected_unique_max_degree_exists_G.Reachable 0 7 :=
    r01.trans (SimpleGraph.Adj.reachable (by decide))
  fin_cases w
  · exact SimpleGraph.Reachable.rfl
  · exact r01
  · exact r02
  · exact r03
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact r07
  · exact r07.trans (SimpleGraph.Adj.reachable (by decide))
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact r01.trans (SimpleGraph.Adj.reachable (by decide))
  · exact r03.trans (SimpleGraph.Adj.reachable (by decide))

open scoped Classical in
/-- Open Problem OP-3577: existence of a connected factorable graph with a unique maximum degree. -/
theorem factorable_connected_unique_max_degree_exists :
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G H K : SimpleGraph V),
    G.Connected ∧ Fintype.card V ≥ 2 ∧
    G.adjMatrix ℝ = H.adjMatrix ℝ * K.adjMatrix ℝ ∧
    ∃! v : V, ∀ u : V, G.degree u ≤ G.degree v := by
  use Fin 12, inferInstance, inferInstance
  use factorable_connected_unique_max_degree_exists_G
  use factorable_connected_unique_max_degree_exists_H
  use factorable_connected_unique_max_degree_exists_K
  refine ⟨factorable_connected_unique_max_degree_exists_g_connected, by decide, ?_, ?_⟩
  · have h_eq : factorable_connected_unique_max_degree_exists_G.adjMatrix ℕ =
        factorable_connected_unique_max_degree_exists_H.adjMatrix ℕ *
        factorable_connected_unique_max_degree_exists_K.adjMatrix ℕ := by decide
    have h_real := factorable_connected_unique_max_degree_exists_factor_nat_to_real
      factorable_connected_unique_max_degree_exists_G
      factorable_connected_unique_max_degree_exists_H
      factorable_connected_unique_max_degree_exists_K h_eq
    convert h_real
  · have h_deg : (∀ (v : Fin 12) (h1 h2 : Fintype ↑(factorable_connected_unique_max_degree_exists_G.neighborSet v)),
        @SimpleGraph.degree (Fin 12) factorable_connected_unique_max_degree_exists_G v h1 =
        @SimpleGraph.degree (Fin 12) factorable_connected_unique_max_degree_exists_G v h2) := by
      intro v h1 h2; congr 1; exact Subsingleton.elim h1 h2
    have h_uniq := factorable_connected_unique_max_degree_exists_g_unique_max_deg
    simp_rw [h_deg _ _ inferInstance]
    exact h_uniq
