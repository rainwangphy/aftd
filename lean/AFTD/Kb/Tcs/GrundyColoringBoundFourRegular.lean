import AFTD.Prelude
import AFTD.Kb.Tcs.GraphIsGrundyColoring

/-!
# grundy_coloring_bound_four_regular

Topic: graphs   Node: 81365837829a

Provenance: formalization of a published result. Source: arXiv:2612.32930:116

Every Grundy coloring of a non-empty finite 4-regular simple graph uses at most 5 colors.
-/

/-- In a 4-regular graph, any Grundy coloring uses at most 5 colors. -/
theorem grundy_coloring_bound_four_regular {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4)
    {k : ℕ} (c : G.Coloring (Fin k)) (hc : graph_is_grundy_coloring G c) :
    k ≤ 5 := by
  classical
  have hk_pos : 0 < k := by
    by_contra hk
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
    subst k
    obtain ⟨v⟩ := ‹Nonempty V›
    exact Fin.elim0 (c v)
  let top : Fin k := ⟨k - 1, by omega⟩
  obtain ⟨v, hv⟩ := hc.1 top
  have hneighbor : ∀ j : Fin (k - 1),
      ∃ u : V, G.Adj v u ∧ c u = (⟨j.val, by omega⟩ : Fin k) := by
    intro j
    apply hc.2 v
    rw [hv]
    exact Fin.mk_lt_mk.mpr j.isLt
  choose f hadj hcol using hneighbor
  have hmaps : Set.MapsTo f
      ↑(Finset.univ : Finset (Fin (k - 1))) ↑(G.neighborFinset v) := by
    intro j _
    exact (SimpleGraph.mem_neighborFinset G v (f j)).mpr (hadj j)
  have hinj : Set.InjOn f ↑(Finset.univ : Finset (Fin (k - 1))) := by
    intro i _ j _ hij
    have hci : c (f i) = (⟨i.val, by omega⟩ : Fin k) := hcol i
    have hcj : c (f j) = (⟨j.val, by omega⟩ : Fin k) := hcol j
    rw [hij] at hci
    have hmk : (⟨i.val, by omega⟩ : Fin k) = ⟨j.val, by omega⟩ := hci.symm.trans hcj
    have hval : i.val = j.val := congrArg (fun x : Fin k => x.val) hmk
    exact Fin.ext hval
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  rw [SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq v] at hcard
  omega
