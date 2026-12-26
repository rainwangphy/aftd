import AFTD.Prelude
import AFTD.Kb.Tcs.Op1058Sun
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.SimpleGraphPower

/-!
# op1058_sun_large_bad

Topic: graphs   Node: 71ce12a2d8f8

Provenance: helper lemma. Proof of the counterexample to OP-1058, arXiv:2611.03956 Question 1.1.

Power two of the Cartesian product of the three-sun and the complete graph of order 65536 is not well-covered.
-/

theorem op1058_sun_large_bad :
    ¬ simple_graph_is_well_covered
      (simple_graph_power (op1058_sun □ (⊤ : SimpleGraph (Fin 65536))) 2) := by
  let F := simple_graph_power (op1058_sun □ (⊤ : SimpleGraph (Fin 65536))) 2
  have maximal (s : Finset ((Fin 3 × Bool) × Fin 65536))
      (hsep : ∀ p ∈ s, ∀ q ∈ s, p ≠ q →
        p.1 ≠ q.1 ∧ ¬op1058_sun.Adj p.1 q.1 ∧ p.2 ≠ q.2)
      (hcov : ∀ a : Fin 3 × Bool, ∃ p ∈ s, op1058_sun.Adj a p.1 ∨ a = p.1) :
      Maximal (fun t : Finset _ => F.IsIndepSet (t : Set _)) s := by
    constructor
    · intro p hp q hq hne hadj
      obtain ⟨h₁, h₂, h₃⟩ := hsep p hp q hq hne
      have hd := hadj.2
      rw [SimpleGraph.edist_boxProd, SimpleGraph.edist_top_of_ne h₃,
        ENat.add_one_le_natCast_iff, Nat.cast_ofNat, ENat.lt_two_iff,
        SimpleGraph.edist_le_one_iff_adj_or_eq] at hd
      exact hd.elim h₂ h₁
    · intro t ht hsub p hp
      obtain ⟨q, hq, h⟩ := hcov p.1
      by_cases e : p = q
      · exact e.symm ▸ hq
      exfalso
      apply ht hp (hsub hq) e
      refine ⟨e, ?_⟩
      rw [SimpleGraph.edist_boxProd]
      have hk : (⊤ : SimpleGraph (Fin 65536)).edist p.2 q.2 ≤ 1 :=
        SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (ne_or_eq p.2 q.2)
      exact (add_le_add (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr h) hk).trans
        (by norm_num)
  let s : Finset ((Fin 3 × Bool) × Fin 65536) :=
    {((0, false), 0), ((0, true), 1)}
  let t : Finset ((Fin 3 × Bool) × Fin 65536) :=
    {((0, true), 0), ((1, true), 1), ((2, true), 2)}
  have hs : Maximal (fun u : Finset _ => F.IsIndepSet (u : Set _)) s := by
    apply maximal
    · intro p hp q hq hpq
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
        first | exact (hpq rfl).elim | simp only [op1058_sun]; decide
    · simp only [s, Finset.exists_mem_insert, Finset.mem_singleton, exists_eq_left, op1058_sun]
      decide
  have ht : Maximal (fun u : Finset _ => F.IsIndepSet (u : Set _)) t := by
    apply maximal
    · intro p hp q hq hpq
      simp only [t, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        first | exact (hpq rfl).elim | simp only [op1058_sun]; decide
    · simp only [t, Finset.exists_mem_insert, Finset.mem_singleton, exists_eq_left, op1058_sun]
      decide
  intro hw
  exact (show s.card ≠ t.card by dsimp only [s, t]; decide) (hw s t hs ht)
