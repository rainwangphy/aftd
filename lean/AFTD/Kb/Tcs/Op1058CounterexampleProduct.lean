import AFTD.Prelude
import AFTD.Kb.Tcs.Op1058SunConnected
import AFTD.Kb.Tcs.Op1058SunBinaryWcp
import AFTD.Kb.Tcs.Op1058SplitEdistLeTwo
import AFTD.Kb.Tcs.Op1058FirstPower
import AFTD.Kb.Tcs.Op1058ProjectPower
import AFTD.Kb.Tcs.Op1058SplitFresh
import AFTD.Kb.Tcs.Op1058WellCoveredRelabel
import AFTD.Kb.Tcs.BoxProdCompleteGraphAllPowersWellCovered
import AFTD.Kb.Tcs.SimpleGraphIsWellCoveredBot
import AFTD.Kb.Tcs.SimpleGraphPowerOne
import AFTD.Kb.Tcs.Op1058Sun
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.SimpleGraphHasWellCoveredPowers
import AFTD.Kb.Tcs.Op1058Split
import AFTD.Kb.Tcs.SimpleGraphPower

/-!
# op1058_counterexample_product

Topic: graphs   Node: e35252a0c79f

Provenance: helper lemma. Proof of the counterexample to OP-1058, arXiv:2611.03956 Question 1.1.

The product of the three-sun times the 65536-vertex clique with the binary clique times the ordered-pair split graph has all its positive powers well-covered.
-/

theorem op1058_counterexample_product :
    simple_graph_has_well_covered_powers
      ((op1058_sun □ (⊤ : SimpleGraph (Fin 65536))) □
        ((⊤ : SimpleGraph (Fin 2)) □ op1058_split)) := by
  let S := op1058_sun
  let B := (⊤ : SimpleGraph (Fin 2))
  let K := (⊤ : SimpleGraph (Fin 65536))
  let L := op1058_split
  let U := S □ B
  let X := U □ K
  let F := (S □ K) □ (B □ L)
  have hc : U.Connected := op1058_sun_connected.boxProd SimpleGraph.connected_top
  have cs : Fintype.card ((Fin 3 × Bool) × Fin 2) = 12 := by simp
  have wx : simple_graph_has_well_covered_powers X :=
    boxProd_completeGraph_all_powers_well_covered U hc (by rw [cs]; decide)
      op1058_sun_binary_wcp 65536 (by rw [cs]; decide)
  intro r hr
  rcases r with _ | _ | d
  · omega
  · rw [simple_graph_power_one]
    let e : ((Fin 3 × Bool) × Fin 65536) × (Fin 2 × ((Fin 128 × Fin 128) ⊕
        (Fin 128 × Fin 16384))) ≃
        ((Fin 3 × Bool) × (Fin 2 × ((Fin 128 × Fin 128) ⊕ (Fin 128 × Fin 16384)))) ×
          Fin 65536 :=
      ⟨fun x => ((x.1.1, x.2), x.1.2), fun x => ((x.1.1, x.2), x.1.2),
        fun _ => rfl, fun _ => rfl⟩
    refine op1058_well_covered_relabel F ((S □ (B □ L)) □ K) e ?_ op1058_first_power
    rintro ⟨⟨a,b⟩,c⟩ ⟨⟨a',b'⟩,c'⟩
    simp only [F, e, Equiv.coe_fn_mk, SimpleGraph.boxProd_adj, Prod.mk.injEq]
    tauto
  · have hd : simple_graph_is_well_covered (simple_graph_power X d) := by
      by_cases hz : d = 0
      · subst d
        have hzero : simple_graph_power X 0 = ⊥ := by
          ext a b
          simp [simple_graph_power, SimpleGraph.edist_eq_zero_iff]
        rw [hzero]
        exact simple_graph_is_well_covered_bot
      exact wx d (by omega)
    have hhi := op1058_project_power X L d op1058_split_edist_le_two
      (op1058_split_fresh U cs.le op1058_split_edist_le_two d) hd
    let e : ((Fin 3 × Bool) × Fin 65536) × (Fin 2 × ((Fin 128 × Fin 128) ⊕
        (Fin 128 × Fin 16384))) ≃
        (((Fin 3 × Bool) × Fin 2) × Fin 65536) × ((Fin 128 × Fin 128) ⊕ (Fin 128 × Fin 16384)) :=
      ⟨fun x => (((x.1.1,x.2.1), x.1.2), x.2.2), fun x => ((x.1.1.1, x.1.2), (x.1.1.2,x.2)),
        fun _ => rfl, fun _ => rfl⟩
    refine op1058_well_covered_relabel (simple_graph_power F (d+2))
      (simple_graph_power (X □ L) (d+2)) e ?_ hhi
    intro x y
    have he : F.edist x y = (X □ L).edist (e x) (e y) := by
      simp only [F, X, U, e, Equiv.coe_fn_mk, SimpleGraph.edist_boxProd]
      ac_rfl
    change (x ≠ y ∧ F.edist x y ≤ _) ↔ (e x ≠ e y ∧ (X □ L).edist (e x) (e y) ≤ _)
    rw [he, e.injective.ne_iff]
