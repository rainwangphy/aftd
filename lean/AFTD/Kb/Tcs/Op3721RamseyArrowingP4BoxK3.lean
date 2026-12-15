import AFTD.Prelude
import AFTD.Kb.Physics.InstDecidableRelPathGraph
import AFTD.Kb.Tcs.Op2883PartialThreeByThreeGridEdgeCard
import AFTD.Kb.Tcs.SimpleGraphSizeRamseyArrows

/-!
# op_3721_ramsey_arrowing_p4_box_k3

Topic: graphs   Node: d30b4ca6abde

Provenance: helper lemma. arXiv:2612.20314 Question 20, Ramsey Non-equivalence of Trees

The Cartesian product of the 4-vertex path graph pathGraph 4 with the complete graph on 3 vertices arrows pathGraph 4 in two colors: every 2-edge-coloring of pathGraph 4 □ completeGraph (Fin 3) contains a monochromatic copy of pathGraph 4.
-/

open SimpleGraph

abbrev op_3721_ramsey_arrowing_p4_box_k3_V := Fin 4 × Fin 3
abbrev op_3721_ramsey_arrowing_p4_box_k3_G : SimpleGraph op_3721_ramsey_arrowing_p4_box_k3_V :=
  pathGraph 4 □ completeGraph (Fin 3)

def op_3721_ramsey_arrowing_p4_box_k3_path4Copy {α : Type*} {G : SimpleGraph α}
    (v : Fin 4 → α)
    (h01 : G.Adj (v 0) (v 1)) (h12 : G.Adj (v 1) (v 2)) (h23 : G.Adj (v 2) (v 3))
    (hinj : Function.Injective v) :
    (pathGraph 4).Copy G where
  toHom := {
    toFun := v
    map_rel' := by
      intro a b
      fin_cases a <;> fin_cases b <;> intro hab
      · exfalso; revert hab; decide
      · exact h01
      · exfalso; revert hab; decide
      · exfalso; revert hab; decide
      · exact h01.symm
      · exfalso; revert hab; decide
      · exact h12
      · exfalso; revert hab; decide
      · exfalso; revert hab; decide
      · exact h12.symm
      · exfalso; revert hab; decide
      · exact h23
      · exfalso; revert hab; decide
      · exfalso; revert hab; decide
      · exact h23.symm
      · exfalso; revert hab; decide
  }
  injective' := hinj

lemma op_3721_ramsey_arrowing_p4_box_k3_red_p4 (R : SimpleGraph op_3721_ramsey_arrowing_p4_box_k3_V)
    (v0 v1 v2 v3 : op_3721_ramsey_arrowing_p4_box_k3_V)
    (h01 : R.Adj v0 v1) (h12 : R.Adj v1 v2) (h23 : R.Adj v2 v3)
    (hinj : Function.Injective (![v0, v1, v2, v3] : Fin 4 → op_3721_ramsey_arrowing_p4_box_k3_V) := by decide) :
    (pathGraph 4).IsContained R :=
  ⟨op_3721_ramsey_arrowing_p4_box_k3_path4Copy ![v0, v1, v2, v3] h01 h12 h23 hinj⟩

lemma op_3721_ramsey_arrowing_p4_box_k3_blue_p4 (R : SimpleGraph op_3721_ramsey_arrowing_p4_box_k3_V)
    (v0 v1 v2 v3 : op_3721_ramsey_arrowing_p4_box_k3_V)
    (h01 : ¬ R.Adj v0 v1) (h12 : ¬ R.Adj v1 v2) (h23 : ¬ R.Adj v2 v3)
    (g01 : op_3721_ramsey_arrowing_p4_box_k3_G.Adj v0 v1 := by decide)
    (g12 : op_3721_ramsey_arrowing_p4_box_k3_G.Adj v1 v2 := by decide)
    (g23 : op_3721_ramsey_arrowing_p4_box_k3_G.Adj v2 v3 := by decide)
    (hinj : Function.Injective (![v0, v1, v2, v3] : Fin 4 → op_3721_ramsey_arrowing_p4_box_k3_V) := by decide) :
    (pathGraph 4).IsContained (op_3721_ramsey_arrowing_p4_box_k3_G \ R) :=
  ⟨op_3721_ramsey_arrowing_p4_box_k3_path4Copy ![v0, v1, v2, v3] ⟨g01, h01⟩ ⟨g12, h12⟩ ⟨g23, h23⟩ hinj⟩

/-- The 4-vertex path satisfies P₄ □ K₃ → (P₄)₂. -/
theorem op_3721_ramsey_arrowing_p4_box_k3 :
    simple_graph_size_ramsey_arrows
      (SimpleGraph.pathGraph 4 □ SimpleGraph.completeGraph (Fin 3))
      (SimpleGraph.pathGraph 4) (SimpleGraph.pathGraph 4) := by
  intro R hR_le
  by_contra h
  have h_no_red : ¬ (pathGraph 4).IsContained R := fun hc => h (Or.inl hc)
  have h_no_blue : ¬ (pathGraph 4).IsContained (op_3721_ramsey_arrowing_p4_box_k3_G \ R) :=
    fun hc => h (Or.inr hc)
  classical
  by_cases h0_01 : R.Adj (0, 0) (0, 1)
  · by_cases h0_12 : R.Adj (0, 1) (0, 2)
    · by_cases h0_02 : R.Adj (0, 0) (0, 2)
      · -- Case 7: All Red
        by_cases h_m01_0 : R.Adj (0, 0) (1, 0)
        · exact h_no_red (op_3721_ramsey_arrowing_p4_box_k3_red_p4 R (1, 0) (0, 0) (0, 1) (0, 2) h_m01_0.symm h0_01 h0_12)
        by_cases h_m01_1 : R.Adj (0, 1) (1, 1)
        · exact h_no_red (op_3721_ramsey_arrowing_p4_box_k3_red_p4 R (1, 1) (0, 1) (0, 0) (0, 2) h_m01_1.symm h0_01.symm h0_02)
        by_cases h_m01_2 : R.Adj (0, 2) (1, 2)
        · exact h_no_red (op_3721_ramsey_arrowing_p4_box_k3_red_p4 R (1, 2) (0, 2) (0, 0) (0, 1) h_m01_2.symm h0_02.symm h0_01)
        by_cases h1_01 : R.Adj (1, 0) (1, 1)
        · by_cases h1_12 : R.Adj (1, 1) (1, 2)
          · by_cases h1_02 : R.Adj (1, 0) (1, 2)
            · by_cases h_m12_0 : R.Adj (1, 0) (2, 0)
              · exact h_no_red (op_3721_ramsey_arrowing_p4_box_k3_red_p4 R (2, 0) (1, 0) (1, 1) (1, 2) h_m12_0.symm h1_01 h1_12)
              by_cases h_m12_1 : R.Adj (1, 1) (2, 1)
              · exact h_no_red (op_3721_ramsey_arrowing_p4_box_k3_red_p4 R (2, 1) (1, 1) (1, 0) (1, 2) h_m12_1.symm h1_01.symm h1_02)
              by_cases h_m12_2 : R.Adj (1, 2) (2, 2)
              · exact h_no_red (op_3721_ramsey_arrowing_p4_box_k3_red_p4 R (2, 2) (1, 2) (1, 0) (1, 1) h_m12_2.symm h1_02.symm h1_01)
              by_cases h2_01 : R.Adj (2, 0) (2, 1)
              · by_cases h2_12 : R.Adj (2, 1) (2, 2)
                · by_cases h2_02 : R.Adj (2, 0) (2, 2)
                  · by_cases h_m23_0 : R.Adj (2, 0) (3, 0)
                    · exact h_no_red (op_3721_ramsey_arrowing_p4_box_k3_red_p4 R (3, 0) (2, 0) (2, 1) (2, 2) h_m23_0.symm h2_01 h2_12)
                    · exact h_no_blue (op_3721_ramsey_arrowing_p4_box_k3_blue_p4 R (0, 0) (1, 0) (2, 0) (3, 0) h_m01_0 h_m12_0 h_m23_0)
                  · exact h_no_blue (op_3721_ramsey_arrowing_p4_box_k3_blue_p4 R (1, 0) (2, 0) (2, 2) (1, 2) h_m12_0 h2_02 (fun h => h_m12_2 h.symm))
                · exact h_no_blue (op_3721_ramsey_arrowing_p4_box_k3_blue_p4 R (1, 1) (2, 1) (2, 2) (1, 2) h_m12_1 h2_12 (fun h => h_m12_2 h.symm))
              · exact h_no_blue (op_3721_ramsey_arrowing_p4_box_k3_blue_p4 R (1, 0) (2, 0) (2, 1) (1, 1) h_m12_0 h2_01 (fun h => h_m12_1 h.symm))
            · exact h_no_blue (op_3721_ramsey_arrowing_p4_box_k3_blue_p4 R (0, 0) (1, 0) (1, 2) (0, 2) h_m01_0 h1_02 (fun h => h_m01_2 h.symm))
          · exact h_no_blue (op_3721_ramsey_arrowing_p4_box_k3_blue_p4 R (0, 1) (1, 1) (1, 2) (0, 2) h_m01_1 h1_12 (fun h => h_m01_2 h.symm))
        · exact h_no_blue (op_3721_ramsey_arrowing_p4_box_k3_blue_p4 R (0, 0) (1, 0) (1, 1) (0, 1) h_m01_0 h1_01 (fun h => h_m01_1 h.symm))
      · -- Case 1: h0_01, h0_12, ¬ h0_02
        by_cases h_m0 : R.Adj (0, 0) (1, 0)
        · exact h_no_red (op_3721_ramsey_arrowing_p4_box_k3_red_p4 R (1, 0) (0, 0) (0, 1) (0, 2) h_m0.symm h0_01 h0_12)
        by_cases h_m2 : R.Adj (0, 2) (1, 2)
        · exact h_no_red (op_3721_ramsey_arrowing_p4_box_k3_red_p4 R (1, 2) (0, 2) (0, 1) (0, 0) h_m2.symm h0_12.symm h0_01.symm)
        · exact h_no_blue (op_3721_ramsey_arrowing_p4_box_k3_blue_p4 R (1, 0) (0, 0) (0, 2) (1, 2) (fun h => h_m0 h.symm) h0_02 h_m2)
    · by_cases h0_02 : R.Adj (0, 0) (0, 2)
      · -- Case 2: h0_01, ¬ h0_12, h0_02
        by_cases h_m1 : R.Adj (0, 1) (1, 1)
        · exact h_no_red (op_3721_ramsey_arrowing_p4_box_k3_red_p4 R (1, 1) (0, 1) (0, 0) (0, 2) h_m1.symm h0_01.symm h0_02)
        by_cases h_m2 : R.Adj (0, 2) (1, 2)
        · exact h_no_red (op_3721_ramsey_arrowing_p4_box_k3_red_p4 R (1, 2) (0, 2) (0, 0) (0, 1) h_m2.symm h0_02.symm h0_01)
        · exact h_no_blue (op_3721_ramsey_arrowing_p4_box_k3_blue_p4 R (1, 1) (0, 1) (0, 2) (1, 2) (fun h => h_m1 h.symm) h0_12 h_m2)
      · -- Case 6: h0_01, ¬ h0_12, ¬ h0_02
        by_cases h_m0 : R.Adj (0, 0) (1, 0)
        · by_cases h_m1 : R.Adj (0, 1) (1, 1)
          · exact h_no_red (op_3721_ramsey_arrowing_p4_box_k3_red_p4 R (1, 0) (0, 0) (0, 1) (1, 1) h_m0.symm h0_01 h_m1)
          · exact h_no_blue (op_3721_ramsey_arrowing_p4_box_k3_blue_p4 R (1, 1) (0, 1) (0, 2) (0, 0) (fun h => h_m1 h.symm) h0_12 (fun h => h0_02 h.symm))
        · exact h_no_blue (op_3721_ramsey_arrowing_p4_box_k3_blue_p4 R (1, 0) (0, 0) (0, 2) (0, 1) (fun h => h_m0 h.symm) h0_02 (fun h => h0_12 h.symm))
  · by_cases h0_12 : R.Adj (0, 1) (0, 2)
    · by_cases h0_02 : R.Adj (0, 0) (0, 2)
      · -- Case 3: ¬ h0_01, h0_12, h0_02
        by_cases h_m0 : R.Adj (0, 0) (1, 0)
        · exact h_no_red (op_3721_ramsey_arrowing_p4_box_k3_red_p4 R (1, 0) (0, 0) (0, 2) (0, 1) h_m0.symm h0_02 h0_12.symm)
        by_cases h_m1 : R.Adj (0, 1) (1, 1)
        · exact h_no_red (op_3721_ramsey_arrowing_p4_box_k3_red_p4 R (1, 1) (0, 1) (0, 2) (0, 0) h_m1.symm h0_12 h0_02.symm)
        · exact h_no_blue (op_3721_ramsey_arrowing_p4_box_k3_blue_p4 R (1, 0) (0, 0) (0, 1) (1, 1) (fun h => h_m0 h.symm) h0_01 h_m1)
      · -- Case 5: ¬ h0_01, h0_12, ¬ h0_02
        by_cases h_m1 : R.Adj (0, 1) (1, 1)
        · by_cases h_m2 : R.Adj (0, 2) (1, 2)
          · exact h_no_red (op_3721_ramsey_arrowing_p4_box_k3_red_p4 R (1, 1) (0, 1) (0, 2) (1, 2) h_m1.symm h0_12 h_m2)
          · exact h_no_blue (op_3721_ramsey_arrowing_p4_box_k3_blue_p4 R (1, 2) (0, 2) (0, 0) (0, 1) (fun h => h_m2 h.symm) (fun h => h0_02 h.symm) h0_01)
        · exact h_no_blue (op_3721_ramsey_arrowing_p4_box_k3_blue_p4 R (1, 1) (0, 1) (0, 0) (0, 2) (fun h => h_m1 h.symm) (fun h => h0_01 h.symm) h0_02)
    · by_cases h0_02 : R.Adj (0, 0) (0, 2)
      · -- Case 4: ¬ h0_01, ¬ h0_12, h0_02
        by_cases h_m0 : R.Adj (0, 0) (1, 0)
        · by_cases h_m2 : R.Adj (0, 2) (1, 2)
          · exact h_no_red (op_3721_ramsey_arrowing_p4_box_k3_red_p4 R (1, 0) (0, 0) (0, 2) (1, 2) h_m0.symm h0_02 h_m2)
          · exact h_no_blue (op_3721_ramsey_arrowing_p4_box_k3_blue_p4 R (1, 2) (0, 2) (0, 1) (0, 0) (fun h => h_m2 h.symm) (fun h => h0_12 h.symm) (fun h => h0_01 h.symm))
        · exact h_no_blue (op_3721_ramsey_arrowing_p4_box_k3_blue_p4 R (1, 0) (0, 0) (0, 1) (0, 2) (fun h => h_m0 h.symm) h0_01 h0_12)
      · -- Case 8: All Blue
        by_cases h_m01_0 : R.Adj (0, 0) (1, 0)
        · by_cases h_m01_1 : R.Adj (0, 1) (1, 1)
          · by_cases h_m01_2 : R.Adj (0, 2) (1, 2)
            · by_cases h1_01 : R.Adj (1, 0) (1, 1)
              · exact h_no_red (op_3721_ramsey_arrowing_p4_box_k3_red_p4 R (0, 0) (1, 0) (1, 1) (0, 1) h_m01_0 h1_01 h_m01_1.symm)
              by_cases h1_12 : R.Adj (1, 1) (1, 2)
              · exact h_no_red (op_3721_ramsey_arrowing_p4_box_k3_red_p4 R (0, 1) (1, 1) (1, 2) (0, 2) h_m01_1 h1_12 h_m01_2.symm)
              by_cases h1_02 : R.Adj (1, 0) (1, 2)
              · exact h_no_red (op_3721_ramsey_arrowing_p4_box_k3_red_p4 R (0, 0) (1, 0) (1, 2) (0, 2) h_m01_0 h1_02 h_m01_2.symm)
              by_cases h_m12_0 : R.Adj (1, 0) (2, 0)
              · by_cases h_m12_1 : R.Adj (1, 1) (2, 1)
                · by_cases h_m12_2 : R.Adj (1, 2) (2, 2)
                  · by_cases h2_01 : R.Adj (2, 0) (2, 1)
                    · exact h_no_red (op_3721_ramsey_arrowing_p4_box_k3_red_p4 R (1, 0) (2, 0) (2, 1) (1, 1) h_m12_0 h2_01 h_m12_1.symm)
                    by_cases h2_12 : R.Adj (2, 1) (2, 2)
                    · exact h_no_red (op_3721_ramsey_arrowing_p4_box_k3_red_p4 R (1, 1) (2, 1) (2, 2) (1, 2) h_m12_1 h2_12 h_m12_2.symm)
                    by_cases h2_02 : R.Adj (2, 0) (2, 2)
                    · exact h_no_red (op_3721_ramsey_arrowing_p4_box_k3_red_p4 R (1, 0) (2, 0) (2, 2) (1, 2) h_m12_0 h2_02 h_m12_2.symm)
                    by_cases h_m23_0 : R.Adj (2, 0) (3, 0)
                    · exact h_no_red (op_3721_ramsey_arrowing_p4_box_k3_red_p4 R (0, 0) (1, 0) (2, 0) (3, 0) h_m01_0 h_m12_0 h_m23_0)
                    · exact h_no_blue (op_3721_ramsey_arrowing_p4_box_k3_blue_p4 R (3, 0) (2, 0) (2, 1) (2, 2) (fun h => h_m23_0 h.symm) h2_01 h2_12)
                  · exact h_no_blue (op_3721_ramsey_arrowing_p4_box_k3_blue_p4 R (2, 2) (1, 2) (1, 0) (1, 1) (fun h => h_m12_2 h.symm) (fun h => h1_02 h.symm) h1_01)
                · exact h_no_blue (op_3721_ramsey_arrowing_p4_box_k3_blue_p4 R (2, 1) (1, 1) (1, 0) (1, 2) (fun h => h_m12_1 h.symm) (fun h => h1_01 h.symm) h1_02)
              · exact h_no_blue (op_3721_ramsey_arrowing_p4_box_k3_blue_p4 R (2, 0) (1, 0) (1, 1) (1, 2) (fun h => h_m12_0 h.symm) h1_01 h1_12)
            · exact h_no_blue (op_3721_ramsey_arrowing_p4_box_k3_blue_p4 R (1, 2) (0, 2) (0, 0) (0, 1) (fun h => h_m01_2 h.symm) (fun h => h0_02 h.symm) h0_01)
          · exact h_no_blue (op_3721_ramsey_arrowing_p4_box_k3_blue_p4 R (1, 1) (0, 1) (0, 0) (0, 2) (fun h => h_m01_1 h.symm) (fun h => h0_01 h.symm) h0_02)
        · exact h_no_blue (op_3721_ramsey_arrowing_p4_box_k3_blue_p4 R (1, 0) (0, 0) (0, 1) (0, 2) (fun h => h_m01_0 h.symm) h0_01 h0_12)
