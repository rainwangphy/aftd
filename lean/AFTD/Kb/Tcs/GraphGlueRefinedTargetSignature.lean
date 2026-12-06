import AFTD.Prelude
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo
import AFTD.Kb.Tcs.GraphGlueRootedCount
import AFTD.Kb.Tcs.GraphGlueRootedPairCount
import AFTD.Kb.Tcs.GraphGlueRightRootedCount
import AFTD.Kb.Tcs.ConnectedRootTwoVertexProductBound
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwoPos
import AFTD.Kb.Tcs.CutVertexTerminalRefinedSignatureArithmetic
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# graph_glue_refined_target_signature

Topic: graphs   Node: b8e34ce9a594

Provenance: helper lemma. Propagation of refined terminal-target counts toward arXiv:2612.00029, Conjecture 1.

Glue connected graphs H and K at x and r. If z is distinct from r, belongs to at most half the r-rooted connected sets of K, and has no more rooted sets than r in K, then its target signature in the glued graph satisfies the displayed half and refined inequalities relative to any H root y.
-/

private lemma graph_glue_refined_target_signature_two_le_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u v : V) :
    connected_vertex_subset_count_through_two G u v ≤ connected_vertex_subset_count_through G u := by
  unfold connected_vertex_subset_count_through_two connected_vertex_subset_count_through
  apply Finset.card_le_card
  intro S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

private lemma graph_glue_refined_target_signature_two_le_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u v : V) :
    connected_vertex_subset_count_through_two G u v ≤ connected_vertex_subset_count_through G v := by
  unfold connected_vertex_subset_count_through_two connected_vertex_subset_count_through
  apply Finset.card_le_card
  intro S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

private lemma graph_glue_refined_target_signature_two_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) :
    connected_vertex_subset_count_through_two G v v = connected_vertex_subset_count_through G v := by
  unfold connected_vertex_subset_count_through_two connected_vertex_subset_count_through
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

private lemma graph_glue_refined_target_signature_arith (hy hx C hKr hKz gK : ℤ)
    (hC : 1 ≤ C) (hg0 : 0 ≤ gK)
    (hyC : C ≤ hy) (hKzg : gK ≤ hKz)
    (prod : hx + C^2 ≤ C*(hy+1))
    (hord : hKz ≤ hKr) (hhalf : 2*gK ≤ hKr) :
    2*(C*gK) ≤ hy + C*(hKr-1) ∧
      hKz + gK*(hx-1) ≤ (C*gK)*(hy + C*(hKr-1) - 2*(C*gK)) + (hy + C*(hKr-1)) := by
  have hC0 : (0:ℤ) ≤ C := by linarith
  have hhalf1 : (0:ℤ) ≤ hKr - 2*gK := by linarith
  have hord1 : (0:ℤ) ≤ hKr - hKz := by linarith
  have hzg1 : (0:ℤ) ≤ hKz - gK := by linarith
  have hC1 : (0:ℤ) ≤ C - 1 := by linarith
  have hhy : (0:ℤ) ≤ hy - C := by linarith
  have key1 : (0:ℤ) ≤ C*(hKr - 2*gK) := mul_nonneg hC0 hhalf1
  have key2 : (0:ℤ) ≤ (C*C*gK)*(hKr - 2*gK) := by
    have a : (0:ℤ) ≤ C*C := mul_nonneg hC0 hC0
    have b : (0:ℤ) ≤ C*C*gK := mul_nonneg a hg0
    exact mul_nonneg b hhalf1
  have key3 : (0:ℤ) ≤ C*(hKr - hKz) := mul_nonneg hC0 hord1
  have key4 : (0:ℤ) ≤ (C-1)*(hKz - gK) := mul_nonneg hC1 hzg1
  refine ⟨?_, ?_⟩
  · nlinarith [key1, hhalf]
  · nlinarith [key2, key3, key4, hhy, hhalf, hord, hKzg, prod, hC]

theorem graph_glue_refined_target_signature {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x y : V) (r z : W) (hz : z ≠ r)
    (hH : H.Connected) (hK : K.Connected)
    (half : 2 * connected_vertex_subset_count_through_two K r z ≤ connected_vertex_subset_count_through K r)
    (order : connected_vertex_subset_count_through K z ≤ connected_vertex_subset_count_through K r) :
    let G := graph_glue_at_root H K x r
    let h := connected_vertex_subset_count_through G (Sum.inl y)
    let q := connected_vertex_subset_count_through_two G (Sum.inl y) (Sum.inr ⟨z,hz⟩)
    2*q ≤ h ∧ connected_vertex_subset_count_through G (Sum.inr ⟨z,hz⟩) ≤ q*(h-2*q)+h := by
  dsimp only
  set hy : ℤ := (connected_vertex_subset_count_through H y : ℤ) with hhy
  set hx : ℤ := (connected_vertex_subset_count_through H x : ℤ) with hhx
  set C : ℤ := (connected_vertex_subset_count_through_two H y x : ℤ) with hCdef
  set hKr : ℤ := (connected_vertex_subset_count_through K r : ℤ) with hKrdef
  set hKz : ℤ := (connected_vertex_subset_count_through K z : ℤ) with hKzdef
  set gK : ℤ := (connected_vertex_subset_count_through_two K r z : ℤ) with hgKdef
  set hhn : ℕ := connected_vertex_subset_count_through (graph_glue_at_root H K x r) (Sum.inl y) with hhndef
  set qqn : ℕ := connected_vertex_subset_count_through_two (graph_glue_at_root H K x r) (Sum.inl y) (Sum.inr ⟨z,hz⟩) with qqndef
  set zzn : ℕ := connected_vertex_subset_count_through (graph_glue_at_root H K x r) (Sum.inr ⟨z,hz⟩) with zzndef
  have hC : (1:ℤ) ≤ C := by
    rw [hCdef]
    have hpos := connected_vertex_subset_count_through_two_pos H y x hH
    have : (0:ℤ) < (connected_vertex_subset_count_through_two H y x : ℤ) := by exact_mod_cast hpos
    linarith
  have hg0 : (0:ℤ) ≤ gK := by
    rw [hgKdef]
    have hpos := connected_vertex_subset_count_through_two_pos K r z hK
    have : (0:ℤ) < (connected_vertex_subset_count_through_two K r z : ℤ) := by exact_mod_cast hpos
    linarith
  have hyC : C ≤ hy := by
    rw [hCdef, hhy]
    exact_mod_cast graph_glue_refined_target_signature_two_le_left H y x
  have hKzg : gK ≤ hKz := by
    rw [hgKdef, hKzdef]
    exact_mod_cast graph_glue_refined_target_signature_two_le_right K r z
  have hord : hKz ≤ hKr := by
    rw [hKzdef, hKrdef]
    exact_mod_cast order
  have hhalf : 2*gK ≤ hKr := by
    rw [hgKdef, hKrdef]
    exact_mod_cast half
  have prod : hx + C^2 ≤ C*(hy+1) := by
    by_cases hxy : x = y
    · have hxhy : hx = hy := by rw [hhx, hhy, hxy]
      have hChy : C = hy := by
        rw [hCdef, hhy, hxy]
        rw [graph_glue_refined_target_signature_two_self H y]
      rw [hxhy, hChy]; nlinarith
    · rw [hCdef, hhy, hhx]
      have pb := connected_root_two_vertex_product_bound H y x hH (Ne.symm hxy)
      have pbz : ((connected_vertex_subset_count_through H x + (connected_vertex_subset_count_through_two H y x)^2 : ℕ):ℤ)
          ≤ ((connected_vertex_subset_count_through_two H y x * (connected_vertex_subset_count_through H y + 1) : ℕ):ℤ) := by
        exact_mod_cast pb
      push_cast at pbz
      exact pbz
  have arith := graph_glue_refined_target_signature_arith hy hx C hKr hKz gK hC hg0 hyC hKzg prod hord hhalf
  have hid_h : (hhn:ℤ) = hy + C*(hKr-1) := by
    rw [hhndef, hhy, hCdef, hKrdef]
    exact graph_glue_rooted_count H K x y r
  have hid_q : (qqn:ℤ) = C*gK := by
    rw [qqndef, graph_glue_rooted_pair_count H K x y r z hz, hCdef, hgKdef, Nat.cast_mul]
  have hid_z : (zzn:ℤ) = hKz + gK*(hx-1) := by
    rw [zzndef, hKzdef, hgKdef, hhx]
    exact graph_glue_right_rooted_count H K x r z hz
  have h2z : 2*(qqn:ℤ) ≤ (hhn:ℤ) := by
    rw [hid_q, hid_h]; exact arith.1
  have h2q : 2*qqn ≤ hhn := by exact_mod_cast h2z
  refine ⟨h2q, ?_⟩
  have key : (zzn:ℤ) ≤ (qqn:ℤ)*((hhn:ℤ)-2*(qqn:ℤ)) + (hhn:ℤ) := by
    rw [hid_z, hid_q, hid_h]; exact arith.2
  have hcast : ((qqn*(hhn-2*qqn)+hhn : ℕ):ℤ) = (qqn:ℤ)*((hhn:ℤ)-2*(qqn:ℤ))+(hhn:ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h2q]
    push_cast; ring
  rw [← hcast] at key
  exact_mod_cast key
