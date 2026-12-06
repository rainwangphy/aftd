import AFTD.Prelude
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo
import AFTD.Kb.Tcs.GraphGlueRootedCount
import AFTD.Kb.Tcs.GraphGlueRootedPairCount
import AFTD.Kb.Tcs.GraphGlueRightRootedCount
import AFTD.Kb.Tcs.ConnectedRootTwoVertexProductBound
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwoPos
import AFTD.Kb.Tcs.CutVertexTerminalStrongSignatureArithmetic
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# graph_glue_strong_target_signature

Topic: graphs   Node: 656472fb2f59

Provenance: helper lemma. Terminal-block target signatures toward arXiv:2612.00029, Conjecture 1.

If the terminal target in K satisfies the half bound and the stronger target-only bound, then the same bounds hold after gluing K to a connected rooted graph H, relative to any root of H.
-/

lemma graph_glue_strong_target_signature_two_le_left {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u v : V) :
    connected_vertex_subset_count_through_two G u v ≤ connected_vertex_subset_count_through G u := by
  dsimp [connected_vertex_subset_count_through_two, connected_vertex_subset_count_through]
  apply Finset.card_le_card
  intro S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

lemma graph_glue_strong_target_signature_two_self {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) :
    connected_vertex_subset_count_through_two G v v = connected_vertex_subset_count_through G v := by
  dsimp [connected_vertex_subset_count_through_two, connected_vertex_subset_count_through]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

theorem graph_glue_strong_target_signature {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x y : V) (r z : W) (hz : z ≠ r)
    (hH : H.Connected) (hK : K.Connected)
    (half : 2 * connected_vertex_subset_count_through_two K r z ≤ connected_vertex_subset_count_through K r)
    (strong : connected_vertex_subset_count_through K z ≤
       connected_vertex_subset_count_through_two K r z *
        (connected_vertex_subset_count_through K r - 2*connected_vertex_subset_count_through_two K r z) +
        connected_vertex_subset_count_through_two K r z + 1) :
    let G := graph_glue_at_root H K x r
    let h := connected_vertex_subset_count_through G (Sum.inl y)
    let q := connected_vertex_subset_count_through_two G (Sum.inl y) (Sum.inr ⟨z,hz⟩)
    2*q ≤ h ∧ connected_vertex_subset_count_through G (Sum.inr ⟨z,hz⟩) ≤ q*(h-2*q)+q+1 := by
  dsimp only
  set hy : ℤ := (connected_vertex_subset_count_through H y : ℤ) with hhy
  set hx : ℤ := (connected_vertex_subset_count_through H x : ℤ) with hhx
  set C : ℤ := (connected_vertex_subset_count_through_two H y x : ℤ) with hCdef
  set hKr : ℤ := (connected_vertex_subset_count_through K r : ℤ) with hKrdef
  set hKz : ℤ := (connected_vertex_subset_count_through K z : ℤ) with hKzdef
  set g : ℤ := (connected_vertex_subset_count_through_two K r z : ℤ) with hgdef
  set hhn : ℕ := connected_vertex_subset_count_through (graph_glue_at_root H K x r) (Sum.inl y) with hhndef
  set qqn : ℕ := connected_vertex_subset_count_through_two (graph_glue_at_root H K x r) (Sum.inl y) (Sum.inr ⟨z,hz⟩) with qqndef
  set zzn : ℕ := connected_vertex_subset_count_through (graph_glue_at_root H K x r) (Sum.inr ⟨z,hz⟩) with zzndef
  set a : ℤ := hy - C
  set d : ℤ := hx - C
  set p : ℤ := hKr - g
  set s : ℤ := hKz - g
  have hyC : C ≤ hy := by
    rw [hCdef, hhy]
    exact_mod_cast graph_glue_strong_target_signature_two_le_left H y x
  have ha : 0 ≤ a := by
    dsimp [a]; linarith
  have hc : 1 ≤ C := by
    rw [hCdef]
    have hpos := connected_vertex_subset_count_through_two_pos H y x hH
    have : (0:ℤ) < (connected_vertex_subset_count_through_two H y x : ℤ) := by exact_mod_cast hpos
    linarith
  have hg0 : 0 ≤ g := by
    rw [hgdef]
    have hpos := connected_vertex_subset_count_through_two_pos K r z hK
    have : (0:ℤ) < (connected_vertex_subset_count_through_two K r z : ℤ) := by exact_mod_cast hpos
    linarith
  have hhalf : 2*g ≤ hKr := by
    rw [hgdef, hKrdef]
    exact_mod_cast half
  have hpg : g ≤ p := by
    dsimp [p]; linarith
  have hs : s ≤ g*(p-g)+1 := by
    have hstrong : (connected_vertex_subset_count_through K z : ℤ) ≤
        (connected_vertex_subset_count_through_two K r z *
          (connected_vertex_subset_count_through K r - 2*connected_vertex_subset_count_through_two K r z) +
          connected_vertex_subset_count_through_two K r z + 1 : ℕ) := by
      exact_mod_cast strong
    push_cast at hstrong
    rw [Nat.cast_sub half] at hstrong
    push_cast at hstrong
    dsimp [s, p, hKz, hKr, g]
    linarith
  have hda : d ≤ C * a := by
    by_cases hxy : x = y
    · have hxhy : hx = hy := by rw [hhx, hhy, hxy]
      have hChy : C = hy := by
        rw [hCdef, hhy, hxy, graph_glue_strong_target_signature_two_self H y]
      dsimp [d, a]
      rw [hxhy, hChy]
      linarith
    · have pb := connected_root_two_vertex_product_bound H y x hH (Ne.symm hxy)
      have pbz : ((connected_vertex_subset_count_through H x + (connected_vertex_subset_count_through_two H y x)^2 : ℕ):ℤ)
          ≤ ((connected_vertex_subset_count_through_two H y x * (connected_vertex_subset_count_through H y + 1) : ℕ):ℤ) := by
        exact_mod_cast pb
      push_cast at pbz
      dsimp [d, a, hx, hy, C] at *
      linarith
  have arith := cut_vertex_terminal_strong_signature_arithmetic a C d p g s ha hc hg0 hpg hs hda
  have hid_h : (hhn:ℤ) = a + C*(p+g) := by
    rw [hhndef, graph_glue_rooted_count H K x y r, ← hhy, ← hCdef, ← hKrdef]
    dsimp [a, p]
    ring
  have hid_q : (qqn:ℤ) = C*g := by
    rw [qqndef, graph_glue_rooted_pair_count H K x y r z hz, hCdef, hgdef, Nat.cast_mul]
  have hid_z : (zzn:ℤ) = s + g*d + (qqn:ℤ) := by
    rw [zzndef, graph_glue_right_rooted_count H K x r z hz, ← hKzdef, ← hgdef, ← hhx, hid_q]
    dsimp [s, d]
    ring
  have h2z : 2*(qqn:ℤ) ≤ (hhn:ℤ) := by
    rw [hid_q, hid_h]; exact arith.1
  have h2q : 2*qqn ≤ hhn := by exact_mod_cast h2z
  refine ⟨h2q, ?_⟩
  have key : (zzn:ℤ) ≤ (qqn:ℤ)*((hhn:ℤ)-2*(qqn:ℤ)) + (qqn:ℤ) + 1 := by
    rw [hid_z, hid_q, hid_h]
    have := arith.2
    linarith
  have hcast : ((qqn*(hhn-2*qqn)+qqn+1 : ℕ):ℤ) = (qqn:ℤ)*((hhn:ℤ)-2*(qqn:ℤ))+(qqn:ℤ)+1 := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub h2q]
    push_cast; ring
  rw [← hcast] at key
  exact_mod_cast key
