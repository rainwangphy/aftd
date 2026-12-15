import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraph

/-!
# bidirected_normalize_srcDir

Topic: graphs   Node: 27c401776948

Provenance: helper lemma. step towards signed_cubic_zero_mean_congruent_six_flows_of_card_lt_eight

Normalize all source end directions of a bidirected multigraph to +1, moving the information into the target directions: srcDir := 1 and tgtDir e := srcDir e * tgtDir e.
-/

/-- Rewrite a bidirected multigraph with all source directions +1 and target directions the edge sign product. -/
def bidirected_normalize_srcDir {V E : Type*} (G : BidirectedMultigraph V E) : BidirectedMultigraph V E where
  src := G.src
  tgt := G.tgt
  srcDir := fun _ => 1
  tgtDir := fun e => G.srcDir e * G.tgtDir e
  srcDir_mem := fun _ => Or.inl rfl
  tgtDir_mem := fun e => by
    obtain (h | h) := G.srcDir_mem e <;> obtain (h' | h') := G.tgtDir_mem e <;>
      simp [h, h']
