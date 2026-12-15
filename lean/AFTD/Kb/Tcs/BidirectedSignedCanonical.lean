import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraph

/-!
# bidirected_signed_canonical

Topic: graphs   Node: 88a774b22fcb

Provenance: helper lemma. step towards signed_cubic_zero_mean_congruent_six_flows_of_card_lt_eight

The canonical signed bidirected graph on Fin n with edge type Fin m: edge e goes from src e to tgt e, its source end has direction +1 and its target end has direction s e (with s e = ±1).
-/

/-- Canonical normalized signed graph: source directions +1, target directions s e. -/
def bidirected_signed_canonical {n m : ℕ} (src tgt : Fin m → Fin n) (s : Fin m → ℤ)
    (hs : ∀ e, s e = 1 ∨ s e = -1) : BidirectedMultigraph (Fin n) (Fin m) where
  src := src
  tgt := tgt
  srcDir := fun _ => 1
  tgtDir := s
  srcDir_mem := fun _ => Or.inl rfl
  tgtDir_mem := hs
