import AFTD.Prelude
import AFTD.Kb.Tcs.TokenSlideStep

/-!
# TokenSlidePath

Topic: graphs   Node: d9b2d495243d

Provenance: formalization of a published result. Source: arXiv:2612.35252 Sec. 2

A token-sliding sequence of length n from independent set I to J is an n-step walk in the reconfiguration graph where consecutive independent sets are related by a single token slide.
-/

/-- Length-indexed token sliding reconfiguration sequence. -/
inductive TokenSlidePath {V : Type*} [DecidableEq V] (G : SimpleGraph V) : ℕ → Finset V → Finset V → Prop where
  | refl (I : Finset V) (h : G.IsIndepSet (I : Set V)) : TokenSlidePath G 0 I I
  | step {n : ℕ} {I J K : Finset V} : TokenSlidePath G n I J → token_slide_step G J K → TokenSlidePath G (n + 1) I K
