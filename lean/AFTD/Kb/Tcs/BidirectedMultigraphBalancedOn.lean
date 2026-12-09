import AFTD.Prelude

/-!
# bidirected_multigraph_balanced_on

Topic: graphs   Node: b008ac4f26e4

Provenance: original. Related work: Lu, Luo, Schubert, Steffen and Zhang, Flows on signed graphs without long barbells, Theorem 3.5 and Problem 3.14, https://arxiv.org/pdf/1908.11004. The exact criterion with oriented-sum compatibility is proposed here.

Given arbitrary types V and E with decidable equality on V, functions src,tgt from E to V, Boolean end-direction functions srcOut,tgtOut on E, and a finite vertex subset S represented by a Finset V, define a proposition. There exists a Boolean label c on all of V such that for every edge e with src(e) in S and tgt(e) in S, srcOut(e) and tgtOut(e) are equal if and only if c(src(e)) and c(tgt(e)) differ. This means the induced signed multigraph on this finite S can be switched to all-positive.
-/

def bidirected_multigraph_balanced_on {V E : Type*} [DecidableEq V] (src tgt : E → V) (srcOut tgtOut : E → Bool) (S : Finset V) : Prop := ∃ c : V → Bool, ∀ e, src e ∈ S → tgt e ∈ S → (srcOut e = tgtOut e ↔ c (src e) ≠ c (tgt e))
