import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsWeightedUncovered

/-!
# online_wus_winner

Topic: social_choice   Node: d1e2ebbfe1d7

Provenance: formalization of a published result. Source: arXiv:2611.30683, Section 4, Algorithm 3

Given a finite type of voters V, candidate type C with decidable equality, preference profile prof : V → LinearOrder C, and a sequence of candidates c : ℕ → C, online_wus_winner prof c : ℕ → C is defined recursively: at round 0 the winner is c 0; at round s + 1, with candidate finset Ct1 = (Finset.range (s + 2)).image c and phi = (Real.sqrt 5 - 1) / 2, if the previous winner online_wus_winner prof c s satisfies is_weighted_uncovered prof phi Ct1 then the winner is online_wus_winner prof c s, otherwise the winner is c (s + 1).
-/

/-- Algorithm 3: online weighted uncovered set rule keeping the incumbent if still phi-weighted uncovered, else switching to the challenger. -/
noncomputable def online_wus_winner {V C : Type*} [Fintype V] [DecidableEq C]
    (prof : V → LinearOrder C) (c : ℕ → C) : ℕ → C := fun t =>
  @Nat.rec (fun _ => C)
    (c 0)
    (fun s ih =>
      let Ct1 := (Finset.range (s + 2)).image c
      let phi := (Real.sqrt 5 - 1) / 2
      @ite C (is_weighted_uncovered prof phi Ct1 ih) (Classical.propDecidable _)
        ih
        (c (s + 1)))
    t
