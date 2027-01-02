import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamBallLayoutBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ulam_layout_rate_lower

Topic: combinatorics   Node: ee53d47de7ff

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/layout-3959.md

Write ULayoutRate t C for the requirement that every t-sharing family of permutations of n=d+t letters admits a t-element mark set and a subfamily G distinguished by the positions of the other labels, with (C+1)|F|≤C n!/t!+|G|. For every t≥4 any such natural C must be at least t.
-/

open Finset UBound

def ULayoutRate (t C : ℕ) : Prop :=
  ∀ n d : ℕ, n = d+t → ∀ F : Fam n, Anti F d →
    ∃ (S : Pool n) (G : Fam n), S.card = t ∧ G ⊆ F ∧
      (∀ a ∈ G, ∀ b ∈ G, (∀ i ∉ S, pos a i = pos b i) → a = b) ∧
      (C+1)*F.card ≤ C*n.descFactorial d + G.card

theorem ulam_layout_rate_lower (t C : ℕ) (ht : 4 ≤ t) (h : ULayoutRate t C) :
    t ≤ C := by
  obtain ⟨F,anti,big,bound⟩ := ulam_ball_layout_bound t ht
  obtain ⟨S,G,st,gf,inj,gain⟩ := h (t+2) 2 (by omega) F anti
  have cap := bound S G st gf inj
  have price : (t+2).descFactorial 2 = (t+1)*(t+2) := by
    rw [Nat.descFactorial_succ,Nat.descFactorial_one,show t+2-1=t+1 by omega]
  rw [price] at gain
  by_contra! no
  linarith only [Nat.mul_le_mul_left (C+1) big,cap,gain,Nat.mul_le_mul_left t (show C+1 ≤ t by omega),ht]
