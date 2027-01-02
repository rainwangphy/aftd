import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# not_ulam_area_payment

Topic: combinatorics   Node: 946c8dc12fa6

Provenance: original. Related work: OP-4544, IN-4040. Conjecture 1 of arXiv:2403.02276 for common length three, arXiv:2612.40620 Section 6. Auxiliary rank question ulam_mean_rank_spread. See state/campaigns/ulam_three_anticode/rank-projection.md. The papers do not assert the auxiliary statements. The formulas and derivation are in state/campaigns/ulam_three_anticode/rank-area.md.

For every natural s≥1 the explicitly scaled UVoteArea quantities satisfy 4 times scale s plus minority s at most 3 times crossing s plus leading s. Also, for every natural k there is a natural s≥1 with area s at most crossing s and k times the difference crossing s minus area s strictly less than interaction s. Here P=scale s=(s+1)(s+2)(s+3)(s+4), crossing is P+6(s+3)(s+4)−72, area is P+6(s+1)(s+4)−8(s+4), minority is 2(s+3)(s+4), leading is P−6(s+1)(s+4) and interaction is 2(s+1)(s+4), with natural number subtraction. This is the arithmetic of a mixed rule with s regular positive voters, one distinguished positive voter and one negative voter.
-/

namespace UVoteArea

-- The quantities below are multiplied by 3 * scale.
def scale (s : ℕ) := (s+1)*(s+2)*(s+3)*(s+4)
def crossing (s : ℕ) := scale s + 6*(s+3)*(s+4) - 72
def area (s : ℕ) := scale s + 6*(s+1)*(s+4) - 8*(s+4)
def interaction (s : ℕ) := 2*(s+1)*(s+4)
def minority (s : ℕ) := 2*(s+3)*(s+4)
def leading (s : ℕ) := scale s - 6*(s+1)*(s+4)

lemma formulas (s : ℕ) (hs : 1 ≤ s) :
    crossing s = area s + 2*(10*s+4) ∧
    4*scale s + minority s ≤ 3*crossing s + leading s := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hs
  unfold crossing area minority leading scale
  have h₀ : 72 ≤ (1+r+1)*(1+r+2)*(1+r+3)*(1+r+4) + 6*(1+r+3)*(1+r+4) := by
    ring_nf
    omega
  have h₁ : 6*(1+r+1)*(1+r+4) ≤ (1+r+1)*(1+r+2)*(1+r+3)*(1+r+4) := by
    ring_nf
    omega
  have h₂ : 8*(1+r+4) ≤ (1+r+1)*(1+r+2)*(1+r+3)*(1+r+4) + 6*(1+r+1)*(1+r+4) := by
    ring_nf
    omega
  have t := Nat.sub_add_cancel h₀
  have u := Nat.sub_add_cancel h₁
  have v := Nat.sub_add_cancel h₂
  constructor <;> nlinarith only [t,u,v,Nat.zero_le r,Nat.zero_le (r^2)]

end UVoteArea
open UVoteArea

theorem not_ulam_area_payment :
    (∀ s : ℕ, 1 ≤ s → 4*scale s + minority s ≤ 3*crossing s + leading s) ∧
    (∀ k : ℕ, ∃ s : ℕ, 1 ≤ s ∧ area s ≤ crossing s ∧
      k * (crossing s - area s) < interaction s) := by
  constructor
  · exact fun s hs => (formulas s hs).2
  intro k
  let s := 10*k+1
  have hs : 1 ≤ s := by omega
  refine ⟨s,hs,?_,?_⟩
  · rw [(formulas s hs).1]; omega
  rw [(formulas s hs).1,Nat.add_sub_cancel_left]
  unfold interaction s
  nlinarith
