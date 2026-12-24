import AFTD.Prelude

/-!
# condorcet_clock_shared_cap_obstruction

Topic: social_choice   Node: 2919a17d0963

Provenance: helper lemma. OP-4157, IN-2704. Independent time comparison for the competing-clock construction. See state/campaigns/condorcet_four_tools/clock_band.md. See also branch_clock.md, experiments 77067 and 77071. No assertion about elections follows.

For the explicit rational clock sums in AnchorCredit, total early plus late credit exceeds .7 but after scaling to .50015 credit the early part still exceeds .4275. These sums test one common clock with three replies to it and three private inputs each.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace AnchorCredit
set_option maxHeartbeats 3000000

def fast : ℚ := 21/50
def slow : ℚ := 1-fast
def target : ℚ := 10003/20000
def mass (n k : ℕ) : ℚ := (Nat.choose n k : ℚ) * fast^k * slow^(n-k)
def score : ℚ := slow^4 + mass 4 1 + mass 4 2 / 2 + mass 4 3 / 3 + mass 4 4 / 4
def keep : ℚ := target / score
def coeff (s : ℕ) (i : ℕ) : ℚ := keep * mass 3 i / (i+s : ℕ)
def poly (s : ℕ) (i : ℕ) : ℚ :=
  if i = 0 then 1-coeff s 1-coeff s 2-coeff s 3 else coeff s i
def retired (i : ℕ) : ℚ :=
  poly 0 i - if i = 0 then 0 else keep * mass 3 i

def four (f : ℕ → ℚ) := f 0 + f 1 + f 2 + f 3
def moment (f : ℕ → ℚ) (r : ℕ) :=
  four fun i => four fun j => four fun k =>
    if i+j+k+r = 0 then 0 else
      f i * f j * f k / ((i+j+k+r : ℕ) : ℚ)

def early := fast * moment (poly 1) 1 + slow * (moment (poly 0) 0 - moment retired 0)
def late := slow * (poly 0 0)^3
end AnchorCredit

theorem condorcet_clock_shared_cap_obstruction :
    let W := AnchorCredit.early + AnchorCredit.late
    7/10 < W ∧
      171/400 < AnchorCredit.target * AnchorCredit.early / W := by
  decide +kernel
