import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrSeedDuesLocal

/-!
# ejr_seed_dues_start

Topic: social_choice   Node: f5f183395120

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. An approach to ejr_prepaid_schemes_exist that prices unsupported demands before making repairs. Uses the disjoint mark method and a separate reserve for remaining seed hits.

For a fixed disjoint family of marks the payments after t+1 full copies and after t−1 copies plus the seed potential have a combined local identity. Both lists obey the initial hit and balance bounds required in their respective branches.
-/

set_option maxHeartbeats 1200000
open EJRDues EJRThree EJRPrepaid Finset

theorem ejr_seed_dues_start {t d m u : ℕ}
    (ht : 4 ≤ t) (md : m ≤ 1) (dd : d ≤ 1) (elig : u = (1-d)*(1-m)) :
    let h := 2*d+(t-1)*m
    let w := 2*d+(t+1)*m
    h ≤ t+1 ∧ 1 ≤ h+u ∧ full t d m ≤ 1+w ∧ full t d m + u ≤ 1+t ∧
    (t-1)*(2*t*(1+d)+2*t*(t-1)*m+2*((1-d)*m)) + t*(t+1)*d =
        cash t d u h + (t-1)*t*full t d m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  subst u
  rcases (show d=0 ∨ d=1 by omega) with rfl|rfl <;>
    rcases (show m=0 ∨ m=1 by omega) with rfl|rfl <;>
    simp [cash,value,full,show 4+k-1=3+k by omega,show 2+(3+k)=4+k+1 by omega,
      min_eq_left (show 3+k≤4+k+1 by omega)] <;>
    repeat' first | apply And.intro | omega | ring
