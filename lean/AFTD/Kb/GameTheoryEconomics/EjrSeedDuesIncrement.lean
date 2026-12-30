import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrSeedDuesLocal

/-!
# ejr_seed_dues_increment

Topic: social_choice   Node: b986a1b0d8c4

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. An approach to ejr_prepaid_schemes_exist that prices unsupported demands before making repairs. Uses the disjoint mark method and a separate reserve for remaining seed hits.

At a voter belonging to a newly purchased unmet demand, the increase in (t−1) times the balance plus t times the seed hits, together with (t−1) squared times the old price, is at least t(t−1) squared plus t squared for a seed.
-/

set_option maxHeartbeats 1200000
open EJRDues EJRThree EJRPrepaid Finset

theorem ejr_seed_dues_increment {t d u h : ℕ} (ht : 4 ≤ t)
    (mx : d+u ≤ 1) (cap : h ≤ t) :
    cash t d u h + t*(t-1)^2 + t^2*d ≤
      cash t d u (h+1) + (t-1)^2*fee t d u h := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  have eq : 4+k-1=3+k := by omega
  rcases (show d=1 ∧ u=0 ∨ d=0 ∧ u=0 ∨ d=0 ∧ u=1 by omega) with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp [cash,value,fee,eq]
    exact le_of_eq (by ring)
  · simp [cash,value,fee,eq ,
      min_eq_left (show h+1≤4+k+1 by omega),min_eq_left (show h≤4+k+1 by omega)]
    exact le_of_eq (by ring)
  rcases cap.eq_or_lt with rfl|l
  · simp [cash,value,fee,eq]
    exact le_of_eq (by ring)
  simp [cash,value,fee,eq,min_eq_left l.le,min_eq_left (show h+1≤4+k by omega),l.ne]
  exact le_of_eq (by ring)
