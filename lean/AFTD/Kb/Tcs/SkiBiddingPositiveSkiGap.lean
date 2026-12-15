import AFTD.Prelude
import AFTD.Kb.Tcs.SkiBiddingMode
import AFTD.Kb.Tcs.SkiBiddingPositiveTest
import AFTD.Kb.Tcs.MultislopeSkiRentalCubicPerronGap

/-!
# ski_bidding_positive_ski_gap

Topic: online_algorithms   Node: e9d2599e9e01

Provenance: helper lemma. Reduction for OP-3623 using AFTD multislope_ski_rental_cubic_perron_gap and the positive modes of Lemma 6.6 of arXiv:2612.13287.

There is c>0 such that for every ski mode at length n with complex eigenvalue z, if the same table p,q has a real mode with eigenvalue r>0 and strictly positive active d and h entries then n²(3−‖z‖)³≥c.
-/

theorem ski_bidding_positive_ski_gap :
    ∃ c : ℝ, 0 < c ∧ ∀ n p q z d h A, ski_bidding_mode true n p q z d h A →
    ∀ (r : ℝ) (D H a : ℕ → ℝ), 0 < r →
    (∀ j, 1 ≤ j → j ≤ n → 0 < D j) → (∀ j, 1 ≤ j → j < n → 0 < H j) →
    ski_bidding_mode true n p q r (fun j => D j) (fun j => H j) (fun j => a j) →
    c ≤ (n:ℝ)^2*(3-‖z‖)^3 := by
  obtain ⟨c,pc,g⟩ := multislope_ski_rental_cubic_perron_gap
  refine ⟨c,pc,?_⟩
  intro n p q z d h A m r D H a pr pD pH w
  obtain ⟨pn,s,t,b,l,v,f,e,u,y,_⟩ := w
  dsimp only at f u y
  have a0 : a 0=0 := by exact_mod_cast f
  have step (j) (i : 1 ≤ j) (k : j < n) : a j = a (p j)+H j := by
    have h := e j i k
    simp only [if_true] at h
    exact_mod_cast h
  have dd (i) (k : i < n) : r*D (i+1) = a i + D (q i) := by exact_mod_cast u i k
  have hh (j) (i : 1 ≤ j) (k : j < n) : r*H j = a (p j)+D j := by exact_mod_cast y rfl j i k
  have old : c ≤ (n:ℝ)^2*(3-r)^3 := by
    refine g n pn p q s t b l v D a r pr a0 pD ?_ dd
    intro j i k
    rw [step _ i k];linarith [hh _ i k]
  have t : ‖z‖ ≤ r := ski_bidding_positive_test m D H a pD (fun _ => pH) a0.ge
    (fun j i k => (step j i k).ge) (fun j k => (dd j k).ge) (fun _ j i k => (hh j i k).ge)
  exact old.trans (mul_le_mul_of_nonneg_left
    (Odd.strictMono_pow (by decide : Odd 3) |>.monotone (by linarith)) (sq_nonneg _))
