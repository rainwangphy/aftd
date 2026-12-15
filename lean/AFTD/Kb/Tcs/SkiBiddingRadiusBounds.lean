import AFTD.Prelude
import AFTD.Kb.Tcs.SkiBiddingMode
import AFTD.Kb.Tcs.SkiBiddingMaxRadius
import AFTD.Kb.Tcs.SkiBiddingPositiveTest

/-!
# ski_bidding_radius_bounds

Topic: online_algorithms   Node: 1e9c2ff6f5f0

Provenance: helper lemma. Definition checks for OP-3623 on arXiv:2612.13287, Definitions 6.1 and 6.4, Theorem 6.7 and Section 7.

In either model at length n every mode has eigenvalue modulus at most n and the maximum radius is at most n. At length one the maximum radius equals one.
-/

theorem ski_bidding_radius_bounds (ski : Bool) (n : ℕ) :
    (∀ p q z d h A, ski_bidding_mode ski n p q z d h A → ‖z‖ ≤ (n:ℝ)) ∧
    ski_bidding_max_radius ski n ≤ (n:ℝ) ∧ ski_bidding_max_radius ski 1 = 1 := by
  have bound (N : ℕ) (p q z d h A) (m : ski_bidding_mode ski N p q z d h A) : ‖z‖ ≤ (N:ℝ) := by
    have e := m.2.2.2.1
    refine ski_bidding_positive_test m (fun _ => 1) (fun _ => 1) (fun i => i)
      (by simp) (by simp) (by simp) ?_ ?_ ?_
    · intro j l u
      simp only [ite_self]
      exact_mod_cast (e j l u : p j+1 ≤ j)
    · intro i l;rw [mul_one]
      exact_mod_cast (show i+1 ≤ N from l)
    · intro _ j l u;rw [mul_one]
      exact_mod_cast (show p j+1 ≤ N from (e j l u).le.trans_lt u)
  have up (N) : ski_bidding_max_radius ski N ≤ (N:ℝ) := by
    unfold ski_bidding_max_radius
    apply Real.sSup_le _ (by positivity)
    rintro _ ⟨p,q,z,d,h,A,m,rfl⟩
    exact bound N p q z d h A m
  refine ⟨bound n,up n,le_antisymm (by simpa using up 1) ?_⟩
  have ex : ski_bidding_mode ski 1 id (fun _ => 1) 1 (fun _ => 1) (fun _ => 0) (fun _ => 0) := by
    refine ⟨le_rfl,rfl,rfl,fun j l u => by omega,fun _ _ a _ => a,?_,rfl,?_,?_,?_,
      Or.inl ⟨1,le_rfl,le_rfl,one_ne_zero⟩⟩
    · intro i l
      exact ⟨le_rfl,le_rfl,l,fun _ a b => by change _ < 1 at b;omega⟩
    · intro j l u;omega
    · simp
    · intro _ j l u;omega
  unfold ski_bidding_max_radius
  apply le_csSup
  · refine ⟨1,?_⟩
    rintro _ ⟨p,q,z,d,h,A,m,rfl⟩
    simpa using bound 1 p q z d h A m
  exact ⟨_,_,_,_,_,_,ex,by simp⟩
