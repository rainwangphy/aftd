import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_seed_rank_cap

Topic: social_choice   Node: a9009a92c460

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. Arithmetic of experiment 95024 on a proposed induction making the zero-price surplus proportional to the number of disjoint demands. This is separate from the unrestricted seed alternative.

At ratio t=k+7 a family with t−1 ordinary cores and t−2 positions has the following payment obstruction. Under the three necessary accounting bounds, with the shorter lists containing one full block per position, the margin g is strictly below four times the seed packet size z for every k.
-/

open Finset

theorem ejr_seed_rank_cap (k W L q z b g : ℕ)
    (hW : 0 < W) (hq : q = (k+7)^4*W) (hz : z+1 = (k+7)^3*W)
    (hb : b+W = q+1)
    (pay : q*L+g ≤ (k+6)^2*b + (k+5)*(q+1) + (k+8)*(k+6)*z + W*L)
    (full : L < (k+6)*(k+8) →
      ∃ u, L = (k+5)*(k+8)+u ∧
        q*L+g ≤ (k+6)^2*b + (k+5)*(q+1) + ((k+8)+(k+5)^2+u)*z + W*L ∧
        q*L+g+u*(k+7) ≤ (k+5)*(k+7)*(q+1)+((k+8)+(k+5)^2)*z+u*(q+1+z)) :
    g < 4*z := by
  have hqW : W ≤ q := by
    rw [hq]
    exact Nat.le_mul_of_pos_left W (by positivity)
  have cut : L < (k+6)*(k+8) := by
    by_contra! le
    obtain ⟨l,eqL⟩ := Nat.exists_eq_add_of_le le
    rw [eqL] at pay
    linarith only [Nat.mul_le_mul_right l hqW,pay,Nat.zero_le g,
      congrArg (fun x => (k+6)^2*x) hb,congrArg (fun x => (k+8)*(k+6)*x) hz,
      congrArg (fun x => ((k+6)*(k+8))*x) hq,congrArg (fun x => (k+6)^2*x) hq,
      congrArg (fun x => (k+5)*x) hq, hW,Nat.zero_le (k*W),Nat.zero_le (k^2*W),
      Nat.zero_le (k^3*W),Nat.zero_le k]
  obtain ⟨u,eq,p2,p3⟩ := full cut
  have lim : u ≤ k+7 := by linarith only [eq,cut]
  have lim2 : u ≤ k+6 := by
    by_contra! big
    have ueq : u = k+7 := by omega
    rw [ueq] at eq p2
    rw [eq] at p2
    linarith only [p2,Nat.zero_le g,
      congrArg (fun x => (k+6)^2*x) hb,congrArg (fun x => ((k+8)+(k+5)^2+(k+7))*x) hz,
      congrArg (fun x => ((k+5)*(k+8)+(k+7))*x) hq,congrArg (fun x => (k+6)^2*x) hq,
      congrArg (fun x => (k+5)*x) hq,hW,Nat.mul_le_mul_left k (show 1 ≤ W from hW),
      Nat.zero_le (k*W),Nat.zero_le (k^2*W),Nat.zero_le (k^3*W),Nat.zero_le (k^4*W)]
  rw [eq] at p3
  have eqz : (k+7)*(z+1) = q := by rw [hz,hq]; ring
  have zp : 0<z := by
    have le := Nat.mul_le_mul (Nat.pow_le_pow_left (show 7 ≤ k+7 by omega) 3) (show 1≤W from hW)
    omega
  by_cases eu : u=0
  · subst u
    linarith only [p3,congrArg (fun x => (k+5)*x) eqz,zp,Nat.zero_le (k*z)]
  linarith only [p3,congrArg (fun x => (k+5)*x) eqz,Nat.mul_le_mul_right z lim2,
    Nat.zero_le (u*k),Nat.pos_of_ne_zero eu]
