import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.Op4040ZonalLowering
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op4040_angular_jump_obstructions

Topic: combinatorics   Node: 6113d9da10c7

Provenance: helper lemma. OP-4040, IN-2827. Auxiliary comparisons proposed in session IN-2586 for the cubic variation in op4040_third_sign, in the design linear program of arXiv:2612.00830 for the unequal-radius problem related to arXiv:2612.17520. Experiments 77121, 77126 and 79918. These are tests of the proposed method only.

In dimension three let Z_k be the normalized spherical zonal polynomial and set q_k(v)=(1−Z_k(v))/(k(k+1)) for k≥1. Two proposed inequalities for angular jumps fail separately. At v=0 one has q_8(v)<q_10(v). At v=183/184 one has 2(q_1(v)−q_80(v))<81·82(q_81(v)−q_80(v)).
-/

set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

namespace DesignJump

lemma degreeOne (t : ℝ) : spherical_zonal_term 3 1 t = t := by
  have h := (op4040_zonal_lowering 3 (by decide) 0 t).2
  norm_num [(spherical_zonal_term_one 3 0 (by decide)).2] at h
  linarith

-- Consecutive values at a/b, with the same positive denominator.
def row (a b : ℤ) : ℕ → ℤ × ℤ × ℤ
  | 0 => (b,a,b)
  | n+1 =>
    let (u,v,d) := row a b n
    ((n+2:ℤ)*b*v, (2*(n:ℤ)+3)*a*v-((n:ℤ)+1)*b*u, ((n:ℤ)+2)*b*d)

lemma valid (a b : ℤ) (hb : 0 < b) (t : ℝ) (e : (a:ℝ) = (b:ℝ)*t) (n : ℕ) :
    0 < (row a b n).2.2 ∧
    ((row a b n).1 : ℝ) = ((row a b n).2.2 : ℝ) * spherical_zonal_term 3 n t ∧
    ((row a b n).2.1 : ℝ) = ((row a b n).2.2 : ℝ) * spherical_zonal_term 3 (n+1) t := by
  induction n with
  | zero =>
    simpa only [row,Nat.zero_add,(spherical_zonal_term_one 3 0 (by decide)).2,mul_one,degreeOne] using
      And.intro hb (And.intro (rfl : (b:ℝ) = b) e)
  | succ n ih =>
    obtain ⟨hd,hu,hv⟩ := ih
    have h := (op4040_zonal_lowering 3 (by decide) (n+1) t).2
    norm_num at h
    simp only [row]
    refine ⟨by positivity,?_,?_⟩
    · push_cast
      rw [hv]
      ring
    push_cast
    rw [hu,hv,e]
    linear_combination -(b:ℝ) * ((row a b n).2.2 : ℝ) * h

lemma jumpCheck :
    let r := row 183 184 80
    81 * (183 * r.2.2 - 184 * r.2.1) > 83 * 184 * (r.2.2 - r.1) := by
  decide +kernel

lemma adjacent (u v d : ℤ) (hd : 0 < d) (s t : ℝ)
    (hu : (u:ℝ) = (d:ℝ)*s) (hv : (v:ℝ) = (d:ℝ)*t)
    (h : 81 * (183*d - 184*v) > 83 * 184 * (d-u)) :
    2 * ((1-183/184)/2 - (1-s)/(80*81)) <
      (81*82) * ((1-t)/(81*82) - (1-s)/(80*81)) := by
  have z : (81:ℝ) * (183*d - 184*v) > 83 * 184 * (d - (u:ℝ)) := by exact_mod_cast h
  rw [hu,hv] at z
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (d:ℝ) by exact_mod_cast hd.le)
  linarith only [z]

end DesignJump

open DesignJump

theorem op4040_angular_jump_obstructions :
    let q (k : ℕ) (v : ℝ) := (1 - spherical_zonal_term 3 k v) / ((k:ℝ)*(k+1))
    q 8 0 < q 10 0 ∧
    2 * (q 1 (183/184) - q 80 (183/184)) <
      (81*82) * (q 81 (183/184) - q 80 (183/184)) := by
  intro q
  constructor
  · have step (k : ℕ) := (op4040_zonal_lowering 3 (by decide) k 0).2
    have s₁ := step 1
    have s₃ := step 3
    have s₅ := step 5
    have s₇ := step 7
    have s₉ := step 9
    norm_num [(spherical_zonal_term_one 3 0 (by decide)).2,q] at s₁ s₃ s₅ s₇ s₉ ⊢
    linarith only [s₁,s₃,s₅,s₇,s₉]
  obtain ⟨hd,hu,hv⟩ := valid 183 184 (by decide) (183/184) (by norm_num) 80
  unfold q
  rw [degreeOne]
  have h := adjacent _ _ _ hd _ _ hu hv jumpCheck
  norm_num only [Nat.cast_one,Nat.cast_ofNat] at h ⊢
  exact h
