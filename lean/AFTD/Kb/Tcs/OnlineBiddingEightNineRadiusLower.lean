import AFTD.Prelude
import AFTD.Kb.Tcs.SkiBiddingMaxRadius
import AFTD.Kb.Tcs.SkiBiddingMode
import AFTD.Kb.Tcs.SkiBiddingRadiusBounds
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# online_bidding_eight_nine_radius_lower

Topic: online_algorithms   Node: eb9c65f1b2dd

Provenance: original. Related work: AFTD small cases for OP-3623, building on arXiv:2612.13287, Definitions 6.1 and 6.4, Theorem 6.7 and Section 7. The paper gives a counterexample at n=7 to the lag-one formula. These are lower bounds for the next two sizes using particular tables, without a claim of optimality.

The maximum bidding radius ski_bidding_max_radius false 8 exceeds 27229/10000 and ski_bidding_max_radius false 9 exceeds 28030/10000.
-/

namespace BidProof
noncomputable section
set_option maxHeartbeats 1600000

def p8 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 3
  | 6 => 4
  | 7 => 6
  | 8 => 8
  | _ => 0

def q8 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 5
  | 3 => 6
  | 4 => 7
  | 5 => 7
  | 6 => 8
  | 7 => 8
  | _ => 0

def d8 (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => x^7 - x^6 - 2*x^5 - 5*x^4 - 5*x^3 + 5*x^2 + 6*x + 1
  | 2 => x^6 - x^4 - 4*x^3 - 6*x^2 - 2*x
  | 3 => x^6 + x^5 - 4*x^3 - 9*x^2 - 4*x
  | 4 => x^6 + x^5 + x^4 - x^3 - 7*x^2 - 6*x - 1
  | 5 => x^6 + 2*x^5 + 2*x^4 - 3*x^2 - 4*x - 1
  | 6 => x^6 + 2*x^5 + 4*x^4 + 2*x^3 - 2*x^2 - 3*x - 1
  | 7 => x^6 + 3*x^5 + 5*x^4 + 7*x^3 + 4*x^2 + x
  | 8 => x^6 + 4*x^5 + 8*x^4 + 12*x^3 + 11*x^2 + 5*x + 1
  | _ => 0

def a8 (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => (0) + d8 x 1
  | 2 => ((0) + d8 x 1) + d8 x 2
  | 3 => ((0) + d8 x 1) + d8 x 3
  | 4 => (((0) + d8 x 1) + d8 x 2) + d8 x 4
  | 5 => (((0) + d8 x 1) + d8 x 3) + d8 x 5
  | 6 => ((((0) + d8 x 1) + d8 x 2) + d8 x 4) + d8 x 6
  | 7 => (((((0) + d8 x 1) + d8 x 2) + d8 x 4) + d8 x 6) + d8 x 7
  | _ => 0

def poly8 (x : ℝ) := x^8 - x^7 - 3*x^6 - 5*x^5 - 4*x^4 + 9*x^3 + 12*x^2 + 3*x

theorem check8 (x : ℝ) (xp : 0 < x) (e : poly8 x = 0) :
    ski_bidding_mode false 8 p8 q8 x (fun j => d8 x j) (fun _ => 0) (fun j => a8 x j) := by
  refine ⟨by decide,rfl,rfl,?_,?_,?_,by simp [a8],?_,?_,by simp,
    Or.inl ⟨8,by decide,le_rfl,?_⟩⟩
  · intro j l u;interval_cases j <;> decide
  · intro i j l u
    have g : i ≤ 8 := l.trans u
    interval_cases i <;> interval_cases j <;> decide
  · intro i l
    interval_cases i <;> norm_num [q8,p8] <;>
      intro j a b <;> interval_cases j <;> decide
  · intro j l u;interval_cases j <;> simp [p8,a8]
  · intro i l
    have eq : x*d8 x (i+1) = a8 x i + d8 x (q8 i) := by
      interval_cases i <;> norm_num [d8,a8,q8] <;> first | ring1 | (unfold poly8 at e;linear_combination e)
    dsimp only; exact_mod_cast eq
  · have p : 0 < d8 x 8 := by simp only [d8];positivity
    dsimp only; exact_mod_cast p.ne'

theorem lower8 : (27229:ℝ)/10000 < ski_bidding_max_radius false 8 := by
  have c : Continuous poly8 := by unfold poly8;fun_prop
  have l : poly8 (27229/10000) < 0 := by norm_num [poly8]
  have r : 0 < poly8 (27230/10000) := by norm_num [poly8]
  obtain ⟨x,⟨a,b⟩,e⟩ := intermediate_value_Icc (by norm_num : (27229:ℝ)/10000 ≤ 27230/10000)
    c.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨l.le,r.le⟩)
  have s : 27229/10000 < x := a.lt_of_ne fun t => l.ne (t ▸ e)
  have xp : 0 < x := by linarith
  apply s.trans_le
  unfold ski_bidding_max_radius
  apply le_csSup
  · refine ⟨(8:ℝ),?_⟩
    rintro _ ⟨p,q,z,d,h,A,m,rfl⟩
    simpa using (ski_bidding_radius_bounds false 8).1 p q z d h A m
  exact ⟨_,_,_,_,_,_,check8 x xp e,by simp [abs_of_pos xp]⟩

def p9 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 3
  | 6 => 4
  | 7 => 5
  | 8 => 7
  | 9 => 9
  | _ => 0

def q9 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 5
  | 3 => 6
  | 4 => 7
  | 5 => 8
  | 6 => 8
  | 7 => 9
  | 8 => 9
  | _ => 0

def d9 (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => x^8 - x^7 - 2*x^6 - 6*x^5 - 7*x^4 + 4*x^3 + 15*x^2 + 6*x
  | 2 => x^7 - x^5 - 5*x^4 - 9*x^3 - 4*x^2 + 2*x + 1
  | 3 => x^7 + x^6 - 5*x^4 - 14*x^3 - 13*x^2 - x + 1
  | 4 => x^7 + x^6 + x^5 - 2*x^4 - 8*x^3 - 13*x^2 - 5*x
  | 5 => x^7 + 2*x^6 + 2*x^5 - 2*x^4 - 8*x^3 - 12*x^2 - 7*x - 1
  | 6 => x^7 + 2*x^6 + 4*x^5 + 4*x^4 - 3*x^3 - 7*x^2 - 5*x - 1
  | 7 => x^7 + 3*x^6 + 4*x^5 + 6*x^4 + x^3 - 5*x^2 - 4*x - 1
  | 8 => x^7 + 3*x^6 + 8*x^5 + 11*x^4 + 11*x^3 + 5*x^2 + x
  | 9 => x^7 + 4*x^6 + 11*x^5 + 19*x^4 + 22*x^3 + 16*x^2 + 6*x + 1
  | _ => 0

def a9 (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => (0) + d9 x 1
  | 2 => ((0) + d9 x 1) + d9 x 2
  | 3 => ((0) + d9 x 1) + d9 x 3
  | 4 => (((0) + d9 x 1) + d9 x 2) + d9 x 4
  | 5 => (((0) + d9 x 1) + d9 x 3) + d9 x 5
  | 6 => ((((0) + d9 x 1) + d9 x 2) + d9 x 4) + d9 x 6
  | 7 => ((((0) + d9 x 1) + d9 x 3) + d9 x 5) + d9 x 7
  | 8 => (((((0) + d9 x 1) + d9 x 3) + d9 x 5) + d9 x 7) + d9 x 8
  | _ => 0

def poly9 (x : ℝ) := x^9 - x^8 - 3*x^7 - 6*x^6 - 6*x^5 + 9*x^4 + 24*x^3 + 10*x^2 - 2*x - 1

theorem check9 (x : ℝ) (xp : 0 < x) (e : poly9 x = 0) :
    ski_bidding_mode false 9 p9 q9 x (fun j => d9 x j) (fun _ => 0) (fun j => a9 x j) := by
  refine ⟨by decide,rfl,rfl,?_,?_,?_,by simp [a9],?_,?_,by simp,
    Or.inl ⟨9,by decide,le_rfl,?_⟩⟩
  · intro j l u;interval_cases j <;> decide
  · intro i j l u
    have g : i ≤ 9 := l.trans u
    interval_cases i <;> interval_cases j <;> decide
  · intro i l
    interval_cases i <;> norm_num [q9,p9] <;>
      intro j a b <;> interval_cases j <;> decide
  · intro j l u;interval_cases j <;> simp [p9,a9]
  · intro i l
    have eq : x*d9 x (i+1) = a9 x i + d9 x (q9 i) := by
      interval_cases i <;> norm_num [d9,a9,q9] <;> first | ring1 | (unfold poly9 at e;linear_combination e)
    dsimp only; exact_mod_cast eq
  · have p : 0 < d9 x 9 := by simp only [d9];positivity
    dsimp only; exact_mod_cast p.ne'

theorem lower9 : (28030:ℝ)/10000 < ski_bidding_max_radius false 9 := by
  have c : Continuous poly9 := by unfold poly9;fun_prop
  have l : poly9 (28030/10000) < 0 := by norm_num [poly9]
  have r : 0 < poly9 (28031/10000) := by norm_num [poly9]
  obtain ⟨x,⟨a,b⟩,e⟩ := intermediate_value_Icc (by norm_num : (28030:ℝ)/10000 ≤ 28031/10000)
    c.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨l.le,r.le⟩)
  have s : 28030/10000 < x := a.lt_of_ne fun t => l.ne (t ▸ e)
  have xp : 0 < x := by linarith
  apply s.trans_le
  unfold ski_bidding_max_radius
  apply le_csSup
  · refine ⟨(9:ℝ),?_⟩
    rintro _ ⟨p,q,z,d,h,A,m,rfl⟩
    simpa using (ski_bidding_radius_bounds false 9).1 p q z d h A m
  exact ⟨_,_,_,_,_,_,check9 x xp e,by simp [abs_of_pos xp]⟩

end
end BidProof

theorem online_bidding_eight_nine_radius_lower :
    27229/10000 < ski_bidding_max_radius false 8 ∧
    28030/10000 < ski_bidding_max_radius false 9 := by
  exact ⟨BidProof.lower8,BidProof.lower9⟩
