import AFTD.Prelude
import AFTD.Kb.Tcs.G

/-!
# prior_blind_poisson_high_order_moments

Topic: online_algorithms   Node: decbf477e038

Provenance: helper lemma. OP-3532, higher-order lattice splitting in prior_blind_exact_poisson_minimax_and_first_plateau_lattice_splitting.

For t equal to five or six, k natural, and a positive real x with x²=k, take natural labels and real weights on any finite type. The binomial moment equations of the Poisson law of mean k through degree t−1 are equivalent to the first t moment equations using the recentered columns PBHigh.col and targets PBHigh.goal.
-/

set_option maxHeartbeats 3000000
namespace PBHigh
open Finset Filter Matrix
open scoped Topology Matrix
noncomputable section

theorem sumSix (f : Fin 6 → ℝ) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) := by
  simp [Fin.sum_univ_succ]

theorem indexSix2 {α : Type} (a b c d e f : α) :
    ![a,b,c,d,e,f] 2 = c := rfl

theorem indexSix3 {α : Type} (a b c d e f : α) :
    ![a,b,c,d,e,f] 3 = d := rfl

theorem indexSix4 {α : Type} (a b c d e f : α) :
    ![a,b,c,d,e,f] 4 = e := rfl

theorem indexSix5 {α : Type} (a b c d e f : α) :
    ![a,b,c,d,e,f] 5 = f := rfl

def col (x z : ℝ) : Fin 6 → ℝ :=
  ![1, z/x, (z^2-x^2)/(2*x), z*(z^2-x^2)/(2*x^2), (z^2-x^2)^2/x^4, z*(z^2-x^2)^2/x^6]

def goal (x : ℝ) : Fin 6 → ℝ :=
  ![1, 0, 0, 1/2, 2+1/x^2, 8/x^2+1/x^4]

def fee (x z : ℝ) : ℝ :=
  (z+x)^2/4 - x^3 * (max 0 (z+1)/(x^2+z+1))

def rad (k : ℕ) := Real.sqrt k

def center (x : ℝ) := ⌊x + 1/2⌋₊

def phase (x : ℝ) := x - center x

theorem phase_abs {x : ℝ} (hx : 0 ≤ x) :
    |phase x| = min (x - (⌊x⌋₊:ℝ)) (1-(x-(⌊x⌋₊:ℝ))) ∧ |phase x| ≤ 1/2 := by
  have a := Nat.floor_le hx
  have b := Nat.lt_floor_add_one x
  unfold phase center
  by_cases h : x-(⌊x⌋₊:ℝ) < 1/2
  · rw [show ⌊x+1/2⌋₊ = ⌊x⌋₊ from (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith, by linarith⟩,
      abs_of_nonneg (by linarith), min_eq_left (by linarith)]
    exact ⟨rfl,h.le⟩
  · rw [show ⌊x+1/2⌋₊ = ⌊x⌋₊+1 from (Nat.floor_eq_iff (by positivity)).mpr
        ⟨by push_cast; linarith, by push_cast; linarith⟩,
      Nat.cast_add,Nat.cast_one,abs_of_nonpos (by linarith),min_eq_right (by linarith)]
    constructor <;> linarith

def gam (t : ℕ) (u : ℝ) := if t = 6 then (1:ℝ) else max (3/4) (1/2+u)
def mark (t : ℕ) (u : ℝ) :=
  if t = 6 then 11/8 + u*(1-u)/4 else if u ≤ 1/4 then 19/32-u^2/4 else 5/8-u*(1-u)/4

theorem gam_cases (t : ℕ) {u : ℝ} (_hu : u ≤ 1/2) :
    (t = 6 ∧ gam t u = 1) ∨ (t ≠ 6 ∧ u ≤ 1/4 ∧ gam t u = 3/4) ∨
      (t ≠ 6 ∧ 1/4 < u ∧ gam t u = 1/2+u) := by
  by_cases h : t = 6
  · exact .inl ⟨h,if_pos h⟩
  by_cases g : u ≤ 1/4
  · exact .inr (.inl ⟨h,g,by rw [gam,if_neg h,max_eq_left (by linarith)]⟩)
  · exact .inr (.inr ⟨h,by linarith,by rw [gam,if_neg h,max_eq_right (by linarith)]⟩)

private def falling (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | r+1 => a * falling (a-1) r

private theorem falling_eq (a r : ℕ) : (a.choose r:ℝ) * r.factorial = falling a r := by
  induction r generalizing a with
  | zero => simp [falling]
  | succ r ih =>
    cases a with
    | zero => simp [falling]
    | succ a =>
      have e : ((a:ℝ)+1) * (a.choose r:ℝ) = ((a+1).choose (r+1):ℝ) * (r+1:ℝ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq a r
      rw [Nat.factorial_succ,Nat.cast_mul,falling,← mul_assoc]
      push_cast
      rw [← e,add_sub_cancel_right,mul_assoc,ih]

private theorem moments {I : Type} [Fintype I] (t k : ℕ) (ht : t = 5 ∨ t = 6)
    (x : ℝ) (xp : 0 < x) (hx : x^2 = k) (a : I → ℕ) (w : I → ℝ) :
    (∀ j : Fin t, ∑ i, w i * ((a i).choose j.val:ℝ) = (k:ℝ)^j.val / j.val.factorial) ↔
    (∀ j : Fin 6, j.val < t → ∑ i, w i * col x (a i-k) j = goal x j) := by
  let B (j : ℕ) := ∑ i, w i * ((a i).choose j:ℝ) = (k:ℝ)^j / j.factorial
  let C (j : Fin 6) := ∑ i, w i * col x (a i-k) j = goal x j
  have e0 : B 0 ↔ C 0 := by simp [B,C,col,goal]
  have e1 (h0 : C 0) : B 1 ↔ C 1 := by
    have id (i : I) : w i * ((a i).choose 1:ℝ) * Nat.factorial 1 =
        (x^2) * (w i * col x (a i-k) 0) +
        (x) * (w i * col x (a i-k) 1) := by
      rw [mul_assoc,falling_eq,← hx]
      norm_num [falling,col,indexSix2,indexSix3,indexSix4,indexSix5]
      field_simp
      <;> ring
    have targ : (k:ℝ)^1 =
        (x^2) * goal x 0 +
        (x) * goal x 1 := by
      rw [← hx]
      norm_num [goal]
    unfold B C
    unfold C at h0
    rw [eq_div_iff (by positivity),sum_mul]
    simp only [id,sum_add_distrib,← mul_sum]
    rw [h0,targ,add_right_inj,mul_right_inj' (by positivity)]
  have e2 (h0 : C 0) (h1 : C 1) : B 2 ↔ C 2 := by
    have id (i : I) : w i * ((a i).choose 2:ℝ) * Nat.factorial 2 =
        (x^4) * (w i * col x (a i-k) 0) +
        (x*(2*x^2-1)) * (w i * col x (a i-k) 1) +
        (2*x) * (w i * col x (a i-k) 2) := by
      rw [mul_assoc,falling_eq,← hx]
      norm_num [falling,col,indexSix2,indexSix3,indexSix4,indexSix5]
      field_simp
      <;> ring
    have targ : (k:ℝ)^2 =
        (x^4) * goal x 0 +
        (x*(2*x^2-1)) * goal x 1 +
        (2*x) * goal x 2 := by
      rw [← hx]
      norm_num [goal,indexSix2,indexSix3,indexSix4,indexSix5]
      field_simp
    unfold B C
    unfold C at h0 h1
    rw [eq_div_iff (by positivity),sum_mul]
    simp only [id,sum_add_distrib,← mul_sum]
    rw [h0,h1,targ,add_right_inj,mul_right_inj' (by positivity)]
  have e3 (h0 : C 0) (h1 : C 1) (h2 : C 2) : B 3 ↔ C 3 := by
    have id (i : I) : w i * ((a i).choose 3:ℝ) * Nat.factorial 3 =
        (x^2*(x-1)*(x+1)*(x^2+1)) * (w i * col x (a i-k) 0) +
        (x*(x-1)*(x+1)*(3*x^2-2)) * (w i * col x (a i-k) 1) +
        (6*x*(x-1)*(x+1)) * (w i * col x (a i-k) 2) +
        (2*x^2) * (w i * col x (a i-k) 3) := by
      rw [mul_assoc,falling_eq,← hx]
      norm_num [falling,col,indexSix2,indexSix3,indexSix4,indexSix5]
      field_simp
      <;> ring
    have targ : (k:ℝ)^3 =
        (x^2*(x-1)*(x+1)*(x^2+1)) * goal x 0 +
        (x*(x-1)*(x+1)*(3*x^2-2)) * goal x 1 +
        (6*x*(x-1)*(x+1)) * goal x 2 +
        (2*x^2) * goal x 3 := by
      rw [← hx]
      norm_num [goal,indexSix2,indexSix3,indexSix4,indexSix5] <;> field_simp
      <;> ring
    unfold B C
    unfold C at h0 h1 h2
    rw [eq_div_iff (by positivity),sum_mul]
    simp only [id,sum_add_distrib,← mul_sum]
    rw [h0,h1,h2,targ,add_right_inj,mul_right_inj' (by positivity)]
  have e4 (h0 : C 0) (h1 : C 1) (h2 : C 2) (h3 : C 3) : B 4 ↔ C 4 := by
    have id (i : I) : w i * ((a i).choose 4:ℝ) * Nat.factorial 4 =
        (x^2*(x-1)*(x+1)*(x^4+x^2-5)) * (w i * col x (a i-k) 0) +
        (2*x*(x-1)^2*(x+1)^2*(2*x^2-3)) * (w i * col x (a i-k) 1) +
        (2*x*(6*x^4-16*x^2+11)) * (w i * col x (a i-k) 2) +
        (4*x^2*(2*x^2-3)) * (w i * col x (a i-k) 3) +
        (x^4) * (w i * col x (a i-k) 4) := by
      rw [mul_assoc,falling_eq,← hx]
      norm_num [falling,col,indexSix2,indexSix3,indexSix4,indexSix5]
      field_simp
      <;> ring
    have targ : (k:ℝ)^4 =
        (x^2*(x-1)*(x+1)*(x^4+x^2-5)) * goal x 0 +
        (2*x*(x-1)^2*(x+1)^2*(2*x^2-3)) * goal x 1 +
        (2*x*(6*x^4-16*x^2+11)) * goal x 2 +
        (4*x^2*(2*x^2-3)) * goal x 3 +
        (x^4) * goal x 4 := by
      rw [← hx]
      norm_num [goal,indexSix2,indexSix3,indexSix4,indexSix5] <;> field_simp
      <;> ring
    unfold B C
    unfold C at h0 h1 h2 h3
    rw [eq_div_iff (by positivity),sum_mul]
    simp only [id,sum_add_distrib,← mul_sum]
    rw [h0,h1,h2,h3,targ,add_right_inj,mul_right_inj' (by positivity)]
  have e5 (h0 : C 0) (h1 : C 1) (h2 : C 2) (h3 : C 3) (h4 : C 4) : B 5 ↔ C 5 := by
    have id (i : I) : w i * ((a i).choose 5:ℝ) * Nat.factorial 5 =
        (x^2*(x-1)*(x+1)*(x^2-2)*(x^4+3*x^2-13)) * (w i * col x (a i-k) 0) +
        (x*(x-1)*(x+1)*(5*x^6-25*x^4+41*x^2-24)) * (w i * col x (a i-k) 1) +
        (10*x*(x^2-2)*(2*x^4-6*x^2+5)) * (w i * col x (a i-k) 2) +
        (2*x^2*(10*x^4-38*x^2+35)) * (w i * col x (a i-k) 3) +
        (5*x^4*(x^2-2)) * (w i * col x (a i-k) 4) +
        (x^6) * (w i * col x (a i-k) 5) := by
      rw [mul_assoc,falling_eq,← hx]
      norm_num [falling,col,indexSix2,indexSix3,indexSix4,indexSix5]
      field_simp
      <;> ring
    have targ : (k:ℝ)^5 =
        (x^2*(x-1)*(x+1)*(x^2-2)*(x^4+3*x^2-13)) * goal x 0 +
        (x*(x-1)*(x+1)*(5*x^6-25*x^4+41*x^2-24)) * goal x 1 +
        (10*x*(x^2-2)*(2*x^4-6*x^2+5)) * goal x 2 +
        (2*x^2*(10*x^4-38*x^2+35)) * goal x 3 +
        (5*x^4*(x^2-2)) * goal x 4 +
        (x^6) * goal x 5 := by
      rw [← hx]
      norm_num [goal,indexSix2,indexSix3,indexSix4,indexSix5] <;> field_simp
      <;> ring
    unfold B C
    unfold C at h0 h1 h2 h3 h4
    rw [eq_div_iff (by positivity),sum_mul]
    simp only [id,sum_add_distrib,← mul_sum]
    rw [h0,h1,h2,h3,h4,targ,add_right_inj,mul_right_inj' (by positivity)]
  have h5 : 5 ≤ t := by omega
  constructor
  · intro H
    have c0 : C 0 := e0.mp (H ⟨0,by omega⟩)
    have c1 : C 1 := (e1 c0).mp (H ⟨1,by omega⟩)
    have c2 : C 2 := (e2 c0 c1).mp (H ⟨2,by omega⟩)
    have c3 : C 3 := (e3 c0 c1 c2).mp (H ⟨3,by omega⟩)
    have c4 : C 4 := (e4 c0 c1 c2 c3).mp (H ⟨4,by omega⟩)
    intro j
    fin_cases j
    · exact fun _ => c0
    · exact fun _ => c1
    · exact fun _ => c2
    · exact fun _ => c3
    · exact fun _ => c4
    · exact fun h => (e5 c0 c1 c2 c3 c4).mp (H ⟨5,h⟩)
  · intro H
    have c (j : Fin 6) (h : j.val < t) : C j := H j h
    have c0 := c 0 (by simpa using (show 0 < t by omega))
    have c1 := c 1 (by simpa using (show 1 < t by omega))
    have c2 := c 2 (by simpa using (show 2 < t by omega))
    have c3 := c 3 (by simpa using (show 3 < t by omega))
    have c4 := c 4 (by simpa using (show 4 < t by omega))
    rintro ⟨j,hj⟩
    change B j
    have : j ≤ 5 := by omega
    interval_cases j
    · exact e0.mpr c0
    · exact (e1 c0).mpr c1
    · exact (e2 c0 c1).mpr c2
    · exact (e3 c0 c1 c2).mpr c3
    · exact (e4 c0 c1 c2 c3).mpr c4
    · exact (e5 c0 c1 c2 c3 c4).mpr (c 5 hj)

theorem cost_eq {I : Type} [Fintype I] (t k : ℕ) (ht : t = 5 ∨ t = 6)
    (x : ℝ) (xp : 0 < x) (hx : x^2 = k) (a : I → ℕ) (w : I → ℝ)
    (h : ∀ j : Fin 6, j.val < t → ∑ i, w i * col x (a i-k) j = goal x j) :
    ∑ i, w i * fee x (a i-k) =
    x^3 * (1/(2*x) - ∑ i, w i * (max 0 ((a i:ℝ)+1-k)/((a i:ℝ)+1))) := by
  have q (i : I) :
      w i * fee x (a i-k) =
      (x^2/2) * (w i * col x (a i-k) 0) + (x^2/2) * (w i * col x (a i-k) 1) +
      (x/2) * (w i * col x (a i-k) 2) - x^3 * (w i * (max 0 ((a i:ℝ)+1-k)/((a i:ℝ)+1))) := by
    simp only [fee,show (a i:ℝ)-k+1 = a i+1-k by ring,show x^2+((a i:ℝ)-k)+1 = a i+1 by rw [hx];ring]
    norm_num [col,indexSix2,indexSix3,indexSix4,indexSix5]
    field_simp
    <;> ring
  simp only [q,sum_sub_distrib,sum_add_distrib,← mul_sum]
  rw [h 0 (by simp; omega),h 1 (by simp; omega),h 2 (by simp; omega)]
  norm_num [goal,indexSix2,indexSix3,indexSix4,indexSix5]
  field_simp
  <;> ring


def baseCost (s d : ℝ) := d^2/4 + (1+s)*(2*d+1)/2


theorem fee_approx (x z s d : ℝ) (hx : 1 ≤ x) (hd : d = z-s*x)
    (hs : (s = 1 ∧ 0 ≤ z) ∨ (s = -1 ∧ z ≤ -1)) :
    |fee x z - baseCost s d| ≤ 10*(1+d^2)/x := by
  have xp : 0 < x := by linarith
  rcases hs with ⟨rfl,hz⟩|⟨rfl,hz⟩
  · let D := x^2+z+1
    have dp : 0 < D := by unfold D; positivity
    have id : (fee x z - baseCost 1 d)*D =
        x*(d^2-d-1) - (2*d+1)*(d+1) := by
      rw [fee, max_eq_right (by linarith)]
      change ((z+x)^2/4-x^3*((z+1) / D) - _) * D = _
      rw [sub_mul,sub_mul,mul_assoc,div_mul_cancel₀ _ dp.ne']
      dsimp [baseCost,D]
      rw [hd]; ring
    have A : -(1+d^2) ≤ d ∧ d ≤ 1+d^2 := by constructor <;> nlinarith [sq_nonneg (d+1),sq_nonneg (d-1)]
    have H : |(fee x z-baseCost 1 d)*D| ≤ 10*(1+d^2)*x := by
      rw [id,abs_le]
      constructor <;> linarith only [mul_le_mul_of_nonneg_left A.1 xp.le,
        mul_le_mul_of_nonneg_left A.2 xp.le, mul_le_mul_of_nonneg_right hx (sq_nonneg d),
        A.1,A.2,sq_nonneg d,hx]
    rw [abs_mul,abs_of_pos dp] at H
    rw [le_div_iff₀ xp]
    apply le_of_mul_le_mul_right _ xp
    rw [mul_assoc,←sq]
    exact le_trans (mul_le_mul_of_nonneg_left (show x^2 ≤ D by dsimp [D]; linarith)
      (abs_nonneg _)) H
  · rw [fee,max_eq_left (by linarith),zero_div,mul_zero]
    rw [show (z+x)^2/4-0 - baseCost (-1) d = 0 by rw [hd]; unfold baseCost;ring,abs_zero]
    positivity


end
end PBHigh

theorem prior_blind_poisson_high_order_moments {I : Type} [Fintype I] (t k : ℕ) (ht : t = 5 ∨ t = 6)
    (x : ℝ) (xp : 0 < x) (hx : x^2 = k) (a : I → ℕ) (w : I → ℝ) :
    (∀ j : Fin t, ∑ i, w i * ((a i).choose j.val:ℝ) = (k:ℝ)^j.val / j.val.factorial) ↔
    (∀ j : Fin 6, j.val < t → ∑ i, w i * PBHigh.col x (a i-k) j = PBHigh.goal x j) := by
  exact PBHigh.moments t k ht x xp hx a w
