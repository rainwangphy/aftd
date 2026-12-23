import AFTD.Prelude
import AFTD.Kb.Tcs.Op4252MonicZonalProducts
import AFTD.Kb.Tcs.Op4252MiddleMoments
import AFTD.Kb.Tcs.Op4252CompactQuadrature
import AFTD.Kb.Tcs.SphericalDesignLpTwoZeroRule

/-!
# op4252_band_diagonal_estimate

Topic: combinatorics   Node: 81c29b5f990f

Provenance: helper lemma. OP-4252, IN-2617. Below the threshold of Hexagon 2612.00434v1, Theorem 1. The scaling here has strength divided by dimension tending to zero, outside the positive limiting ratio in arXiv:2612.00830.

For a finite index type take any real weights w, nodes x and real α. Let n,d,m be natural with d≥5, n≥4, n²≤2d and m≤n. Put ρ=n²/d with 1≤ρ≤2. Suppose 0<δ≤1/1024, 1000000/n≤δ and 1000000m/n≤δ. Use the monic zonal modes P_i in dimension d with square masses mass_i and values h_i at one. Put W(i,j)=∑_l w_l P_i(x_l)P_j(x_l), M(i,j)=W(i,j)+α h_i h_j and μ(k)=M(0,k) as in CompactRule. Assume for i,j≤n that W(i,j) equals (mass_i if i=j and zero otherwise) minus α h_i h_j. Suppose Z>0 and for all natural 1≤s≤m the ratio M(n,n+s)/Z differs by at most δ in absolute value from 1/ρ if s≤2 and from 1 otherwise. Then for all 5≤s≤m we have μ(2n+s)/Z+1024δ≥min((2−ρ)/4,1/15).
-/

namespace BandDiag
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

lemma remainder (x h : ℝ) (hx : 0≤x) (xu : x≤1) (hp : 0≤h) (hu : h≤x) (k : ℕ) :
    |x^k-(x-h)^k-k*h*x^(k-1)| ≤ (k:ℝ)^2*h^2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have u : (k:ℝ)*x^(k-1)*x=k*x^k := by
      cases k with
      | zero => simp
      | succ j => rw [Nat.add_sub_cancel,mul_assoc,← pow_succ]
    have id : x^(k+1)-(x-h)^(k+1)-↑(k+1)*h*x^(k+1-1) =
        (x-h)*(x^k-(x-h)^k-k*h*x^(k-1)) - k*h^2*x^(k-1) := by
      rw [Nat.add_sub_cancel,pow_succ,pow_succ (x-h)]
      push_cast
      linear_combination h*u
    rw [id]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu),abs_of_nonneg
      (by positivity : 0 ≤ (k:ℝ)*h^2*x^(k-1))]
    have p := pow_le_one₀ hx xu (n:=k-1)
    have l := mul_le_of_le_one_left (abs_nonneg (x^k-(x-h)^k-k*h*x^(k-1)))
      (show x-h≤1 by linarith)
    push_cast
    linarith only [l,ih,mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ (k:ℝ)*h^2),
      show 0 ≤ (k:ℝ)*h^2 by positivity,sq_nonneg h]

def weight (x : ℝ) := (1+x)^10

lemma weight_step {x h : ℝ} (hx : 0≤x) (xu : x≤1) (hp : 0≤h) (hu : h≤x) :
    5*h*weight x-25600*h^2 ≤ weight x-weight (x-h) := by
  have a := (abs_le.mp (remainder ((1+x)/2) (h/2) (by positivity) (by linarith)
    (by positivity) (by linarith) 10)).1
  norm_num at a
  unfold weight
  linarith only [a,mul_nonneg (show 0≤h*(1+x)^9 by positivity) (sub_nonneg.mpr xu)]

structure Curve where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
def Curve.val (g : Curve) (x : ℝ) :=
  g.a - g.b*x^2 + g.c*x^4 - g.d*x^6 + g.e*x^8 - g.f*x^10
def Curve.slope (g : Curve) (x : ℝ) :=
  -2*g.b*x + 4*g.c*x^3 - 6*g.d*x^5 + 8*g.e*x^7 - 10*g.f*x^9
def Curve.small (g : Curve) :=
  g.a ∈ Set.Icc (0:ℝ) 10 ∧ g.b ∈ Set.Icc (0:ℝ) 10 ∧ g.c ∈ Set.Icc (0:ℝ) 10 ∧
  g.d ∈ Set.Icc (0:ℝ) 10 ∧ g.e ∈ Set.Icc (0:ℝ) 10 ∧ g.f ∈ Set.Icc (0:ℝ) 10

lemma Curve.estimate {g : Curve} (sm : g.small) {x : ℝ} (hx : 0≤x) (xu : x≤1) :
    |g.val x| ≤ 60 := by
  have z (c : ℝ) (hc : c ∈ Set.Icc (0:ℝ) 10) (k : ℕ) :
      0 ≤ c*x^k ∧ c*x^k ≤ 10 :=
    ⟨mul_nonneg hc.1 (pow_nonneg hx _),(mul_le_of_le_one_right hc.1 (pow_le_one₀ hx xu)).trans hc.2⟩
  obtain ⟨a,b,c,d,e,f⟩ := sm
  unfold val
  rw [abs_le]
  constructor <;> linarith only [a.1,a.2,z _ b 2,z _ c 4,z _ d 6,z _ e 8,z _ f 10]

lemma Curve.taylor {g : Curve} (sm : g.small) {x h : ℝ} (hx : 0≤x) (xu : x≤1)
    (hp : 0≤h) (hu : h≤x) :
    |g.val x-g.val (x-h)-h*g.slope x| ≤ 2200*h^2 := by
  have z (c : ℝ) (hc : c ∈ Set.Icc (0:ℝ) 10) (k : ℕ) :
      -(10*k^2*h^2) ≤ c*(x^k-(x-h)^k-k*h*x^(k-1)) ∧
        c*(x^k-(x-h)^k-k*h*x^(k-1)) ≤ 10*k^2*h^2 := by
    apply abs_le.mp
    rw [abs_mul,abs_of_nonneg hc.1,mul_assoc 10]
    exact mul_le_mul hc.2 (remainder x h hx xu hp hu k) (abs_nonneg _) (by norm_num)
  obtain ⟨_,b,c,d,e,f⟩ := sm
  have h2 := z _ b 2
  have h4 := z _ c 4
  have h6 := z _ d 6
  have h8 := z _ e 8
  have h10 := z _ f 10
  norm_num at h2 h4 h6 h8 h10
  unfold val slope
  rw [abs_le]
  constructor <;> linarith only [h2,h4,h6,h8,h10]

def lower (ρ : ℝ) (s : ℕ) : Curve :=
  if s ≤ 2 then ⟨1/ρ,0,0,0,0,0⟩ else
  if s ≤ 4 then ⟨1,1,0,0,0,0⟩ else
  if s ≤ 6 then ⟨1,ρ,ρ/2,0,0,0⟩ else
  if s ≤ 8 then ⟨1,ρ,ρ^2/2,ρ^2/6,0,0⟩ else
  if s ≤ 10 then ⟨1,ρ,ρ^2/2,ρ^3/6,ρ^3/24,0⟩ else
  ⟨1,ρ,ρ^2/2,ρ^3/6,ρ^4/24,ρ^5/120⟩
def upper (ρ : ℝ) (s : ℕ) : Curve :=
  if s ≤ 10 then lower ρ s else ⟨1,ρ,ρ^2/2,ρ^3/6,ρ^4/24,0⟩

lemma curves {ρ : ℝ} (rl : 1 ≤ ρ) (ru : ρ ≤ 2) (s : ℕ) :
    (lower ρ s).small ∧ (upper ρ s).small := by
  have r : 0 < ρ := by linarith
  have r1 : 1/ρ ≤ 1 := (div_le_iff₀ r).mpr (by linarith)
  have r2 := pow_le_pow_left₀ r.le ru 2
  have r3 := pow_le_pow_left₀ r.le ru 3
  have r4 := pow_le_pow_left₀ r.le ru 4
  have r5 := pow_le_pow_left₀ r.le ru 5
  have check (g : Curve) (h : g=lower ρ s ∨ g=upper ρ s) : g.small := by
    rcases h with rfl|rfl <;> unfold Curve.small <;> simp only [upper,lower] <;>
      split_ifs <;> simp only [Set.mem_Icc] <;> refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,
        ⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> first | positivity | linarith
  exact ⟨check _ (Or.inl rfl),check _ (Or.inr rfl)⟩

lemma slopes {ρ x : ℝ} (rl : 1 ≤ ρ) (ru : ρ ≤ 2) (hx : 0≤x) (xu : x≤1)
    (s : ℕ) (hs : 3≤ s) :
    (lower ρ s).slope x ≤ -2*ρ*x*(upper ρ (s-2)).val x ∧
    -2*ρ*x*(lower ρ (s-2)).val x ≤ (upper ρ s).slope x := by
  have rp : 0 < ρ := by linarith
  by_cases a : s ≤ 4
  · simp only [upper,lower,if_pos (by omega : s≤10), if_neg (by omega : ¬s≤2),
      if_pos a,if_pos (by omega : s-2≤10),if_pos (by omega : s-2≤2), Curve.slope, Curve.val]
    constructor <;> apply le_of_eq <;> field_simp <;> ring
  by_cases b : s ≤ 6
  · simp only [upper,lower,if_pos (by omega : s≤10),if_neg (by omega : ¬s≤2),if_neg a,
      if_pos b,if_pos (by omega : s-2≤10),if_neg (by omega : ¬s-2≤2),
      if_pos (by omega : s-2≤4),Curve.slope,Curve.val]
    constructor <;> apply le_of_eq <;> ring
  by_cases c : s ≤ 8
  · simp only [upper,lower,if_pos (by omega : s≤10),if_neg (by omega : ¬s≤2),if_neg a,
      if_neg b,if_pos c,if_pos (by omega : s-2≤10),if_neg (by omega : ¬s-2≤2),
      if_neg (by omega : ¬s-2≤4),if_pos (by omega : s-2≤6),Curve.slope,Curve.val]
    constructor <;> apply le_of_eq <;> ring
  by_cases d : s ≤ 10
  · simp only [upper,lower,if_pos d,if_neg (by omega : ¬s≤2),if_neg a,if_neg b,if_neg c,
      if_pos (by omega : s-2≤10),if_neg (by omega : ¬s-2≤2),if_neg (by omega : ¬s-2≤4),
      if_neg (by omega : ¬s-2≤6),if_pos (by omega : s-2≤8),Curve.slope,Curve.val]
    constructor <;> apply le_of_eq <;> ring
  have pos : 0≤ρ^5*x^9*(5-ρ*x^2) := by
    have p := mul_le_mul ru (pow_le_one₀ hx xu (n:=2)) (sq_nonneg _) (by norm_num)
    exact mul_nonneg (by positivity) (by linarith)
  simp only [upper,lower,if_neg d,if_neg (by omega : ¬s≤2),if_neg a,if_neg b,if_neg c,
    if_neg (by omega : ¬s-2≤2),if_neg (by omega : ¬s-2≤4),if_neg (by omega : ¬s-2≤6),
    if_neg (by omega : ¬s-2≤8)]
  split_ifs <;> simp only [Curve.slope,Curve.val] <;> constructor <;>
    linarith only [pos,show 0≤ρ^4*x^9 by positivity,
      mul_nonneg (show 0≤ρ^4*x^9 by positivity) (sub_nonneg.mpr rl)]

lemma endpoint {ρ : ℝ} (rl : 1 ≤ ρ) (ru : ρ ≤ 2) {s : ℕ} (hs : 5≤ s) :
    min ((2-ρ)/4) (1/15) ≤ (lower ρ s).val 1 := by
  have hp : 0 ≤ 2-ρ := by linarith
  have p : 0 ≤ ρ := by linarith
  by_cases h : s ≤ 10
  · apply (min_le_left _ _).trans
    simp only [lower,if_neg (by omega : ¬s ≤ 2),if_neg (by omega : ¬s ≤ 4),if_pos h]
    split_ifs <;> simp only [Curve.val] <;>
      linarith only [hp,sq_nonneg (ρ-1),mul_nonneg hp (sq_nonneg (ρ-1)),
        sq_nonneg (ρ-2),mul_nonneg p (sq_nonneg (ρ-2))]
  apply (min_le_right _ _).trans
  simp only [lower,if_neg (by omega : ¬s ≤ 2),if_neg (by omega : ¬s ≤ 4),
    if_neg (by omega : ¬s ≤ 6),if_neg (by omega : ¬s ≤ 8),if_neg h,Curve.val]
  linarith only [hp,mul_nonneg hp (sq_nonneg (2-ρ)),show 0 ≤ (2-ρ)^5 by positivity,
    mul_nonneg hp p,mul_nonneg (show 0≤(2-ρ)^3 by positivity) (show 0≤2+ρ by linarith),
    mul_nonneg (sq_nonneg (2-ρ)) (show 0 ≤ 2*ρ-2 by linarith),sq_nonneg (2-ρ),
    show 0 ≤ (2-ρ)^4 by positivity]
end
end BandDiag

namespace BandDiag
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 4500

def RangeOK (ρ δ q : ℝ) (s i : ℕ) (y : ℝ) : Prop :=
  (lower ρ s).val (i*q)-δ*weight (i*q) ≤ y ∧
    y ≤ (upper ρ s).val (i*q)+δ*weight (i*q)

lemma coord {n i : ℕ} {q : ℝ} (qp : 0<q) (nq : n*q=1) (hi : i ≤ n) :
    0 ≤ (i:ℝ)*q ∧ (i:ℝ)*q ≤ 1 :=
  ⟨by positivity, (mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (i:ℝ) ≤ n) qp.le).trans_eq nq⟩

lemma bound {ρ δ q y : ℝ} {n s i : ℕ} (rl : 1≤ρ) (ru : ρ≤2)
    (dp : 0<δ) (du : δ≤1/1024) (qp : 0<q) (nq : n*q=1) (hi : i≤n)
    (ok : RangeOK ρ δ q s i y) : |y| ≤ 100 := by
  obtain ⟨l,u⟩ := coord qp nq hi
  have w : weight (i*q) ≤ 1024 := by
    exact (pow_le_pow_left₀ (by positivity) (show 1+i*q ≤ 2 by linarith) 10).trans (by norm_num)
  have lb := (abs_le.mp (Curve.estimate (curves rl ru s).1 l u)).1
  have ub := (abs_le.mp (Curve.estimate (curves rl ru s).2 l u)).2
  rw [abs_le]
  constructor <;> linarith only [lb,ub,ok.1,ok.2,mul_le_mul_of_nonneg_left w dp.le,du]

lemma propagate {ρ δ q z y a x : ℝ} {s : ℕ} (rl : 1≤ρ) (ru : ρ≤2)
    (dp : 0<δ) (du : δ≤1/1024) (qp : 0<q) (qu : 1000000*q ≤ δ)
    (hs : 3≤ s) (xl : q≤x) (xu : x≤1)
    (old : (lower ρ s).val (x-q)-δ*weight (x-q) ≤ z ∧
      z ≤ (upper ρ s).val (x-q)+δ*weight (x-q))
    (prev : (lower ρ (s-2)).val x-δ*weight x ≤ a ∧
      a ≤ (upper ρ (s-2)).val x+δ*weight x)
    (update : |y-z+2*ρ*x*q*a| ≤ δ*q/4) :
    (lower ρ s).val x-δ*weight x ≤ y ∧ y ≤ (upper ρ s).val x+δ*weight x := by
  have xp := qp.le.trans xl
  have rp : 0≤ρ := by linarith
  have p : 0≤2*ρ*x*q := by positivity
  have w := weight_step xp xu qp.le xl
  have wp : 1≤weight x := one_le_pow₀ (by linarith : 1≤1+x)
  have u : 2*ρ*x ≤ 4 := by linarith only [mul_le_mul ru xu xp (by norm_num : (0:ℝ)≤2)]
  have h : 2*ρ*x*q*(δ*weight x)+2200*q^2+δ*q/4 ≤ δ*(weight x-weight (x-q)) := by
    have q2 := mul_le_mul_of_nonneg_right qu qp.le
    have v : 0 ≤ weight x := by linarith
    linarith only [sq_nonneg q,q2,mul_le_mul_of_nonneg_left w dp.le,
      mul_le_mul_of_nonneg_right (show δ≤1 by linarith) (sq_nonneg q),
      mul_le_mul_of_nonneg_right u (show 0≤q*δ*weight x by positivity),
      mul_le_mul_of_nonneg_left wp (mul_pos dp qp).le]
  obtain ⟨l,r⟩ := slopes rl ru xp xu s hs
  constructor
  · linarith only [old.1,(abs_le.mp update).1,h,mul_le_mul_of_nonneg_left prev.2 p,
      (abs_le.mp (Curve.taylor (curves rl ru s).1 xp xu qp.le xl)).2,mul_le_mul_of_nonneg_left l qp.le]
  · linarith only [old.2,(abs_le.mp update).2,h,mul_le_mul_of_nonneg_left prev.1 p,
      (abs_le.mp (Curve.taylor (curves rl ru s).2 xp xu qp.le xl)).1,mul_le_mul_of_nonneg_left r qp.le]

lemma reduce {δ q ρ x a b u v z y : ℝ}
    (qp : 0<q) (qu : 1000000*q ≤ δ)
    (A : |a| ≤ 8*q) (B : |b| ≤ 8*q) (E : |a-b-2*ρ*x*q| ≤ δ/1000*q)
    (U : |u| ≤ 100) (V : |v| ≤ 100) (step : b=0 ∨ |v-u| ≤ 2000*q)
    (eq : y-z = -a*u + b*v) :
    |y-z| ≤ 2000*q ∧ |y-z+2*ρ*x*q*u| ≤ δ*q/4 := by
  have dp : 0<δ := by linarith
  constructor
  · rw [eq]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_neg]
    linarith only [mul_le_mul A U (abs_nonneg _) (by positivity),
      mul_le_mul B V (abs_nonneg _) (by positivity),qp]
  have hv : |b*(v-u)| ≤ 16000*q^2 := by
    rcases step with h|h
    · rw [h,zero_mul,abs_zero]; positivity
    rw [abs_mul]
    linarith only [mul_le_mul B h (abs_nonneg _) (by positivity)]
  rw [eq, show -a*u+b*v+2*ρ*x*q*u=b*(v-u)-(a-b-2*ρ*x*q)*u by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul (a-b-2*ρ*x*q)]
  linarith only [hv,mul_le_mul E U (abs_nonneg _) (by positivity),
    mul_le_mul_of_nonneg_right qu qp.le,sq_nonneg q]

lemma compare {ρ δ q : ℝ} {n m : ℕ} (rl : 1≤ρ) (ru : ρ≤2)
    (dp : 0<δ) (du : δ≤1/1024) (qp : 0<q) (qu : 1000000*q ≤ δ)
    (nq : n*q=1) (X : ℕ → ℕ → ℝ)
    (base : ∀ s, 1 ≤ s → s ≤ m → |X s 0-(if s≤2 then 1/ρ else 1)| ≤ δ)
    (start : ∀ s, 1 ≤ s → s ≤ 2 → s ≤ m → ∀ i, i≤n → X s i=X s 0)
    (step : ∀ s, 3 ≤ s → s ≤ m → ∀ i, i<n →
      ∃ a b : ℝ, |a| ≤ 8*q ∧ |b| ≤ 8*q ∧ |a-b-2*ρ*((i+1:ℕ)*q)*q| ≤ δ/1000*q ∧
        (i+1=n → b=0) ∧ X s (i+1)-X s i = -a*X (s-2) (i+1)+b*X (s-2) (i+2)) :
    ∀ s, 5≤ s → s≤ m → min ((2-ρ)/4) (1/15) ≤ X s n+1024*δ := by
  have all (s : ℕ) (hs : 1 ≤ s) (hm : s≤ m) :
      (∀ i, i≤n → RangeOK ρ δ q s i (X s i)) ∧
      (∀ i, i<n → |X s (i+1)-X s i| ≤ 2000*q) := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      have b := abs_le.mp (base s hs hm)
      by_cases tiny : s≤2
      · rw [if_pos tiny] at b
        constructor
        · intro i hi
          have h := (coord qp nq hi).1
          have w : 1 ≤ weight (i*q) := one_le_pow₀ (by linarith : 1≤1+i*q)
          rw [start s hs tiny hm i hi]
          simp only [RangeOK,upper,lower,if_pos tiny, if_pos (by omega : s≤10),
            Curve.val,zero_mul,sub_zero,add_zero]
          constructor <;> linarith only [b,mul_le_mul_of_nonneg_left w dp.le]
        intro i hi
        rw [start s hs tiny hm (i+1) hi,start s hs tiny hm i hi.le,sub_self,abs_zero]
        positivity
      rw [if_neg tiny] at b
      have h3 : 3 ≤ s := by omega
      obtain ⟨prev,diff⟩ := ih (s-2) (by omega) (by omega) (by omega)
      have pair (i : ℕ) (hi : i<n) :
          |X s (i+1)-X s i| ≤ 2000*q ∧
          |X s (i+1)-X s i+2*ρ*((i+1:ℕ)*q)*q*X (s-2) (i+1)| ≤ δ*q/4 := by
        obtain ⟨a,b,ha,hb,e,last,eq⟩ := step s h3 hm i hi
        have u := bound rl ru dp du qp nq hi (prev (i+1) hi)
        by_cases hn : i+1=n
        · rw [last hn,zero_mul,← zero_mul (X (s-2) (i+1))] at eq
          rw [last hn] at hb e
          exact reduce qp qu ha hb e u u (Or.inl rfl) eq
        have v := bound rl ru dp du qp nq (by omega : i+2 ≤ n) (prev (i+2) (by omega))
        exact reduce qp qu ha hb e u v (Or.inr (diff (i+1) (by omega))) eq
      refine ⟨?_,fun i hi => (pair i hi).1⟩
      intro i hi
      induction i with
      | zero =>
        simp only [RangeOK, Nat.cast_zero,zero_mul]
        have z : (lower ρ s).val 0 = 1 ∧ (upper ρ s).val 0 = 1 := by
          simp only [upper,lower,if_neg tiny]
          split_ifs <;> norm_num [Curve.val]
        rw [z.1,z.2,show weight 0=1 by norm_num [weight]]
        constructor <;> linarith
      | succ i h =>
        have t := h (by omega)
        have e : (↑(i+1)*q:ℝ)-q=i*q := by push_cast; ring
        apply propagate rl ru dp du qp qu h3 (by rw [← sub_nonneg,e]; positivity)
          (coord qp nq hi).2 _ (prev (i+1) hi) (pair i hi).2
        rw [e]; exact t
  intro s hs hm
  have h := ((all s (by omega) hm).1 n le_rfl).1
  rw [nq,show weight 1=1024 by norm_num [weight]] at h
  linarith only [endpoint rl ru hs,h]
end
end BandDiag

namespace BandDiag
open EvenZonal CompactRule
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 4200

lemma approx {d n : ℕ} (hd : 5 ≤ d) (hn : 4 ≤ n) (hb : n^2 ≤ 2*d) (i : ℕ) (hi : i ≤ 3*n) :
    |b d i| ≤ 8*(1/(n:ℝ)) ∧ |b d i - (i:ℝ)/d| ≤ 160*(1/(n:ℝ))^2 := by
  have d5 : (5:ℝ) ≤ d := by exact_mod_cast hd
  have n4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (n:ℝ)^2 ≤ 2*d := by exact_mod_cast hb
  have ip : (i:ℝ) ≤ 3*n := by exact_mod_cast hi
  have np : 0 < (n:ℝ) := by linarith
  have dp : 0 < (d:ℝ) := by linarith
  have db : 0 < 2*(i:ℝ)+d-2 := by linarith
  obtain ⟨bp,bB,Bu,_⟩ := bsmall hd hn hb i hi
  have Bp : 0≤ B d i := bp.trans bB
  have U := (bsmall hd hn hb (i-1) (by omega)).2.2.1
  refine ⟨by rw [abs_of_nonneg bp]; exact (bB.trans Bu).trans_eq (by ring),?_⟩
  have m : |b d i-B d i| ≤ 64*(1/(n:ℝ))^2 := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr bB),b,← mul_one_sub]
    rw [show 1-A d (i-1)=B d (i-1) by linarith only [splitA hd (i-1)]]
    apply (mul_le_mul Bu U (show 0≤B d (i-1) from
      (bsmall hd hn hb (i-1) (by omega)).1.trans (bsmall hd hn hb (i-1) (by omega)).2.1)
      (by positivity)).trans_eq
    ring
  have k : |B d i-(i:ℝ)/d| ≤ 96*(1/(n:ℝ))^2 := by
    have g : |2-2*(i:ℝ)| ≤ 6*n := abs_le.mpr ⟨by linarith,by linarith [Nat.cast_nonneg (α:=ℝ) i]⟩
    have eq : B d i-(i:ℝ)/d = B d i*(2-2*i)/d := by
      unfold B; field_simp (disch := (first | positivity | linarith)); ring
    rw [eq,abs_div,abs_mul,abs_of_nonneg Bp,abs_of_pos dp,div_le_iff₀ dp]
    apply (mul_le_mul Bu g (abs_nonneg _) (by positivity)).trans
    field_simp
    linarith
  linarith only [abs_sub_le (b d i) (B d i) ((i:ℝ)/d),m,k]

lemma drift {n d i s : ℕ} {δ q ρ : ℝ} (hd : 5 ≤ d) (hn : 4 ≤ n)
    (hb : n^2 ≤ 2*d) (hq : q=1/(n:ℝ)) (hr : ρ=(n:ℝ)^2/d)
    (qu : 1000000*q ≤ δ) (hs : 3 ≤ s) (sm : s ≤ n) (se : 1000000*s*q ≤ δ)
    (hi : i<n) :
    |b d (n+s+i)| ≤ 8*q ∧ |b d (n-(i+1))| ≤ 8*q ∧
    |b d (n+s+i)-b d (n-(i+1))-2*ρ*((i+1:ℕ)*q)*q| ≤ δ/1000*q := by
  have dp : (5:ℝ) ≤ d := by exact_mod_cast hd
  have np : (4:ℝ) ≤ n := by exact_mod_cast hn
  have dl : (n:ℝ)^2 ≤ 2*d := by exact_mod_cast hb
  have dn : 0<(d:ℝ) := by linarith
  have nn : 0<(n:ℝ) := by linarith
  have qp : 0<q := by rw [hq]; positivity
  obtain ⟨a,ax⟩ := approx hd hn hb (n+s+i) (by omega)
  obtain ⟨b',bx⟩ := approx hd hn hb (n-(i+1)) (by omega)
  rw [← hq] at a ax b' bx
  refine ⟨a,b',?_⟩
  have eq : (↑(n+s+i):ℝ)/d - (↑(n-(i+1)):ℝ)/d - 2*ρ*((i+1:ℕ)*q)*q =
      ((s:ℝ)-1)/d := by
    rw [Nat.cast_sub hi,hr,hq]
    push_cast
    field_simp
    ring
  have l : 0 ≤ ((s:ℝ)-1)/d := div_nonneg (by
    have : (3:ℝ)≤ s := by exact_mod_cast hs
    linarith) dn.le
  have u : ((s:ℝ)-1)/d ≤ 2*s*q^2 := by
    rw [hq]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left dl (Nat.cast_nonneg s),sq_nonneg (n:ℝ)]
  rw [abs_le]
  constructor <;> linarith only [eq,l,u,abs_le.mp ax,abs_le.mp bx,
      mul_le_mul_of_nonneg_right se qp.le,mul_le_mul_of_nonneg_right qu qp.le,sq_nonneg q]

lemma middle {ι : Type} [Fintype ι] (w x : ι → ℝ) (α : ℝ) {d n m : ℕ}
    (hd : 5 ≤ d) (hn : 4 ≤ n) (hb : n^2 ≤ 2*d) (hm : m ≤ n)
    {ρ δ : ℝ} (hr : ρ=(n:ℝ)^2/d) (rl : 1 ≤ ρ) (ru : ρ ≤ 2)
    (dp : 0<δ) (du : δ≤1/1024) (qu : 1000000*(1/(n:ℝ)) ≤ δ)
    (se : 1000000*m*(1/(n:ℝ)) ≤ δ)
    (base : ∀ i ≤ n, ∀ j ≤ n, W w x d i j = G d α i j)
    {Z : ℝ} (zp : 0 < Z)
    (center : ∀ s, 1 ≤ s → s ≤ m →
      |CompactRule.M w x α d n (n+s)/Z - (if s≤2 then 1/ρ else 1)| ≤ δ) :
    ∀ s, 5 ≤ s → s ≤ m → min ((2-ρ)/4) (1/15) ≤ μ w x α d (2*n+s)/Z+1024*δ := by
  let X := fun s r => CompactRule.M w x α d (n-r) (n+s+r)/Z
  let q := 1/(n:ℝ)
  have np : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have qp : 0<q := by unfold q; positivity
  have nq : n*q=1 := by unfold q; field_simp
  have const (s : ℕ) (hs : 1 ≤ s) (h2 : s ≤ 2) (_ : s ≤ m) (r : ℕ) (hr : r ≤ n) :
      X s r = X s 0 := by
    unfold X
    rw [firstTwo w x α hd base (n-r) (n+s+r) (by omega) (by omega) (by omega),
        if_neg (by omega : n-r ≠ n+s+r),firstTwo w x α hd base (n-0) (n+s+0)
          (by omega) (by omega) (by omega),if_neg (by omega : n-0 ≠ n+s+0),
        show n-r+(n+s+r)=n-0+(n+s+0) by omega]
  have step (s : ℕ) (hs : 3 ≤ s) (sm : s ≤ m) (r : ℕ) (hi : r < n) :
      ∃ a b' : ℝ, |a| ≤ 8*q ∧ |b'| ≤ 8*q ∧ |a-b'-2*ρ*((r+1:ℕ)*q)*q| ≤ δ/1000*q ∧
        (r+1=n → b'=0) ∧ X s (r+1)-X s r = -a*X (s-2) (r+1)+b'*X (s-2) (r+2) := by
    have ss : 1000000*s*q ≤ δ := by
      apply le_trans _ se
      change 1000000*s*q ≤ 1000000*m*q
      gcongr
    obtain ⟨a,b',e⟩ := drift hd hn hb (show q=1/(n:ℝ) from rfl) hr qu hs (sm.trans hm) ss hi
    refine ⟨_,_,a,b',e,?_,?_⟩
    · intro he; rw [he,Nat.sub_self]; simp [b,B]
    · have y := CompactRule.comm w x α hd (n-(r+1)) (n+s+r)
      rw [show n-(r+1)+1=n-r by omega, show n-(r+1)-1=n-(r+2) by omega,
        show n+s+r-1=n+(s-2)+(r+1) by omega,
        show n+s+r+1=n+s+(r+1) by omega] at y
      unfold X
      rw [show n+(s-2)+(r+2)=n+s+r by omega]
      linear_combination -y/Z
  have bd : ∀ s, 1 ≤ s → s ≤ m → |X s 0-(if s≤2 then 1/ρ else 1)| ≤ δ := by
    intro s hs h
    simpa [X] using center s hs h
  intro s hs sm
  have e := compare rl ru dp du qp qu nq X bd const step s hs sm
  simp only [X,Nat.sub_self,show n+s+n=2*n+s by omega] at e
  exact e
end
end BandDiag

open CompactRule
set_option maxHeartbeats 2000000

theorem op4252_band_diagonal_estimate {ι : Type} [Fintype ι] (w x : ι → ℝ) (α : ℝ) {d n m : ℕ}
    (hd : 5 ≤ d) (hn : 4 ≤ n) (hb : n^2 ≤ 2*d) (hm : m ≤ n)
    {ρ δ : ℝ} (hr : ρ=(n:ℝ)^2/d) (rl : 1 ≤ ρ) (ru : ρ ≤ 2)
    (dp : 0<δ) (du : δ≤1/1024) (qu : 1000000*(1/(n:ℝ)) ≤ δ)
    (se : 1000000*m*(1/(n:ℝ)) ≤ δ)
    (base : ∀ i ≤ n, ∀ j ≤ n, W w x d i j = G d α i j)
    {Z : ℝ} (zp : 0 < Z)
    (center : ∀ s, 1 ≤ s → s ≤ m →
      |CompactRule.M w x α d n (n+s)/Z - (if s≤2 then 1/ρ else 1)| ≤ δ) :
    ∀ s, 5 ≤ s → s ≤ m → min ((2-ρ)/4) (1/15) ≤ μ w x α d (2*n+s)/Z+1024*δ := by
  exact BandDiag.middle w x α hd hn hb hm hr rl ru dp du qu se base zp center
