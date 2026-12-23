import AFTD.Prelude
import AFTD.Kb.Tcs.Op4252CompactQuadrature
import AFTD.Kb.Tcs.Op4252MonicZonalProducts

/-!
# op4252_middle_moments

Topic: combinatorics   Node: b045575978f5

Provenance: helper lemma. OP-4252, IN-2598. Below the threshold of Hexagon 2612.00434v1, Theorem 1. The scaling here has strength divided by dimension tending to zero, outside the positive limiting ratio in arXiv:2612.00830.

Suppose n≥10⁶, d≥5, n²≤2d, and 0.99999 n²≤d≤n²+2. Take any rule M on products of monic zonal polynomials, consisting of n+1 real nodes with real weights plus an endpoint term of weight α at 1. Assume M(P_i P_j)=δ_ij m_i for i,j≤n, and for some Z>0 each M(P_n P_(n+s))/Z is within 0.01 of 1 for 1≤s≤floor(n/100000). Then M(P_0 P_(2n+s))≥0 for all 5≤s≤floor(n/100000).
-/

namespace CompactRule
open Finset EvenZonal
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {ι : Type} [Fintype ι]
def M (w x : ι → ℝ) (α : ℝ) (d i j : ℕ) :=
  W w x d i j + α*(h d i * h d j)
def μ (w x : ι → ℝ) (α : ℝ) (d k : ℕ) := M w x α d 0 k

lemma comm (w x : ι → ℝ) (α : ℝ) {d : ℕ} (hd : 5 ≤ d) (i j : ℕ) :
    M w x α d (i+1) j + b d i*M w x α d (i-1) j =
      M w x α d i (j+1) + b d j*M w x α d i (j-1) := by
  unfold M W
  simp only [mul_add,mul_sum,add_add_add_comm (∑ _ : ι, _) (α * _) (∑ _ : ι, _) (b d _ * _)]
  rw [← sum_add_distrib,← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro l _
    linear_combination w l * P d i (x l) * step hd j (x l) -
      w l * P d j (x l) * step hd i (x l)
  · linear_combination α*h d i*hstep hd j - α*h d j*hstep hd i

lemma project (w x : ι → ℝ) (α : ℝ) {d : ℕ} (hd : 5 ≤ d)
    (i j : ℕ) {u : ℕ → ℝ} (U : Expansion d i j u) :
    M w x α d i j = ∑ k ∈ range (i+j+1), u k * μ w x α d k := by
  unfold μ M W
  simp only [pzero hd,one_mul,h,mul_add,mul_sum,sum_add_distrib]
  rw [sum_comm]
  congr 1
  · apply sum_congr rfl
    intro l _
    rw [← U.eval (i+j) le_rfl, mul_sum]
    apply sum_congr rfl; intro k _; ring
  · have e := U.eval (i+j) le_rfl 1
    simp only [pone hd] at e
    rw [← e,mul_sum]
    apply sum_congr rfl; intro k _; ring

lemma getTop (w x : ι → ℝ) (α : ℝ) {d : ℕ} (hd : 5 ≤ d)
    (h0 : μ w x α d 0=1) (i j : ℕ) (ij : i ≤ j) (pos : 0 < i+j)
    (hz : ∀ k, 1 ≤ k → k < i+j → (i+j)%2 = k%2 → μ w x α d k=0) :
    M w x α d i j = (if i=j then mass d i else 0) + μ w x α d (i+j) := by
  obtain ⟨u,U⟩ := expand hd i j ij
  rw [project w x α hd i j U,sum_range_succ,U.top,one_mul]
  congr 1
  rw [sum_eq_single 0,U.const,h0,mul_one]
  · intro k hk hk0
    by_cases e : (i+j)%2=k%2
    · rw [hz _ (by omega) (mem_range.mp hk) e,mul_zero]
    rw [U.odd k e,zero_mul]
  · simp [pos]

lemma exactLow (w x : ι → ℝ) (α : ℝ) {d n : ℕ} (hd : 5 ≤ d)
    (base : ∀ i ≤ n, ∀ j ≤ n, W w x d i j = G d α i j) :
    μ w x α d 0=1 ∧ ∀ k, 1 ≤ k → k ≤ 2*n → μ w x α d k = 0 := by
  have gg (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
      M w x α d i j = if i=j then mass d i else 0 := by
    rw [M,base i hi j hj,G]
    ring
  have h0 : μ w x α d 0 = 1 := by rw [μ,gg _ _ (by omega) (by omega)]; simp [mass]
  refine ⟨h0,?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk hu
    have L := getTop w x α hd h0 (k/2) (k-k/2) (by omega) (by omega)
      (fun j hj hl _ => ih j (by omega) hj (by omega))
    rw [gg _ _ (by omega) (by omega),show k/2+(k-k/2)=k by omega] at L
    linarith

lemma firstTwo (w x : ι → ℝ) (α : ℝ) {d n : ℕ} (hd : 5 ≤ d)
    (base : ∀ i ≤ n, ∀ j ≤ n, W w x d i j = G d α i j)
    (i j : ℕ) (ij : i ≤ j) (lo : 2*n < i+j) (hi : i+j ≤ 2*n+2) :
    M w x α d i j = (if i=j then mass d i else 0) + μ w x α d (i+j) := by
  obtain ⟨a,b⟩ := exactLow w x α hd base
  exact getTop w x α hd a i j ij (by omega) (fun k hk h e => b k hk (by omega))

lemma nextTwo (w x : ι → ℝ) (α : ℝ) {d n : ℕ} (hd : 5 ≤ d)
    (base : ∀ i ≤ n, ∀ j ≤ n, W w x d i j = G d α i j)
    (i j : ℕ) (ij : i ≤ j) (lo : 2*n+2 < i+j) (hi : i+j ≤ 2*n+4) :
    M w x α d i j = (if i=j then mass d i else 0) +
        (R d (i+j)-R d i-R d j)*μ w x α d (i+j-2) + μ w x α d (i+j) := by
  obtain ⟨a,b⟩ := exactLow w x α hd base
  obtain ⟨u,U⟩ := expand hd i j ij
  rw [project w x α hd i j U,sum_range_succ,U.top,one_mul]
  congr 1
  rw [← add_sum_erase _ _ (show i+j-2 ∈ range (i+j) from mem_range.mpr (by omega)),
      U.penult _ (by omega),add_comm]
  congr 1
  rw [sum_eq_single 0,U.const,a,mul_one]
  · intro k hk hk0
    simp only [mem_erase,mem_range] at hk
    by_cases e : (i+j)%2=k%2
    · rw [b k (by omega) (by omega),mul_zero]
    rw [U.odd k e,zero_mul]
  · intro h
    exfalso
    simp only [mem_erase,mem_range] at h
    omega
end
end CompactRule

namespace DiagonalTest
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

def lo (u : ℝ) := 0.99-1.02*u^2-0.035*u
def hi (u : ℝ) := 1.01-0.9*u^2+0.6*u^4+0.02*u
def sharp (u : ℝ) := lo u+0.14*u^4

lemma bounds {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    -2 ≤ lo u ∧ hi u ≤ 1.02 ∧ hi u ≤ 1.01-0.3*u^2+0.02*u := by
  have h2 : u^2 ≤ 1 := by nlinarith
  have h4 : u^4 ≤ u^2 := by nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg u)]
  unfold lo hi
  refine ⟨by linarith,?_,by linarith⟩
  linarith [sq_nonneg (u-0.05)]

lemma diff4 {u q : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hq : 0 < q) (hq' : q ≤ 0.0001) :
    4*u^3*q ≤ (u+q)^4-u^4 ∧ (u+q)^4-u^4 ≤ (4*u^3+0.002)*q := by
  have h : u^2 ≤ 1 := by nlinarith
  have l : q^2 ≤ q := by nlinarith
  have l' : q^3 ≤ q^2 := by nlinarith [mul_le_mul_of_nonneg_right l hq.le]
  have t : 6*u^2*q+4*u*q^2+q^3 ≤ 0.002 := by
    linarith [mul_le_mul_of_nonneg_right h hq.le,mul_le_mul_of_nonneg_right hu' (sq_nonneg q)]
  constructor
  · linarith [show 0 ≤ 6*u^2*q^2+4*u*q^3+q^4 by positivity]
  · linarith [mul_le_mul_of_nonneg_right t hq.le]

lemma propagate {u q y v x : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hq : 0 < q) (hq' : q ≤ 0.0001)
    (hv : lo u ≤ v) (hv' : v ≤ 1.02)
    (e : |y-x + 2*u*v*q| ≤ 0.01*q) (hx : lo u ≤ x) (hx' : x ≤ hi u) :
    lo (u+q) ≤ y ∧ y ≤ hi (u+q) ∧ |y-x| ≤ 10*q ∧
      (v ≤ hi u → sharp u ≤ x → sharp (u+q) ≤ y) := by
  obtain ⟨em,ep⟩ := abs_le.mp e
  obtain ⟨d,e'⟩ := diff4 hu hu' hq hq'
  have a := mul_le_mul_of_nonneg_right hv (show 0 ≤ u*q by positivity)
  have b := mul_le_mul_of_nonneg_right hv' (show 0 ≤ u*q by positivity)
  have low := (bounds hu hu').1.trans hv
  have s : q^2 ≤ 0.0001*q := by nlinarith
  have v1 : u*v ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_left hv' hu]
  have v2 : -2 ≤ u*v := by nlinarith [mul_le_mul_of_nonneg_left low hu]
  have uv : u^2 ≤ u := by nlinarith
  unfold lo hi at *
  refine ⟨?_,?_,abs_le.mpr ⟨?_,?_⟩,?_⟩
  · linarith [sq_nonneg q]
  · linarith [mul_le_mul_of_nonneg_right uv hq.le,show 0 ≤ u*q by positivity,show 0 ≤ u^3*q by positivity]
  · linarith [mul_le_mul_of_nonneg_right v1 hq.le]
  · linarith [mul_le_mul_of_nonneg_right v2 hq.le]
  · intro hvu hs
    have c := mul_le_mul_of_nonneg_right (hvu.trans (bounds hu hu').2.2)
      (show 0 ≤ u*q by positivity)
    unfold sharp lo at hs ⊢
    linarith [mul_le_mul_of_nonneg_right uv hq.le,mul_le_mul_of_nonneg_right hu' hq.le,
      sq_nonneg q,show 0 ≤ u^3*q by positivity]

def Valid (n : ℕ) (q : ℝ) (X : ℕ → ℝ) :=
  (∀ r ≤ n, lo (r*q) ≤ X r ∧ X r ≤ hi (r*q)) ∧
    (∀ r < n, |X (r+1)-X r| ≤ 10*q)

lemma update {n : ℕ} {q : ℝ} (hq : 0 < q) (hq' : q ≤ 0.0001) (hn : n*q = 1)
    (X Y : ℕ → ℝ) (base : |Y 0 - 1| ≤ 0.01)
    (hx : ∀ r ≤ n, lo (r*q) ≤ X r ∧ X r ≤ 1.02)
    (step : ∀ r < n, |Y (r+1)-Y r+2*(r*q)*X r*q| ≤ 0.01*q) :
    Valid n q Y ∧ (Valid n q X → 0 ≤ Y n) := by
  have ind (r : ℕ) (hr : r ≤ n) :
      lo (r*q) ≤ Y r ∧ Y r ≤ hi (r*q) ∧ (Valid n q X → sharp (r*q) ≤ Y r) := by
    induction r with
    | zero =>
      obtain ⟨l,u⟩ := abs_le.mp base
      simp only [Nat.cast_zero,zero_mul,sharp,lo,hi]
      exact ⟨by linarith,by linarith,fun _ => by linarith⟩
    | succ r ih =>
      obtain ⟨l,u,b⟩ := ih (by omega)
      have ur : (r:ℝ)*q ≤ 1 := hn ▸ (mul_le_mul_of_nonneg_right
        (show (r:ℝ) ≤ n by exact_mod_cast (show r ≤ n by omega)) hq.le)
      obtain ⟨ll,uu,_,c⟩ := propagate (by positivity) ur hq hq' (hx r (by omega)).1
        (hx r (by omega)).2 (step r hr) l u
      rw [Nat.cast_succ,add_mul,one_mul]
      exact ⟨ll,uu,fun hv => c (hv.1 r (by omega)).2 (b hv)⟩
  refine ⟨⟨fun r hr => ⟨(ind r hr).1,(ind r hr).2.1⟩,?_⟩,?_⟩
  · intro r hr
    have ur : (r:ℝ)*q ≤ 1 := by
      rw [← hn]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr.le) hq.le
    exact (propagate (by positivity) ur hq hq' (hx r hr.le).1 (hx r hr.le).2
      (step r hr) (ind r hr.le).1 (ind r hr.le).2.1).2.2.1
  · intro hv
    have h := (ind n le_rfl).2.2 hv
    rw [hn] at h
    exact le_trans (by norm_num [sharp,lo]) h
end
end DiagonalTest

namespace DiagonalTest
open EvenZonal
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4500

lemma updateRec {n : ℕ} {q : ℝ} (hq : 0 < q) (hq' : q ≤ 0.00001) (hn : n*q = 1)
    (X Y : ℕ → ℝ) (base : |Y 0 - 1| ≤ 0.01)
    (hx : ∀ r ≤ n, lo (r*q) ≤ X r ∧ X r ≤ 1.02)
    (dx : ∀ r < n, |X (r+1)-X r| ≤ 10*q)
    (step : ∀ r < n, ∃ a b : ℝ, |a| ≤ 4*q ∧ |b| ≤ 4*q ∧
      |a-b-2*(r*q)*q| ≤ 0.002*q ∧ (r+1=n → b=0) ∧
      Y (r+1)-Y r = -a*X (r+1)+b*X (r+2)) :
    Valid n q Y ∧ (Valid n q X → 0 ≤ Y n) := by
  apply update hq (by linarith) hn X Y base hx
  intro r hr
  obtain ⟨a,b,ha,hb,he,hb0,h⟩ := step r hr
  have ru : (r:ℝ)*q ≤ 1 := by
    rw [← hn]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr.le) hq.le
  have xr : |X r| ≤ 2 := abs_le.mpr
    ⟨(bounds (by positivity) ru).1.trans (hx r hr.le).1,(hx r hr.le).2.trans (by norm_num)⟩
  have t : |b*(X (r+2)-X (r+1))| ≤ 4*q*(10*q) := by
    by_cases l : r+1=n
    · rw [hb0 l,zero_mul,abs_zero]; positivity
    rw [abs_mul]
    exact mul_le_mul hb (dx (r+1) (by omega)) (abs_nonneg _) (by positivity)
  have g : |(b-a)*(X (r+1)-X r)| ≤ (4*q+4*q)*(10*q) := by
    rw [abs_mul]
    exact mul_le_mul ((abs_sub _ _).trans (add_le_add hb ha)) (dx r hr)
      (abs_nonneg _) (by positivity)
  have z : |(a-b-2*(r*q)*q)*X r| ≤ 0.002*q*2 := by
    rw [abs_mul]
    exact mul_le_mul he xr (abs_nonneg _) (by positivity)
  obtain ⟨tl,tu⟩ := abs_le.mp t
  obtain ⟨gl,gu⟩ := abs_le.mp g
  obtain ⟨zl,zu⟩ := abs_le.mp z
  have := mul_le_mul_of_nonneg_right hq' hq.le
  apply abs_le.mpr
  constructor <;> linarith

lemma many {n m : ℕ} {q : ℝ} (hq : 0 < q) (hq' : q ≤ 0.00001) (hn : n*q = 1)
    (X : ℕ → ℕ → ℝ)
    (base : ∀ s, 1 ≤ s → s ≤ m → |X s 0 - 1| ≤ 0.01)
    (const : ∀ s, 1 ≤ s → s ≤ 2 → s ≤ m → ∀ r ≤ n, X s r = X s 0)
    (step : ∀ s, 3 ≤ s → s ≤ m → ∀ r < n, ∃ a b : ℝ, |a| ≤ 4*q ∧ |b| ≤ 4*q ∧
      |a-b-2*(r*q)*q| ≤ 0.002*q ∧ (r+1=n → b=0) ∧
      X s (r+1)-X s r = -a*X (s-2) (r+1)+b*X (s-2) (r+2)) :
    ∀ s, 5 ≤ s → s ≤ m → 0 ≤ X s n := by
  have L (s : ℕ) (h : 1 ≤ s) (hm : s ≤ m) :
      (∀ r ≤ n, lo (r*q) ≤ X s r ∧ X s r ≤ 1.02) ∧
      (∀ r < n, |X s (r+1)-X s r| ≤ 10*q) ∧
      (3 ≤ s → Valid n q (X s)) ∧ (5 ≤ s → 0 ≤ X s n) := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      by_cases h2 : s ≤ 2
      · refine ⟨?_,?_,fun h => by omega,fun h => by omega⟩
        · intro r hr
          rw [const s h h2 hm r hr]
          obtain ⟨low,up⟩ := abs_le.mp (base s h hm)
          unfold lo
          constructor <;> linarith [show 0 ≤ (r:ℝ)*q by positivity,sq_nonneg ((r:ℝ)*q)]
        · intro r hr
          rw [const s h h2 hm _ hr,const s h h2 hm _ hr.le,sub_self,abs_zero]
          positivity
      obtain ⟨l,d,v,_⟩ := ih (s-2) (by omega) (by omega) (by omega)
      obtain ⟨p,z⟩ := updateRec hq hq' hn (X (s-2)) (X s) (base s h hm) l d (step s (by omega) hm)
      refine ⟨?_,p.2,fun _ => p,fun h => z (v (by omega))⟩
      intro r hr
      have ru : (r:ℝ)*q ≤ 1 := by
        rw [← hn]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hq.le
      exact ⟨(p.1 r hr).1,(p.1 r hr).2.trans (bounds (by positivity) ru).2.1⟩
  exact fun s h hm => (L s (by omega) hm).2.2.2 h
end
end DiagonalTest

namespace CompactRule
open EvenZonal DiagonalTest
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 4500

lemma closer {d n : ℕ} (hd : 5 ≤ d) (hn : 1000000 ≤ n)
    (hb : n^2 ≤ 2*d) (lo : 0.99999*(n:ℝ)^2 ≤ d) (hi : (d:ℝ) ≤ (n:ℝ)^2+2)
    (i : ℕ) (h : i ≤ 3*n) :
    |b d i| ≤ 4*(1/(n:ℝ)) ∧ |b d i - (i:ℝ)*(1/n)*(1/n)| ≤ 0.0005*(1/n) := by
  have dp : (5:ℝ) ≤ d := by exact_mod_cast hd
  have np : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have ip : (i:ℝ) ≤ 3*n := by exact_mod_cast h
  have np' : 0 < (n:ℝ) := by linarith
  have db : 0 < 2*(i:ℝ)+d-2 := by linarith
  have hl : 0.99998*(n:ℝ)^2 ≤ 2*i+d-2 := by nlinarith
  have hu : 2*(i:ℝ)+d-2 ≤ 1.00002*(n:ℝ)^2 := by nlinarith
  have Bx : B d i ≤ 4*(1/(n:ℝ)) := by
    unfold B
    rw [← mul_div_assoc,div_le_div_iff₀ db np']
    nlinarith
  have approx : |B d i - (i:ℝ)*(1/n)*(1/n)| ≤ 0.0002*(1/n) := by
    rw [show B d i - (i:ℝ)*(1/n)*(1/n) =
        (i*((n:ℝ)^2-(2*i+d-2)))/((2*i+d-2)*n^2) by unfold B; field_simp (disch := (first | positivity | linarith))]
    rw [abs_div,abs_of_pos (by positivity : 0 < (2*(i:ℝ)+d-2)*n^2),← mul_div_assoc 0.0002,
        div_le_div_iff₀ (by positivity) np',abs_mul,abs_of_nonneg (Nat.cast_nonneg i)]
    have m : |(n:ℝ)^2-(2*i+d-2)| ≤ 0.00002*(n:ℝ)^2 := by
      rw [abs_le]; constructor <;> linarith
    have j := mul_le_mul ip m (abs_nonneg _) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right j np'.le,
      mul_le_mul_of_nonneg_right hl (sq_nonneg (n:ℝ)),show 0 ≤ (n:ℝ)^4 by positivity]
  obtain ⟨e,f,_⟩ := bsmall hd (by omega : 4 ≤ n) hb i h
  refine ⟨by rw [abs_of_nonneg e]; exact f.trans Bx,?_⟩
  have a : B d i - b d i ≤ 0.0003*(1/n) := by
    have b1 := (bsmall hd (by omega : 4 ≤ n) hb (i-1) (by omega)).2.2.1
    have eq : 1-A d (i-1)=B d (i-1) := by
      unfold A B
      field_simp (disch := (first | positivity | linarith))
      ring
    rw [b,← mul_one_sub,eq]
    have t := mul_le_mul Bx b1 (div_nonneg (by positivity) (by linarith)) (by positivity)
    apply t.trans
    field_simp
    linarith
  obtain ⟨a1,a2⟩ := abs_le.mp approx
  exact abs_le.mpr ⟨by linarith,by linarith [show 0 < 1/(n:ℝ) by positivity]⟩

variable {ι : Type} [Fintype ι]
lemma middle (w x : ι → ℝ) (α : ℝ) {d n : ℕ} (hd : 5 ≤ d) (hn : 1000000 ≤ n)
    (hb : n^2 ≤ 2*d) (lo : 0.99999*(n:ℝ)^2 ≤ d) (hi : (d:ℝ) ≤ (n:ℝ)^2+2)
    (base : ∀ i ≤ n, ∀ j ≤ n, W w x d i j = G d α i j)
    {Z : ℝ} (zp : 0 < Z)
    (center : ∀ s, 1 ≤ s → s ≤ n/100000 →
      |M w x α d n (n+s)/Z - 1| ≤ 0.01) :
    ∀ s, 5 ≤ s → s ≤ n/100000 → 0 ≤ μ w x α d (2*n+s) := by
  let X := fun s r => M w x α d (n-r) (n+s+r)/Z
  have np : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  let q := 1/(n:ℝ)
  have p : 0 < (n:ℝ) := by linarith
  have qp : 0 < q := by unfold q; positivity
  have qu : q ≤ 0.00001 := by unfold q; rw [div_le_iff₀ p]; linarith
  have nq : n*q=1 := by unfold q; field_simp
  have const (s : ℕ) (hs : 1 ≤ s) (h2 : s ≤ 2) (_ : s ≤ n/100000) (r : ℕ) (hr : r ≤ n) :
      X s r = X s 0 := by
    unfold X
    rw [firstTwo w x α hd base (n-r) (n+s+r) (by omega) (by omega) (by omega),
        if_neg (by omega : n-r ≠ n+s+r),firstTwo w x α hd base (n-0) (n+s+0)
          (by omega) (by omega) (by omega),if_neg (by omega : n-0 ≠ n+s+0),
        show n-r+(n+s+r)=n-0+(n+s+0) by omega]
  have step' (s : ℕ) (hs : 3 ≤ s) (sm : s ≤ n/100000) (r : ℕ) (hr : r < n) :
      ∃ a b' : ℝ, |a| ≤ 4*q ∧ |b'| ≤ 4*q ∧ |a-b'-2*(r*q)*q| ≤ 0.002*q ∧
        (r+1=n → b'=0) ∧ X s (r+1)-X s r = -a*X (s-2) (r+1)+b'*X (s-2) (r+2) := by
    obtain ⟨a,ax⟩ := closer hd hn hb lo hi (n+s+r) (by omega)
    obtain ⟨c,cx⟩ := closer hd hn hb lo hi (n-(r+1)) (by omega)
    refine ⟨_,_,a,c,?_,?_,?_⟩
    · rw [Nat.cast_sub (by omega : r+1 ≤ n)] at cx
      push_cast at ax cx
      change |b d (n+s+r) - ((n:ℝ)+s+r)*q*q| ≤ 0.0005*q at ax
      change |b d (n-(r+1))-((n:ℝ)-(r+1))*q*q| ≤ 0.0005*q at cx
      have ss : (s:ℝ)*100000 ≤ n := by exact_mod_cast (show s*100000 ≤ n by omega)
      have u : (s:ℝ)*q ≤ 0.00001 := by linarith [mul_le_mul_of_nonneg_right ss qp.le]
      obtain ⟨a1,a2⟩ := abs_le.mp ax
      obtain ⟨c1,c2⟩ := abs_le.mp cx
      rw [abs_le]
      constructor <;> linarith [mul_le_mul_of_nonneg_right u qp.le,
        mul_le_mul_of_nonneg_right qu qp.le,show 0 ≤ s*q*q by positivity,sq_nonneg q]
    · intro he; rw [he,Nat.sub_self]; simp [b,B]
    · have e := comm w x α hd (n-(r+1)) (n+s+r)
      rw [show n-(r+1)+1=n-r by omega, show n-(r+1)-1=n-(r+2) by omega,
        show n+s+r-1=n+(s-2)+(r+1) by omega,
        show n+s+r+1=n+s+(r+1) by omega] at e
      unfold X
      rw [show n+(s-2)+(r+2)=n+s+r by omega]
      linear_combination -e/Z
  have bd : ∀ s, 1 ≤ s → s ≤ n/100000 → |X s 0-1| ≤ 0.01 := by
    intro s hs h
    simpa [X] using center s hs h
  intro s hs hm
  have e := many qp qu nq X bd const step' s hs hm
  simp only [X,Nat.sub_self,show n+s+n=2*n+s by omega] at e
  have v := (le_div_iff₀ zp).mp e
  rw [zero_mul] at v
  exact v
end
end CompactRule

open EvenZonal in
theorem op4252_middle_moments (d n : ℕ) (hd : 5 ≤ d) (hn : 1000000 ≤ n)
    (hb : n^2 ≤ 2*d) (lo : 0.99999*(n:ℝ)^2 ≤ d) (hi : (d:ℝ) ≤ (n:ℝ)^2+2)
    (w x : Fin (n+1) → ℝ) (α Z : ℝ) (zp : 0 < Z) :
    let M (i j : ℕ) := (∑ l, w l * (P d i (x l)*P d j (x l))) + α*(h d i*h d j)
    (∀ i ≤ n, ∀ j ≤ n, M i j = if i=j then mass d i else 0) →
    (∀ s, 1 ≤ s → s ≤ n/100000 → |M n (n+s)/Z - 1| ≤ 0.01) →
    ∀ s, 5 ≤ s → s ≤ n/100000 → 0 ≤ M 0 (2*n+s) := by
  intro M base center
  apply CompactRule.middle w x α hd hn hb lo hi _ zp center
  intro i hi j hj
  have e := base i hi j hj
  unfold M at e
  unfold CompactRule.W CompactRule.G
  linarith
