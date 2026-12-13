import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindExactPoissonMinimax
import AFTD.Kb.Tcs.PriorBlindUniformContentionValue
import AFTD.Kb.Tcs.PriorBlindPoissonLosses
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.Wt

/-!
# prior_blind_first_plateau_lattice_error_le_four

Topic: online_algorithms   Node: f6f4266a1022

Provenance: original. Related work: OP-3532, proposed here. The leading limit in prior_blind_contention_first_four_order_plateau and the square case of the order-three moment problem leave the oscillating correction open.

Let t and k be natural numbers with 3 ≤ t ≤ 4 and k ≥ 400. Write x for the square root of k, f for x minus its natural floor and u for min(f,1−f). The absolute value of x³ times (1/(2x) minus (1 minus prior_blind_uniform_contention_value t k)), minus (−1/2 + u(1−u)/4), is at most 1000/x.
-/

open Finset
set_option maxHeartbeats 2000000
set_option maxHeartbeats 2800000
namespace PBGrid
noncomputable section
open Finset

private def norm (m k : ℝ) := 2*m*(2*m+1)*(k+m-1)
private def quad (m y : ℝ) := (m-1)*(y+m)*(y+m+1)
private def expNum (m k : ℝ) := (m-1)*(k+m^2+5*m+6)
private def pay (k y : ℝ) := max 0 (y-1) / (k+y-1)

private theorem diff (m k y : ℝ) :
    quad m y * (k+y-1) - norm m k * (y-1) =
    (y-m) * (-2*(2*m+1)*(k-m^2+m)+(y-m-1)*(m-1)*(y-m+1+k+5*m)) := by
  unfold quad norm
  ring

private theorem pb_majorant (m k y : ℝ) (hm : 20 ≤ m) (hl : m^2 ≤ k) (hu : k ≤ m^2+2*m)
    (neg : y+m ≤ -1 ∨ 0 ≤ y+m)
    (pos : y ≤ m ∨ y=m+1 ∨ m+2 ≤ y) :
    norm m k * pay k y ≤ quad m y + 18 := by
  have kp : 0 < k := by nlinarith
  unfold pay
  by_cases low : y ≤ 1
  · rw [max_eq_left (by linarith), zero_div,mul_zero]
    have q : 0 ≤ (y+m)*(y+m+1) := by rcases neg with h|h <;> nlinarith
    unfold quad
    rw [mul_assoc]
    linarith [mul_nonneg (show 0 ≤ m-1 by linarith) q]
  have hp : 0 < k+y-1 := by linarith
  rw [max_eq_right (by linarith), ← mul_div_assoc, div_le_iff₀ hp]
  have h := diff m k y
  have sign : 0 ≤ 2*(2*m+1)*(k-m^2+m) :=
    mul_nonneg (by linarith) (by linarith)
  have small : 2*(2*m+1)*(k-m^2+m) ≤ 18*k := by
    nlinarith [mul_le_mul_of_nonneg_left (show k-m^2+m ≤ 3*m by linarith)
      (show 0 ≤ 2*(2*m+1) by linarith)]
  rcases pos with a|a|a
  · have b := mul_nonpos_of_nonpos_of_nonneg (show y-m-1 ≤ 0 by linarith)
      (show 0 ≤ m-1 by linarith)
    have c := mul_nonpos_of_nonpos_of_nonneg b (show 0 ≤ y-m+1+k+5*m by linarith)
    have e := mul_nonneg_of_nonpos_of_nonpos (show y-m ≤ 0 by linarith)
      (show -2*(2*m+1)*(k-m^2+m)+(y-m-1)*(m-1)*(y-m+1+k+5*m) ≤ 0 by linarith)
    linarith only [h,e,hp]
  · rw [show y-m=1 by linarith] at h
    linarith only [h,small,low]
  · have fac := mul_le_mul_of_nonneg_right (show 1 ≤ y-m-1 by linarith)
      (show 0 ≤ m-1 by linarith)
    have le : 18*k ≤ (y-m-1)*(m-1)*(y-m+1+k+5*m) := by
      apply mul_le_mul (by linarith) (by linarith) kp.le (by linarith)
    have e := mul_nonneg (show 0 ≤ y-m by linarith)
      (show 0 ≤ -2*(2*m+1)*(k-m^2+m)+(y-m-1)*(m-1)*(y-m+1+k+5*m) by linarith)
    linarith only [e,h,hp]

private theorem pb_touch (m k : ℝ) (hm : 20 ≤ m) (hl : m^2 ≤ k) (hu : k ≤ m^2+2*m) :
    (∀ y : ℝ, y = -m ∨ y = -(m+1) ∨ y = m ∨ y = m+1 →
      quad m y ≤ norm m k * pay k y) ∧
    (∀ y : ℝ, y = -(m+4) ∨ y = m+4 →
      quad m y ≤ norm m k * pay k y + 24*m) := by
  have kp : 0 < k := by nlinarith
  have sign : 0 ≤ 2*(2*m+1)*(k-m^2+m) := mul_nonneg (by linarith) (by linarith)
  have pos (y : ℝ) (hy : m ≤ y) (B : ℝ)
      (h : (y-m) * (-2*(2*m+1)*(k-m^2+m)+(y-m-1)*(m-1)*(y-m+1+k+5*m)) ≤ B*(k+y-1)) :
      quad m y ≤ norm m k * pay k y + B := by
    unfold pay
    rw [max_eq_right (by linarith), ← mul_div_assoc, ← sub_le_iff_le_add,
      le_div_iff₀ (show 0 < k+y-1 by linarith)]
    linarith only [diff m k y,h]
  constructor
  · rintro y (rfl|rfl|rfl|rfl)
    · unfold quad pay; rw [max_eq_left (by linarith)]; apply le_of_eq; ring
    · unfold quad pay; rw [max_eq_left (by linarith)]; apply le_of_eq; ring
    · simpa using pos y le_rfl 0 (by simp)
    · simpa using pos (m+1) (by linarith) 0 (by linarith)
  · rintro y (rfl|rfl)
    · unfold quad pay; rw [max_eq_left (by linarith),zero_div,mul_zero]; linarith
    · apply pos (m+4) (by linarith)
      have u : 5+k+5*m ≤ 2*k := by nlinarith
      linarith [mul_le_mul_of_nonneg_left u (show 0 ≤ m-1 by linarith)]


private theorem pb_grid_mean {I : Type} [Fintype I] (m k : ℝ) (y w : I → ℝ)
    (tot : ∑ i, w i = 1) (avg : ∑ i, w i*y i = 2) (v : ∑ i, w i*y i^2 = k+4) :
    ∑ i, w i * quad m (y i) = expNum m k := by
  have eq (i) : w i * quad m (y i) = (m-1) * (w i*y i^2 + (2*m+1)*(w i*y i) +
      (m*(m+1))*w i) := by unfold quad; ring
  simp_rw [eq]
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,tot,avg,v]
  unfold expNum
  ring

private theorem pb_grid_upper (t m k : ℕ) (ht : 3 ≤ t) (hm : 20 ≤ (m:ℝ))
    (hl : (m:ℝ)^2 ≤ k) (hu : (k:ℝ) ≤ (m:ℝ)^2+2*m) :
    ∀ v ∈ prior_blind_poisson_losses t k, norm m k * v ≤ expNum m k + 18 := by
  rintro _ ⟨n,a,w,wp,mom,rfl⟩
  let y (i) : ℝ := (a i:ℝ)-k+2
  have tot : ∑ i, w i = 1 := by simpa using mom ⟨0,by omega⟩
  have avg : ∑ i, w i*(a i:ℝ) = k := by simpa using mom ⟨1,by omega⟩
  have sec := mom ⟨2,by omega⟩
  norm_num [Nat.factorial,Nat.cast_choose_two] at sec
  have y1 : ∑ i, w i*y i = 2 := by
    simp only [y,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,avg,tot]
    ring
  have y2 : ∑ i, w i*y i^2 = (k:ℝ)+4 := by
    have eq (i) : w i*y i^2 = 2*(w i*((a i:ℝ)*((a i:ℝ)-1)/2)) +
        (5-2*(k:ℝ))*(w i*(a i:ℝ)) + (2-(k:ℝ))^2*w i := by unfold y; ring
    simp_rw [eq]
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,avg,tot]
    linarith
  have step (i) : norm m k * (max 0 ((a i:ℝ)+1-k) / ((a i:ℝ)+1)) ≤
      quad m (y i) + 18 := by
    have hn : y i + m ≤ -1 ∨ 0 ≤ y i + m := by
      dsimp [y]
      exact_mod_cast (show (a i:ℤ)-k+2+m ≤ -1 ∨ 0 ≤ (a i:ℤ)-k+2+m by omega)
    have hc : y i ≤ m ∨ y i = m+1 ∨ (m:ℝ)+2 ≤ y i := by
      dsimp [y]
      exact_mod_cast (show (a i:ℤ)-k+2 ≤ m ∨ (a i:ℤ)-k+2=m+1 ∨ (m:ℤ)+2 ≤ (a i:ℤ)-k+2 by omega)
    have q := pb_majorant m k (y i) hm hl hu hn hc
    unfold pay at q
    rwa [show y i-1=(a i:ℝ)+1-k by dsimp [y]; ring,
      show (k:ℝ)+y i-1=(a i:ℝ)+1 by dsimp [y]; ring] at q
  have sum := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (step i) (wp i).le
  simp only [mul_add,sum_add_distrib,← sum_mul,pb_grid_mean m k y w tot y1 y2,tot,one_mul] at sum
  rw [mul_sum]
  refine le_trans ?_ sum
  exact sum_le_sum fun i _ => (mul_left_comm _ _ _).le


private theorem pb_choose3 (a : ℕ) : (a.choose 3:ℝ) = (a:ℝ)*(a-1)*(a-2)/6 := by
  cases a with
  | zero => norm_num
  | succ l =>
    have h : ((l:ℝ)+1) * (l.choose 2:ℝ) = ((l+1).choose 3:ℝ) * 3 := by
      exact_mod_cast Nat.add_one_mul_choose_eq l 2
    rw [Nat.cast_choose_two] at h
    push_cast
    linarith

private theorem pb_law {I : Type} [Fintype I] (t k : ℕ) (ht : t ≤ 4)
    (y w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (nat : ∀ i, ∃ a : ℕ, (a:ℝ) = k+y i-2)
    (tot : ∑ i, w i = 1) (avg : ∑ i, w i*y i = 2) (v : ∑ i, w i*y i^2 = (k:ℝ)+4)
    (sk : ∑ i, w i*y i^3 = 7*(k:ℝ)+8) :
    ∑ i, w i * pay k (y i) ∈ prior_blind_poisson_losses t k := by
  classical
  choose a ha using nat
  let T := {i // 0 < w i}
  let e := (Fintype.equivFin T).symm
  have cut (f : I → ℝ) : ∑ j, w (e j).val * f (e j).val = ∑ i, w i * f i := by
    rw [e.sum_comp (fun i => w i.val * f i.val)]
    rw [← sum_subtype (univ.filter (fun i => 0 < w i))
      (show ∀ i, i ∈ univ.filter (fun j => 0 < w j) ↔ 0 < w i from fun i => by simp) (fun i => w i * f i)]
    refine sum_subset (filter_subset _ _) fun i _ hi => ?_
    simp at hi
    rw [le_antisymm hi (hw i),zero_mul]
  have pol (r s b c : ℝ) :
      ∑ i, w i * (r + s*y i + b*y i^2 + c*y i^3) =
      r + s*2 + b*((k:ℝ)+4) + c*(7*(k:ℝ)+8) := by
    simp only [mul_add, sum_add_distrib]
    simp_rw [show ∀ i, w i * (s * y i) = s * (w i * y i) from fun _ => mul_left_comm _ _ _,
      show ∀ i, w i * (b * y i^2) = b * (w i * y i^2) from fun _ => mul_left_comm _ _ _,
      show ∀ i, w i * (c * y i^3) = c * (w i * y i^3) from fun _ => mul_left_comm _ _ _]
    rw [← sum_mul,← mul_sum,← mul_sum,← mul_sum,tot,avg,v,sk,one_mul]
    ring
  refine ⟨Fintype.card T,fun j => a (e j).val,fun j => w (e j).val,
    fun j => (e j).property,?_,?_⟩
  · rintro ⟨r,hr⟩
    refine (cut (fun i => ((a i).choose r : ℝ))).trans ?_
    have hl : r ≤ 3 := by omega
    let K : ℝ := (k:ℝ)-2
    have ax (i) : (a i:ℝ) = K+y i := by dsimp [K]; rw [ha]; ring
    change ∑ i, w i * ((a i).choose r:ℝ) = (k:ℝ)^r/r.factorial
    interval_cases r
    · simpa using tot
    · simp only [Nat.choose_one_right,ax]
      convert (pol K 1 0 0) using 1
      · simp
      · simp [K]
    · simp only [Nat.cast_choose_two,ax]
      refine Eq.trans (sum_congr rfl fun i _ => ?_)
        ((pol (K*(K-1)/2) ((2*K-1)/2) (1/2) 0).trans ?_)
      · ring
      · norm_num [K,Nat.factorial]; ring
    · simp only [pb_choose3,ax]
      refine Eq.trans (sum_congr rfl fun i _ => ?_)
        ((pol (K*(K-1)*(K-2)/6) ((3*K^2-6*K+2)/6) ((3*K-3)/6) (1/6)).trans ?_)
      · ring
      · norm_num [K,Nat.factorial]; ring
  · rw [← cut (fun i => pay k (y i))]
    refine sum_congr rfl fun j _ => ?_
    dsimp only [pay]
    rw [ha,show (k:ℝ)+y (e j).val-2+1-k = y (e j).val-1 by ring,
      show (k:ℝ)+y (e j).val-2+1=k+y (e j).val-1 by ring]


private theorem pb_main_law (m k : ℕ) (hm : 20 ≤ m) (hl : m^2 ≤ k) (hu : k ≤ m^2+2*m) :
    ∃ (y w : Fin 3 × Fin 2 → ℝ), (∀ i, 0 ≤ w i) ∧
      (∀ i, ∃ a : ℕ, (a:ℝ) = k+y i-2) ∧
      (∑ i, w i = 1) ∧ (∑ i, w i*y i = 2) ∧
      (∑ i, w i*y i^2 = (k:ℝ)+4) ∧ (∑ i, w i*y i^3 = 2*((k:ℝ)+4)) ∧
      expNum m k ≤ norm m k * (∑ i, w i * pay k (y i)) + 24 := by
  let M : ℝ := m
  let K : ℝ := k
  have hm' : 20 ≤ M := by dsimp [M]; exact_mod_cast hm
  have hl' : M^2 ≤ K := by dsimp [M,K]; exact_mod_cast hl
  have hu' : K ≤ M^2+2*M := by dsimp [M,K]; exact_mod_cast hu
  have mp : 0 < M := by linarith
  let b := (K-M^2)/(2*M+1)
  let c := 1/(2*M+4)
  let p : Fin 3 → ℝ := ![1-b-c,b,c]
  let d : Fin 3 → ℝ := ![M,M+1,M+4]
  have pp (i) : 0 ≤ p i := by
    fin_cases i
    · change 0 ≤ 1-b-c
      have v : b ≤ 2*M/(2*M+1) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have u : c ≤ 1/(2*M+1) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      linarith [show 2*M/(2*M+1) + 1/(2*M+1) = 1 by rw [←add_div,div_self (by positivity)]]
    · exact div_nonneg (sub_nonneg.mpr hl') (by positivity)
    · exact div_nonneg zero_le_one (by positivity)
  have ds (i) : 2 < d i := by fin_cases i <;> simp [d] <;> linarith
  have pt : ∑ i, p i = 1 := by simp [p,Fin.sum_univ_three]; ring
  have pv : ∑ i, p i * d i^2 = K+4 := by
    simp [Fin.sum_univ_three,p,d,b,c]
    field_simp
    ring
  let y (z : Fin 3 × Fin 2) := if z.2=0 then d z.1 else -d z.1
  let w (z : Fin 3 × Fin 2) := p z.1 * (if z.2=0 then (d z.1+2)/(2*d z.1)
        else (d z.1-2)/(2*d z.1))
  have wp (i) : 0 ≤ w i := by
    have tmp := ds i.1
    dsimp only [w]
    apply mul_nonneg (pp _)
    split <;> apply div_nonneg <;> linarith
  have nat (i : Fin 3 × Fin 2) : ∃ a : ℕ, (a:ℝ) = k+y i-2 := by
    have big : m+6 ≤ k := by nlinarith
    rcases i with ⟨i,j⟩
    fin_cases i <;> fin_cases j
    · exact ⟨k+m-2,by simp [y,d,M,Nat.cast_sub (show 2 ≤ k+m by omega)]⟩
    · exact ⟨k-m-2,by simp [y,d,M,Nat.cast_sub (show m ≤ k by omega),
        Nat.cast_sub (show 2 ≤ k-m by omega)]; ring⟩
    · exact ⟨k+m-1,by simp [y,d,M,Nat.cast_sub (show 1 ≤ k+m by omega)]; ring⟩
    · exact ⟨k-(m+3),by simp [y,d,M,Nat.cast_sub (show m+3 ≤ k by omega)]; ring⟩
    · exact ⟨k+m+2,by simp [y,d,M]; ring⟩
    · exact ⟨k-(m+6),by simp [y,d,M,Nat.cast_sub big]; ring⟩
  have pair (i : Fin 3) :
      (∑ j, w (i,j)) = p i ∧
      (∑ j, w (i,j)*y (i,j)) = 2*p i ∧
      (∑ j, w (i,j)*y (i,j)^2) = p i*d i^2 ∧
      (∑ j, w (i,j)*y (i,j)^3) = 2*(p i*d i^2) := by
    have dp : 0 < d i := by linarith [ds i]
    simp [w,y,Fin.sum_univ_two]
    constructor
    · field_simp; ring
    constructor
    · field_simp; ring
    constructor <;> field_simp <;> ring
  have tot : ∑ i, w i = 1 := by rw [Fintype.sum_prod_type]; simp_rw [fun i => (pair i).1,pt]
  have avg : ∑ i, w i*y i = 2 := by
    rw [Fintype.sum_prod_type]; simp_rw [fun i => (pair i).2.1]; rw [←mul_sum,pt,mul_one]
  have vs : ∑ i, w i*y i^2 = K+4 := by
    rw [Fintype.sum_prod_type]; simp_rw [fun i => (pair i).2.2.1,pv]
  have sk : ∑ i, w i*y i^3 = 2*(K+4) := by
    rw [Fintype.sum_prod_type]; simp_rw [fun i => (pair i).2.2.2]; rw [←mul_sum,pv]
  refine ⟨y,w,wp,nat,tot,avg,vs,sk,?_⟩
  obtain ⟨core,far⟩ := pb_touch M K hm' hl' hu'
  have err (i : Fin 3 × Fin 2) :
      quad M (y i) ≤ norm M K * pay K (y i) + if i.1=2 then 24*M else 0 := by
    rcases i with ⟨i,j⟩
    by_cases h : i=2
    · subst i
      rw [if_pos (show (2,j).1=(2:Fin 3) from rfl)]
      apply far
      fin_cases j <;> simp [y,d]
    · rw [if_neg h,add_zero]
      apply core
      fin_cases i <;> fin_cases j <;> simp [y,d] at h ⊢
  have sum := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (err i) (wp i)
  have ed : (∑ i : Fin 3 × Fin 2, w i * (if i.1=2 then 24*M else 0)) ≤ 24 := by
    rw [Fintype.sum_prod_type,Fin.sum_univ_three]
    simp only [show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide, ↓reduceIte, mul_zero, sum_const_zero, zero_add, ←sum_mul,(pair 2).1]
    change c * (24*M) ≤ 24
    dsimp [c]
    field_simp
    linarith
  simp only [mul_add,sum_add_distrib] at sum
  rw [pb_grid_mean M K y w tot avg vs] at sum
  simp_rw [show ∀ i, w i * (norm M K * pay K (y i)) = norm M K * (w i * pay K (y i))
      from fun i => mul_left_comm _ _ _] at sum
  rw [← mul_sum] at sum
  exact sum.trans (add_le_add le_rfl ed)


private theorem pb_tail_law (k N : ℕ) (hk : 1 ≤ k) (hn : k ≤ N) :
    ∃ (y w : Fin 3 → ℝ), (∀ i, 0 ≤ w i) ∧
      (∀ i, ∃ a : ℕ, (a:ℝ) = k+y i-2) ∧
      (∑ i, w i = 1) ∧ (∑ i, w i*y i = 2) ∧
      (∑ i, w i*y i^2 = (k:ℝ)+4) ∧ (∑ i, w i*y i^3 = (k:ℝ)*(N+5)+8) ∧
      0 ≤ ∑ i, w i * pay k (y i) := by
  let K : ℝ := k
  let R : ℝ := N
  have l : 1 ≤ K := by dsimp [K]; exact_mod_cast hk
  have h : K ≤ R := by dsimp [K,R]; exact_mod_cast hn
  have p : 0 < R := by linarith
  let y : Fin 3 → ℝ := ![1,2,R+2]
  let w : Fin 3 → ℝ := ![K/(R+1),1-K/R,K/(R*(R+1))]
  have wp (i) : 0 ≤ w i := by
    have kp : 0 < K := by linarith
    fin_cases i
    · exact div_nonneg kp.le (by positivity)
    · exact sub_nonneg.mpr ((div_le_one p).mpr h)
    · exact div_nonneg kp.le (by positivity)
  refine ⟨y,w,wp,?_,?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact ⟨k-1,by simp [y,Nat.cast_sub hk]; ring⟩
    · exact ⟨k,by simp [y]⟩
    · exact ⟨k+N,by simp [y,R]; ring⟩
  · simp [Fin.sum_univ_three,w]; field_simp; ring
  · simp [Fin.sum_univ_three,w,y]; field_simp; ring
  · change _ = K+4
    simp [Fin.sum_univ_three,w,y]; field_simp; ring
  · change _ = K*(R+5)+8
    simp [Fin.sum_univ_three,w,y]; field_simp; ring
  · refine sum_nonneg fun i _ => mul_nonneg (wp i) (div_nonneg (le_max_left _ _) ?_)
    change 0 ≤ K+y i-1
    fin_cases i <;> simp [y] <;> linarith

private theorem pb_grid_lower (t m k : ℕ) (ht : t ≤ 4) (hm : 20 ≤ m) (hl : m^2 ≤ k)
    (hu : k ≤ m^2+2*m) (b : ℝ) (hb : b ∈ upperBounds (prior_blind_poisson_losses t k)) :
    expNum m k ≤ norm m k * b + 29 := by
  have hk : 1 ≤ k := by nlinarith
  have l : 20 ≤ (m:ℝ) := by exact_mod_cast hm
  have h : (m:ℝ)^2 ≤ k := by exact_mod_cast hl
  have k0 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have k1 : 0 < (k:ℝ)+m-1 := by linarith
  have dp : 0 < norm m k := by unfold norm; positivity
  have ub : expNum m k ≤ norm m k := by
    unfold norm expNum
    have e : (m:ℝ)^2+5*m+6 ≤ 2*(k:ℝ) := by nlinarith
    have f : (m:ℝ)-1 ≤ m := by linarith
    calc
      _ ≤ (m:ℝ)*(3*k) := mul_le_mul f (by linarith) (by positivity) (by positivity)
      _ ≤ 2*(m:ℝ)*(2*m+1)*k :=
        by rw [← mul_assoc, mul_comm (m:ℝ) 3]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨N,nd⟩ := exists_nat_ge (norm m k + k + 2)
  have nk : k ≤ N := by exact_mod_cast (show (k:ℝ) ≤ N by linarith)
  have nh : (2:ℝ) ≤ N := by linarith
  obtain ⟨y,w,wp,yn,wt,wy,wv,ws,err⟩ := pb_main_law m k hm hl hu
  obtain ⟨z,p,pp,zn,pt,py,pv,ps,p0⟩ := pb_tail_law k N hk nk
  let a := 5/((N:ℝ)+3)
  have an : 0 < a := by unfold a; positivity
  have au : 0 ≤ 1-a := by
    apply sub_nonneg.mpr
    rw [div_le_one (by positivity : 0 < (N:ℝ)+3)]
    linarith
  have ad : a * ((N:ℝ)+3) = 5 := div_mul_cancel₀ _ (by positivity)
  let Y : (Fin 3 × Fin 2) ⊕ Fin 3 → ℝ := Sum.elim y z
  let W : (Fin 3 × Fin 2) ⊕ Fin 3 → ℝ :=
    Sum.elim (fun i => (1-a)*w i) (fun i => a*p i)
  have law : ∑ i, W i * pay k (Y i) ∈ prior_blind_poisson_losses t k := by
    apply pb_law t k ht
    · rintro (i|i)
      · exact mul_nonneg au (wp _)
      · exact mul_nonneg an.le (pp _)
    · rintro (i|i)
      · exact yn _
      · exact zn _
    · simp only [Fintype.sum_sum_type,W,Sum.elim_inl,Sum.elim_inr,← mul_sum,wt,pt]; ring
    · simp only [Fintype.sum_sum_type,W,Y,Sum.elim_inl,Sum.elim_inr,mul_assoc,← mul_sum,wy,py]; ring
    · simp only [Fintype.sum_sum_type,W,Y,Sum.elim_inl,Sum.elim_inr,mul_assoc,← mul_sum,wv,pv]; ring
    · simp only [Fintype.sum_sum_type,W,Y,Sum.elim_inl,Sum.elim_inr,mul_assoc,← mul_sum,ws,ps]
      linear_combination (k:ℝ)*ad
  have cap := hb law
  simp only [Fintype.sum_sum_type,W,Y,Sum.elim_inl,Sum.elim_inr,mul_assoc,← mul_sum] at cap
  have u := mul_le_mul_of_nonneg_left cap dp.le
  have v := mul_le_mul_of_nonneg_left err au
  have d := mul_le_mul_of_nonneg_left (show expNum m k ≤ (N:ℝ)+3 by linarith) an.le
  linarith only [u,v,d,ad,an,mul_nonneg dp.le (mul_nonneg an.le p0)]


private theorem pb_scaled (m x L : ℝ) (hm : 20 ≤ m) (hf : m ≤ x) (hf' : x ≤ m+1)
    (lower : expNum m (x^2) ≤ norm m (x^2) * L + 29)
    (upper : norm m (x^2) * L ≤ expNum m (x^2) + 18) :
    let f := x-m
    let u := min f (1-f)
    |x^3*(1/(2*x)-L)-(-(1/2)+u*(1-u)/4)| ≤ 1000/x := by
  dsimp only
  let f := x-m
  have e : min (x-m) (1-(x-m)) * (1-min (x-m) (1-(x-m))) = f*(1-f) := by
    simp only [f,min_def]
    split <;> ring
  rw [e]
  have fp : 0 ≤ f := sub_nonneg.mpr hf
  have fu : f ≤ 1 := by unfold f; linarith
  have mp : 1 ≤ m := by linarith
  have xp : 0 < x := by linarith
  have m0 : 0 < m := by linarith
  let D := norm m (x^2)
  let B := expNum m (x^2)
  have dl : m^4 ≤ D := by
    have h : m^2 ≤ x^2+m-1 := by nlinarith
    calc
      _ = m*m*m^2 := by ring
      _ ≤ 2*m*(2*m+1)*(x^2+m-1) := by
        gcongr <;> linarith
  have d0 : 0 < D := lt_of_lt_of_le (by positivity) dl
  have mon (i j : ℕ) (hj : j ≤ 3) : 0 ≤ f^i*m^j ∧ f^i*m^j ≤ m^3 := by
    refine ⟨by positivity,(mul_le_of_le_one_left (pow_nonneg m0.le j) (pow_le_one₀ fp fu)).trans ?_⟩
    exact pow_le_pow_right₀ mp hj
  have h51 := mon 5 1 (by decide)
  have h50 := mon 5 0 (by decide)
  have h42 := mon 4 2 (by decide)
  have h41 := mon 4 1 (by decide)
  have h33 := mon 3 3 (by decide)
  have h32 := mon 3 2 (by decide)
  have h31 := mon 3 1 (by decide)
  have h30 := mon 3 0 (by decide)
  have h23 := mon 2 3 (by decide)
  have h22 := mon 2 2 (by decide)
  have h21 := mon 2 1 (by decide)
  have h13 := mon 1 3 (by decide)
  have h12 := mon 1 2 (by decide)
  have h11 := mon 1 1 (by decide)
  have h03 := mon 0 3 (by decide)
  have h02 := mon 0 2 (by decide)
  have h01 := mon 0 1 (by decide)
  simp only [pow_zero,pow_one,one_mul,mul_one] at h51 h50 h42 h41 h33 h32 h31 h30 h23 h22 h21 h13 h12 h11 h03 h02 h01
  let E := (x^2*D - 2*x^3*B) - 2*D*(-(1/2)+f*(1-f)/4)
  have id : E = -(2*f^5*m - 2*f^5 + 4*f^4*m^2 - 13*f^4*m + 2*f^3*m^3 - 20*f^3*m^2 +
      3*f^3*m - 12*f^3 - 11*f^2*m^3 + 7*f^2*m^2 - 35*f^2*m + 5*f*m^3 - 37*f*m^2 -
      f*m - 16*m^3 + 2*m^2 + 2*m) := by
    dsimp [E,D,B,norm,expNum,f]
    ring
  have err : |E| ≤ 200*m^3 := by
    rw [id,abs_le]
    constructor <;> linarith only [h51,h50,h42,h41,h33,h32,h31,h30,h23,h22,h21,h13,h12,h11,h03,h02,h01]
  have h1 : -18 ≤ B-D*L := by dsimp [D,B]; linarith only [upper]
  have h2 : B-D*L ≤ 29 := by dsimp [D,B]; linarith only [lower]
  have cube : x^3 ≤ 8*m^3 := by
    have a := pow_le_pow_left₀ xp.le (show x ≤ 2*m by linarith) 3
    linarith only [a]
  have eq : (x^3*(1/(2*x)-L)-(-(1/2)+f*(1-f)/4)) * (2*D) =
      E + 2*x^3*(B-D*L) := by dsimp [E]; field_simp; ring
  have fin : |x^3*(1/(2*x)-L)-(-(1/2)+f*(1-f)/4)| * (2*D) ≤ 800*m^3 := by
    rw [←abs_of_pos (show 0 < 2*D by positivity),←abs_mul,eq]
    have v : 0 ≤ 2*x^3 := by positivity
    rw [abs_le] at err ⊢
    constructor <;> linarith only [err,cube,mul_le_mul_of_nonneg_left h1 v,mul_le_mul_of_nonneg_left h2 v]
  rw [le_div_iff₀ xp]
  apply le_of_mul_le_mul_right _ (show 0 < 2*D by positivity)
  linarith only [mul_le_mul_of_nonneg_right fin xp.le,dl,d0,
    mul_le_mul_of_nonneg_right (show x ≤ 2*m by linarith) (show 0 ≤ m^3 by positivity)]

end
end PBGrid

open PBGrid

theorem prior_blind_first_plateau_lattice_error_le_four (t k : ℕ) (h3 : 3 ≤ t) (h4 : t ≤ 4)
    (hk : 400 ≤ k) :
    let x := Real.sqrt k
    let f := x - (⌊x⌋₊ : ℝ)
    let u := min f (1-f)
    |x^3 * (1/(2*x) - (1 - prior_blind_uniform_contention_value t k)) -
      (-(1/2) + u*(1-u)/4)| ≤ 1000/x := by
  let m := Nat.sqrt k
  have hm : 20 ≤ m := Nat.le_sqrt.mpr (by omega)
  have hl : m^2 ≤ k := by simpa [m,sq] using Nat.sqrt_le k
  have hu : k ≤ m^2+2*m := by
    have h : k < (m+1)^2 := Nat.lt_succ_sqrt' k
    nlinarith
  have H : 20 ≤ (m:ℝ) := by exact_mod_cast hm
  have L : (m:ℝ)^2 ≤ k := by exact_mod_cast hl
  have U : (k:ℝ) ≤ (m:ℝ)^2+2*m := by exact_mod_cast hu
  let D := PBGrid.norm m k
  have dp : 0 < D := by
    have : 0 < (k:ℝ)+m-1 := by linarith [Nat.cast_nonneg (α:=ℝ) k]
    have : 0 < (m:ℝ) := by linarith
    dsimp [D,PBGrid.norm]
    positivity
  have opt := prior_blind_exact_poisson_minimax t k (by omega) (by omega)
  have ub : 1-prior_blind_uniform_contention_value t k ≤ (expNum m k + 18)/D :=
    opt.2 (fun y hy => (le_div_iff₀ dp).mpr (by rw [mul_comm]; exact pb_grid_upper t m k h3 H L U y hy))
  have hi := (le_div_iff₀ dp).mp ub
  rw [mul_comm] at hi
  have lo := pb_grid_lower t m k h4 hm hl hu _ opt.1
  dsimp only
  rw [Real.nat_floor_real_sqrt_eq_nat_sqrt]
  apply pb_scaled (m:ℝ) _ _ H Real.nat_sqrt_le_real_sqrt Real.real_sqrt_le_nat_sqrt_succ
  · rw [Real.sq_sqrt (by positivity)]
    exact lo
  · rw [Real.sq_sqrt (by positivity)]
    exact hi
