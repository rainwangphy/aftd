import AFTD.Prelude
import AFTD.Kb.Tcs.Op4252BalancedZonalInverse
import AFTD.Kb.Tcs.SphericalDesignLpFourMomentTest
import AFTD.Kb.Tcs.SphericalDesignLpTwoModeSignTest
import AFTD.Kb.Tcs.Op4252MonicZonalProducts
import AFTD.Kb.Tcs.Op4252CompactQuadrature
import AFTD.Kb.Tcs.SphericalZonalTailEnergy
import AFTD.Kb.Tcs.Op4040ZonalLowering
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalDesignLpEvenTrial
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op4252_constant_offset_tail

Topic: combinatorics   Node: 3886028e60d8

Provenance: helper lemma. OP-4252, IN-2617. Below the threshold of Hexagon 2612.00434v1, Theorem 1. The scaling here has strength divided by dimension tending to zero, outside the positive limiting ratio in arXiv:2612.00830.

Let n,d be natural with n≥512, n²≤2d and d≤n²−2. For monic zonal modes P_i in dimension d write h_i=P_i(1), m_i for their spherical square norms, and Z_i=P_i/h_i. Take α>0, nonnegative real weights w_l and real nodes x_l indexed by Fin(n+1), with x_l²≤9/n whenever w_l is nonzero. Put W(i,j)=∑_l w_l P_i(x_l)P_j(x_l). Assume for all i,j≤n that W(i,j)=(m_i if i=j and zero otherwise)−α h_i h_j. Suppose m_n/h_n²≤5nα/4, W(n+1,n+1)≤α h_(n+1)² and |W(n,n+1)|≤α h_n h_(n+1). Then for every natural k≥2n+20, α+∑_l w_l Z_k(x_l)≥0.
-/

namespace OffsetRule
open EvenZonal CompactRule Finset MonicOrder
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 5200
local notation "Z" => spherical_zonal_term
def rho (d i : ℕ) := (i:ℝ)/(d+i-2)
def norm (d i : ℕ) := mass d i / (h d i)^2
def cov {ι : Type} [Fintype ι] (w x : ι → ℝ) (d i j : ℕ) :=
  ∑ l, w l*(Z d i (x l)*Z d j (x l))
variable {d n i : ℕ} {α : ℝ} {ι : Type} [Fintype ι] {w x : ι → ℝ}

lemma liftW (w x : ι → ℝ) (d i j : ℕ) :
    W w x d i j = cov w x d i j * (h d i*h d j) := by
  simp only [W,cov,P,sum_mul]
  apply sum_congr rfl
  intro i _
  ring

lemma covpos (d i : ℕ) (wp : ∀ l, 0≤ w l) : 0≤ cov w x d i i :=
  sum_nonneg fun l _ => mul_nonneg (wp l) (by rw [← sq]; positivity)

lemma covcs (d i j : ℕ) (wp : ∀ l, 0≤ w l) :
    (cov w x d i j)^2 ≤ cov w x d i i * cov w x d j j := by
  unfold cov
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro l _; rw [← sq]; exact mul_nonneg (wp l) (sq_nonneg _)
  · intro l _; rw [← sq]; exact mul_nonneg (wp l) (sq_nonneg _)
  · intro l _; exact le_of_eq (by ring)

lemma whiten (hd : 5≤ d) (e : W w x d i i = G d α i i) :
    cov w x d i i = norm d i-α := by
  rw [liftW,G,if_pos rfl,← sq] at e
  have v := hpos hd i
  unfold norm
  apply (mul_left_inj' (pow_pos v 2).ne').mp
  rw [sub_mul,div_mul_cancel₀ _ (pow_pos v 2).ne']
  linarith only [e]

lemma cross {j : ℕ} (hd : 5≤ d) (ne : i≠j) (e : W w x d i j = G d α i j) :
    cov w x d i j = -α := by
  rw [liftW,G,if_neg ne] at e
  apply (mul_left_inj' (mul_pos (hpos hd i) (hpos hd j)).ne').mp
  linarith only [e]

lemma normStep (hd : 5≤ d) (i : ℕ) :
    norm d (i+1) = B d (i+1)/A d i * norm d i := by
  unfold norm
  rw [mass,h,b,Nat.add_sub_cancel]
  have a := apos hd i
  have v := hpos hd i
  field_simp

lemma bounds (hn : 512≤ n) (hb : n^2≤2*d) (hi : i≤6*n) :
    0≤ rho d i ∧ rho d i ≤ 121/10/n ∧
    2*(rho d i)^2 ≤ 300/(n:ℝ)^2 ∧
    (i=n+1 → 2*(rho d i)^2 ≤ 9/(n:ℝ)^2) := by
  have hv : (512:ℝ)≤ n := by exact_mod_cast hn
  have hp : (n:ℝ)^2≤2*d := by exact_mod_cast hb
  have hu : (i:ℝ)≤6*n := by exact_mod_cast hi
  have dn : (0:ℝ)< d+i-2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) i]
  have np : (0:ℝ)< n := by linarith
  have v : 0≤ rho d i := div_nonneg (by positivity) dn.le
  have u : rho d i≤121/10/n := by
    unfold rho
    rw [div_le_div_iff₀ dn np]
    nlinarith [Nat.cast_nonneg (α:=ℝ) i]
  refine ⟨v,u,?_,?_⟩
  · have a := pow_le_pow_left₀ v u 2
    rw [div_pow] at a
    apply (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ)≤2)).trans
    rw [← mul_div_assoc]
    gcongr <;> norm_num
  intro e
  have z : rho d i≤21/10/n := by
    unfold rho
    rw [div_le_div_iff₀ dn np,e]
    push_cast
    nlinarith
  have a := pow_le_pow_left₀ v z 2
  rw [div_pow] at a
  apply (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ)≤2)).trans
  rw [← mul_div_assoc]
  gcongr <;> norm_num

lemma boundStep (hn : 512≤ n) (hb : n^2≤2*d) (hd : 5≤ d) (hi : i≤6*n) {s : ℝ}
    (hs : s^2≤9/n) :
    (Z d (i+1) s)^2 ≤ 20/n*(Z d i s)^2 + 2*(rho d i)^2*(Z d (i-1) s)^2 := by
  have hv : (512:ℝ)≤ n := by exact_mod_cast hn
  have h5 : (5:ℝ)≤ d := by exact_mod_cast hd
  have np : (0:ℝ)< n := by linarith
  have dp : (0:ℝ)< d+i-2 := by linarith [Nat.cast_nonneg (α:=ℝ) i]
  obtain ⟨rp,ru,_⟩ := bounds hn hb hi
  have r : rho d i ≤ 1/40 := ru.trans ((div_le_iff₀ np).mpr (by linarith))
  have sr := mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add (le_refl (1:ℝ)) r) 2)
    hs (sq_nonneg _) (by positivity)
  have p : 2*((1+rho d i)*s)^2≤20/n := by
    rw [mul_pow]
    have a : 2*(1+(1:ℝ)/40)^2*(9/n) ≤ 20/n := by field_simp; norm_num
    linarith only [sr,a]
  have e : Z d (i+1) s = (1+rho d i)*s*Z d i s-rho d i*Z d (i-1) s := by
    unfold rho
    field_simp
    <;> linarith only [(op4040_zonal_lowering d (by omega) i s).2]
  rw [e]
  linarith only [sq_nonneg ((1+rho d i)*s*Z d i s + rho d i*Z d (i-1) s),
    mul_le_mul_of_nonneg_right p (sq_nonneg (Z d i s))]

lemma contract (hn : 512≤ n) {u v r a : ℝ} (p : 0≤ a) (s : 0≤ r) (ru : r≤300/(n:ℝ)^2)
    (hu : u≤ a) (hv : v≤32/n*a) :
    20/n*v+r*u ≤ 32/n*(32/n*a) := by
  have h : (0:ℝ)< n := by exact_mod_cast (by omega : 0< n)
  apply (add_le_add (mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ)≤20/n))
      ((mul_le_mul_of_nonneg_left hu s).trans (mul_le_mul_of_nonneg_right ru p))).trans
  field_simp
  <;> linarith

lemma cov_step (hn : 512≤ n) (hb : n^2≤2*d) (hd : 5≤ d)
    (wp : ∀ l, 0≤ w l) (nodes : ∀ l,w l≠0 → (x l)^2≤9/n) (hi : i≤6*n) :
    cov w x d (i+1) (i+1) ≤ 20/n*cov w x d i i+2*(rho d i)^2*cov w x d (i-1) (i-1) := by
  unfold cov
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro l _
  by_cases h : w l=0
  · simp [h]
  linarith only [mul_le_mul_of_nonneg_left (boundStep hn hb hd hi (nodes l h)) (wp l)]

lemma cov_decay (hn : 512≤ n) (hb : n^2≤2*d) (hd : 5≤ d)
    (wp : ∀ l, 0≤ w l) (nodes : ∀ l,w l≠0 → (x l)^2≤9/n)
    (ap : 0< α) (base : cov w x d n n ≤ 5/4*n*α)
    (one : cov w x d (n+1) (n+1)≤ α) {k : ℕ} (h : n< k) (u : k≤6*n) :
    cov w x d k k ≤ (1/16:ℝ)^(k-(n+1))*α := by
  have nv : (512:ℝ)≤ n := by exact_mod_cast hn
  have np : (0:ℝ)< n := by linarith
  have b (s : ℕ) (hs : n+1+s≤6*n) :
      cov w x d (n+1+s) (n+1+s)≤ (32/(n:ℝ))^s*α := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      rcases s with _|(_|s)
      · simpa using one
      · have p := cov_step hn hb hd wp nodes (by omega : n+1≤6*n)
        rw [Nat.add_sub_cancel] at p
        apply p.trans
        have t := (bounds hn hb (by omega : n+1≤6*n)).2.2.2 rfl
        refine le_trans (add_le_add (mul_le_mul_of_nonneg_left one (by positivity : (0:ℝ)≤20/n))
          (mul_le_mul t base (covpos _ _ wp) (by positivity))) ?_
        rw [pow_one]
        field_simp
        <;> linarith
      have p := cov_step hn hb hd wp nodes (by omega : n+1+s+1≤6*n)
      rw [Nat.add_sub_cancel] at p
      apply p.trans
      rw [pow_succ' (32/(n:ℝ)) (s+1),pow_succ' (32/(n:ℝ)) s,mul_assoc (32/(n:ℝ)) _ α,mul_assoc (32/(n:ℝ)) _ α]
      apply contract hn (by positivity) (by positivity) (bounds hn hb (by omega : n+1+s+1≤6*n)).2.2.1
        (ih s (by omega) (by omega))
      have a := ih (s+1) (by omega) (by omega)
      rw [pow_succ',mul_assoc] at a
      exact a
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show n+1≤ k by omega)
  rw [Nat.add_sub_cancel_left]
  exact (b s u).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    ((div_le_iff₀ np).mpr (by linarith) : 32/(n:ℝ)≤1/16) s) ap.le)

lemma norm_decay (hn : 512≤ n) (hb : n^2≤2*d) (hd : 5≤ d)
    (ap : 0< α) (sz : norm d n ≤ 5/4*n*α)
    {k : ℕ} (h : n< k) (u : k≤3*n) :
    norm d k ≤ 3*(1/16:ℝ)^(k-(n+1))*α := by
  have nv : (512:ℝ)≤ n := by exact_mod_cast hn
  have dh : (n:ℝ)^2≤2*d := by exact_mod_cast hb
  have np : (0:ℝ)< n := by linarith
  have first : norm d (n+1)≤3*α := by
    rw [normStep hd]
    have a : B d (n+1)/A d n ≤ (12/5)/n := by
      rw [div_le_iff₀ (apos hd n)]
      have b : B d (n+1)≤(21/10)/n := by
        unfold B
        push_cast
        rw [div_le_div_iff₀ (by nlinarith) np]
        nlinarith
      have c : 9/10≤ A d n := by
        unfold A
        rw [le_div_iff₀ (by nlinarith)]
        nlinarith
      apply b.trans
      apply le_trans _ (mul_le_mul_of_nonneg_left c (by positivity : (0:ℝ)≤12/5/n))
      field_simp
      <;> norm_num
    apply (mul_le_mul a sz (div_nonneg (mpos hd _).le (sq_nonneg _)) (by positivity)).trans
    field_simp
    <;> linarith
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show n+1≤ k by omega)
  rw [Nat.add_sub_cancel_left]
  induction s with
  | zero => simpa using first
  | succ s ih =>
    obtain ⟨_,_,a,_,_⟩ := bsmall hd (by omega : 4≤ n) hb (n+1+s+1) u
    obtain ⟨_,_,_,b,_⟩ := bsmall hd (by omega : 4≤ n) hb (n+1+s) (by omega)
    have g : B d (n+1+s+1)/A d (n+1+s) ≤ 1/16 := by
      rw [div_le_iff₀ (apos hd _)]
      linarith only [a,b,show 8/(n:ℝ)≤1/64 from (div_le_iff₀ np).mpr (by linarith)]
    rw [show n+1+s.succ=n+1+s+1 by omega,normStep hd]
    apply (mul_le_mul g (ih (by omega) (by omega)) (div_nonneg (mpos hd _).le (sq_nonneg _))
      (by norm_num)).trans
    rw [pow_succ]
    exact le_of_eq (by ring)

lemma balance (hd : 5≤ d) (k : ℕ) (hk : 0< k) (j e : ℕ) (c : ℕ → ℝ)
    (exp : ∀ z, Z d k z=∑ i ∈ range (j+1), c i*(Z d i z*Z d (i+e) z))
    (ap : 0< α) (w x : ι → ℝ) :
    moment w x α d k=α*(1+∑ i ∈ range (j+1),
      c i*((cov w x d i (i+e)-(if e=0 then norm d i else 0))/α)) := by
  have combine {β : Type} [Fintype β] (v y : β → ℝ) :
      (∑ l,v l*Z d k (y l))=∑ i ∈ range (j+1),c i*cov v y d i (i+e) := by
    simp only [exp,mul_sum,cov]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    exact sum_congr rfl (fun l _ => by ring)
  obtain ⟨v,y,_,base,_⟩ := rule (n:=j+e+k) hd 0 0 0 le_rfl (by simp) (by simp)
  have zero : ∑ l,v l*Z d k (y l) = 0 := by
    have m := base 0 (by omega) k (by omega)
    rw [liftW,G,if_neg (by omega : 0≠k),zero_mul,zero_mul,sub_zero] at m
    have eq := (mul_eq_zero.mp m).resolve_right (mul_pos (hpos hd _) (hpos hd _)).ne'
    simpa only [cov,(spherical_zonal_term_one d 0 (by omega)).2,one_mul] using eq
  rw [combine] at zero
  have a : (∑ i ∈ range (j+1),c i*(if e=0 then norm d i else 0)) = 0 := by
    refine Eq.trans ?_ zero
    apply sum_congr rfl
    intro i hi
    have il := mem_range.mp hi
    by_cases q : e=0
    · rw [if_pos q,show i+e=i by omega,whiten hd (base i (by omega) i (by omega)),sub_zero]
    rw [if_neg q,cross hd (by omega) (base i (by omega) (i+e) (by omega)),neg_zero]
  rw [moment,combine,mul_add,mul_one,mul_sum]
  congr 1
  refine Eq.trans (show (∑ i ∈ range (j+1), c i*cov w x d i (i+e)) =
    (∑ i ∈ range (j+1), c i*cov w x d i (i+e)) -
    (∑ i ∈ range (j+1),c i*(if e=0 then norm d i else 0)) by rw [a,sub_zero]) ?_
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  field_simp
  <;> ring

lemma upto (hn : 512≤ n) (hb : n^2≤2*d) (hd : 5≤ d)
    (wp : ∀ l, 0≤ w l) (nodes : ∀ l,w l≠0 → (x l)^2≤9/n) (ap : 0< α)
    (base : ∀ i≤ n, ∀ j≤ n, W w x d i j = G d α i j)
    (sz : norm d n ≤ 5/4*n*α) (one : cov w x d (n+1) (n+1)≤ α)
    (odd : |cov w x d n (n+1)|≤ α) (k : ℕ) (hk : 2*n+20≤ k) (ku : k≤6*n) :
    0≤ moment w x α d k := by
  have hn0 := whiten hd (base n le_rfl n le_rfl)
  have l : cov w x d n n ≤ 5/4*n*α := by linarith
  have decay := fun i h u => cov_decay hn hb hd wp nodes ap l one (k:=i) h u
  let j := k/2
  have jh : n+10≤ j := by unfold j; omega
  have ju : j≤3*n := by unfold j; omega
  let D := (d:ℝ)-2
  obtain ⟨even,adj,bnd⟩ := op4252_balanced_zonal_inverse d hd j
  rcases (by unfold j; omega : k=2*j ∨ k=2*j+1) with eq|eq
  · rw [eq,balance hd _ (by omega) j 0 (BalancedZonal.ev D j) even ap]
    simp only [Nat.add_zero,if_true]
    let f := fun i => (cov w x d i i-norm d i)/α
    have low : ∀ i≤ n, |f i|≤1 := by
      intro i h
      unfold f
      rw [whiten hd (base i h i h),sub_right_comm,sub_self,zero_sub,neg_div,div_self ap.ne']
      norm_num
    have high : ∀ i, n< i → i≤ j → |f i|≤3*(1/16:ℝ)^(i-(n+1)) := by
      intro i hi hu
      unfold f
      rw [abs_div,abs_of_pos ap,div_le_iff₀ ap,abs_le]
      have a := norm_decay hn hb hd ap sz hi (by omega : i≤3*n)
      have b := decay i hi (by omega)
      have p : 0≤ norm d i := div_nonneg (mpos hd _).le (sq_nonneg _)
      constructor <;> linarith only [a,b,p,covpos (x:=x) d i wp]
    have q := (abs_le.mp (bnd n hn hb jh ju f low high).1).1
    exact mul_nonneg ap.le (by unfold f at q; linarith only [q])
  rw [eq,balance hd _ (by omega) j 1 (BalancedZonal.od D j) adj ap]
  simp only [one_ne_zero,if_false,sub_zero]
  let f := fun i => cov w x d i (i+1)/α
  have low : ∀ i≤ n, |f i|≤1 := by
    intro i h
    unfold f
    rw [abs_div,abs_of_pos ap,div_le_one ap]
    by_cases a : i=n
    · subst i; exact odd
    rw [cross hd (by omega) (base i h (i+1) (by omega)),abs_neg,abs_of_pos ap]
  have high : ∀ i, n< i → i≤ j → |f i|≤3*(1/16:ℝ)^(i-(n+1)) := by
    intro i hi hu
    unfold f
    rw [abs_div,abs_of_pos ap,div_le_iff₀ ap]
    have a := decay i hi (by omega)
    have b := decay (i+1) (by omega) (by omega)
    rw [show i+1-(n+1)=i-(n+1)+1 by omega,pow_succ] at b
    have t := mul_le_mul a b (covpos _ _ wp) (by positivity)
    have q := (covcs (x:=x) d i (i+1) wp).trans t
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith only [q, sq_nonneg ((1/16:ℝ)^(i-(n+1))*α)]
  have q := (abs_le.mp (bnd n hn hb jh ju f low high).2).1
  exact mul_nonneg ap.le (by unfold f at q; linarith only [q])

lemma pointwise (hn : 512≤ n) (hb : n^2≤2*d) (hd : 5≤ d)
    {s : ℝ} (hs : s^2≤9/n) (i : ℕ) (hi : i≤6*n+1) :
    (Z d i s)^2≤(32/(n:ℝ))^i := by
  have np : (0:ℝ)< n := by exact_mod_cast (by omega : 0< n)
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases i with _|(_|i)
    · simp [(spherical_zonal_term_one d 0 (by omega)).2]
    · have z := boundStep hn hb hd (by omega : 0≤6*n) hs
      simp [rho,(spherical_zonal_term_one d 0 (by omega)).2] at z
      rw [pow_one]
      exact z.trans (by gcongr; norm_num)
    have z := boundStep hn hb hd (by omega : i+1≤6*n) hs
    rw [Nat.add_sub_cancel] at z
    apply z.trans
    rw [pow_succ' (32/(n:ℝ)) (i+1),pow_succ' (32/(n:ℝ)) i]
    apply contract hn (by positivity) (by positivity) (bounds hn hb (by omega : i+1≤6*n)).2.2.1
      (ih i (by omega) (by omega))
    rw [← pow_succ']
    exact ih _ (by omega) (by omega)

lemma dim_small (hn : 512≤ n) (hd : 5≤ d) (hu : d≤ n^2-2) :
    h d n^2/mass d n ≤ (3*(n:ℝ))^n*2 := by
  have dp : (5:ℝ) ≤ d := by exact_mod_cast hd
  have np : (512:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 < (n:ℝ) := by linarith
  have q : 0 < (d:ℝ)+n-2 := by linarith
  have cs : ((d+n-2).choose n : ℝ) ≤ (3*(n:ℝ))^n := by
    apply (Nat.choose_le_pow_div _ _).trans
    rw [Nat.cast_sub (by omega)]
    push_cast
    have dh : (d:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast (show d≤ n^2 by omega)
    have upper : (d:ℝ)+n-2 ≤ 11/10*n*n := by nlinarith
    apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ q.le upper n)
      (by positivity : 0 ≤ (n.factorial:ℝ))).trans
    calc
      _ = (11/10*(n:ℝ))^n * ((n:ℝ)^n/n.factorial) := by rw [mul_pow,mul_div_assoc]
      _ ≤ (11/10*(n:ℝ))^n * Real.exp n :=
        mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ p.le n) (by positivity)
      _ ≤ _ := by
        rw [show Real.exp (n:ℝ)=(Real.exp 1)^n by rw [← Real.exp_nat_mul,mul_one],← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by nlinarith [Real.exp_one_lt_d9]) _
  rw [dim hd, mul_div_assoc]
  exact mul_le_mul cs ((div_le_iff₀ q).mpr (by linarith)) (div_nonneg (by linarith) q.le) (by positivity)

lemma atomic (hn : 512≤ n) (hd : 5≤ d) (hu : d≤ n^2-2) (ap : 0< α) (sz : norm d n ≤ 5/4*n*α) :
    (32/(n:ℝ))^(6*n)≤ α^2/10 := by
  have nv : (512:ℝ)≤ n := by exact_mod_cast hn
  have np : (0:ℝ)< n := by linarith
  have m := dim_small hn hd hu
  have e : 1=norm d n*(h d n^2/mass d n) := by
    have a := hpos hd n
    have b := mpos hd n
    unfold norm
    field_simp
  have y := mul_le_mul sz m (div_nonneg (sq_nonneg _) (mpos hd _).le) (by positivity)
  have l : 1 ≤ (3*(n:ℝ))^n * (5/2*n)*α := by linarith only [e,y]
  have r : (32/(n:ℝ))^3*(3*n)≤1/2 := by
    field_simp
    nlinarith
  have g (i : ℕ) (ih : 16≤ i) : (40:ℝ)*i≤2^i := by
    induction i, ih using Nat.le_induction with
    | base => norm_num
    | succ i ih t =>
      have it : (16:ℝ)≤ i := by exact_mod_cast ih
      rw [pow_succ,Nat.cast_succ]
      linarith
  have u : (1/2:ℝ)^n * (5/2*n) ≤ 1/4 := by
    rw [div_pow,one_pow,one_div,inv_mul_le_iff₀ (by positivity)]
    linarith only [g n (by omega),np]
  have v := pow_le_pow_left₀ (by positivity) r n
  rw [mul_pow,← pow_mul] at v
  have z : (32/(n:ℝ))^(3*n) ≤ α/4 := by
    have s := mul_le_mul_of_nonneg_left l (show 0≤(32/(n:ℝ))^(3*n) by positivity)
    have p := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right v
      (by positivity : 0≤5/2*(n:ℝ))) ap.le
    linarith only [s,p,mul_le_mul_of_nonneg_right u ap.le]
  rw [show 6*n=3*n*2 by omega,pow_mul]
  linarith only [pow_le_pow_left₀ (by positivity) z 2,sq_nonneg α]

lemma beyond (hn : 512≤ n) (hb : n^2≤2*d) (hd : 5≤ d) (hu : d≤ n^2-2) (ap : 0< α)
    (sz : norm d n ≤ 5/4*n*α) {s : ℝ} (hs : s^2≤9/n) :
    ∀ k, 6*n< k → |Z d k s|≤ α := by
  have nv : (512:ℝ)≤ n := by exact_mod_cast hn
  have np : (0:ℝ)< n := by linarith
  have xu : s^2≤1/2 := hs.trans ((div_le_iff₀ np).mpr (by linarith))
  have x1 : |s|<1 := by nlinarith [sq_abs s]
  have sm := atomic hn hd hu ap sz
  have e := (pointwise hn hb hd hs (6*n) (by omega)).trans sm
  have f := pointwise hn hb hd hs (6*n+1) le_rfl
  have r : 32/(n:ℝ)≤1 := (div_le_iff₀ np).mpr (by linarith)
  rw [pow_succ] at f
  have g := f.trans ((mul_le_of_le_one_right (by positivity : 0 ≤ (32/(n:ℝ))^(6*n)) r).trans sm)
  apply (spherical_zonal_tail_energy d (by omega) s x1 α ap).2 (6*n)
  let y := Z d (6*n) s
  let z := Z d (6*n+1) s
  have b : (s*z)^2 ≤ α^2/10 := by
    rw [mul_pow]; exact (mul_le_of_le_one_left (sq_nonneg _) (by linarith : s^2 ≤ 1)).trans g
  change (1-s^2)*z^2 + (y-s*z)^2 ≤ (1-s^2)*α^2
  change y^2 ≤ α^2/10 at e
  change z^2 ≤ α^2/10 at g
  linarith [mul_le_mul_of_nonneg_right xu (sq_nonneg α),sq_nonneg (y+s*z),sq_nonneg (s*z)]

end
end OffsetRule

open EvenZonal CompactRule MonicOrder Finset OffsetRule
set_option maxRecDepth 5200
set_option maxHeartbeats 4200000

theorem op4252_constant_offset_tail (n d : ℕ) (hn : 512≤ n) (hb : n^2≤2*d) (hu : d≤ n^2-2)
    (w x : Fin (n+1) → ℝ) (α : ℝ) (ap : 0< α) (wp : ∀ l, 0≤ w l)
    (nodes : ∀ l,w l≠0 → (x l)^2≤9/n)
    (base : ∀ i≤ n, ∀ j≤ n, W w x d i j = G d α i j)
    (sz : mass d n/(h d n)^2 ≤ 5/4*n*α)
    (one : W w x d (n+1) (n+1) ≤ α*(h d (n+1))^2)
    (odd : |W w x d n (n+1)| ≤ α*h d n*h d (n+1)) :
    ∀ k : ℕ, 2*n+20≤ k → 0≤ moment w x α d k := by
  have hd : 5≤ d := by nlinarith
  intro k hk
  by_cases e : k≤6*n
  · have a := hpos hd n
    have b := hpos hd (n+1)
    rw [liftW,← sq] at one
    rw [liftW,abs_mul,abs_of_pos (mul_pos a b),mul_assoc α] at odd
    exact upto hn hb hd wp nodes ap base sz (le_of_mul_le_mul_right one (by positivity))
      (le_of_mul_le_mul_right odd (by positivity)) k hk e
  have total : ∑ i,w i=1-α := by
    have t := base 0 (by omega) 0 (by omega)
    simpa only [W,G,if_true,h,mass,pzero hd,one_mul,mul_one] using t
  have l : ∑ i,w i*(-α) ≤ ∑ i,w i*spherical_zonal_term d k (x i) := by
    apply sum_le_sum
    intro i _
    by_cases b : w i=0
    · simp [b]
    exact mul_le_mul_of_nonneg_left (abs_le.mp (beyond hn hb hd hu ap sz (nodes i b) k
      (by omega))).1 (wp i)
  rw [← sum_mul,total] at l
  unfold moment
  nlinarith
