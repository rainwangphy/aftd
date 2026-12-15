import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# cradle_near_rotation_discrepancy

Topic: classical_mechanics   Node: 95e0e534bd91

Provenance: helper lemma. OP-3551. AFTD rounding route for arXiv:2008.01685, Sections III–V. A discrepancy estimate for locally aligned shifts is needed both for the pole sums and for the sampling of reflected waves.

Let H be a positive integer, w real, and dⱼ in [−1/2,1/2) for 0≤j<H. Suppose for each j the difference dⱼ−w−j(√2−1) is within 1/√H of an integer. Then |∑ dⱼ|≤1000√H. Also the number of dⱼ in every half-open interval [x,y) within [−1/2,1/2) differs from H(y−x) by at most 1000√H.
-/

namespace CradleRotate
open Finset Real
noncomputable section
set_option maxHeartbeats 1900000
variable {H : ℕ} {d : Fin H → ℝ} {p q : ℕ} {w x y : ℝ}

lemma pell (n : ℕ) : ∃ p q : ℕ, n+1 ≤ q ∧ q ≤ 3*(n+1) ∧ q ≤ p ∧ p ≤ 2*q ∧
    ((p:ℤ)^2-2*(q:ℤ)^2=1 ∨ (p:ℤ)^2-2*(q:ℤ)^2= -1) := by
  induction n with
  | zero => exact ⟨1,1,by decide⟩
  | succ n ih =>
    obtain ⟨u,v,hi,lo,a,b,z⟩ := ih
    by_cases h : n+1+1 ≤ v
    · exact ⟨u,v,h,by omega,a,b,z⟩
    refine ⟨u+2*v,u+v,by omega,by omega,by omega,by omega,?_⟩
    push_cast
    rcases z with z|z
    · right;linarith
    left;linarith

structure Den (H p q : ℕ) : Prop where
  sq : 1 ≤ Real.sqrt (H:ℝ)
  lo : Real.sqrt (H:ℝ) ≤ q
  hi : (q:ℝ) ≤ 6*Real.sqrt (H:ℝ)
  approx : |(p:ℝ)-(q:ℝ)*Real.sqrt 2| *(q:ℝ) ≤ 1
  id : (p:ℤ)^2-2*(q:ℤ)^2=1 ∨ (p:ℤ)^2-2*(q:ℤ)^2= -1

lemma make (pH : 1 ≤ H) : ∃ p q, Den H p q := by
  have y : 1 ≤ Real.sqrt (H:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast pH)
  let n := ⌊Real.sqrt (H:ℝ)⌋₊
  obtain ⟨p,q,a,b,u,_,z⟩ := pell n
  have lo : Real.sqrt (H:ℝ) ≤ q := by
    have t := Nat.lt_floor_add_one (Real.sqrt (H:ℝ))
    exact t.le.trans (show (n:ℝ)+1 ≤ q by exact_mod_cast a)
  have hi : (q:ℝ) ≤ 6*Real.sqrt (H:ℝ) := by
    have k : (q:ℝ) ≤ 3*((n:ℝ)+1) := by exact_mod_cast b
    have e : (n:ℝ) ≤ Real.sqrt (H:ℝ) := Nat.floor_le (by positivity)
    linarith
  refine ⟨p,q,y,lo,hi,?_,z⟩
  have t : (q:ℝ) ≤ p := by exact_mod_cast u
  have eq : |(p:ℝ)^2-2*(q:ℝ)^2|=1 := by
    rcases z with z|z
    · rw [show (p:ℝ)^2-2*(q:ℝ)^2=1 by exact_mod_cast z,abs_one]
    rw [show (p:ℝ)^2-2*(q:ℝ)^2= -1 by exact_mod_cast z,abs_neg,abs_one]
  have pp : (q:ℝ) ≤ |(p:ℝ)+q*Real.sqrt 2| := by
    exact t.trans ((le_add_of_nonneg_right (by positivity)).trans (le_abs_self _))
  apply le_trans (mul_le_mul_of_nonneg_left pp (abs_nonneg _))
  rw [←abs_mul,show ((p:ℝ)-q*Real.sqrt 2)*(p+q*Real.sqrt 2)=(p:ℝ)^2-2*(q:ℝ)^2 by
    linear_combination -(q:ℝ)^2*(Real.sq_sqrt (by norm_num : (0:ℝ)≤2)),eq]

def loc (p q : ℕ) (w : ℝ) (k : ℕ) :=
  (k:ℝ)*q*((p:ℝ)-q*Real.sqrt 2)-(q:ℝ)*w
def num (p q : ℕ) (l : Fin H → ℤ) (i : Fin H) :=
  (p:ℤ)*i.val+(q:ℤ)*(l i-(i.val:ℤ))
def code (p q : ℕ) (l : Fin H → ℤ) (w : ℝ) (i : Fin H) :=
  (i.val/q,num p q l i-⌊loc p q w (i.val/q)⌋)

variable (h : Den H p q)
include h

lemma qp : 0 < (q:ℝ) := by linarith [h.lo,h.sq]

lemma inj (l : Fin H → ℤ) (w : ℝ) :
    Function.Injective (code p q l w) := by
  intro i j eq
  have e : i.val/q=j.val/q := congrArg Prod.fst eq
  have r : num p q l i=num p q l j := by
    have v := congrArg Prod.snd eq
    simp only [code,e] at v
    exact sub_left_inj.mp v
  have a : (q:ℤ) ∣ (p:ℤ)*((i.val:ℤ)-j.val) := by
    refine ⟨(l j-(j.val:ℤ))-(l i-(i.val:ℤ)),?_⟩
    unfold num at r
    linarith
  have b : (q:ℤ) ∣ ((i.val:ℤ)-j.val) := by
    obtain ⟨k,hk⟩ := a
    have y : ((p:ℤ)^2-2*(q:ℤ)^2)*((i.val:ℤ)-j.val) =
        q*((p:ℤ)*k-2*q*((i.val:ℤ)-j.val)) := by
      linear_combination (p:ℤ)*hk
    rcases h.id with z|z
    · rw [z,one_mul] at y;exact ⟨_,y⟩
    rw [z,neg_one_mul] at y
    exact dvd_neg.mp ⟨_,y⟩
  have po : 0<q := by exact_mod_cast qp h
  have g : |(i.val:ℤ)-j.val| < (q:ℤ) := by
    have di := Nat.mod_add_div i.val q
    rw [e] at di
    have dj := Nat.mod_add_div j.val q
    have mi := Nat.mod_lt i.val po
    have mj := Nat.mod_lt j.val po
    rw [abs_lt];omega
  apply Fin.ext
  have z := Int.eq_zero_of_abs_lt_dvd b g
  omega

lemma pin (l : Fin H → ℤ) (i : Fin H)
    (ap : |d i-w-(i.val:ℝ)*(Real.sqrt 2-1)-(l i:ℝ)| ≤ 1/Real.sqrt (H:ℝ)) :
    |((code p q l w i).2:ℝ)-(q:ℝ)*d i| ≤ 8 := by
  have po : 0 < q := by exact_mod_cast qp h
  have u : (i.val:ℝ)-(i.val/q:ℕ)* (q:ℝ)=((i.val%q:ℕ):ℝ) := by
    rw [sub_eq_iff_eq_add]
    exact_mod_cast (show i.val=i.val%q+i.val/q*q by rw [mul_comm (i.val/q)];exact (Nat.mod_add_div _ _).symm)
  have mv : ((i.val%q:ℕ):ℝ) ≤ q := by exact_mod_cast (Nat.mod_lt i.val po).le
  have y : |((p:ℝ)-q*Real.sqrt 2)*((i.val:ℝ)-(i.val/q:ℕ)*(q:ℝ))| ≤ 1 := by
    rw [abs_mul,u,abs_of_nonneg (show (0:ℝ) ≤ ((i.val%q:ℕ):ℝ) by positivity)]
    exact (mul_le_mul_of_nonneg_left mv (abs_nonneg _)).trans h.approx
  have z : |(q:ℝ)*(d i-w-(i.val:ℝ)*(Real.sqrt 2-1)-(l i:ℝ))| ≤ 6 := by
    rw [abs_mul,abs_of_pos (qp h)]
    apply (mul_le_mul_of_nonneg_left ap (qp h).le).trans
    rw [←mul_div_assoc,mul_one,div_le_iff₀ (by linarith [h.sq])]
    exact h.hi
  have a := Int.floor_le (loc p q w (i.val/q))
  have b := Int.lt_floor_add_one (loc p q w (i.val/q))
  rw [abs_le]
  simp only [code,num]
  push_cast
  unfold loc at a b ⊢
  constructor <;> linarith only [a,b,abs_le.mp y,abs_le.mp z]

lemma upper (l : Fin H → ℤ)
    (ap : ∀ i, |d i-w-(i.val:ℝ)*(Real.sqrt 2-1)-(l i:ℝ)| ≤ 1/Real.sqrt (H:ℝ))
    (xy : x ≤ y) (len : y-x ≤ 1) :
    (((univ : Finset (Fin H)).filter (fun j => x ≤ d j ∧ d j ≤ y)).card:ℝ)
      ≤ (y-x)*H+40*Real.sqrt (H:ℝ) := by
  let a : ℤ := ⌈(q:ℝ)*x-8⌉
  let b : ℤ := ⌊(q:ℝ)*y+8⌋
  have q0 := qp h
  have po : 0<q := by exact_mod_cast q0
  have cnt : ((Icc a b).card:ℝ) ≤ (q:ℝ)*(y-x)+17 := by
    rw [Int.card_Icc]
    rcases le_total 0 (b+1-a) with u|u
    · have e : ((b+1-a).toNat:ℝ)=(b:ℝ)+1-a := by exact_mod_cast Int.toNat_of_nonneg u
      rw [e]
      have s : (q:ℝ)*x-8 ≤ a := Int.le_ceil _
      have t : (b:ℝ) ≤ (q:ℝ)*y+8 := Int.floor_le _
      linarith
    have e : (b+1-a).toNat=0 := by omega
    rw [e,Nat.cast_zero];nlinarith
  let A := (univ : Finset (Fin H)).filter (fun j => x ≤ d j ∧ d j ≤ y)
  have go : A.image (code p q l w) ⊆ (range (H/q+1)) ×ˢ (Icc a b) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have v := (mem_filter.mp hi).2
    have u := abs_le.mp (pin h l i (ap i))
    apply mem_product.mpr
    refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)),mem_Icc.mpr ?_⟩
    constructor
    · apply Int.ceil_le.mpr
      linarith only [u.1,mul_le_mul_of_nonneg_left v.1 q0.le]
    apply Int.le_floor.mpr
    linarith only [u.2,mul_le_mul_of_nonneg_left v.2 q0.le]
  have c := card_le_card go
  rw [card_image_of_injective A (inj h l w),card_product,card_range] at c
  have g : (A.card:ℝ) ≤ (↑(H/q:ℕ)+1)*((Icc a b).card:ℝ) := by exact_mod_cast c
  have t : (↑(H/q:ℕ):ℝ)*q ≤ (H:ℝ) := by exact_mod_cast Nat.div_mul_le_self H q
  have r : (↑(H/q:ℕ):ℝ) ≤ Real.sqrt (H:ℝ) := by
    apply le_of_mul_le_mul_right _ q0
    nlinarith only [t,mul_le_mul_of_nonneg_left h.lo (show 0≤Real.sqrt (H:ℝ) by positivity),
      Real.sq_sqrt (Nat.cast_nonneg H)]
  refine g.trans ((mul_le_mul_of_nonneg_left cnt (by positivity)).trans ?_)
  linarith only [r,h.sq,h.hi,mul_le_mul_of_nonneg_right t (sub_nonneg.mpr xy),
    mul_le_mul_of_nonneg_left len q0.le]

omit h
def counts (d : Fin H → ℝ) (x y : ℝ) :=
    ∑ j, if x ≤ d j ∧ d j ≤ y then (1:ℝ) else 0

def sorted (d : Fin H → ℝ) :=
  ∀ x y : ℝ, -1/2 ≤ x → x ≤ y → y ≤ 1/2 →
      counts d x y ≤ (y-x)*H+40*Real.sqrt (H:ℝ)

lemma mean (ran : ∀ i, -1/2 ≤ d i ∧ d i ≤ 1/2) (v : sorted d) :
    (∑ i, d i) ≤ 40*Real.sqrt (H:ℝ) := by
  by_cases hz : H=0
  · subst H;simp
  have ord (i : Fin H) :
      (d i+1/2)*H ≤ 40*Real.sqrt (H:ℝ)+(∑ j, if d j < d i then (1:ℝ) else 0) := by
    have t := v (d i) (1/2) (ran i).1 (ran i).2 le_rfl
    have eq : counts d (d i) (1/2)+(∑ j, if d j < d i then (1:ℝ) else 0)=H := by
      unfold counts
      rw [←sum_add_distrib]
      have e (j) : (if d i ≤ d j ∧ d j ≤ 1/2 then (1:ℝ) else 0)+
          (if d j < d i then (1:ℝ) else 0)=1 := by
        have g := (ran j).2
        split_ifs <;> grind
      simp only [e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    linarith
  let S := ∑ i, ∑ j, if d j < d i then (1:ℝ) else 0
  have pair : S+S ≤ (H:ℝ)*H := by
    have e : S=∑ i, ∑ j, if d i < d j then (1:ℝ) else 0 := sum_comm
    nth_rw 2 [e]
    unfold S
    rw [←sum_add_distrib]
    have b (i : Fin H) :
        (∑ j, if d j < d i then (1:ℝ) else 0)+(∑ j, if d i < d j then (1:ℝ) else 0) ≤ H := by
      rw [←sum_add_distrib]
      apply le_trans (b:=∑ j : Fin H, (1:ℝ)) _ (by simp)
      refine sum_le_sum fun j _ => ?_
      split_ifs <;> linarith
    apply le_trans (sum_le_sum (fun i _ => b i))
    simp
  have a := sum_le_sum (s:=univ) (fun i _ => ord i)
  rw [←sum_mul,sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul] at a
  unfold S at pair
  apply le_of_mul_le_mul_right _ (show 0<(H:ℝ) by exact_mod_cast Nat.pos_of_ne_zero hz)
  linarith only [pair,a]

lemma total (ran : ∀ i, -1/2 ≤ d i ∧ d i ≤ 1/2) (v : sorted d) :
    |∑ i, d i| ≤ 1000*Real.sqrt (H:ℝ) := by
  have neg : sorted (fun i => -d i) := by
    intro x y sx xy sy
    have h := v (-y) (-x) (by linarith) (by linarith) (by linarith)
    rw [show -x- -y=y-x by ring] at h
    have e : counts (fun i => -d i) x y=counts d (-y) (-x) := by
      apply sum_congr rfl
      intro j _
      simp only [show (x ≤ -d j ∧ -d j ≤ y) ↔ (-y ≤ d j ∧ d j ≤ -x) by
        constructor <;> intro g <;> constructor <;> linarith]
    rwa [e]
  have a := mean (d:=fun i => -d i) (fun i => by constructor <;> linarith [ran i]) neg
  rw [sum_neg_distrib] at a
  rw [abs_le]
  constructor <;> linarith [mean ran v,Real.sqrt_nonneg (H:ℝ)]

lemma intervals (ran : ∀ i, -1/2 ≤ d i ∧ d i ≤ 1/2) (v : sorted d)
    (x y : ℝ) (sx : -1/2≤x) (xy : x ≤ y) (sy : y ≤ 1/2) :
    |(((Finset.univ : Finset (Fin H)).filter (fun j => x ≤ d j ∧ d j < y)).card:ℝ)
      -(y-x)*H| ≤ 1000*Real.sqrt (H:ℝ) := by
  let S := ∑ j, if x ≤ d j ∧ d j < y then (1:ℝ) else 0
  have a : S=(((Finset.univ : Finset (Fin H)).filter (fun j => x ≤ d j ∧ d j < y)).card:ℝ) := by
    unfold S;rw [←sum_filter];simp
  have b : S ≤ counts d x y := by
    apply sum_le_sum
    intro j _
    by_cases h : x ≤ d j ∧ d j < y
    · rw [if_pos h,if_pos (And.intro h.1 h.2.le)]
    rw [if_neg h];split <;> norm_num
  have e : (H:ℝ) ≤ counts d (-1/2) x + S + counts d y (1/2) := by
    unfold counts S
    rw [←sum_add_distrib,←sum_add_distrib]
    apply le_trans (b:=∑ j : Fin H, (1:ℝ)) (by simp)
    refine sum_le_sum fun i _ => ?_
    have g := ran i
    split_ifs <;> grind
  rw [←a,abs_le]
  constructor <;> linarith only [v x y sx xy sy,v (-1/2) x le_rfl sx (xy.trans sy),
    v y (1/2) (sx.trans xy) sy le_rfl,e,b,Real.sqrt_nonneg (H:ℝ)]

end
end CradleRotate

theorem cradle_near_rotation_discrepancy {H : ℕ} (pH : 1 ≤ H)
    (d : Fin H → ℝ) (w : ℝ)
    (ran : ∀ j, -1/2 ≤ d j ∧ d j < 1/2)
    (rot : ∀ j, ∃ l : ℤ,
      |d j-w-(j.val:ℝ)*(Real.sqrt 2-1)-(l:ℝ)| ≤ 1/Real.sqrt (H:ℝ)) :
    |∑ j, d j| ≤ 1000*Real.sqrt (H:ℝ) ∧
      ∀ x y : ℝ, -1/2 ≤ x → x ≤ y → y ≤ 1/2 →
        |(((Finset.univ : Finset (Fin H)).filter (fun j => x ≤ d j ∧ d j < y)).card:ℝ)
          -(y-x)*H| ≤ 1000*Real.sqrt (H:ℝ) := by
  obtain ⟨p,q,h⟩ := CradleRotate.make pH
  choose l hl using rot
  have r (i) := And.intro (ran i).1 (ran i).2.le
  have v : CradleRotate.sorted d := by
    intro x y hx xy hy
    have z := CradleRotate.upper h l hl xy (by linarith)
    unfold CradleRotate.counts
    rw [←Finset.sum_filter]
    simpa using z
  exact ⟨CradleRotate.total r v,CradleRotate.intervals r v⟩
