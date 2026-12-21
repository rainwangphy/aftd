import AFTD.Prelude
import AFTD.Kb.Tcs.FlatTransverseSignedObstruction
import AFTD.Kb.Tcs.FlatTransverseSignedTriangle
import AFTD.Kb.Tcs.FlatObservableSignedDivisibility
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.FlatObservableTripleEnergy
import AFTD.Kb.Tcs.FlatSignedBinaryNegativeNorm
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.Weight

/-!
# flat_transverse_signed_share_congruence

Topic: quantum   Node: 1ce070231d9d

Provenance: helper lemma. OP-4076. A step toward the exact threshold for signed probe families using the flatness channel identity and the projection weight formula.

For any signed flat family A of m traceless trace-orthonormal Hermitian r by r matrices with r=4^k ≥ 2, k ≥ 3 and positive real c satisfying cr=2^k−1, the quantity r times the sum over i of TransSigned.share A j i belongs to 8ℤ+4 for each j. The share is twice the sum of squared triple trace magnitudes over the third probe for commuting i,j and zero otherwise.
-/

open Finset
namespace SignedChart
open SignedWalsh
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
abbrev Idx (d : ℕ) := Fin d × Bool
abbrev Label (d : ℕ) := Finset (Idx d)
def rev (d : ℕ) : Equiv.Perm (Idx d) where
  toFun x := (x.1,!x.2)
  invFun x := (x.1,!x.2)
  left_inv x := by simp
  right_inv x := by simp
lemma rtwice (d : ℕ) : Function.Involutive (rev d) := by
  intro x
  simp [rev]
lemma rfree (d : ℕ) (x : Idx d) : rev d x ≠ x := by
  rcases x with ⟨i,b⟩
  cases b <;> simp [rev]
def val (a : Bool) : ℤ := if a then -1 else 1
def cross (a b c e : Bool) : ℤ := val (a && e) * val (b && c)
lemma cross_sym (a b c e : Bool) : cross a b c e = cross c e a b := by
  simp only [cross,Bool.and_comm,mul_comm]
lemma cross_sq (a b c e : Bool) : cross a b c e * cross a b c e = 1 := by
  cases a <;> cases b <;> cases c <;> cases e <;> decide
lemma cross_same (a b : Bool) : cross a b a b = 1 := by
  cases a <;> cases b <;> decide
lemma cross_sign (a b c e : Bool) : cross a b c e = 1 ∨ cross a b c e = -1 := by
  cases a <;> cases b <;> cases c <;> cases e <;> decide
lemma val_inj : Function.Injective val := by
  intro a b h
  cases a <;> cases b <;> simp [val] at *

variable {d m : ℕ}
def inc (d : ℕ) : Idx d ↪ Idx (d+1) where
  toFun x := (x.1.succ,x.2)
  inj' := by rintro ⟨x,t⟩ ⟨y,u⟩; simp
@[simp] lemma inc_apply (i : Fin d) (u : Bool) : inc d (i,u) = (i.succ,u) := rfl
def addBit (t : Idx (d+1)) (b : Bool) (s : Label (d+1)) :=
  if b then insert t s else s
def extend (a b : Bool) (s : Label d) : Label (d+1) :=
  addBit (0,false) a (addBit (0,true) b (s.map (inc d)))
lemma empty_head (s : Label d) (b : Bool) : ((0,b) : Idx (d+1)) ∉ s.map (inc d) := by
  simp
lemma mem_zero1 (a b : Bool) (s : Label d) : (0,false) ∈ extend a b s ↔ a := by
  cases a <;> cases b <;> simp [extend,addBit,empty_head]
lemma mem_zero2 (a b : Bool) (s : Label d) : (0,true) ∈ extend a b s ↔ b := by
  cases a <;> cases b <;> simp [extend,addBit,empty_head]
lemma mem_tail (a b : Bool) (s : Label d) (i : Fin d) (t : Bool) :
    (i.succ,t) ∈ extend a b s ↔ (i,t) ∈ s := by
  have h : (i.succ,t) ∈ s.map (inc d) ↔ (i,t) ∈ s := mem_map'
    (inc d) (a := (i,t)) (s := s)
  cases a <;> cases b <;> simp [extend,addBit,h]
lemma decompose (s : Label (d+1)) : ∃ (a b : Bool) (x : Label d), s=extend a b x := by
  refine ⟨decide ((0,false) ∈ s),decide ((0,true) ∈ s),univ.filter (fun i => inc d i ∈ s),?_⟩
  ext ⟨i,t⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · cases t <;> simp [mem_zero1,mem_zero2]
  · rw [mem_tail,mem_filter,inc_apply]; simp

lemma phase_extend (a b c e : Bool) (s t : Label d) :
    phase (rev (d+1)) (extend a b s) (extend c e t) =
      cross a b c e * phase (rev d) s t := by
  have z : (∏ i ∈ s.map (inc d), if rev (d+1) i ∈ extend c e t then (-1:ℤ) else 1)
      = phase (rev d) s t := by
    rw [prod_map,phase]
    refine prod_congr rfl fun ⟨j,u⟩ _ => ?_
    apply if_congr _ rfl rfl
    exact mem_tail c e t j (!u)
  have g1 : (if rev (d+1) (0,false) ∈ extend c e t then (-1:ℤ) else 1) = val e := by
    simp [val,rev,mem_zero2]
  have g2 : (if rev (d+1) (0,true) ∈ extend c e t then (-1:ℤ) else 1) = val c := by
    simp [val,rev,mem_zero1]
  have add0 (v : Bool) : ((0,false) : Idx (d+1)) ∉ addBit (0,true) v (s.map (inc d)) := by
    cases v <;> simp [addBit,empty_head]
  let f := fun i => if rev (d+1) i ∈ extend c e t then (-1:ℤ) else 1
  have p (i : Idx (d+1)) (v : Bool) (S : Label (d+1)) (h : i ∉ S) :
      ∏ k ∈ addBit i v S, f k = (if v then f i else 1) * ∏ k ∈ S, f k := by
    cases v <;> simp [addBit,h]
  change (∏ i ∈ addBit (0,false) a (addBit (0,true) b (s.map (inc d))), f i) = _
  rw [p _ _ _ (add0 b),p _ _ _ (empty_head s true)]
  change (if a then _ else 1) * ((if b then _ else 1) * (∏ i ∈ s.map (inc d), f i)) = _
  have fa : f (0,false) = val e := g1
  have fb : f (0,true) = val c := g2
  have fz : (∏ i ∈ s.map (inc d), f i) = phase (rev d) s t := z
  rw [fa,fb,fz]
  cases a <;> cases b <;> simp [cross,show val false=1 from rfl,mul_assoc]

abbrev Row (m : ℕ) := Fin m → ℤ
def chart (L : Fin m → Label d) (x : Label d) : Row m :=
  fun i => phase (rev d) x (L i)
def flipBit (v : ℤ) := decide (v = -1)
lemma bit_sign {v : ℤ} (h : v = 1 ∨ v = -1) : val (flipBit v)=v := by
  rcases h with rfl|rfl <;> decide
def form (B : Fin m → Row m) : Prop :=
  (∀ i, B i i=1) ∧ (∀ i k, B i k = B k i) ∧ (∀ i k, B i k=1 ∨ B i k = -1)
def closed (K : Row m → Prop) : Prop :=
  K 1 ∧ ∀ x y, K x → K y → K (x*y)
def swing (p q : Row m) (a b : Bool) : Row m :=
  fun k => cross a b (flipBit (p k)) (flipBit (q k))

lemma swing_eq (p q : Row m) (hp : ∀ k, p k=1 ∨ p k= -1)
    (hq : ∀ k, q k=1 ∨ q k= -1) (a b : Bool) :
    swing p q a b = (if a then q else 1)*(if b then p else 1) := by
  funext i
  cases a <;> cases b <;> simp [swing,cross,bit_sign (hp i),bit_sign (hq i),show val false=1 from rfl]

def trim (B : Fin m → Row m) (j l i : Fin m) : Row m :=
  swing (B j) (B l) (flipBit (B j i)) (flipBit (B l i)) * B i
lemma trim_form {B : Fin m → Row m} (hb : form B) (j l : Fin m) : form (trim B j l) := by
  refine ⟨fun i => ?_,fun i k => ?_,fun i k => ?_⟩
  · simp [trim,swing,cross_same,hb.1]
  · simp only [trim,swing,Pi.mul_apply]
    rw [cross_sym,hb.2.1 i k]
  · simp only [trim,swing,Pi.mul_apply]
    rcases cross_sign (flipBit (B j i)) (flipBit (B l i)) (flipBit (B j k)) (flipBit (B l k)) with h|h
    all_goals rcases hb.2.2 i k with e|e <;> norm_num [h,e]

lemma trim_K {K : Row m → Prop} {B : Fin m → Row m} (kc : closed K)
    (hb : form B) (kb : ∀ i, K (B i)) (j l i : Fin m) : K (trim B j l i) := by
  refine kc.2 _ _ ?_ (kb i)
  rw [swing_eq _ _ (hb.2.2 j) (hb.2.2 l)]
  apply kc.2 <;> split_ifs <;> first | exact kc.1 | apply kb

lemma trim_j {B : Fin m → Row m} (hb : form B) {j l : Fin m} (h : B j l = -1) :
    trim B j l j = 1 ∧ trim B j l l = 1 := by
  have g := hb.2.1 l j
  rw [h] at g
  constructor <;> funext i <;> rw [trim,swing_eq _ _ (hb.2.2 j) (hb.2.2 l)]
  all_goals simp [hb.1,h,g,flipBit]
  · rcases hb.2.2 j i with e|e <;> norm_num [e]
  · rcases hb.2.2 l i with e|e <;> norm_num [e]

lemma zero_label {L : Fin m → Label d} {B : Fin m → Row m}
    (hl : ∀ i, chart L (L i)=B i) (hi : Function.Injective (chart L))
    {j : Fin m} (hj : B j=1) : L j=∅ := by
  apply hi
  rw [hl,hj]
  funext i
  simp [chart,phase]


def occupied (B : Fin m → Row m) := univ.filter (fun i => B i ≠ 1)
lemma trim_lt {B : Fin m → Row m} (hb : form B) {j l : Fin m} (h : B j l = -1) :
    (occupied (trim B j l)).card < (occupied B).card := by
  refine card_lt_card ⟨?_,fun z => ?_⟩
  · intro i hi
    simp only [occupied,mem_filter,mem_univ,true_and] at *
    intro e
    have ej : B j i=1 := by rw [hb.2.1 j i,e]; rfl
    have el : B l i=1 := by rw [hb.2.1 l i,e]; rfl
    apply hi
    rw [trim,swing_eq _ _ (hb.2.2 j) (hb.2.2 l),ej,el,e]
    simp [flipBit]
  · have hne : B j ≠ 1 := fun e => by simp [e] at h
    have t := z (show j ∈ occupied B by simp [occupied,hne])
    simp [occupied,(trim_j hb h).1] at t

lemma extend_chart (L : Fin m → Label d) (p q : Row m) (a b : Bool) (x : Label d) :
    chart (fun i => extend (flipBit (p i)) (flipBit (q i)) (L i)) (extend a b x) =
      swing p q a b * chart L x := by
  ext i
  exact phase_extend _ _ _ _ _ _

lemma trim_inj {L : Fin m → Label d} {B : Fin m → Row m}
    (hb : form B) {j l : Fin m} (h : B j l= -1)
    (hl : ∀ i, chart L (L i)=trim B j l i) (hi : Function.Injective (chart L)) :
    Function.Injective (chart (fun i => extend (flipBit (B j i)) (flipBit (B l i)) (L i))) := by
  have z1 := zero_label hl hi (trim_j hb h).1
  have z2 := zero_label hl hi (trim_j hb h).2
  have g := hb.2.1 l j
  rw [h] at g
  have one (x : Label d) : chart L x j = 1 ∧ chart L x l=1 := by
    simp [chart,z1,z2,phase]
  intro x y e
  obtain ⟨a,b,x,rfl⟩ := decompose x
  obtain ⟨c,t,y,rfl⟩ := decompose y
  rw [extend_chart,extend_chart] at e
  have ej := congrFun e j
  have el := congrFun e l
  simp only [Pi.mul_apply,swing,(one x).1,(one x).2,(one y).1,(one y).2,mul_one,hb.1,g,h] at ej el
  have ac : a=c := by
    apply val_inj
    simpa [cross,flipBit,show val false=1 from rfl] using ej
  have bt : b=t := by
    apply val_inj
    simpa [cross,flipBit,show val false=1 from rfl] using el
  subst c t
  have xy : x=y := by
    apply hi
    ext i
    have ei := congrFun e i
    simp only [Pi.mul_apply,swing] at ei
    exact mul_left_cancel₀ (by
      rcases cross_sign a b (flipBit (B j i)) (flipBit (B l i)) with v|v <;> simp [v]) ei
  rw [xy]

lemma coordinates {K : Row m → Prop} (kc : closed K)
    (B : Fin m → Row m) (hb : form B) (kb : ∀ i, K (B i)) :
    ∃ (d : ℕ) (L : Fin m → Label d), Function.Injective (chart L) ∧
      (∀ i, chart L (L i)=B i) ∧ (∀ x, K (chart L x)) := by
  by_cases v : ∃ j l, B j l = -1
  · obtain ⟨j,l,h⟩ := v
    obtain ⟨d,L,hi,hl,hk⟩ := coordinates kc (trim B j l) (trim_form hb j l)
      (trim_K kc hb kb j l)
    refine ⟨d+1,fun i => extend (flipBit (B j i)) (flipBit (B l i)) (L i),
      trim_inj hb h hl hi,fun i => ?_,fun x => ?_⟩
    · rw [extend_chart,hl,trim]
      ext k
      simp only [swing,Pi.mul_apply,← mul_assoc,cross_sq,one_mul]
    · obtain ⟨a,b,x,rfl⟩ := decompose x
      rw [extend_chart,swing_eq _ _ (hb.2.2 j) (hb.2.2 l)]
      refine kc.2 _ _ (kc.2 _ _ ?_ ?_) (hk x)
      all_goals split_ifs <;> first | exact kc.1 | apply kb
  · have z (s : Label 0) : s=∅ := by
      ext i
      exact Fin.elim0 i.1
    refine ⟨0,fun _ => ∅,fun s t _ => (z s).trans (z t).symm,fun i => ?_,fun x => ?_⟩
    · ext k
      have h := (hb.2.2 i k).resolve_right fun g => v ⟨i,k,g⟩
      simp [chart,phase,h]
    · have : chart (fun _ : Fin m => (∅:Label 0)) x=1 := by ext; simp [chart,phase]
      rw [this]
      exact kc.1
termination_by (occupied B).card
decreasing_by exact trim_lt hb h

end SignedChart


open scoped Matrix
open Matrix Finset QUniform
namespace SignedWord
open SignedChart
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

variable {r m : ℕ} {A : Fam r m} {c : ℝ} {t : ℤ}

structure Data (A : Fam r m) (c : ℝ) (t : ℤ) : Prop where
  hr : 2 ≤ r
  hp : 0 < c
  h : flat A c
  ha : ∀ i, (A i).IsHermitian
  ht : ∀ i, (A i).trace=0
  hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0
  hs : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i)
  eq : c*r = t

def β (A : Fam r m) (i : Fin m) : Row m :=
  fun k => if A i * A k = A k * A i then 1 else -1

lemma form_β (A : Fam r m) : form (β A) := by
  refine ⟨fun i => by simp [β],fun i k => ?_,fun i k => ?_⟩
  · simp [β,eq_comm (a:= A k * A i)]
  · unfold β
    split_ifs <;> simp

lemma cast_β (A : Fam r m) (i k : Fin m) : (β A i k : ℂ)=FlatSigns.sign A k i := by
  rw [FlatSigns.ss]
  simp [β,FlatSigns.sign]

def realizes (A : Fam r m) (v : Row m) (W : Mat r) :=
  ∀ i, A i * W = (v i : ℂ) • (W * A i)
def words (A : Fam r m) (v : Row m) : Prop :=
  ∃ W : Mat r, (∀ Z, W*Z=0 → Z=0) ∧ realizes A v W

variable {v w : Row m} {W Z : Mat r}
lemma realizes_mul (h : realizes A v W) (k : realizes A w Z) :
    realizes A (v*w) (W*Z) := by
  intro i
  rw [← Matrix.mul_assoc,h i,Matrix.smul_mul,Matrix.mul_assoc,k i,Matrix.mul_smul,
    ← Matrix.mul_assoc,smul_smul,Pi.mul_apply,Int.cast_mul]

lemma words_closed (A : Fam r m) : closed (words A) := by
  refine ⟨⟨1,by simp,fun i => by simp⟩,?_⟩
  rintro v w ⟨U,hu,e⟩ ⟨V,hv,g⟩
  exact ⟨U*V,fun Z h => hv Z (hu _ (by rwa [← Matrix.mul_assoc])),realizes_mul e g⟩

variable (H : Data A c t)
include H

lemma sqr (i : Fin m) : A i * A i = (r:ℂ)⁻¹ • (1:Mat r) :=
  FlatSigns.square H.hr H.hp H.h H.ht H.hg H.hs i

lemma nz : (r:ℂ) ≠ 0 := by
  exact_mod_cast (show r≠0 from by have := H.hr; omega)
lemma eqt : (c:ℂ)*r=t := by exact_mod_cast H.eq
lemma count : (m:ℤ)=t*(r+1) := by
  have g : (m:ℝ)=(t:ℝ)*(r+1) := by rw [scale H.h H.ht H.hg,← H.eq]; ring
  exact_mod_cast g

lemma cancel (i : Fin m) (Z : Mat r) (h : A i * Z = 0) : Z = 0 := by
  have e := congrArg (fun V => A i * V) h
  simp only [← Matrix.mul_assoc,sqr H,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_zero] at e
  exact (smul_eq_zero.mp e).resolve_left (inv_ne_zero (nz H))

lemma probes (i : Fin m) : realizes A (β A i) (A i) :=
  fun k => by rw [cast_β,FlatSigns.law H.hs k i]

lemma members (i : Fin m) : words A (β A i) := ⟨_,cancel H i,probes H i⟩

lemma avg_s (hw : realizes A v W) :
    avg A W = (((∑ i, v i : ℤ) : ℂ)*(r:ℂ)⁻¹) • W := by
  rw [Int.cast_sum,Finset.sum_mul,sum_smul,avg]
  refine sum_congr rfl fun i _ => ?_
  rw [hw i,Matrix.smul_mul,Matrix.mul_assoc,sqr H,Matrix.mul_smul,Matrix.mul_one,smul_smul]

lemma trace_zero (hw : realizes A v W) (h : v ≠ 1) : W.trace=0 := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 1 := by
    by_contra! hn
    exact h (funext hn)
  have e : (A i * W * A i).trace = ((r:ℂ)⁻¹)*W.trace := by
    rw [trace_mul_comm,← Matrix.mul_assoc,sqr H,Matrix.smul_mul,Matrix.one_mul,
      trace_smul,smul_eq_mul]
  rw [hw i,Matrix.smul_mul,Matrix.mul_assoc,sqr H,Matrix.mul_smul,Matrix.mul_one,trace_smul,
    trace_smul,smul_eq_mul,smul_eq_mul] at e
  by_contra hn
  apply hi
  have h₀ : (v i : ℂ) = 1 :=
    mul_right_cancel₀ (mul_ne_zero (inv_ne_zero (nz H)) hn) (e.trans (one_mul _).symm)
  exact_mod_cast h₀

lemma rows (i : Fin m) : ∑ k, β A i k = t-r := by
  have e : ((∑ k, β A i k : ℤ):ℂ) = (t:ℂ)-r := by
    rw [Int.cast_sum]
    simp_rw [cast_β,fun k => FlatSigns.ss A k i]
    rw [FlatSigns.rows H.hr H.hp H.h H.ht H.hg H.hs,← eqt H]
    ring
  exact_mod_cast e

lemma row_ne (i : Fin m) : β A i ≠ 1 := by
  intro h
  have e := rows H i
  rw [h] at e
  simp only [Pi.one_apply,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_id,mul_one,count H] at e
  have ht : 0 < (t:ℝ) := by rw [← H.eq]; have := H.hr; exact mul_pos H.hp (by positivity)
  have ht' : 0 < t := by exact_mod_cast ht
  have hr := H.hr
  nlinarith

lemma pair_ne (i j : Fin m) : A i * A j ≠ 0 := by
  intro h
  have a := cancel H i _ h
  have b := H.hg j j
  simp [a] at b

lemma pair_s (i j : Fin m) (hne : i ≠ j) :
    ((∑ k, (β A i * β A j) k : ℤ) : ℝ) +
      (r:ℝ)*((r:ℝ)*∑ k, TransSigned.weight A i j k) = t := by
  have e := channel H.h (A i * A j)
  rw [avg_s H (realizes_mul (probes H i) (probes H j)),
    TransSigned.rel H.hr H.hp H.h H.ha H.ht H.hg H.hs,H.hg,if_neg hne,zero_smul,
    add_zero,← add_smul] at e
  have z := smul_left_injective ℂ (pair_ne H i j) e
  have ee := congrArg (fun v : ℂ => v * (r:ℂ)) z
  simp only [add_mul,mul_assoc,inv_mul_cancel₀ (nz H),mul_one,eqt H] at ee
  rw [mul_comm (r:ℝ) ((r:ℝ)*_)]
  exact_mod_cast ee

lemma distinct : Function.Injective (β A) := by
  intro i j e
  by_contra ne
  have b : β A i * β A j = 1 := by
    ext k
    rw [e,Pi.mul_apply,Pi.one_apply]
    rcases (form_β A).2.2 j k with a|a <;> norm_num [a]
  have s := pair_s H i j ne
  rw [b] at s
  simp only [Pi.one_apply,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,count H] at s
  push_cast at s
  have pos : 0 ≤ (r:ℝ)*((r:ℝ)*∑ k, TransSigned.weight A i j k) :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => Complex.normSq_nonneg _))
  have hr : 0 < (r:ℝ) := by have := H.hr; positivity
  have ht : 0 < (t:ℝ) := by rw [← H.eq]; exact mul_pos H.hp hr
  nlinarith [mul_pos ht hr]


lemma other (hw : words A v) (hv : v ≠ 1) (hne : ∀ i, v ≠ β A i) :
    ∑ i, v i = t := by
  obtain ⟨W,hZ,hW⟩ := hw
  have n : W ≠ 0 := by
    intro h
    have e := hZ 1 (by rw [h,Matrix.zero_mul])
    have := congrArg Matrix.trace e
    simpa [nz H] using this
  have p (i : Fin m) : (A i * W).trace = 0 := by
    apply trace_zero H (realizes_mul (probes H i) hW)
    intro e
    apply hne i
    ext k
    have a := congrFun e k
    rw [Pi.mul_apply,Pi.one_apply] at a
    rcases (form_β A).2.2 i k with b|b <;> simp [b] at a ⊢ <;> omega
  have ep : part A W=0 := by simp [part,p]
  have e := channel H.h W
  rw [avg_s H hW,ep,add_zero,trace_zero H hW hv,zero_smul,add_zero] at e
  have z := smul_left_injective ℂ n e
  have zz := congrArg (fun x : ℂ => x * (r:ℂ)) z
  simp only [mul_assoc,inv_mul_cancel₀ (nz H),mul_one,eqt H] at zz
  exact_mod_cast zz

def digit (B : Fin m → Row m) (v : Row m) : ℤ :=
  ∑ i, if v=B i then 1 else 0
lemma digit_one : digit (β A) 1=0 := by simp [digit,fun i => (row_ne H i).symm]
lemma digit_self (i : Fin m) : digit (β A) (β A i)=1 := by
  simp [digit,(distinct H).eq_iff]
lemma totals (hw : words A v) :
    ∑ i, v i = t - r*(digit (β A) v - if v=1 then t else 0) := by
  by_cases h : v=1
  · rw [h,digit_one H,if_pos rfl]
    simp [count H]
    <;> ring
  rw [if_neg h,sub_zero]
  by_cases g : ∃ i, v=β A i
  · obtain ⟨i,rfl⟩ := g
    rw [rows H,digit_self H,mul_one]
  · push Not at g
    simp [other H hw h g,digit,g]

lemma pair_digit (i j : Fin m) :
    (r:ℝ) * (∑ k, TransSigned.weight A i j k) = (digit (β A) (β A i * β A j) : ℝ) := by
  have hr : 0 < (r:ℝ) := by have := H.hr; positivity
  have b : β A i * β A j = 1 ↔ i=j := by
    constructor
    · intro e
      apply distinct H
      ext k
      have a := congrFun e k
      rw [Pi.mul_apply,Pi.one_apply] at a
      rcases (form_β A).2.2 i k with b|b <;> simp [b] at a ⊢ <;> omega
    · rintro rfl
      ext k
      rw [Pi.mul_apply,Pi.one_apply]
      rcases (form_β A).2.2 i k with a|a <;> norm_num [a]
  by_cases e : i=j
  · rw [b.mpr e,digit_one H,e]
    simp [TransSigned.weight,sqr H,H.ht,Matrix.mul_assoc]
  · have s := pair_s H i j e
    rw [totals H ((words_closed A).2 _ _ (members H i) (members H j)),if_neg (mt b.mp e),
      sub_zero] at s
    push_cast at s
    apply mul_left_cancel₀ hr.ne'
    linarith only [s]

lemma share_digit (j : Fin m) :
    (r:ℝ)*(∑ i, TransSigned.share A j i) =
      2*((∑ i, if β A j i = 1 then digit (β A) (β A j * β A i) else 0 : ℤ) : ℝ) := by
  rw [Int.cast_sum,Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [(form_β A).2.1 j i,mul_comm (β A j),TransSigned.share]
  by_cases he : A i*A j=A j*A i
  · rw [if_pos he,mul_left_comm,pair_digit H]
    simp [β,he]
  · simp [β,he]

end
end SignedWord


open Finset QUniform
namespace SignedFold
open SignedChart SignedWord SignedWalsh
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

variable {r m d : ℕ} {A : Fam r m} {c : ℝ} {t : ℤ} {B : Fin m → Row m}
  {j l : Fin m} {L : Fin m → Label d}

def commset (B : Fin m → Row m) (j : Fin m) := univ.filter (fun i => B j i=1)
lemma memC (B : Fin m → Row m) (j i : Fin m) :
    i ∈ commset B j ↔ B j i=1 := by simp [commset]

structure At (B : Fin m → Row m) (j l : Fin m) (L : Fin m → Label d) : Prop where
  hb : form B
  hjl : B j l= -1
  hi : Function.Injective (chart L)
  hl : ∀ i, chart L (L i) = trim B j l i

def reduced (B : Fin m → Row m) (j : Fin m) (L : Fin m → Label d) (t : ℤ) (x : Label d) :=
  (∑ i ∈ commset B j, if x=L i then (1:ℤ) else 0) - if x=∅ then t else 0

lemma test (B : Fin m → Row m) (j : Fin m) (L : Fin m → Label d)
    (t : ℤ) (w : Label d → ℤ) :
    ∑ x, w x * reduced B j L t x = (∑ i ∈ commset B j, w (L i)) - w ∅*t := by
  simp only [reduced,mul_sub,mul_sum,sum_sub_distrib]
  rw [sum_comm]
  simp [mul_ite]

lemma all_one (B : Fin m → Row m) (hb : form B) (j : Fin m) (v : Row m) :
    B j*(B j*v) = v := by
  ext i
  simp only [Pi.mul_apply]
  rcases hb.2.2 j i with e|e <;> simp [e]

lemma empty (L : Fin m → Label d) : chart L ∅ = 1 := by
  ext; simp [chart,phase]

lemma comm_sum (B : Fin m → Row m) (hb : form B) (j : Fin m) (v : Row m) :
    2*(∑ i ∈ commset B j, v i) = (∑ i, v i) + ∑ i, (B j*v) i := by
  rw [commset,sum_filter,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases hb.2.2 j i with e|e <;> simp [e,two_mul]

variable (u : At B j l L)
include u

lemma at_j (x : Label d) : chart L x j=1 := by
  have e := zero_label u.hl u.hi (trim_j u.hb u.hjl).1
  simp [chart,e,phase]
lemma at_l (x : Label d) : chart L x l=1 := by
  have e := zero_label u.hl u.hi (trim_j u.hb u.hjl).2
  simp [chart,e,phase]

lemma alt {i : Fin m} (h : i ∈ commset B j) :
    chart L (L i) = B i ∨ chart L (L i)=B j*B i := by
  rw [u.hl,trim,swing_eq _ _ (u.hb.2.2 j) (u.hb.2.2 l),(memC _ _ _).mp h]
  simp only [show flipBit 1=false by decide,Bool.false_eq_true,ite_false,one_mul]
  split_ifs <;> simp

lemma count_once (x : Label d) (i : Fin m) :
    (if x=L i then (1:ℤ) else 0) * (if B j i=1 then 1 else 0) =
      (if chart L x = B i then 1 else 0) + (if B j * chart L x=B i then 1 else 0) := by
  by_cases h : B j i=1
  · have p : B j * chart L x ≠ chart L x := by
      intro e
      have a := congrFun e l
      simp [u.hjl,at_l u] at a
    by_cases g : x=L i
    · rw [g] at p ⊢
      rcases alt u ((memC _ _ _).mpr h) with e|e
      · simp only [e] at p
        simp [e,p,h]
      · have ne : B j * B i ≠ B i := by
          intro a
          rw [e,a] at p
          exact p a
        simp [e,all_one B u.hb,ne,h]
    · have e : chart L x ≠ chart L (L i) := fun h => g (u.hi h)
      have ne : chart L x ≠ B i ∧ B j*chart L x ≠ B i := by
        rcases alt u ((memC _ _ _).mpr h) with z|z
        · rw [z] at e
          refine ⟨e,fun a => ?_⟩
          have f := congrFun z l
          have w := congrFun a l
          simp [at_l u,u.hjl] at f w
          omega
        · rw [z] at e
          refine ⟨fun a => ?_,fun a => e ?_⟩
          · have f := congrFun z l
            have w := congrFun a l
            simp [at_l u,u.hjl] at f w
            omega
          · rw [← a,all_one B u.hb]
      simp [ne.1,ne.2,g,h]
  · have hn : chart L x ≠ B i := by
      intro e
      exact h (by rw [u.hb.2.1 j i,← e,at_j u])
    have hn' : B j*chart L x ≠ B i := by
      intro e
      exact h (by rw [u.hb.2.1 j i,← e,Pi.mul_apply,u.hb.1,at_j u,one_mul])
    simp [h,hn,hn']

lemma folded (t : ℤ) (x : Label d) :
    reduced B j L t x =
      (digit B (chart L x) - if chart L x=1 then t else 0) +
      (digit B (B j*chart L x) - if B j*chart L x=1 then t else 0) := by
  have h : B j*chart L x ≠ 1 := by
    intro e
    have f := congrFun e l
    simp [at_l u,u.hjl] at f
  have e : chart L x=1 ↔ x=∅ := by rw [← empty L,u.hi.eq_iff]
  rw [if_neg h,sub_zero,if_congr e rfl rfl,reduced,sub_add_eq_add_sub,digit,digit,
    commset,sum_filter,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simpa only [mul_ite,mul_one,mul_zero] using count_once u x i

omit u

variable (H : Data A c t)
include H
lemma at_origin (u : At (β A) j l L) : reduced (β A) j L t ∅ = 1-t := by
  rw [folded u,empty,mul_one,digit_one H,digit_self H,if_pos rfl,if_neg (row_ne H j)]
  ring

lemma at_index (u : At (β A) j l L) (i : Fin m) (h : i ∈ commset (β A) j) :
    reduced (β A) j L t (L i) = 1 + digit (β A) (β A j*β A i) - if i=j then t else 0 := by
  have e : β A j * β A i=1 ↔ i=j := by
    constructor
    · intro a
      apply distinct H
      have z := all_one _ (form_β A) j (β A i)
      rwa [a,mul_one,eq_comm] at z
    · rintro rfl
      simpa using all_one _ (form_β A) i 1
  rw [folded u]
  rcases alt u h with a|a
  · rw [a,digit_self H,if_neg (row_ne H _),if_congr e rfl rfl]
    ring
  · rw [a,all_one _ (form_β A),digit_self H,if_neg (row_ne H _),if_congr e rfl rfl]
    ring

lemma eigen (u : At (β A) j l L) (hw : ∀ x, words A (chart L x)) (x : Label d) :
    2*(∑ y, phase (rev d) x y * reduced (β A) j L t y) =
      -(r:ℤ)*reduced (β A) j L t x := by
  rw [test,show phase (rev d) x ∅=1 by simp [phase],one_mul,mul_sub]
  change 2*(∑ i ∈ commset (β A) j, chart L x i) - _ = _
  rw [comm_sum _ u.hb,totals H (hw x),totals H ((words_closed A).2 _ _ (members H j) (hw x)),folded u]
  ring

lemma comm_count (j : Fin m) :
    2*((commset (β A) j).card:ℤ)=t*(r+1)+t-r := by
  have e := comm_sum _ (form_β A) j 1
  rw [mul_one,rows H] at e
  simp only [Pi.one_apply,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin,count H] at e
  linarith

lemma square_count (u : At (β A) j l L) :
    ∑ x, (reduced (β A) j L t x)^2 =
      ((commset (β A) j).card:ℤ) +
      (∑ i, if β A j i = 1 then digit (β A) (β A j * β A i) else 0 : ℤ) + t^2-2*t := by
  simp only [sq]
  rw [test,at_origin H u,← sum_filter]
  have e := sum_congr (s₁ := commset (β A) j) rfl (at_index H u)
  rw [e,sum_sub_distrib,sum_add_distrib,sum_ite_eq',if_pos ((memC _ _ _).mpr (u.hb.1 j)),
    sum_const,nsmul_eq_mul,mul_one]
  unfold commset
  ring

end
end SignedFold

open Finset QUniform
namespace SignedFold
open SignedWalsh SignedWord SignedChart
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

lemma dimension {d e : ℕ} (g : Label d → ℤ)
    (hne : g ∅ ≠ 0)
    (he : ∀ x, ∑ y, phase (rev d) x y*g y = -((2:ℤ)^e)*g x) : d=e := by
  have hz := he ∅
  simp [phase] at hz
  have hs := sum_congr (s₁:=univ) rfl (fun x _ => he x)
  rw [sum_comm,← mul_sum,hz] at hs
  have hall : (univ : Finset (Idx d)).powerset = univ := by ext; simp
  have hz' : flip (rev d) univ=univ := by ext; simp [mem_flip _ (rtwice d)]
  have ph (y : Label d) : ∑ x, phase (rev d) x y =
      if y=∅ then (2:ℤ)^(2*d) else 0 := by
    have h := partial_phase (rev d) univ y
    rw [hall,hz',card_univ] at h
    simpa [Idx,Fintype.card_prod,mul_comm] using h
  simp_rw [← sum_mul,ph,ite_mul,zero_mul] at hs
  rw [sum_ite_eq',if_pos (mem_univ _),neg_mul_neg,← mul_assoc,← pow_add] at hs
  have ex := mul_right_cancel₀ hne hs
  have w := (pow_right_strictMono₀ (show (1:ℤ)<2 by norm_num)).injective ex
  omega

lemma parity_core {r m k : ℕ} {A : Fam r m} {c : ℝ} (hk : 3 ≤ k)
    (hr : (r:ℤ)=(2:ℤ)^(2*k)) (H : Data A c ((2:ℤ)^k-1)) (j : Fin m) :
    ∃ z : ℤ, (r:ℝ)*(∑ i, TransSigned.share A j i)=8*(z:ℝ)+4 := by
  obtain ⟨l,hl⟩ : ∃ l, β A j l = -1 := by
    by_contra! h
    exact row_ne H j (funext fun l => ((form_β A).2.2 j l).resolve_right (h l))
  obtain ⟨d,L,hi,hd,hw⟩ := coordinates (words_closed A) (trim (β A) j l)
    (trim_form (form_β A) j l) (trim_K (words_closed A) (form_β A) (members H) j l)
  have u : At (β A) j l L := ⟨form_β A,hl,hi,hd⟩
  let g := reduced (β A) j L ((2:ℤ)^k-1)
  have nonzero : g ∅ ≠ 0 := by
    rw [show g ∅ = _ from at_origin H u]
    have e : (2:ℤ)^3 ≤ 2^k := pow_le_pow_right₀ (by norm_num) hk
    norm_num at e
    omega
  have e (x : Label d) : ∑ y, phase (rev d) x y*g y = -((2:ℤ)^(2*k-1))*g x := by
    have h := eigen H u hw x
    have hr' : (r:ℤ)=2^(2*k-1)*2 := by
      rw [hr,← pow_succ,show 2*k-1+1=2*k from by omega]
    rw [hr'] at h
    unfold g
    apply mul_left_cancel₀ (show (2:ℤ)≠0 by decide)
    linear_combination h
  have dd := dimension g nonzero e
  have div := flat_signed_binary_negative_norm (rev d) (rtwice d) (rfree d) d
    (by simp [Idx,Fintype.card_prod,mul_comm]) (show Odd d from ⟨k-1,by omega⟩) (by omega)
    g (by rw [← dd] at e; exact e)
  unfold g at div
  rw [square_count H u] at div
  have cc := comm_count H j
  have a : (8:ℤ) ∣ (2:ℤ)^k := by
    exact pow_dvd_pow 2 hk
  have b : (8:ℤ) ∣ (r:ℤ) := by
    rw [hr]
    exact pow_dvd_pow 2 (show 3 ≤ 2*k by omega)
  obtain ⟨v,hv⟩ := a
  obtain ⟨w,hw⟩ := b
  obtain ⟨y,hy⟩ := div
  rw [hv,hw] at cc
  rw [hv] at hy
  ring_nf at cc hy
  rw [share_digit H]
  let n := ∑ i, if β A j i=1 then digit (β A) (β A j*β A i) else 0
  have dn : 4 ∣ n-2 := by
    unfold n
    omega
  obtain ⟨z,hz⟩ := dn
  refine ⟨z,?_⟩
  have dz : 2*n=8*z+4 := by omega
  exact_mod_cast dz

end SignedFold

open Matrix QUniform

theorem flat_transverse_signed_share_congruence {r m k : ℕ} {A : Fam r m} {c : ℝ}
    (hk : 3 ≤ k) (hr : 2 ≤ r) (hr' : r=4^k) (hp : 0 < c) (hc : c*r=2^k-1)
    (h : flat A c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hs : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i))
    (j : Fin m) :
    ∃ z : ℤ, (r:ℝ)*(∑ i, TransSigned.share A j i)=8*(z:ℝ)+4 := by
  have e : (r:ℤ)=(2:ℤ)^(2*k) := by rw [hr',pow_mul]; norm_num
  exact SignedFold.parity_core hk e ⟨hr,hp,h,ha,ht,hg,hs,by push_cast; exact hc⟩ j
