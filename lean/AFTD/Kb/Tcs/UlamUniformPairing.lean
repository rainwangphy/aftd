import AFTD.Prelude
import AFTD.Kb.Tcs.UlamOrdinaryOrdersLoss
import AFTD.Kb.Tcs.UlamAveragedReflections
import AFTD.Kb.Tcs.UlamStoppedTransport
import AFTD.Kb.Tcs.UlamExteriorExpansion
import AFTD.Kb.Tcs.UlamPolylogAnticode
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamRankGrid
import AFTD.Kb.Tcs.UlamMarkedCoupling
import AFTD.Kb.Tcs.UlamTwoSidedLoss
import AFTD.Kb.Tcs.UlamMergeOrders

/-!
# ulam_uniform_pairing

Topic: combinatorics   Node: e1c00b0ffe8f

Provenance: helper lemma. IN-3879, OP-4544. Dimension-free priority comparison for ulam_long_rows_anticode, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2.

For strings of length n on a prime grid of N cells, the pairing property ULong.Ordinary holds at mark cap K=2^17 times (J+4) and positive additive mixing coefficient ρ if D,L are positive, Dρ²≥1, 2L≤N, 4L≤k, 4096K≤L² and 16LD≤k. This provides a coupling for every two nonempty string sets with log inverse densities at most J+2, including the single-mark and cyclic sum tests in the pairing property.
-/

set_option maxHeartbeats 1200000
namespace UWideMix
open Finset UPath
open scoped BigOperators Classical
variable {n N D : ℕ} [NeZero N] [NeZero D]
abbrev Seeds (D N : ℕ) := Fin D → ZMod N
abbrev Colors (n D : ℕ) := Fin n → Fin D

lemma variance (f : Row n N → ℝ) (unit : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    (𝔼 x, (f x - 𝔼 y, f y)^2) ≤ 𝔼 x, f x := by
  let m := 𝔼 y, f y
  have h : (𝔼 x, f x ^ 2) ≤ m := expect_le_expect fun x _ => by
    nlinarith only [(unit x).1,(unit x).2]
  simp only [sub_sq,expect_add_distrib,expect_sub_distrib,←expect_mul,←mul_expect,
    Fintype.expect_const]
  unfold m at h
  nlinarith only [h,sq_nonneg (𝔼 y, f y)]

lemma average_energy (f : Row n N → ℝ) (zero : ∑ x, f x = 0)
    (A : Equiv.Perm (Row n N)) :
    (D:ℝ) * (𝔼 s : Seeds D N, 𝔼 u : Row n N,
      (𝔼 c : Colors n D, f (UReflect.flip s c (A u)))^2) ≤ 𝔼 y, f y ^ 2 := by
  have st (s : Seeds D N) : (𝔼 u, (𝔼 c : Colors n D, f (UReflect.flip s c (A u)))^2) =
      𝔼 x, (𝔼 c : Colors n D, f (UReflect.flip s c x))^2 :=
    Fintype.expect_equiv A _ _ (fun _ => rfl)
  simp_rw [st]
  simp only [Fintype.expect_eq_sum_div_card, Colors, Seeds, Row, Fintype.card_fun,
    Fintype.card_fin,ZMod.card,Nat.cast_pow,div_pow,←sum_div,div_div]
  have np : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have dp : 0 < (D:ℝ) := by exact_mod_cast NeZero.pos D
  have h := ulam_averaged_reflections (D:=D) f zero
  unfold UReflect.flip
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (N:ℝ)^n) using 1 <;> ring

lemma energy_cost (ρ : ℝ) (rp : 0 < ρ) (budget : 1 ≤ (D:ℝ)*ρ^2)
    (f g : Row n N → ℝ) (fb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (gb : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (A : Equiv.Perm (Row n N)) :
    (𝔼 s : Seeds D N, 𝔼 x, 𝔼 c : Colors n D, f x * g (UReflect.flip s c (A x))) ≤
      (𝔼 x, f x) * (𝔼 x, g x) + ρ * ((𝔼 x, f x) + 𝔼 x, g x) := by
  let m := 𝔼 x, g x
  let z := fun y => g y - m
  have hz : ∑ y, z y = 0 := by
    simp only [z,m,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
      Fintype.card_mul_expect, sub_self]
  let G (s : Seeds D N) (x : Row n N) := 𝔼 c : Colors n D, z (UReflect.flip s c (A x))
  have price : (𝔼 s, 𝔼 x, G s x ^ 2) ≤ ρ^2*m := by
    have dp : 0 < (D:ℝ) := by exact_mod_cast NeZero.pos D
    have nn : 0 ≤ m := expect_nonneg fun x _ => (gb x).1
    apply le_of_mul_le_mul_left _ dp
    refine (average_energy z hz A).trans ((variance g gb).trans ?_)
    rw [←mul_assoc]
    exact le_mul_of_one_le_left nn budget
  have point (s : Seeds D N) (x : Row n N) :
      ρ*(𝔼 c : Colors n D, f x * g (UReflect.flip s c (A x))) ≤
        ρ * (f x * m) + ρ^2 * f x + G s x ^ 2 := by
    have e : (𝔼 c : Colors n D, f x * g (UReflect.flip s c (A x))) = f x * (G s x + m) := by
      unfold G z
      rw [expect_sub_distrib,Fintype.expect_const,sub_add_cancel,←mul_expect]
    rw [e]
    have w := mul_le_mul_of_nonneg_left (show f x ^ 2 ≤ f x by
      nlinarith only [(fb x).1,(fb x).2]) (sq_nonneg ρ)
    nlinarith only [w,sq_nonneg (ρ*f x-G s x),sq_nonneg (G s x),mul_nonneg (sq_nonneg ρ) (fb x).1]
  apply le_of_mul_le_mul_left _ rp
  have b := expect_le_expect (s:=univ) (fun s _ => expect_le_expect (s:=univ) (fun x _ => point s x))
  simp only [expect_add_distrib,←mul_expect,←expect_mul,Fintype.expect_const] at b
  simp only [←mul_expect]
  refine b.trans ?_
  change _ ≤ ρ*((𝔼 x, f x)*m + ρ*((𝔼 x, f x)+m))
  linarith only [price]

end UWideMix

namespace UWideMix
open Finset UPath UGrid UBound
open scoped BigOperators Classical
variable {n N D K : ℕ} [Fact N.Prime] [NeZero D]
abbrev Sample (n N : ℕ) := Row n N × Row n N
noncomputable abbrev count (n N : ℕ) : ℝ := (N:ℝ)^n

lemma count_pos : 0 < count n N := by
  have : 0 < N := (Fact.out (p:=N.Prime)).pos
  unfold UWideMix.count
  positivity

structure Law (P : Sample n N → ℝ) : Prop where
  pos : ∀ x, 0 ≤ P x
  col : ∀ u, count n N * (∑ x, P (x,u)) = 1

noncomputable def event (P : Sample n N → ℝ) (E : Sample n N → Prop) (u : Row n N) :=
  count n N * ∑ x, if E (x,u) then P (x,u) else 0

lemma event_bounds (P : Sample n N → ℝ) (p : Law P) (E : Sample n N → Prop) (u : Row n N) :
    0 ≤ event P E u ∧ event P E u ≤ 1 := by
  have h : 0 < count n N := count_pos
  unfold UWideMix.event
  refine ⟨mul_nonneg h.le (sum_nonneg (fun x _ => ?_)), ?_⟩
  · split
    · exact p.pos _
    · exact le_rfl
  rw [←p.col u]
  exact mul_le_mul_of_nonneg_left (sum_le_sum (fun x _ => by split; exact le_rfl; exact p.pos _)) h.le

lemma marginal (P : Sample n N → ℝ) (E : Sample n N → Prop) (f : Row n N → ℝ) :
    (∑ x, if E x then P x * f x.2 else 0) = 𝔼 u, event P E u * f u := by
  rw [Fintype.sum_prod_type,sum_comm,Fintype.expect_eq_sum_div_card]
  simp only [Row,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow]
  change _ = _ / count n N
  rw [eq_div_iff (count_pos (n:=n) (N:=N)).ne',sum_mul]
  refine sum_congr rfl fun u _ => ?_
  unfold UWideMix.event
  rw [mul_comm _ (count n N),mul_assoc,sum_mul]
  simp only [ite_mul,zero_mul]

lemma event_pr (P : Sample n N → ℝ) (E : Sample n N → Prop) :
    (𝔼 u, event P E u) = pr P E := by
  simpa only [mul_one,pr] using (marginal P E (fun _ => 1)).symm

noncomputable def pair (P Q : Sample n N → ℝ) (F : Equiv.Perm (Row n N))
    (x y : Sample n N) : ℝ :=
  if F x.2 = y.2 then P x * (count n N * Q y) else 0

lemma pair_pos (P Q : Sample n N → ℝ) (p : Law P) (q : Law Q)
    (F : Equiv.Perm (Row n N)) (x y : Sample n N) : 0 ≤ pair P Q F x y := by
  unfold UWideMix.pair
  split
  · exact mul_nonneg (p.pos x) (mul_nonneg count_pos.le (q.pos y))
  exact le_rfl

lemma pair_symm (P Q : Sample n N → ℝ) (F : Equiv.Perm (Row n N))
    (x y : Sample n N) : pair P Q F x y = pair Q P F.symm y x := by
  unfold UWideMix.pair
  simp only [Equiv.symm_apply_eq,eq_comm (a:=y.2)]
  split <;> ring

lemma restricted (P Q : Sample n N → ℝ) (F : Equiv.Perm (Row n N)) (x : Sample n N)
    (H : Sample n N → Prop) :
    (∑ y, if H y then pair P Q F x y else 0) = P x * event Q H (F x.2) := by
  rw [Fintype.sum_prod_type,sum_comm]
  rw [sum_eq_single (F x.2)]
  · simp only [pair,ite_true,event,mul_sum,mul_ite,mul_zero]
  · intro v _ h
    simp [pair,Ne.symm h]
  · exact fun h => False.elim (h (mem_univ _))

lemma pair_total (P Q : Sample n N → ℝ) (q : Law Q) (F : Equiv.Perm (Row n N)) (x : Sample n N) :
    (∑ y, pair P Q F x y) = P x := by
  simpa [event,q.col] using restricted P Q F x (fun _ => True)

lemma pair_joint (P Q : Sample n N → ℝ) (F : Equiv.Perm (Row n N)) (E H : Sample n N → Prop) :
    UGrid.joint (pair P Q F) (fun x y => E x ∧ H y) = 𝔼 u, event P E u * event Q H (F u) := by
  refine Eq.trans ?_ (marginal P E (fun u => event Q H (F u)))
  unfold UGrid.joint
  refine sum_congr rfl fun x _ => ?_
  by_cases h : E x
  · simpa only [h,true_and,ite_true] using restricted P Q F x H
  simp [h]

variable {ι : Type} [Fintype ι] [Nonempty ι]
abbrev Bundle (n N D : ℕ) (ι : Type) :=
  Seeds D N → Colors n D → ι → Equiv.Perm (Row n N)

def family (D : ℕ) (A : ι → Equiv.Perm (Row n N)) : Bundle n N D ι :=
  fun s c e => (A e).trans (Equiv.subLeft (fun i => s (c i)))

noncomputable def spread (P Q : Sample n N → ℝ) (F : Bundle n N D ι) (x y : Sample n N) :=
   𝔼 s, 𝔼 c, 𝔼 e, pair P Q (F s c e) x y

lemma spread_nn (P Q : Sample n N → ℝ) (p : Law P) (q : Law Q) (F : Bundle n N D ι)
    (x y : Sample n N) : 0 ≤ spread P Q F x y :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
    pair_pos P Q p q _ _ _

lemma spread_joint (P Q : Sample n N → ℝ) (F : Bundle n N D ι) (H : Sample n N → Sample n N → Prop) :
    UGrid.joint (spread P Q F) H = 𝔼 s, 𝔼 c, 𝔼 e, UGrid.joint (pair P Q (F s c e)) H := by
  unfold UGrid.joint
  simp only [expect_sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : H x y <;> simp [h,spread]

lemma mixing (P Q : Sample n N → ℝ) (p : Law P) (q : Law Q) (A : ι → Equiv.Perm (Row n N))
    (ρ : ℝ) (rp : 0 < ρ) (budget : 1 ≤ (D:ℝ)*ρ^2) :
    Mix P Q (spread P Q (family D A)) ρ := by
  intro E H
  rw [spread_joint]
  simp_rw [pair_joint]
  let f := event P E
  let h := event Q H
  let G (s : Seeds D N) (c : Colors n D) (e : ι) (u) := f u * h (family D A s c e u)
  have swap : (𝔼 s, 𝔼 c, 𝔼 e, 𝔼 u, G s c e u) =
      𝔼 e, 𝔼 s, 𝔼 u, 𝔼 c, G s c e u := by
    have step (s : Seeds D N) : (𝔼 c, 𝔼 e, 𝔼 u, G s c e u) =
        𝔼 e, 𝔼 u, 𝔼 c, G s c e u := by
      rw [expect_comm]
      exact expect_congr rfl fun _ _ => expect_comm _ _ _
    simp_rw [step]
    exact expect_comm _ _ _
  refine swap.trans_le (expect_le univ_nonempty fun e _ => ?_)
  rw [←event_pr,←event_pr]
  exact energy_cost ρ rp budget f h (event_bounds P p E) (event_bounds Q q H) (A e)

end UWideMix

namespace UWideMix
open Finset UPath UGrid UBound
open scoped BigOperators Classical

variable {n N D K : ℕ} [Fact N.Prime] [NeZero D]

def marks (a : UStop.Pair N) (x : Sample n N) := ULong.exceptions a x.1 x.2

structure Side (P : Sample n N → ℝ) (X : Finset (Row n N)) (a : UStop.Pair N) (K : ℕ)
    : Prop extends Law P where
  unit : ∑ x, P x = 1
  row : ∀ x, (∑ u, P (x,u)) = uniformOn X x
  fee : 16 * (∑ x, P x * ((marks a x).card:ℝ)) ≤ K

lemma stage {J : ℕ} (X : Finset (Row n N)) (xn : X.Nonempty)
    (mass : Real.log ((N:ℝ)^n/X.card) + 2 ≤ J)
    (rate : 2^14*J ≤ K) :
    ∃ (P : Sample n N → ℝ) (a : UStop.Pair N), Side P X a K := by
  let L := (N:ℝ)^n / X.card
  have xp : 0 < (X.card:ℝ) := by exact_mod_cast card_pos.mpr xn
  have lp : 1 ≤ L := by
    unfold L
    rw [le_div_iff₀ xp,one_mul]
    exact_mod_cast (show X.card ≤ N^n by simpa [Row,Fintype.card_fun,ZMod.card] using card_le_univ X)
  have eq : L * X.card = (N:ℝ)^n := div_mul_cancel₀ _ xp.ne'
  obtain ⟨W,nn,row,col,fee⟩ := ulam_stopped_transport X xn L lp eq.le
  let loss (s : UStop.Pair N) :=
    ∑ x, ∑ u, W s x u * ((ULong.exceptions s x u).card:ℝ)
  have total : (∑ s, loss s) ≤ (N:ℝ)^2 * (1024*(Real.log L+2)) := by
    unfold loss
    simp_rw [← ULong.misses]
    rw [←mul_assoc]
    exact fee
  obtain ⟨a,_,lo⟩ := exists_min_image univ loss univ_nonempty
  have price : loss a ≤ 1024*(Real.log L+2) := by
    have all := (sum_le_sum lo).trans total
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,ZMod.card,Nat.cast_mul,←sq] at all
    have np : 0 < N := (Fact.out (p:=N.Prime)).pos
    exact le_of_mul_le_mul_left all (by positivity)
  have unit : (∑ x, ∑ u, W a x u) = 1 := by simp_rw [row]; exact UPath.unit X xn
  have flat (u : Row n N) : count n N * (∑ x, W a x u) = 1 := by
    have all (v : Row n N) : count n N * (∑ x, W a x v) ≤ 1 := by
      simpa only [eq] using col a v
    have zero : (∑ v : Row n N, (1 - count n N * (∑ x, W a x v))) = 0 := by
      rw [sum_sub_distrib,←mul_sum,sum_comm,unit]
      simp [count,Row,Fintype.card_fun,ZMod.card]
    exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun v _ => sub_nonneg.mpr (all v))).mp zero u (mem_univ _)) |>.symm
  refine ⟨fun x => W a x.1 x.2, a, ⟨⟨fun _ => nn _ _ _,flat⟩,?_,row a,?_⟩⟩
  · rw [Fintype.sum_prod_type]
    exact unit
  rw [Fintype.sum_prod_type]
  change 16 * loss a ≤ K
  change Real.log L + 2 ≤ J at mass
  have charge : 2^14 * (J:ℝ) ≤ K := by exact_mod_cast rate
  linarith only [price,mass,charge]

variable {ι : Type} [Fintype ι] [Nonempty ι]

def Fault (X : Finset (Row n N)) (a : UStop.Pair N) (K : ℕ)
    (bad : Sample n N → Row n N → Prop) (x : Sample n N) (v : Row n N) :=
  x.1 ∉ X ∨ K < (marks a x).card ∨ bad x v

def Cheap (F : Bundle n N D ι) (a : UStop.Pair N) (K : ℕ)
    (bad : Sample n N → Row n N → Prop) :=
  ∀ x, (marks a x).card ≤ K →
    (𝔼 s, 𝔼 c, 𝔼 e, if bad x (F s c e x.2) then (1:ℝ) else 0) ≤ 1/8

def back (F : Bundle n N D ι) : Bundle n N D ι := fun s c e => (F s c e).symm

lemma toll (P Q : Sample n N → ℝ) (F : Bundle n N D ι)
    (X : Finset (Row n N)) (a : UStop.Pair N)
    (bad : Sample n N → Row n N → Prop) (kp : 0 < K)
    (p : Side P X a K) (q : Law Q) (small : Cheap F a K bad) :
    UGrid.joint (spread P Q F) (fun x y => Fault X a K bad x y.2) ≤ 3/16 := by
  let E := Fault X a K bad
  have each (f : Equiv.Perm (Row n N)) (x : Sample n N) :
      (∑ y, if E x y.2 then pair P Q f x y else 0) =
        P x * (if E x (f x.2) then 1 else 0) := by
    have equal (y : Sample n N) : (if E x y.2 then pair P Q f x y else 0) =
        pair P Q f x y * (if E x (f x.2) then 1 else 0) := by
      by_cases eq : f x.2 = y.2
      · rw [eq]
        split <;> simp
      simp [pair,eq]
    simp_rw [equal,←sum_mul,pair_total P Q q]
  let t (x : Sample n N) := 𝔼 s, 𝔼 c, 𝔼 e, if E x (F s c e x.2) then (1:ℝ) else 0
  have bill : UGrid.joint (spread P Q F) (fun x y => E x y.2) = ∑ x, P x * t x := by
    rw [spread_joint]
    simp only [UGrid.joint,each,expect_sum_comm,t,←mul_expect]
  have pk : 0 < (K:ℝ) := by exact_mod_cast kp
  have upper (x : Sample n N) :
      P x * t x ≤ P x * (1/8) + (P x * ((marks a x).card:ℝ)) / K := by
    by_cases hx : x.1 ∈ X
    swap
    · have le : P x ≤ ∑ u, P (x.1,u) :=
        single_le_sum (f:=fun u => P (x.1,u)) (fun i _ => p.pos _) (mem_univ x.2)
      rw [p.row,uniformOn,if_neg hx] at le
      rw [le_antisymm le (p.pos x)]
      simp
    rw [mul_div_assoc,←mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (p.pos x)
    by_cases cap : (marks a x).card ≤ K
    · have te : t x ≤ 1/8 := by
        simpa only [t,E,Fault,hx,not_true_eq_false,not_lt.mpr cap,false_or] using small x cap
      exact te.trans (le_add_of_nonneg_right (by positivity))
    have m : (K:ℝ) ≤ ((marks a x).card:ℝ) := by exact_mod_cast (lt_of_not_ge cap).le
    have one : t x ≤ 1 := expect_le univ_nonempty fun _ _ => expect_le univ_nonempty fun _ _ =>
      expect_le univ_nonempty fun _ _ => by split <;> norm_num
    exact one.trans (((le_div_iff₀ pk).mpr (by simpa using m)).trans (le_add_of_nonneg_left (by norm_num)))
  refine bill.trans_le ((sum_le_sum (s:=univ) fun x _ => upper x).trans ?_)
  rw [sum_add_distrib,← sum_mul,p.unit,←sum_div,←le_sub_iff_add_le',div_le_iff₀ pk]
  linarith only [p.fee]

end UWideMix

namespace UWideMix
open Finset UPath UGrid UBound
open scoped BigOperators Classical
variable {n N D K : ℕ} [Fact N.Prime] [NeZero D]
variable {ι : Type} [Fintype ι] [Nonempty ι]

lemma success (P Q : Sample n N → ℝ) (F : Bundle n N D ι)
    (X Y : Finset (Row n N)) (a b : UStop.Pair N) (kp : 0 < K)
    (p : Side P X a K) (q : Side Q Y b K)
    (L R : Sample n N → Row n N → Prop)
    (cl : Cheap F a K L) (cr : Cheap (back F) b K R)
    (Good : Sample n N → Sample n N → Prop)
    (pass : ∀ x y, x.1 ∈ X → y.1 ∈ Y → (marks a x).card ≤ K → (marks b y).card ≤ K →
      ¬L x y.2 → ¬R y x.2 → ∀ s c e, F s c e x.2 = y.2 → Good x y) :
    1/4 < UGrid.joint (spread P Q F) Good := by
  let W := spread P Q F
  let E := fun x y : Sample n N => Fault X a K L x y.2
  let H := fun x y : Sample n N => Fault Y b K R y x.2
  have nn := spread_nn P Q p.toLaw q.toLaw F
  have left : UGrid.joint W E ≤ 3/16 := toll P Q F X a L kp p q.toLaw cl
  have right : UGrid.joint W H ≤ 3/16 := by
    have eq : UGrid.joint W H = UGrid.joint (spread Q P (back F)) (fun y x => H x y) := by
      unfold UGrid.joint
      rw [sum_comm]
      refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
      simp only [W,spread,back,pair_symm P Q]
    rw [eq]
    exact toll Q P (back F) Y b R kp q p.toLaw cr
  have total : (∑ x, ∑ y, W x y) = 1 := by
    simp only [W,spread,←expect_sum_comm,pair_total P Q q.toLaw,p.unit,Fintype.expect_const]
  have positive (x y) (ne : W x y ≠ 0) : ∃ s c e, F s c e x.2 = y.2 := by
    by_contra! no
    apply ne
    simp [W,spread,pair,no]
  have cover : 1 ≤ UGrid.joint W E + UGrid.joint W H + UGrid.joint W Good := by
    rw [←total]
    simp only [UGrid.joint,←sum_add_distrib]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    by_cases ex : E x y
    · rw [if_pos ex]
      split_ifs <;> linarith only [nn x y]
    by_cases hy : H x y
    · rw [if_neg ex,if_pos hy]
      split <;> linarith only [nn x y]
    rw [if_neg ex,if_neg hy,zero_add,zero_add]
    by_cases z : W x y = 0
    · simp [z]
    obtain ⟨s,c,e,he⟩ := positive x y z
    unfold E Fault at ex
    unfold H Fault at hy
    push Not at ex hy
    rw [if_pos (pass x y ex.1 hy.1 ex.2.1 hy.2.1 ex.2.2 hy.2.2 s c e he)]
  change 1/4 < UGrid.joint W Good
  linarith only [left,right,cover]

end UWideMix

namespace UWideMix
open Finset

lemma reverse_blocks {N B : ℕ} [NeZero N] (bp : 0 < B) (bn : B ≤ N) :
    ∃ (g : Equiv.Perm (ZMod N)) (C : Finset (ZMod N)), C.card ≤ 2*B ∧
      ∀ x, x + g x ∈ C ∧ (g x).val ≤ x.val + N/B ∧ x.val ≤ (g x).val + N/B := by
  let m := N / B
  have mp : 0 < m := Nat.div_pos bn bp
  have length : N ≤ 2*B*m := by
    calc
      N = B*m + N%B := (Nat.div_add_mod N B).symm
      _ ≤ B*m + B*m :=
        Nat.add_le_add_left ((Nat.mod_lt N bp).le.trans (Nat.le_mul_of_pos_right _ mp)) _
      _ = 2*B*m := by rw [mul_assoc, two_mul]
  let q := fun x : ZMod N => x.val / m
  let stop := fun i : ℕ => min ((i+1)*m) N
  let total := fun i : ℕ => i*m + stop i - 1
  let f := fun x : ZMod N => ((total (q x) - x.val : ℕ) : ZMod N)
  have loc (x : ZMod N) : q x*m ≤ x.val ∧ x.val < stop (q x) :=
    ⟨Nat.div_mul_le_self _ _,
      lt_min ((Nat.div_lt_iff_lt_mul mp).mp (Nat.lt_succ_self _)) x.val_lt⟩
  have reflect (x : ZMod N) :
      x.val + (f x).val = total (q x) ∧ q x*m ≤ (f x).val ∧ (f x).val < stop (q x) := by
    obtain ⟨lo,hi⟩ := loc x
    have sn : stop (q x) ≤ N := min_le_right _ _
    have fits : total (q x) - x.val < N := by unfold total; omega
    unfold f
    rw [ZMod.val_natCast_of_lt fits]
    unfold total
    omega
  have fixed (x : ZMod N) : q (f x) = q x := by
    obtain ⟨_,lo,hi⟩ := reflect x
    exact Nat.div_eq_of_lt_le lo (hi.trans_le (min_le_left _ _))
  have inv : Function.Involutive f := by
    intro x
    apply ZMod.val_injective N
    have one := (reflect x).1
    have two := (reflect (f x)).1
    rw [fixed x] at two
    omega
  let C := (Finset.range (2*B)).image (fun i => (total i : ZMod N))
  have size : C.card ≤ 2*B := card_image_le.trans_eq (card_range _)
  refine ⟨Function.Involutive.toPerm f inv, C, size, ?_⟩
  intro x
  change x + f x ∈ C ∧ (f x).val ≤ x.val + m ∧ x.val ≤ (f x).val + m
  obtain ⟨sum,fl,fh⟩ := reflect x
  constructor
  · have ix : q x < 2*B := (Nat.div_lt_iff_lt_mul mp).mpr (x.val_lt.trans_le length)
    refine mem_image.mpr ⟨q x, mem_range.mpr ix, ?_⟩
    rw [← sum, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  · obtain ⟨xl,xh⟩ := loc x
    have width : stop (q x) ≤ q x*m + m := by
      unfold stop
      rw [Nat.add_mul, one_mul]
      exact min_le_left _ _
    omega

lemma bad_shifts_bound {N m k : ℕ} [NeZero N] (g : Equiv.Perm (ZMod N))
    (near : ∀ u, (g u).val ≤ u.val + m ∧ u.val ≤ (g u).val + m)
    (S : Finset (ZMod N)) (small : S.card ≤ k) :
    ∃ T : Finset (ZMod N), T.card ≤ k*(8*m+1) ∧
      ∀ σ ∉ T, ∀ x y u : ZMod N, y - x - (g u + σ - u) ∈ S →
        x.val + 3*m < y.val ∨ y.val + 3*m < x.val := by
  let center := fun p : ZMod N × ℕ => (p.2 : ZMod N) - ((4*m : ℕ) : ZMod N) - p.1
  let T := (S ×ˢ Finset.range (8*m+1)).image center
  refine ⟨T, ?_, ?_⟩
  · refine card_image_le.trans ?_
    rw [card_product, card_range]
    exact Nat.mul_le_mul_right _ small
  intro σ outside x y u offset
  by_contra! close
  obtain ⟨l,r⟩ := near u
  let i := y.val + u.val + 4*m - (x.val + (g u).val)
  have lo : x.val + (g u).val ≤ y.val + u.val + 4*m := by omega
  have hi : i < 8*m+1 := by unfold i; omega
  have val : (i : ZMod N) = y + u + ((4*m : ℕ) : ZMod N) - (x + g u) := by
    unfold i
    simp only [Nat.cast_sub lo, Nat.cast_add, ZMod.natCast_zmod_val]
  apply outside
  refine mem_image.mpr ⟨(y - x - (g u + σ - u), i),
    mem_product.mpr ⟨offset, mem_range.mpr hi⟩, ?_⟩
  change (i : ZMod N) - ((4*m : ℕ) : ZMod N) - (y - x - (g u + σ - u)) = σ
  rw [val]
  abel

lemma bad_shifts {N m : ℕ} [NeZero N] (g : Equiv.Perm (ZMod N))
    (near : ∀ u, (g u).val ≤ u.val + m ∧ u.val ≤ (g u).val + m)
    (S : Finset (ZMod N)) (small : S.card ≤ 16) :
    ∃ T : Finset (ZMod N), T.card ≤ 16*(8*m+1) ∧
      ∀ σ ∉ T, ∀ x y u : ZMod N, y - x - (g u + σ - u) ∈ S →
        x.val + 3*m < y.val ∨ y.val + 3*m < x.val :=
  bad_shifts_bound g near S small

end UWideMix

namespace UWideMix
open Finset UPath ULong
open scoped Classical

variable {n N : ℕ} [Fact N.Prime]

private def four (a : ZMod N × ZMod N) : Finset (ZMod N) := {0, 1, a.1, a.2}

private lemma four_size (a : ZMod N × ZMod N) : (four a).card ≤ 4 := by
  unfold four
  have h₀ := card_insert_le (0 : ZMod N) {1, a.1, a.2}
  have h₁ := card_insert_le (1 : ZMod N) {a.1, a.2}
  have h₂ := card_insert_le a.1 {a.2}
  rw [card_singleton] at h₂
  omega

private lemma four_mem (a : ZMod N × ZMod N) (x u : Row n N) (i : Fin n)
    (hi : i ∉ exceptions a x u) : u i - x i ∈ four a := by
  have ok : u i = x i ∨ u i = x i + 1 ∨ u i = x i + a.1 ∨ u i = x i + a.2 := by
    by_contra bad
    exact hi (mem_filter.mpr ⟨mem_univ _, bad⟩)
  rcases ok with h|h|h|h <;> simp [four, h]

lemma rotation_masks {m : ℕ} (K : ℕ) (g : Equiv.Perm (ZMod N))
    (near : ∀ u, (g u).val ≤ u.val + m ∧ u.val ≤ (g u).val + m)
    (a b : ZMod N × ZMod N) :
    ∃ Bad BadR : Row n N → Row n N → Finset (ZMod N),
      (∀ x u, (Bad x u).card ≤ 4*(4+K)*(8*m+1)) ∧
      (∀ y v, (BadR y v).card ≤ 4*(4+K)*(8*m+1)) ∧
      ∀ x u y v : Row n N, (exceptions a x u).card ≤ K → (exceptions b y v).card ≤ K →
        ∀ σ : ZMod N, σ ∉ Bad x u → σ ∉ BadR y v →
          ∀ i ∉ exceptions a x u ∩ exceptions b y v, v i = g (u i) + σ →
            (x i).val + 3*m < (y i).val ∨ (y i).val + 3*m < (x i).val := by
  let tags (s : ZMod N × ZMod N) (p q : Row n N) :=
    if (exceptions s p q).card ≤ K then
      four s ∪ (exceptions s p q).image (fun i => q i - p i)
    else four s
  have count (s : ZMod N × ZMod N) (p q : Row n N) : (tags s p q).card ≤ 4+K := by
    unfold tags
    by_cases ok : (exceptions s p q).card ≤ K
    · rw [if_pos ok]
      exact (card_union_le _ _).trans
        (Nat.add_le_add (four_size s) (card_image_le.trans ok))
    · rw [if_neg ok]
      exact (four_size s).trans (Nat.le_add_right _ _)
  have allTags (s : ZMod N × ZMod N) (p q : Row n N)
      (ok : (exceptions s p q).card ≤ K) (i : Fin n) : q i - p i ∈ tags s p q := by
    unfold tags
    rw [if_pos ok]
    by_cases hi : i ∈ exceptions s p q
    · exact mem_union.mpr (Or.inr (mem_image_of_mem _ hi))
    · exact mem_union.mpr (Or.inl (four_mem s p q i hi))
  let diff (A B : Finset (ZMod N)) := (A ×ˢ B).image (fun p => p.1 - p.2)
  have size (A B : Finset (ZMod N)) : (diff A B).card ≤ A.card * B.card :=
    card_image_le.trans_eq (card_product _ _)
  have left (x u : Row n N) : (diff (tags a x u) (four b)).card ≤ 4*(4+K) := by
    rw [Nat.mul_comm 4 (4+K)]
    exact (size _ _).trans (Nat.mul_le_mul (count a x u) (four_size b))
  have right (y v : Row n N) : (diff (four a) (tags b y v)).card ≤ 4*(4+K) :=
    (size _ _).trans (Nat.mul_le_mul (four_size a) (count b y v))
  choose Bad boundL avoidL using fun x u => bad_shifts_bound g near _ (left x u)
  choose BadR boundR avoidR using fun y v => bad_shifts_bound g near _ (right y v)
  refine ⟨Bad, BadR, boundL, boundR, ?_⟩
  intro x u y v lx ry σ sl sr i out rot
  have eq : (u i - x i) - (v i - y i) = y i - x i - (g (u i) + σ - u i) := by
    rw [rot]
    abel
  by_cases h : i ∈ exceptions b y v
  · have hl : i ∉ exceptions a x u := fun hi => out (mem_inter.mpr ⟨hi,h⟩)
    apply avoidR y v σ sr (x i) (y i) (u i)
    exact mem_image.mpr ⟨(u i - x i, v i - y i),
      mem_product.mpr ⟨four_mem a x u i hl, allTags b y v ry i⟩, eq⟩
  · apply avoidL x u σ sl (x i) (y i) (u i)
    exact mem_image.mpr ⟨(u i - x i, v i - y i),
      mem_product.mpr ⟨allTags a x u lx i, four_mem b y v i h⟩, eq⟩

lemma lift_sums {L k : ℕ} (a b : ZMod N × ZMod N) (x u y v : Row n N)
    (C : Finset (ZMod N)) (cc : C.card ≤ L) (cover : ∀ i, u i + v i ∈ C)
    (large : 16*L ≤ k) :
    ∃ r : Fin k → ZMod N, ∀ i ∉ exceptions a x u ∪ exceptions b y v,
      ∃ j, r j = x i + y i := by
  let sums := ((four a ×ˢ four b) ×ˢ C).image (fun p => p.2 - (p.1.1 + p.1.2))
  have sz : sums.card ≤ k := by
    refine card_image_le.trans ?_
    rw [card_product, card_product]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (four_size a) (four_size b)) cc).trans large
  let r : Fin k → ZMod N := fun j =>
    if h : j.val < sums.card then (sums.equivFin.symm ⟨j.val,h⟩).val else 0
  refine ⟨r, ?_⟩
  intro i hi
  have ha := four_mem a x u i (fun h => hi (mem_union.mpr (Or.inl h)))
  have hb := four_mem b y v i (fun h => hi (mem_union.mpr (Or.inr h)))
  have mem : x i + y i ∈ sums := by
    refine mem_image.mpr ⟨((u i - x i, v i - y i), u i + v i),
      mem_product.mpr ⟨mem_product.mpr ⟨ha,hb⟩, cover i⟩, ?_⟩
    change u i + v i - ((u i - x i) + (v i - y i)) = x i + y i
    abel
  let t : ↥sums := ⟨x i + y i, mem⟩
  let j := sums.equivFin t
  refine ⟨j.castLE sz, ?_⟩
  change (if h : j.val < sums.card then (sums.equivFin.symm ⟨j.val,h⟩).val else 0) = _
  rw [dif_pos j.isLt]
  change (sums.equivFin.symm (sums.equivFin t)).val = t.val
  rw [Equiv.symm_apply_apply]

lemma rotated_sums {B D k : ℕ} (a b : ZMod N × ZMod N) (x u y v : Row n N)
    (g : Equiv.Perm (ZMod N)) (C : Finset (ZMod N)) (cc : C.card ≤ 2*B)
    (cover : ∀ z, z + g z ∈ C) (s : Fin D → ZMod N)
    (rot : ∀ i, ∃ j, v i = g (u i) + s j) (large : 32*B*D ≤ k) :
    ∃ r : Fin k → ZMod N, ∀ i ∉ exceptions a x u ∪ exceptions b y v,
      ∃ j, r j = x i + y i := by
  let E := (C ×ˢ (univ : Finset (Fin D))).image (fun p => p.1 + s p.2)
  have size : E.card ≤ 2*B*D := by
    refine card_image_le.trans ?_
    rw [card_product, card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right D cc
  have room : 16*(2*B*D) ≤ k := by rwa [show 16*(2*B*D) = 32*B*D by ring]
  refine lift_sums a b x u y v E size ?_ room
  intro i
  obtain ⟨j, hj⟩ := rot i
  refine mem_image.mpr ⟨(u i + g (u i), j), mem_product.mpr ⟨cover _, mem_univ _⟩, ?_⟩
  change u i + g (u i) + s j = u i + v i
  rw [hj, add_assoc]

end UWideMix

namespace UWideMix
open Finset UPath UBound
open scoped BigOperators Classical
variable {k K L n N : ℕ} [Fact N.Prime] [NeZero L]

def SingleBad (a : Word n) (S : Pool n) (b : ZMod N × ZMod N) (k : ℕ)
    (v : Row n N) : Prop :=
  ∃ y : Row n N, UJoin.Hit (2*k) a S (ULong.exceptions b y v) y

-- On a fixed offset and carry, the ordinary integer lift preserves order.
private lemma single_extract (lk : 4*L ≤ k) (a : Word n) (S : Pool n)
    (b : ZMod N × ZMod N) (v : Row n N) (bad : SingleBad a S b k v) :
    ∃ T ⊆ S, T.card = L ∧ ∀ i ∈ T, ∀ j ∈ T,
      pos a i < pos a j → (v i).val < (v j).val := by
  obtain ⟨y,I,sub,sz,out,ord⟩ := bad
  let z : Fin 4 → ZMod N := ![0,1,b.1,b.2]
  have offset (i : Fin n) (hi : i ∈ I) : ∃ r : Fin 4, v i = y i + z r := by
    have h : v i = y i ∨ v i = y i + 1 ∨ v i = y i + b.1 ∨ v i = y i + b.2 := by
      by_contra no
      exact out i hi (mem_filter.mpr ⟨mem_univ _,no⟩)
    rcases h with h|h|h|h
    · refine ⟨0, ?_⟩
      change v i = y i + 0
      rw [add_zero,h]
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  have pick (i : Fin n) : ∃ d : Fin 4 × Fin 2, i ∈ I →
      (v i).val + d.2.val*N = (y i).val + (z d.1).val := by
    by_cases hi : i ∈ I
    · obtain ⟨r,hr⟩ := offset i hi
      rcases lt_or_ge ((y i).val + (z r).val) N with h | h
      · refine ⟨(r,0),fun _ => ?_⟩
        change (v i).val + 0*N = _
        rw [zero_mul,add_zero,hr]
        exact ZMod.val_add_of_lt h
      · refine ⟨(r,1),fun _ => ?_⟩
        change (v i).val + 1*N = _
        rw [one_mul,hr]
        exact (ZMod.val_add_val_of_le h).symm
    exact ⟨(0,0),fun h => (hi h).elim⟩
  choose tag eq using pick
  have lp : 0 < L := NeZero.pos L
  have ne : I.Nonempty := card_pos.mp (by omega)
  obtain ⟨d,_,H,hi,_,big,same⟩ := UBound.pin I ne tag univ
    (fun i _ => mem_univ (tag i))
    (show (univ : Finset (Fin 4 × Fin 2)).card ≤ 8 by simp)
  obtain ⟨T,th,td⟩ := exists_subset_card_eq (show L ≤ H.card by omega)
  refine ⟨T,th.trans (hi.trans sub),td,?_⟩
  intro i it j jt less
  have ei := eq i (hi (th it))
  have ej := eq j (hi (th jt))
  rw [same i (th it)] at ei
  rw [same j (th jt)] at ej
  have strict := ord i (hi (th it)) j (hi (th jt)) less
  omega

lemma single_cost (ln : 2*L ≤ N) (lk : 4*L ≤ k) (price : 4096*K ≤ L^2)
    (a : Word n) (S : Pool n) (sk : S.card ≤ K) (b : ZMod N × ZMod N)
    (u : Row n N) :
    (𝔼 e : Fin n → Fin L, if SingleBad a S b k (ULong.turn e u) then (1:ℝ) else 0) ≤
      1/8 := by
  have lp : 0 < L := NeZero.pos L
  let E := univ.filter (fun e : Fin n → Fin L => SingleBad a S b k (ULong.turn e u))
  have small : 4096*S.card ≤ L^2 := (Nat.mul_le_mul_left _ sk).trans price
  have bound : 8*E.card ≤ L^n := by
    refine ULong.chains lp a S small (fun i => ULong.bin ln lp (u i))
      (fun i => ULong.bin_inj ln lp _) E ?_
    intro e he
    obtain ⟨T,ts,td,ord⟩ := single_extract lk a S b (ULong.turn e u) (mem_filter.mp he).2
    exact ⟨T,ts,td,fun i hi j hj lt => ULong.bin_le ln lp _ _ _ _ (ord i hi j hj lt)⟩
  rw [Fintype.expect_eq_sum_div_card, sum_boole, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]
  have pos : (0:ℝ) < (L^n : ℕ) := by exact_mod_cast pow_pos lp n
  rw [div_le_div_iff₀ pos (by norm_num), one_mul, mul_comm]
  exact_mod_cast bound

end UWideMix

namespace UWideMix
open Finset UPath UBound ULong
open scoped BigOperators Classical
variable {n N J k K D L : ℕ} [Fact N.Prime] [NeZero D] [NeZero L]

def spaced (e : Fin n → Fin L) : Equiv.Perm (Row n N) :=
  Equiv.addRight (fun i => -(((e i).val*(N/L) : ℕ) : ZMod N))

lemma spaced_eq (s : Seeds D N) (c : Colors n D) (e : Fin n → Fin L) (x : Row n N) :
    family D spaced s c e x = ULong.turn e (fun i => x i - s (c i)) := by
  funext i
  change s (c i) - (x i + -(((e i).val*(N/L) : ℕ) : ZMod N)) =
    (((e i).val*(N/L) : ℕ) : ZMod N) - (x i - s (c i))
  abel

lemma mirror : back (family D (spaced (n:=n) (N:=N) (L:=L))) = family D spaced := by
  funext s c e
  apply Equiv.ext
  intro x
  apply (Equiv.symm_apply_eq (family D spaced s c e)).mpr
  rw [spaced_eq,spaced_eq]
  funext i
  let d := (((e i).val*(N/L) : ℕ) : ZMod N)
  change x i = d - ((d - (x i - s (c i))) - s (c i))
  abel

lemma cheap_one (a b : UStop.Pair N) (u : Row n N → Word n)
    (ln : 2*L ≤ N) (lk : 4*L ≤ k) (price : 4096*K ≤ L^2) :
    Cheap (family D (spaced (L:=L))) a K
      (fun x => SingleBad (u x.1) (marks a x) b k) := by
  intro x hx
  refine expect_le univ_nonempty fun s _ => expect_le univ_nonempty fun c _ => ?_
  simp_rw [spaced_eq]
  exact single_cost ln lk price (u x.1) _ hx b _

end UWideMix

open UWideMix UPath UBound Finset

theorem ulam_uniform_pairing {n N J k K D L : ℕ} [Fact N.Prime] [NeZero D] [NeZero L]
    {ρ : ℝ} (rp : 0 < ρ) (budget : 1 ≤ (D:ℝ)*ρ^2) (eq : K=2^17*(J+4))
    (ln : 2*L ≤ N) (lk : 4*L ≤ k) (price : 4096*K ≤ L^2) (lines : 16*(L*D) ≤ k) :
    ULong.Ordinary n N J k K ρ := by
  classical
  intro X Y xn yn xm ym u v
  have rate : 2^14*(J+4) ≤ K := by omega
  obtain ⟨P,a,p⟩ := stage X xn (by push_cast; push_cast at xm; linarith only [xm]) rate
  obtain ⟨Q,b,q⟩ := stage Y yn (by push_cast; push_cast at ym; linarith only [ym]) rate
  let F := family D (spaced (n:=n) (N:=N) (L:=L))
  refine ⟨P,Q,spread P Q F,marks a,marks b,p.pos,q.pos,spread_nn P Q p.toLaw q.toLaw F,
    p.row,q.row,mixing P Q p.toLaw q.toLaw _ ρ rp budget,?_⟩
  have lr := cheap_one (D:=D) a b u ln lk price
  have rl := cheap_one (D:=D) b a v ln lk price
  rw [← mirror] at rl
  refine lt_trans (by norm_num : (1:ℝ)/16 < 1/4)
    (success P Q F X Y a b (by omega) p q _ _ lr rl _ ?_)
  intro x y hx hy cx cy bx by' s c e he
  refine ⟨hx,hy,cx,cy,fun hit => bx ⟨y.1,hit⟩,fun hit => by' ⟨x.1,hit⟩,?_⟩
  let C := (univ : Finset (Fin L × Fin D)).image fun z => ((z.1.val*(N/L) : ℕ) : ZMod N) + s z.2
  have size : C.card ≤ L*D := card_image_le.trans (by simp)
  refine lift_sums a b x.1 x.2 y.1 y.2 C size ?_ lines
  intro i
  refine mem_image.mpr ⟨(e i,c i), mem_univ _,?_⟩
  rw [←he]
  unfold F
  rw [spaced_eq]
  change (((e i).val*(N/L) : ℕ) : ZMod N) + s (c i) =
    x.2 i + ((((e i).val*(N/L) : ℕ) : ZMod N) - (x.2 i - s (c i)))
  abel
