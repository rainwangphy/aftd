import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.HalfBundleConfig
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.Rate

/-!
# half_bundle_lottery_of_local_load

Topic: fair_division   Node: 74da8fef52d8

Provenance: original. Related work: OP-4146. Compare arXiv:2612.31277, Lemma 3.1, Claims 3.1–3.3 and Appendix A, and arXiv:2610.09050, Sections 3–4 and Appendix B. Uses a raised bid against independent samples, now with a random sample count and a price bound per item excluding the requesting agent.

For finite subadditive valuations and prescribed bundle lotteries let aᵢₑ be the probability that agent i requests item e. Given a natural k and 0≤r≤1, suppose that for every e the sum of (k+r)aᵢₑ/(1+(k+r)aᵢₑ) over i is at most one. A finite lottery with exactly the prescribed requests, disjoint suballocations and conditional success at least (1−r)k/(k+1)+r(k+1)/(k+2) on each request exists.
-/

noncomputable section
namespace HalfAuction
open Finset
set_option maxHeartbeats 1200000

structure Law (X : Type) where
  Ω : Type
  ft : Fintype Ω
  q : Ω → ℝ
  val : Ω → X
  nn : ∀ w, 0 ≤ q w
  mass : ∑ w, q w = 1
attribute [instance] Law.ft

namespace Law
variable {X Y ι : Type} [Fintype ι] [DecidableEq ι]
def avg (d : Law X) (f : X → ℝ) := ∑ w, d.q w * f (d.val w)
def point (x : X) : Law X where
  Ω := Unit
  ft := inferInstance
  q _ := 1
  val _ := x
  nn _ := zero_le_one
  mass := by simp
def map (d : Law X) (g : X → Y) : Law Y := ⟨d.Ω,d.ft,d.q,g ∘ d.val,d.nn,d.mass⟩
def pair (d : Law X) (e : Law Y) : Law (X × Y) where
  Ω := d.Ω × e.Ω
  ft := inferInstance
  q w := d.q w.1 * e.q w.2
  val w := (d.val w.1,e.val w.2)
  nn w := mul_nonneg (d.nn _) (e.nn _)
  mass := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, e.mass,d.mass]
def joint (d : ι → Law X) : Law (ι → X) where
  Ω := (i : ι) → (d i).Ω
  ft := inferInstance
  q w := ∏ i, (d i).q (w i)
  val w i := (d i).val (w i)
  nn w := prod_nonneg fun i _ => (d i).nn _
  mass := by rw [← Fintype.prod_sum (fun i => (d i).q)]; simp [Law.mass]

variable (d : Law X)
@[simp] lemma avg_const (c : ℝ) : d.avg (fun _ => c) = c := by
  simp [avg,← Finset.sum_mul,d.mass]
@[simp] lemma avg_point (x : X) (f : X → ℝ) : (point x).avg f = f x := by
  change (∑ _ : Unit, (1:ℝ) * f x) = _
  simp
lemma avg_map (g : X → Y) (f : Y → ℝ) :
    (d.map g).avg f = d.avg (fun x => f (g x)) := rfl
lemma avg_pair (e : Law Y) (f : X × Y → ℝ) :
    (d.pair e).avg f = d.avg (fun x => e.avg (fun y => f (x,y))) := by
  change (∑ w : d.Ω × e.Ω, d.q w.1 * e.q w.2 * f (d.val w.1,e.val w.2)) = _
  simp only [avg,Fintype.sum_prod_type,mul_assoc,Finset.mul_sum]
lemma comm (e : Law Y) (f : X → Y → ℝ) :
    d.avg (fun x => e.avg (f x)) = e.avg (fun y => d.avg (fun x => f x y)) := by
  simp only [avg, Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _
lemma mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : d.avg f ≤ d.avg g :=
  sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h _) (d.nn w)
lemma congr {f g : X → ℝ} (h : ∀ x, f x = g x) : d.avg f = d.avg g :=
  congrArg d.avg (funext h)
lemma add (f g : X → ℝ) :
    d.avg (fun x => f x + g x) = d.avg f + d.avg g := by
  simp only [avg,mul_add,sum_add_distrib]
lemma smul (c : ℝ) (f : X → ℝ) :
    d.avg (fun x => c * f x) = c * d.avg f := by
  simp only [avg,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
lemma sums {J : Type} (s : Finset J) (f : J → X → ℝ) :
    d.avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, d.avg (f i) := by
  simp only [avg,mul_sum]
  exact sum_comm
end Law
end HalfAuction
end

noncomputable section
namespace HalfAuction
open Finset
set_option maxHeartbeats 1200000
namespace Law
variable {X ι : Type} [Fintype ι] [DecidableEq ι]

lemma resample (d : ι → Law X) (i : ι) (f : (ι → X) → ℝ) :
    (joint d).avg f = (joint d).avg (fun x => (d i).avg fun y => f (Function.update x i y)) := by
  let Q := (i : ι) → (d i).Ω
  let w (x : Q) := ∏ j, (d j).q (x j)
  let z (x : Q) := fun j => (d j).val (x j)
  let sw : Q × (d i).Ω → Q × (d i).Ω := fun x => (Function.update x.1 i x.2, x.1 i)
  have hi : Function.Involutive sw := by
    intro t
    simp [sw]
  have hw (x : Q) (y : (d i).Ω) :
      w (Function.update x i y) * (d i).q (x i) = w x * (d i).q y := by
    unfold w
    rw [← Finset.mul_prod_erase _ _ (mem_univ i),
        ← Finset.mul_prod_erase (univ : Finset ι) (fun j => (d j).q (x j)) (mem_univ i),
        Function.update_self]
    have he : (∏ j ∈ univ.erase i, (d j).q (Function.update x i y j)) =
        ∏ j ∈ univ.erase i, (d j).q (x j) := by
      exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [he]
    ring
  have hz (x : Q) (y : (d i).Ω) :
      Function.update (z (Function.update x i y)) i ((d i).val (x i)) = z x := by
    ext j
    by_cases h : j=i
    · subst j; simp [z]
    simp [z,h]
  have h := Fintype.sum_equiv (hi.toPerm)
      (fun t : Q × (d i).Ω => w t.1 * ((d i).q t.2 * f (z t.1)))
      (fun t => w t.1 * ((d i).q t.2 * f (Function.update (z t.1) i ((d i).val t.2))))
      (by
        rintro ⟨x,y⟩
        change w x * ((d i).q y * f (z x)) = w (Function.update x i y) *
          ((d i).q (x i) * f (Function.update (z (Function.update x i y)) i ((d i).val (x i))))
        rw [hz,← mul_assoc,← mul_assoc,hw])
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only [← Finset.mul_sum,← Finset.sum_mul, (d i).mass,one_mul] at h
  exact h

lemma marginal (d : ι → Law X) (i : ι) (f : X → ℝ) :
    (joint d).avg (fun x => f (x i)) = (d i).avg f := by
  rw [resample d i]
  simp only [Function.update_self,avg_const]
end Law
end HalfAuction
end

noncomputable section
namespace HalfAuction
open Finset
set_option maxHeartbeats 1200000
namespace Law
variable {X ι : Type} [Fintype ι] [DecidableEq ι]

variable [Preorder X]
def Below (d e : Law X) := ∀ f : X → ℝ, Monotone f → d.avg f ≤ e.avg f

lemma below_joint {d e : ι → Law X} (h : ∀ i, Below (d i) (e i)) :
    Below (joint d) (joint e) := by
  intro f hf
  let z (s : Finset ι) (x y : ι → X) := fun j => if j ∈ s then y j else x j
  let V (s : Finset ι) :=
    (joint d).avg fun x => (joint e).avg fun y => f (z s x y)
  have hs (s : Finset ι) : V ∅ ≤ V s := by
    induction s using Finset.induction_on with
    | empty => exact le_rfl
    | @insert i s hi ih =>
      refine ih.trans ?_
      let g (x y : ι → X) (a : X) := f (Function.update (z s x y) i a)
      calc
        V s = (joint d).avg (fun x => (joint e).avg fun y => (d i).avg (g x y)) := by
          unfold V
          rw [resample d i]
          apply congr
          intro x
          rw [comm]
          apply congr
          intro y
          apply congr
          intro a
          apply congrArg f
          ext j
          by_cases hji : j = i
          · subst j; simp [z,hi]
          simp [z,hji]
        _ ≤ (joint d).avg (fun x => (joint e).avg fun y => (e i).avg (g x y)) := by
          refine mono _ fun x => mono _ fun y => h i _ ?_
          intro a b hab
          apply hf
          intro j
          by_cases hji : j=i
          · subst j; simpa using hab
          simp [hji]
        _ = V (insert i s) := by
          apply congr
          intro x
          symm
          rw [resample e i]
          apply congr
          intro y
          apply congr
          intro a
          apply congrArg f
          ext j
          by_cases hji : j=i
          · subst j; simp [z]
          simp [z,hji]
  simpa [V,z] using hs univ
end Law
end HalfAuction
end

noncomputable section
namespace HalfAuction
open Finset
set_option maxHeartbeats 1200000
namespace Law
variable {X ι : Type} [Fintype ι] [DecidableEq ι]

def bind {Y : Type} (d : Law X) (g : X → Law Y) : Law Y where
  Ω := (w : d.Ω) × (g (d.val w)).Ω
  ft := inferInstance
  q w := d.q w.1 * (g (d.val w.1)).q w.2
  val w := (g (d.val w.1)).val w.2
  nn w := mul_nonneg (d.nn _) ((g _).nn _)
  mass := by simp [Fintype.sum_sigma,← Finset.mul_sum,Law.mass]

lemma avg_bind {Y : Type} (d : Law X) (g : X → Law Y) (f : Y → ℝ) :
    (d.bind g).avg f = d.avg fun x => (g x).avg f := by
  change (∑ w : (w : d.Ω) × (g (d.val w)).Ω, d.q w.1 * (g (d.val w.1)).q w.2 *
    f ((g (d.val w.1)).val w.2)) = _
  simp only [avg,Fintype.sum_sigma,mul_assoc,Finset.mul_sum]

def draw [Fintype X] {p : X → ℝ} (hp : p ∈ Lottery ℝ X) : Law X :=
  ⟨X,inferInstance,p,id,hp.1,hp.2⟩
lemma avg_draw [Fintype X] {p : X → ℝ} (hp : p ∈ Lottery ℝ X) (f : X → ℝ) :
    (draw hp).avg f = ∑ x, p x * f x := rfl
def index (k : ℕ) : Law (Fin (k+1)) where
  Ω := Fin (k+1)
  ft := inferInstance
  val := id
  q _ := ((k : ℝ) + 1)⁻¹
  nn _ := by positivity
  mass := by simp; exact mul_inv_cancel₀ (by positivity)
lemma avg_index (k : ℕ) (f : Fin (k+1) → ℝ) :
    (index k).avg f = (∑ j, f j) / ((k:ℝ)+1) := by
  change (∑ j : Fin (k+1), ((k:ℝ)+1)⁻¹ * f j) = _
  rw [← Finset.mul_sum,div_eq_mul_inv,mul_comm]
end Law
end HalfAuction
end

noncomputable section
namespace HalfAuction
open Finset
set_option maxHeartbeats 1200000
open Law
variable {n m : ℕ}

abbrev Lot (m : ℕ) := Finset (Fin m)
abbrev Bid (m : ℕ) := Fin m → ℕ
abbrev Board (n m : ℕ) := Fin n → Bid m

def win (i : Fin n) (S : Lot m) (z : Bid m) (y : Board n m) :=
  S.filter fun e => ∀ j, j ≠ i → y j e < z e

def score (v : Lot m → ℝ) (S A : Lot m) : ℝ := if v S ≤ 2 * v A then 1 else 0

def raise (i : Fin n) (S : Lot m) {k : ℕ} (a : Fin (k+1)) (x : Fin (k+1) → Board n m) : Bid m :=
  fun e => if e ∈ S then (∑ l ∈ univ.erase a, ∑ j ∈ univ.erase i, x l j e) + 1 else 0

def offer (i : Fin n) (S : Lot m) (k : ℕ) (d : Law (Board n m)) : Law (Bid m) :=
  (index k).bind fun a => (joint fun _ : Fin (k+1) => d).map (raise i S a)

lemma raise_mono (i : Fin n) (S : Lot m) {k : ℕ} (a : Fin (k+1)) :
    Monotone (raise i S a) := by
  intro x y h e
  unfold raise
  split
  · exact Nat.add_le_add_right (sum_le_sum fun l _ => sum_le_sum fun j _ => h l j e) _
  exact le_rfl

lemma offer_mono (i : Fin n) (S : Lot m) (k : ℕ) {d e : Law (Board n m)}
    (h : Below d e) : Below (offer i S k d) (offer i S k e) := by
  intro f hf
  simp only [offer,avg_bind,avg_map]
  exact mono _ fun a => below_joint (fun _ => h) _ (hf.comp (raise_mono i S a))

lemma raise_cover (i : Fin n) (S : Lot m) {k : ℕ} (a b : Fin (k+1))
    (hab : a ≠ b) (x : Fin (k+1) → Board n m) :
    win i S (raise i S a x) (x a) ∪ win i S (raise i S b x) (x b) = S := by
  ext e
  by_cases he : e ∈ S
  · simp only [mem_union,win,mem_filter,he,true_and,iff_true]
    have hh (a b : Fin (k+1)) (h : a ≠ b) (j : Fin n) (hji : j ≠ i) :
        x a j e < raise i S b x e := by
      simp only [raise,he,if_true]
      apply Nat.lt_succ_of_le
      refine le_trans ?_ (single_le_sum (f:=fun l => ∑ t ∈ univ.erase i, x l t e)
        (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨h,mem_univ a⟩))
      exact single_le_sum (f:=fun t => x a t e) (fun _ _ => Nat.zero_le _)
        (mem_erase.mpr ⟨hji,mem_univ _⟩)
    by_cases h : raise i S b x e ≤ raise i S a x e
    · exact Or.inl fun j hj => (hh a b hab j hj).trans_le h
    exact Or.inr fun j hj => (hh b a hab.symm j hj).trans_le (le_of_not_ge h)
  simp [win,he]
end HalfAuction
end

noncomputable section
namespace HalfAuction
open Finset
set_option maxHeartbeats 1200000
open Law
variable {n m : ℕ}

lemma score_sum (i : Fin n) (S : Lot m) {v : Lot m → ℝ}
    (hv : ∀ A B, v (A ∪ B) ≤ v A + v B)
    {k : ℕ} (x : Fin (k+1) → Board n m) :
    (k:ℝ) ≤ ∑ a, score v S (win i S (raise i S a x) (x a)) := by
  let W := fun a => win i S (raise i S a x) (x a)
  change (k:ℝ) ≤ ∑ a, score v S (W a)
  by_cases h : ∀ a, v S ≤ 2 * v (W a)
  · simp [score,h]
  push Not at h
  obtain ⟨b,hb⟩ := h
  have he (a : Fin (k+1)) (ha : a ∈ univ.erase b) : score v S (W a) = 1 := by
    have hab : a ≠ b := (mem_erase.mp ha).1
    have h := hv (W a) (W b)
    rw [show W a ∪ W b = S from raise_cover i S a b hab x] at h
    exact if_pos (by linarith)
  rw [← add_sum_erase _ _ (mem_univ b),sum_congr rfl he]
  simp [score, hb.not_ge,card_erase_of_mem]

lemma raise_update (i : Fin n) (S : Lot m) {k : ℕ} (a : Fin (k+1))
    (x : Fin (k+1) → Board n m) (y : Board n m) :
    raise i S a (Function.update x a y) = raise i S a x := by
  ext e
  simp only [raise]
  split
  · congr 1
    exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rfl

def rate (k : ℕ) : ℝ := (k:ℝ) / (k + 1 : ℝ)

lemma offer_score (i : Fin n) (S : Lot m) (k : ℕ) (d : Law (Board n m))
    {v : Lot m → ℝ} (hv : ∀ A B, v (A ∪ B) ≤ v A + v B) :
    rate k ≤ (offer i S k d).avg (fun z => d.avg fun y => score v S (win i S z y)) := by
  let X := joint fun _ : Fin (k+1) => d
  let f (a : Fin (k+1)) (x : Fin (k+1) → Board n m) :=
    score v S (win i S (raise i S a x) (x a))
  have h (a : Fin (k+1)) : X.avg (f a) =
      X.avg (fun x => d.avg fun y => score v S (win i S (raise i S a x) y)) := by
    unfold X
    rw [resample _ a]
    simp only [f,raise_update, Function.update_self]
  rw [offer,avg_bind,avg_index]
  unfold rate
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [avg_map]
  refine le_trans ?_ (le_of_eq (sum_congr rfl fun a _ => h a))
  rw [← Law.sums X univ f,← avg_const X (k:ℝ)]
  exact X.mono fun x => score_sum i S hv x
end HalfAuction
end

noncomputable section
namespace HalfAuction
open Finset
set_option maxHeartbeats 1200000
open Law
variable {n m : ℕ}

def spend (d : Law (Board n m)) (i : Fin n) (e : Fin m) :=
  d.avg fun x => (x i e : ℝ)

lemma offer_spend (i : Fin n) (S : Lot m) (k : ℕ) (d : Law (Board n m)) (e : Fin m) :
    (offer i S k d).avg (fun z => (z e : ℝ)) =
      if e ∈ S then (k:ℝ) * (∑ j ∈ univ.erase i, spend d j e) + 1 else 0 := by
  let X := joint fun _ : Fin (k+1) => d
  have hm (l : Fin (k+1)) (j : Fin n) :
      X.avg (fun x => (x l j e : ℝ)) = spend d j e :=
    marginal (fun _ => d) l (fun x => (x j e : ℝ))
  rw [offer,avg_bind]
  refine (congrArg (index k).avg (funext ?_)).trans ((index k).avg_const _)
  intro a
  rw [avg_map]
  by_cases he : e ∈ S
  · simp only [raise,he,if_true,Nat.cast_add,Nat.cast_one,Nat.cast_sum]
    rw [Law.add,avg_const,Law.sums]
    simp only [Law.sums]
    change (∑ l ∈ univ.erase a, ∑ j ∈ univ.erase i, X.avg (fun x => (x l j e : ℝ))) + 1 = _
    simp [hm,card_erase_of_mem,mul_sub]
  simp [raise,he]

def response (i : Fin n) {p : Lot m → ℝ} (hp : p ∈ Lottery ℝ (Lot m))
    (t : Law ℕ) (d : Law (Board n m)) : Law (Lot m × Bid m) :=
  (draw hp).bind fun S => t.bind fun k => (offer i S k d).map (fun z => (S,z))

def stage {p : Fin n → Lot m → ℝ} (hp : ∀ i, p i ∈ Lottery ℝ (Lot m))
    (t : Law ℕ) (d : Law (Board n m)) :=
  joint fun i => response i (hp i) t d

def board (x : Fin n → Lot m × Bid m) : Board n m := fun i => (x i).2

def step {p : Fin n → Lot m → ℝ} (hp : ∀ i, p i ∈ Lottery ℝ (Lot m))
    (t : Law ℕ) (d : Law (Board n m)) : Law (Board n m) := (stage hp t d).map board

lemma step_mono {p : Fin n → Lot m → ℝ} (hp : ∀ i, p i ∈ Lottery ℝ (Lot m))
    (t : Law ℕ) {d e : Law (Board n m)} (h : Below d e) :
    Below (step hp t d) (step hp t e) := by
  have aux (i : Fin n) : Below (response i (hp i) t d) (response i (hp i) t e) := by
    intro f hf
    simp only [response,avg_bind,avg_map]
    exact mono _ fun S => mono _ fun k => offer_mono i S k h _ (fun _ _ hz => hf ⟨le_rfl,hz⟩)
  intro f hf
  exact below_joint aux _ (hf.comp (show Monotone (@board n m) from fun _ _ hu j => (hu j).2))

def load (p : Lot m → ℝ) (e : Fin m) := ∑ S, if e ∈ S then p S else 0
def mean (t : Law ℕ) := t.avg fun k => (k:ℝ)

lemma step_spend {p : Fin n → Lot m → ℝ} (hp : ∀ i, p i ∈ Lottery ℝ (Lot m))
    (t : Law ℕ) (d : Law (Board n m)) (i : Fin n) (e : Fin m) :
    spend (step hp t d) i e = load (p i) e *
      (mean t * (∑ j ∈ univ.erase i, spend d j e) + 1) := by
  have ht (C : ℝ) : t.avg (fun k => (k:ℝ)*C + 1) = mean t*C + 1 := by
    rw [Law.add,avg_const]
    simp only [avg,mean,sum_mul,mul_assoc]
  unfold spend step stage
  rw [avg_map]
  change (joint fun l => response l (hp l) t d).avg (fun x => ((x i).2 e : ℝ)) = _
  rw [marginal (fun l => response l (hp l) t d) i (fun x => (x.2 e : ℝ)),response,avg_bind,avg_draw,load,sum_mul]
  apply sum_congr rfl
  intro S _
  simp only [avg_bind,avg_map,offer_spend]
  by_cases he : e ∈ S
  · simp only [he,if_true,ht]; rfl
  simp [he]
end HalfAuction
end

noncomputable section
namespace HalfAuction
open Finset
set_option maxHeartbeats 1200000
open Law
variable {n m : ℕ}

def total (x : Board n m) := ∑ j, ∑ e, (x j e : ℝ)

lemma avg_total (d : Law (Board n m)) :
    d.avg total = ∑ j, ∑ e, spend d j e := by
  unfold total spend
  simp only [Law.sums]

lemma improve {p : Fin n → Lot m → ℝ} (hp : ∀ i, p i ∈ Lottery ℝ (Lot m))
    (t : Law ℕ) (C : Fin n → Fin m → ℝ) (hc : ∀ i e, 0 ≤ C i e)
    (hb : ∀ i e, load (p i) e * (mean t * (∑ j ∈ univ.erase i, C j e) + 1) ≤ C i e)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d : Law (Board n m), Below d (step hp t d) ∧
      (step hp t d).avg total ≤ d.avg total + ε := by
  let D := {r : ℝ | ∃ d : Law (Board n m), Below d (step hp t d) ∧
    (∀ i e, spend d i e ≤ C i e) ∧ d.avg total = r}
  let z : Board n m := fun _ _ => 0
  have h0 : D.Nonempty := by
    refine ⟨_,point z,?_,?_,rfl⟩
    · intro f hf
      rw [avg_point,← avg_const (step _ _ (point z)) (f z)]
      exact mono _ fun x => hf (show z ≤ x from fun _ _ => Nat.zero_le _)
    · simpa [spend,z] using hc
  have hu : BddAbove D := by
    refine ⟨∑ j, ∑ e, C j e,?_⟩
    rintro _ ⟨d,_,hd,rfl⟩
    rw [avg_total]
    exact sum_le_sum fun j _ => sum_le_sum fun e _ => hd j e
  obtain ⟨r,⟨d,hd,hc',rfl⟩,hr⟩ := exists_lt_of_lt_csSup h0
    (show sSup D - ε < sSup D by linarith)
  have hmn : 0 ≤ mean t := by
    simpa [mean] using t.mono (f:=fun _ => 0) (g:=fun k => (k:ℝ)) (fun k => by positivity)
  have hs : (step hp t d).avg total ∈ D := by
    refine ⟨_, step_mono hp t hd,?_,rfl⟩
    intro i e
    have hl : 0 ≤ load (p i) e := by
      exact sum_nonneg fun s _ => by split; exact (hp i).1 _; exact le_rfl
    rw [step_spend]
    refine le_trans ?_ (hb i e)
    apply mul_le_mul_of_nonneg_left _ hl
    exact add_le_add (mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => hc' j e) hmn) le_rfl
  exact ⟨d,hd,by linarith [le_csSup hu hs]⟩
end HalfAuction
end

noncomputable section
namespace HalfAuction
open Finset
set_option maxHeartbeats 1200000
open Law
variable {n m : ℕ}

lemma pay_mono (i : Fin n) (S : Lot m) (z : Bid m) (v : Lot m → ℝ) :
    Monotone fun y => score v S (win i S z y) + total y := by
  intro x y h
  by_cases he : x = y
  · rw [he]
  have H : (∑ j, ∑ e, x j e) < ∑ j, ∑ e, y j e := by
    have hn : ∃ j e, x j e < y j e := by
      by_contra! hn
      exact he (le_antisymm h hn)
    obtain ⟨j,e,hh⟩ := hn
    refine sum_lt_sum (fun l _ => sum_le_sum fun a _ => h l a) ⟨j,mem_univ j,?_⟩
    exact sum_lt_sum (fun a _ => h j a) ⟨e,mem_univ e,hh⟩
  have H' : total x + 1 ≤ total y := by
    unfold total
    exact_mod_cast (Nat.succ_le_of_lt H : (∑ j, ∑ e, x j e) + 1 ≤ ∑ j, ∑ e, y j e)
  simp only [score]
  split_ifs <;> linarith

lemma win_against (i : Fin n) (S : Lot m) (k : ℕ) {d a : Law (Board n m)}
    {v : Lot m → ℝ} (hv : ∀ A B, v (A ∪ B) ≤ v A + v B)
    (ha : Below d a) {ε : ℝ} (hε : a.avg total ≤ d.avg total + ε) :
    rate k - ε ≤ (offer i S k d).avg
      (fun z => a.avg fun y => score v S (win i S z y)) := by
  refine le_trans (sub_le_sub_right (offer_score i S k d hv) _) ?_
  rw [sub_le_iff_le_add,← Law.avg_const (offer i S k d) ε,← Law.add]
  apply mono
  intro z
  have h := ha _ (pay_mono i S z v)
  rw [Law.add,Law.add] at h
  linarith

def outcome (x : Fin n → Lot m × Bid m) : HalfBundleConfig n m :=
  ⟨(fun i => (x i).1, fun i => win i (x i).1 (x i).2 (board x)),
    fun _ => filter_subset _ _, by
      intro i j hij
      apply Finset.disjoint_left.mpr
      intro e he he'
      exact lt_asymm ((mem_filter.mp he).2 j hij.symm) ((mem_filter.mp he').2 i hij)⟩

def requested (i : Fin n) (S : Lot m) (x : HalfBundleConfig n m) : ℝ :=
  if x.val.1 i = S then 1 else 0

def won (v : Lot m → ℝ) (i : Fin n) (S : Lot m) (x : HalfBundleConfig n m) : ℝ :=
  if x.val.1 i = S then score v S (x.val.2 i) else 0

lemma request_prob {p : Fin n → Lot m → ℝ} (hp : ∀ i, p i ∈ Lottery ℝ (Lot m))
    (t : Law ℕ) (d : Law (Board n m)) (i : Fin n) (S : Lot m) :
    ((stage hp t d).map outcome).avg (requested i S) = p i S := by
  have h := marginal (fun l => response l (hp l) t d) i
    (fun x => if x.1 = S then (1:ℝ) else 0)
  refine h.trans ?_
  simp only [response,avg_bind,avg_draw,avg_map,avg_const]
  rw [sum_eq_single S]
  · simp
  · intro B _ hn
    simp [hn]
  simp
end HalfAuction
end

noncomputable section
namespace HalfAuction
open Finset
set_option maxHeartbeats 1200000
open Law
variable {n m : ℕ}

lemma against_update (x : Fin n → Lot m × Bid m) (i : Fin n) (B : Lot m × Bid m)
    (v : Lot m → ℝ) (S : Lot m) :
    won v i S (outcome (Function.update x i B)) =
      if B.1 = S then score v S (win i B.1 B.2 (board x)) else 0 := by
  have he : win i B.1 B.2 (board (Function.update x i B)) = win i B.1 B.2 (board x) := by
    unfold win
    apply Finset.filter_congr
    intro a _
    refine forall_congr' fun l => forall_congr' fun hli => ?_
    simp [board,hli]
  simp only [won,outcome,Function.update_self,he]

lemma win_prob {p : Fin n → Lot m → ℝ} (hp : ∀ i, p i ∈ Lottery ℝ (Lot m))
    (t : Law ℕ) (d : Law (Board n m)) (i : Fin n) (S : Lot m)
    {v : Lot m → ℝ} (hv : ∀ A B, v (A ∪ B) ≤ v A + v B)
    (h : Below d (step hp t d)) {ε : ℝ} (hε : (step hp t d).avg total ≤ d.avg total + ε) :
    (t.avg rate - ε) * p i S ≤ ((stage hp t d).map outcome).avg (won v i S) := by
  rw [avg_map,stage,resample _ i]
  simp only [against_update]
  rw [Law.comm]
  simp only [response,avg_bind,avg_draw,avg_map]
  rw [sum_eq_single S]
  · simp only [if_true]
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ ((hp i).1 S)
    rw [sub_eq_add_neg,← avg_const t (-ε),← Law.add]
    apply mono
    intro k
    rw [← sub_eq_add_neg]
    exact win_against i S k hv h hε
  · intro B _ hb
    simp [hb]
  simp
end HalfAuction
end

noncomputable section
namespace HalfAuction
open Finset
set_option maxHeartbeats 1200000
open Law
variable {n m : ℕ}

lemma to_weights {X : Type} [Fintype X] (d : Law X) :
    ∃ q ∈ Lottery ℝ X, ∀ f : X → ℝ, (∑ a, q a * f a) = d.avg f := by
  classical
  let q := fun a => ∑ w, if d.val w = a then d.q w else 0
  refine ⟨q,⟨fun a => ?_,?_⟩,?_⟩
  · exact sum_nonneg fun w _ => by split; exact d.nn _; exact le_rfl
  · unfold q
    rw [sum_comm]
    simp [d.mass]
  · intro f
    unfold q
    simp only [sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp [avg]

lemma close_law {X : Type} [Fintype X] {J : Type}
    (f g : J → X → ℝ) (b : J → ℝ) (hb : ∀ j, 0 ≤ b j)
    (c : ℝ) (h : ∀ a < c, ∃ d : Law X, ∀ j, d.avg (f j) = b j ∧ a * b j ≤ d.avg (g j)) :
    ∃ q ∈ Lottery ℝ X, ∀ j, (∑ x, q x * f j x) = b j ∧ c * b j ≤ ∑ x, q x * g j x := by
  let K (a : Set.Iio c) := {q : X → ℝ | ∀ j,
    (∑ x, q x * f j x) = b j ∧ (a:ℝ) * b j ≤ ∑ x, q x * g j x}
  have hk (a : Set.Iio c) : IsClosed (K a) := by
    unfold K
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro j
    have hc (u : X → ℝ) : Continuous (fun q : X → ℝ => ∑ x, q x * u x) := by fun_prop
    exact (isClosed_eq (hc (f j)) continuous_const).inter
      (isClosed_le continuous_const (hc (g j)))
  have he (s : Finset (Set.Iio c)) :
      (stdSimplex ℝ X ∩ ⋂ a ∈ s, K a).Nonempty := by
    obtain ⟨a,ha⟩ : ∃ a : Set.Iio c, ∀ x ∈ s, x ≤ a := by
      by_cases hs : s.Nonempty
      · exact ⟨s.max' hs,fun x hx => le_max' _ _ hx⟩
      · exact ⟨⟨c-1,show c-1 < c by linarith⟩,fun x hx => (hs ⟨x,hx⟩).elim⟩
    obtain ⟨d,hd⟩ := h a a.property
    obtain ⟨q,hq,hf⟩ := to_weights d
    refine ⟨q,hq,Set.mem_iInter₂.mpr fun x hx j => ?_⟩
    rw [hf,hf]
    exact ⟨(hd j).1,(mul_le_mul_of_nonneg_right (show (x:ℝ) ≤ a from ha x hx) (hb j)).trans (hd j).2⟩
  obtain ⟨q,hq,ha⟩ := (isCompact_stdSimplex ℝ X).inter_iInter_nonempty K hk he
  have h' := Set.mem_iInter.mp ha
  refine ⟨q,hq,fun j => ⟨(h' ⟨c-1,by show c-1 < c; linarith⟩ j).1,?_⟩⟩
  have H : c ∈ closure (Set.Iio c) := by simp
  have hh : closure (Set.Iio c) ⊆ {r | r * b j ≤ ∑ x, q x * g j x} :=
    closure_minimal (fun x hx => (h' ⟨x,hx⟩ j).2) (isClosed_le (by fun_prop) continuous_const)
  exact hh H
end HalfAuction
end

noncomputable section
namespace HalfAuction
open Finset
set_option maxHeartbeats 1200000
open Law
variable {n m : ℕ}

lemma config_law {p v : Fin n → Lot m → ℝ} (hp : ∀ i, p i ∈ Lottery ℝ (Lot m))
    {c : ℝ} (h : ∀ a < c, ∃ d : Law (HalfBundleConfig n m), ∀ i S,
      d.avg (requested i S) = p i S ∧ a * p i S ≤ d.avg (won (v i) i S)) :
    half_bundle_lottery v p c := by
  obtain ⟨q,hq,hq'⟩ := close_law
    (fun j : Fin n × Lot m => requested j.1 j.2)
    (fun j => won (v j.1) j.1 j.2)
    (fun j => p j.1 j.2)
    (fun j => (hp j.1).1 j.2) c
    (fun a ha => by obtain ⟨d,hd⟩ := h a ha; exact ⟨d,fun j => hd j.1 j.2⟩)
  refine ⟨HalfBundleConfig n m,inferInstance,q,(fun x => x.val.1),(fun x => x.val.2),
    hq,fun x => x.property.1,fun x => x.property.2, fun i S => ?_⟩
  refine ⟨?_,?_⟩
  · simpa [requested,mul_ite] using (hq' (i,S)).1
  · refine (hq' (i,S)).2.trans_eq ?_
    apply sum_congr rfl
    intro x _
    by_cases he : x.val.1 i = S
    · simp [won,he,score,mul_ite]
    simp [won,he]

def blend (k l : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) : Law ℕ where
  Ω := Bool
  ft := inferInstance
  val w := if w then l else k
  q w := if w then r else 1-r
  nn w := by cases w <;> simp <;> linarith
  mass := by simp [Fintype.sum_bool]

lemma avg_blend (k l : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (f : ℕ → ℝ) :
    (blend k l r hr hr').avg f = (1-r)*f k + r*f l := by
  change (∑ w : Bool, (if w then r else 1-r) * f (if w then l else k)) = _
  simp [Fintype.sum_bool,add_comm]

def thin (t : Law ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : Law ℕ :=
  t.bind fun k => blend 0 k r hr hr'

lemma avg_thin (t : Law ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (f : ℕ → ℝ) (hf : f 0 = 0) :
    (thin t hr hr').avg f = r * t.avg f := by
  simp only [thin,avg_bind,avg_blend,hf,mul_zero,zero_add,Law.smul]
end HalfAuction
end

noncomputable section
namespace HalfAuction
open Finset
set_option maxHeartbeats 1200000
open Law
variable {n m : ℕ}

def useShare (t b : ℝ) : ℝ := t*b/(1+t*b)

lemma share_lt {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i) {t : ℝ} (ht : 0 ≤ t)
    (hs : (∑ i, useShare t (b i)) ≤ 1) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    (∑ i, useShare (r*t) (b i)) < 1 := by
  by_cases he : ∃ i, 0 < t * b i
  · obtain ⟨i,hi⟩ := he
    refine lt_of_lt_of_le (sum_lt_sum ?_ ⟨i,mem_univ i,?_⟩) hs
    · intro j _
      have hj := hb j
      unfold useShare
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hr'.le) (mul_nonneg ht hj)]
    · have hj := hb i
      unfold useShare
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos (sub_pos.mpr hr') hi]
  push Not at he
  have he' (j) : t * b j = 0 := le_antisymm (he _) (mul_nonneg ht (hb _))
  simp [useShare,mul_assoc,he']

lemma prices {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i) {t : ℝ} (ht : 0 ≤ t)
    (h : (∑ i, useShare t (b i)) < 1) :
    ∃ C : Fin n → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ i, b i * (t * (∑ j ∈ univ.erase i, C j) + 1) = C i := by
  let D := 1 - ∑ i, useShare t (b i)
  have hd : 0 < D := sub_pos.mpr h
  let C i := (b i / (1+t*b i)) / D
  have hC (i) : t * C i = useShare t (b i) / D := by
    unfold C useShare
    rw [← mul_div_assoc,← mul_div_assoc]
  have hsum : t * (∑ i, C i) + 1 = 1/D := by
    rw [mul_sum]
    simp only [hC,← Finset.sum_div]
    field_simp
    unfold D
    ring
  refine ⟨C,fun i => by have := hb i; unfold C; positivity,?_⟩
  intro i
  rw [← add_sum_erase _ C (mem_univ i)] at hsum
  rw [show t * (∑ j ∈ univ.erase i, C j) + 1 = 1/D - t*C i by linarith]
  have := hb i
  unfold C
  field_simp
  ring
end HalfAuction
end

noncomputable section
namespace HalfAuction
open Finset
set_option maxHeartbeats 1200000
open Law
variable {n m : ℕ}

lemma master {p v : Fin n → Lot m → ℝ}
    (hv : ∀ i A B, v i (A ∪ B) ≤ v i A + v i B)
    (hp : ∀ i, p i ∈ Lottery ℝ (Lot m)) (t : Law ℕ)
    (hs : ∀ e, (∑ i, useShare (mean t) (load (p i) e)) ≤ 1) :
    half_bundle_lottery v p (t.avg rate) := by
  have ht : 0 ≤ mean t := by
    simpa [mean] using t.mono (f:=fun _ => 0) (g:=fun k => (k:ℝ)) (fun k => by positivity)
  have hr : t.avg rate ≤ 1 := by
    refine (t.mono (g:=fun _ => 1) ?_).trans_eq (t.avg_const _)
    intro k
    unfold rate
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hl (i : Fin n) (e : Fin m) : 0 ≤ load (p i) e :=
    sum_nonneg fun s _ => by split; exact (hp i).1 _; exact le_rfl
  apply config_law hp
  intro a ha
  obtain ⟨r,hr0,hr1,ha'⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ a < r * t.avg rate := by
    let r := max 0 (1-(t.avg rate-a)/2)
    have h1 : r < 1 := max_lt (by norm_num) (by linarith)
    refine ⟨r,le_max_left _ _,h1,?_⟩
    have h2 : 1-(t.avg rate-a)/2 ≤ r := le_max_right _ _
    nlinarith
  let u := thin t hr0 hr1.le
  have hu : mean u = r * mean t := avg_thin t hr0 hr1.le (fun k => (k:ℝ)) (by simp)
  have hu' : u.avg rate = r * t.avg rate := avg_thin t hr0 hr1.le rate (by simp [rate])
  have hc (e : Fin m) : ∃ C : Fin n → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ i, load (p i) e * (mean u * (∑ j ∈ univ.erase i, C j) + 1) = C i := by
    rw [hu]
    exact prices (fun i => hl i e) (mul_nonneg hr0 ht)
      (share_lt (fun i => hl i e) ht (hs e) hr0 hr1)
  choose C hC hC' using hc
  obtain ⟨d,hd,hε⟩ := improve hp u (fun i e => C e i) (fun i e => hC e i)
    (fun i e => (hC' e i).le) (sub_pos.mpr (show a < u.avg rate by rwa [hu']))
  refine ⟨(stage hp u d).map outcome,fun i S => ⟨request_prob hp u d i S,?_⟩⟩
  simpa only [sub_sub_cancel] using win_prob hp u d i S (hv i) hd hε
end HalfAuction
end

set_option maxHeartbeats 1200000

theorem half_bundle_lottery_of_local_load
    {n m : ℕ} {v p : Fin n → Finset (Fin m) → ℝ}
    (hv : ∀ i A B, v i (A ∪ B) ≤ v i A + v i B)
    (hp : ∀ i, p i ∈ Lottery ℝ (Finset (Fin m)))
    (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : ∀ e : Fin m, (∑ i, let x := ((k:ℝ)+r) *
        (∑ S : Finset (Fin m), if e ∈ S then p i S else 0)
      x / (1+x)) ≤ 1) :
    half_bundle_lottery v p ((1-r) * ((k:ℝ)/(k+1:ℝ)) + r * (((k:ℝ)+1)/(k+2:ℝ))) := by
  let t := HalfAuction.blend k (k+1) r hr hr'
  have hmean : HalfAuction.mean t = (k:ℝ)+r := by
    rw [HalfAuction.mean,HalfAuction.avg_blend]
    push_cast
    ring
  have hr' : t.avg HalfAuction.rate =
      (1-r) * ((k:ℝ)/(k+1:ℝ)) + r * (((k:ℝ)+1)/(k+2:ℝ)) := by
    rw [HalfAuction.avg_blend]
    unfold HalfAuction.rate
    push_cast
    rw [add_assoc,show (1:ℝ)+1=2 by norm_num]
  rw [← hr']
  apply HalfAuction.master hv hp
  rw [hmean]
  exact hs
