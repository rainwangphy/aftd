import AFTD.Prelude

/-!
# condorcet_rank_arc_disagreement

Topic: social_choice   Node: 382f7f154dbc

Provenance: helper lemma. OP-4157, IN-2651. Four-seat opposition as in https://hexagonmath.org/pdf/2611.00898v1 and the lottery approach in https://arxiv.org/abs/2506.22133. See state/campaigns/condorcet_four_tools/arc_boundary.md.

In the weighted four-child recursion with classes of masses l−x, x, x, where .64 ≤ l ≤ 1 and 0 ≤ x ≤ 1−l, assume nonnegative masses and transition weights. Every class-two point has far class-three mass at least .57(1−l)−x. If each specified pivotal configuration has transition weight at least half, the disagreement at every step is at least the minimum of its initial value and 1/25000.
-/

open Finset
namespace ArcPivot
noncomputable section
open scoped Classical
set_option maxHeartbeats 1500000

abbrev Slot := Fin 4
variable {α : Type} [Fintype α]

def flag (c : α → ℕ) (far : α → α → Bool) (i j : Slot) (z : α) (k : Slot) (y : α) : Prop :=
  if k=i then y=z else if k=j then far z y=true else c y=0

def event (c : α → ℕ) (far : α → α → Bool) (i j : Slot) (z : α) (a : Slot → α) : Prop :=
  c z = (if i=j then 1 else 2) ∧ ∀ k, flag c far i j z k (a k)

def portion (p : α → ℝ) (a : Slot → α) := ∏ k, p (a k)
def mass (p : α → ℝ) (f : α → Prop) := ∑ x, if f x then p x else 0
def piece (c : α → ℕ) (far : α → α → Bool) (p : α → ℝ) (i j : Slot) (z : α) (a : Slot → α) :=
  if event c far i j z a then portion p a else 0

variable {c : α → ℕ} {far : α → α → Bool}
    {p : α → ℝ} {i j k l : Slot} {z w : α} {a : Slot → α}

lemma event_class (fit : ∀ z y, far z y=true → c y=3)
    (e : event c far i j z a) (k : Slot) :
    c (a k) = if k=i then if i=j then 1 else 2 else if k=j then 3 else 0 := by
  have f := e.2 k
  unfold flag at f
  split at f
  next h => rw [if_pos h,f,e.1]
  next h =>
    rw [if_neg h]
    split at f
    next r => rw [if_pos r,fit _ _ f]
    next r => rw [if_neg r,f]

lemma unique (fit : ∀ z y, far z y=true → c y=3)
    (e : event c far i j z a) (f : event c far k l w a) :
    i=k ∧ j=l ∧ z=w := by
  have b := (event_class fit e i).symm.trans (event_class fit f i)
  rw [if_pos rfl] at b
  have ik : i=k := by
    by_contra ne
    rw [if_neg ne] at b
    split_ifs at b <;> contradiction
  subst k
  have jl : j=l := by
    have d := (event_class fit e j).symm.trans (event_class fit f j)
    by_cases r : i=j
    · subst j
      simp only [↓reduceIte] at b
      by_contra u
      simp [u] at b
    rw [if_neg (Ne.symm r), if_pos rfl, if_neg (Ne.symm r)] at d
    by_contra u
    simp [u] at d
  have a1 : a i = z := by simpa [flag] using e.2 i
  have a2 : a i = w := by simpa [flag] using f.2 i
  exact ⟨rfl,jl,a1.symm.trans a2⟩

lemma at_most_one (fit : ∀ z y, far z y=true → c y=3) (hp : ∀ z, 0≤p z)
    (r : ℝ) (rp : 0≤r) (eligible : ∀ i j z, event c far i j z a → 1/2 ≤ r) :
    (∑ i, ∑ j, ∑ z, piece c far p i j z a) ≤ 2*(portion p a*r) := by
  have pos : 0≤portion p a := prod_nonneg fun k _ => hp (a k)
  by_cases some : ∃ i j z, event c far i j z a
  · obtain ⟨i,j,z,e⟩ := some
    rw [sum_eq_single i, sum_eq_single j, sum_eq_single z]
    · rw [piece,if_pos e]
      linarith only [mul_le_mul_of_nonneg_left (eligible i j z e) pos]
    · exact fun w _ ne => if_neg (fun f => ne (unique fit f e).2.2)
    · simp
    · exact fun l _ ne => sum_eq_zero fun w _ => if_neg (fun f => ne (unique fit f e).2.1)
    · simp
    · exact fun k _ ne => sum_eq_zero fun l _ => sum_eq_zero fun w _ =>
        if_neg (fun f => ne (unique fit f e).1)
    · simp
  push Not at some
  simp only [piece,some,if_false,sum_const_zero]
  exact mul_nonneg (by norm_num) (mul_nonneg pos rp)

lemma product_four (i j : Slot) (u v b : ℝ) :
    (∏ k : Slot, if k=i then u else if k=j then v else b) =
    u * (if i=j then b else v) * b^2 := by
  fin_cases i <;> fin_cases j <;> simp +decide [Fin.prod_univ_succ] <;> ring

lemma factor (p : α → ℝ) (c : α → ℕ) (far : α → α → Bool) (i j : Slot) (z : α) :
    let b := mass p (fun y => c y=0)
    let v := mass p (fun y => far z y=true)
    ∑ a, piece c far p i j z a =
      if c z = (if i=j then 1 else 2) then p z * (if i=j then b else v) * b^2 else 0 := by
  intro b v
  by_cases hz : c z = (if i=j then 1 else 2)
  · rw [if_pos hz,← product_four i j (p z) v b]
    have f : ∀ k, (∑ y, if flag c far i j z k y then p y else 0) =
        if k=i then p z else if k=j then v else b := by
      intro k
      by_cases e : k=i
      · simp [flag,e]
      by_cases d : k=j
      · simp [flag,d,show j≠i by exact d ▸ e,v,mass]; exact sum_congr rfl fun y _ => by split_ifs <;> rfl
      simp [flag,e,d,b,mass]; exact sum_congr rfl fun y _ => by split_ifs <;> rfl
    simp_rw [← f]
    rw [Fintype.prod_sum (fun k y => if flag c far i j z k y then p y else 0)]
    apply sum_congr rfl
    intro a _
    simp [piece,event,portion,hz,Fintype.prod_ite_zero]
  simp [piece,event,hz]

lemma lower (p : α → ℝ) (hp : ∀ z, 0≤p z)
    (c : α → ℕ) (far : α → α → Bool) (fit : ∀ z y, far z y=true → c y=3)
    (r : (Slot → α) → ℝ) (rp : ∀ a, 0≤r a)
    (eligible : ∀ a i j z, event c far i j z a → 1/2 ≤ r a)
    (x b d : ℝ)
    (h0 : mass p (fun y => c y=0) = b)
    (h1 : mass p (fun y => c y=1) = x)
    (h2 : mass p (fun y => c y=2) = x)
    (h3 : ∀ z, c z=2 → d ≤ mass p (fun y => far z y=true)) :
    2*x*b^2*(b+3*d) ≤ ∑ a, portion p a*r a := by
  have le := sum_le_sum (s:=univ) (fun a _ => at_most_one fit hp (r a) (rp a) (eligible a))
  rw [← mul_sum,sum_comm] at le
  have tab (i j : Slot) : x*(if i=j then b else d)*b^2 ≤ ∑ z, ∑ a, piece c far p i j z a := by
    have eq : x = mass p (fun y => c y=(if i=j then 1 else 2)) := by
      split <;> first | exact h1.symm | exact h2.symm
    rw [eq,mass,sum_mul,sum_mul]
    apply sum_le_sum
    intro z _
    rw [factor]
    rw [h0]
    by_cases t : c z = (if i=j then 1 else 2)
    · rw [if_pos t,if_pos t]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (hp z)
      split
      · exact le_rfl
      next u =>
        rw [if_neg u] at t
        exact h3 z t
    rw [if_neg t,if_neg t,zero_mul,zero_mul]
  have row (i : Slot) : x*(b+3*d)*b^2 ≤ ∑ a, ∑ j, ∑ z, piece c far p i j z a := by
    rw [sum_comm]
    refine le_trans (b:=∑ j : Slot, x*(if i=j then b else d)*b^2) ?_ (sum_le_sum fun j _ => ?_)
    · show x*(b+3*d)*b^2 ≤ ∑ j : Slot, x*(if i=j then b else d)*b^2
      rw [← sum_mul,← mul_sum]
      rw [show (∑ j : Slot, if i=j then b else d) = b+3*d from by
        fin_cases i <;> simp +decide [Fin.sum_univ_succ] <;> ring]
    · rw [sum_comm]
      exact tab i j
  have t := (sum_le_sum (s:=univ) fun i _ => row i).trans le
  rw [sum_const,nsmul_eq_mul] at t
  norm_num [Slot] at t
  linarith only [t]

lemma numeric {x y l d : ℝ} (x0 : 0 ≤ x) (xl : x≤1-l)
    (lo : 64/100 ≤ l) (hi : l≤1)
    (d0 : 0 ≤ d) (ds : 57/100*(1-l)-x ≤ d)
    (b : 2*x*(l-x)^2*((l-x)+3*d) ≤ y) :
    min x (1/25000) ≤ y := by
  have a : 28/100 ≤ l-x := by linarith only [xl,lo]
  rcases le_total x (1/1000) with u|u
  · have g : 639/1000 ≤ l-x := by linarith only [lo,u]
    have s : 17/10-71/100*(l-x) ≤ (l-x)+3*d := by linarith only [u,ds]
    have c : 1 ≤ 2*(l-x)^2*(17/10-71/100*(l-x)) := by
      have z : 0 ≤ ((l-x)-639/1000) *
          (2*((l-x)+639/1000)*(17/10-71/100*(l-x))-2*71/100*(639/1000)^2) := by
        apply mul_nonneg (sub_nonneg.mpr g)
        linarith only [mul_le_mul (show (1:ℝ) ≤ (l-x)+639/1000 by linarith only [g])
          (show (99:ℝ)/100 ≤ 17/10-71/100*(l-x) by linarith only [hi,x0])
          (by norm_num) (by linarith only [g])]
      linarith only [z]
    apply le_trans (min_le_left _ _)
    linarith only [b,mul_le_mul_of_nonneg_left c x0,
      mul_le_mul_of_nonneg_left s (show 0≤2*x*(l-x)^2 by positivity)]
  apply le_trans (min_le_right _ _)
  have h := mul_le_mul (mul_le_mul u (pow_le_pow_left₀ (by norm_num) a 2)
      (by norm_num) x0) (show 28/100 ≤ l-x+3*d by linarith only [d0,a]) (by norm_num)
      (mul_nonneg x0 (sq_nonneg _))
  linarith only [b,h]
end
end ArcPivot

open scoped Classical
set_option maxHeartbeats 1500000

theorem condorcet_rank_arc_disagreement {α : Type} [Fintype α]
    (c : α → ℕ) (far : α → α → Bool)
    (fit : ∀ z y, far z y=true → c y=3)
    (l : ℝ) (lo : 64/100 ≤ l) (hi : l≤1)
    (x : ℕ → ℝ) (p : ℕ → α → ℝ) (r : ℕ → (Fin 4 → α) → ℝ)
    (hp : ∀ t z, 0≤p t z) (hr : ∀ t a, 0≤r t a)
    (hl : ∀ t, 0≤x t ∧ x t≤1-l)
    (h0 : ∀ t, ArcPivot.mass (p t) (fun y => c y=0) = l-x t)
    (h1 : ∀ t, ArcPivot.mass (p t) (fun y => c y=1) = x t)
    (h2 : ∀ t, ArcPivot.mass (p t) (fun y => c y=2) = x t)
    (h3 : ∀ t z, c z=2 → 57/100*(1-l)-x t ≤
      ArcPivot.mass (p t) (fun y => far z y=true))
    (eligible : ∀ t a i j z, ArcPivot.event c far i j z a → 1/2 ≤ r t a)
    (step : ∀ t, x (t+1) = ∑ a : Fin 4 → α, (∏ k, p t (a k))*r t a) :
    ∀ t, min (x 0) (1/25000) ≤ x t := by
  intro t
  induction t with
  | zero => exact min_le_left _ _
  | succ t ih =>
    have u := (hl t).1
    have v := (hl t).2
    let d := max 0 (57/100*(1-l)-x t)
    have g : ∀ z, c z=2 → d ≤ ArcPivot.mass (p t) (fun y => far z y=true) := by
      intro z hz
      exact max_le (sum_nonneg fun y _ => by split; exact hp t y; exact le_rfl) (h3 t z hz)
    have h := ArcPivot.lower (p t) (hp t) c far fit (r t) (hr t) (eligible t) (x t) (l-x t)
      d (h0 t) (h1 t) (h2 t) g
    rw [step]
    exact (le_min ih (min_le_right _ _)).trans
      (ArcPivot.numeric u v lo hi (le_max_left _ _) (le_max_right _ _) h)
