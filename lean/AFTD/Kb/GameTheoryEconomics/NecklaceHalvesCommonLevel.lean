import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NecklaceHalvesTreeRealize

/-!
# necklace_halves_common_level

Topic: fair_division   Node: 73c841872fa3

Provenance: helper lemma. OP-3243, arXiv:2612.09956 §6.1. For one color, elementary parity induction for every power of two. The paper handles two and three recipients and reports four.

Given any list over a finite type, carrying nonnegative real values, whose length is m times 2^a with m positive, one may repeatedly rotate and divide into two equal-length lists to depth a so that every leaf of size m admits the same real level between its sum after deleting at most one element and its full sum.
-/

namespace NecklaceHalves
variable {α : Type}
def Near (l r : List α) : Prop :=
  l = r ∨ ∃ (i j : ℕ) (x y : α) (u : List α), l.rotate i = x::u ∧ r.rotate j = y::u

def win (h : ℕ) (l : List α) (i : ℕ) := (l.rotate i).take h
variable {l r : List α} {h : ℕ}

lemma win_len (hl : l.length = h+h) (i : ℕ) : (win h l i).length = h := by
  simp only [win, List.length_take, List.length_rotate, hl]
  omega

lemma win_join (hl : l.length = h+h) (i : ℕ) : win h l i ++ win h l (i+h) = l.rotate i := by
  have len : (l.rotate i).length = h+h := (List.length_rotate l i).trans hl
  have hd : ((l.rotate i).drop h).length = h := by rw [List.length_drop, len]; omega
  unfold win
  rw [← List.rotate_rotate l i h,
    List.rotate_eq_drop_append_take (l := l.rotate i) (n := h) (by omega),
    List.take_left' hd, List.take_append_drop]

lemma win_period (hl : l.length = h+h) (i : ℕ) : win h l (i+h+h) = win h l i := by
  unfold win
  rw [Nat.add_assoc i h h, ← hl, Nat.add_comm i l.length, ← List.rotate_rotate,
    List.rotate_length]

lemma win_step (hl : l.length = h+h) (hh : 0<h) (i : ℕ) :
    Near (win h l i) (win h l (i+1)) := by
  have ne (j : ℕ) : win h l j ≠ [] := by
    intro e
    have t := win_len hl j
    rw [e, List.length_nil] at t
    omega
  obtain ⟨x, a, hx⟩ := List.exists_cons_of_ne_nil (ne i)
  obtain ⟨y, b, hy⟩ := List.exists_cons_of_ne_nil (ne (i+h))
  have ha : h = a.length + 1 := by
    have t := win_len hl i
    rw [hx, List.length_cons] at t
    exact t.symm
  have next : win h l (i+1) = a ++ [y] := by
    unfold win
    rw [← List.rotate_rotate l i 1, ← win_join hl i, hx, hy, List.cons_append,
      List.rotate_cons_succ, List.rotate_zero, List.append_assoc, ha,
      List.take_length_add_append]
    simp
  exact .inr ⟨0, a.length, x, y, a, by simp [hx], by simp [next]⟩

lemma win_near (x y : α) (u : List α) (hl : (x::u).length = h+h) (i : ℕ) :
    Near (win h (x::u) i) (win h (y::u) i) := by
  have aligned (j : ℕ) : ∃ a b : List α,
      (x::u).rotate j = a ++ x::b ∧ (y::u).rotate j = a ++ y::b := by
    induction j with
    | zero => exact ⟨[], u, by simp⟩
    | succ j ih =>
      obtain ⟨a, b, e, f⟩ := ih
      rw [← List.rotate_rotate (x::u) j 1, ← List.rotate_rotate (y::u) j 1, e, f]
      cases a with
      | nil => exact ⟨b, [], by simp⟩
      | cons z a => exact ⟨a, b ++ [z], by simp⟩
  obtain ⟨a, b, e, f⟩ := aligned i
  unfold win
  rw [e, f]
  by_cases ha : h ≤ a.length
  · exact .inl (by rw [List.take_append_of_le_length ha,
      List.take_append_of_le_length ha])
  obtain ⟨d, hd⟩ : ∃ d, h = a.length + (d+1) := ⟨h - a.length - 1, by omega⟩
  rw [hd]
  exact .inr ⟨a.length, a.length, x, y, b.take d ++ a, by
    simp only [List.take_length_add_append, List.take_succ_cons,
      List.rotate_append_length_eq, List.cons_append], by
    simp only [List.take_length_add_append, List.take_succ_cons,
      List.rotate_append_length_eq, List.cons_append]⟩

lemma win_square (x y : α) (u : List α) (hl : (x::u).length = h+h) (hh : 0<h) (i : ℕ) (hi : i<h) :
    Near (win h (x::u) i) (win h (y::u) (i+1)) ∧
    Near (win h (y::u) i) (win h (x::u) (i+1)) := by
  have hy : (y::u).length = h+h := hl
  have away (z : α) : win h (z::u) (i+1) = (u.drop i).take h := by
    have len : u.length + 1 = h+h := hl
    unfold win
    rw [List.rotate_cons_succ,
      List.rotate_eq_drop_append_take (l := u ++ [z]) (n := i) (by simp <;> omega),
      List.take_append_of_le_length (l₁ := (u ++ [z]).drop i) (i := h)
        (by simp <;> omega),
      List.drop_append_of_le_length (l₁ := u) (i := i) (by omega),
      List.take_append_of_le_length (l₁ := u.drop i) (i := h)
        (by simp <;> omega)]
  constructor
  · rw [away y, ← away x]
    exact win_step hl hh i
  · rw [away x, ← away y]
    exact win_step hy hh i

end NecklaceHalves

namespace NecklaceHalves
open Finset

inductive Sign where
  | neg | mid | pos
  deriving DecidableEq
open Sign
instance : Fintype Sign := ⟨{neg,mid,pos},by intro s; cases s <;> simp⟩
abbrev Pair := Sign × Sign

def Close (x y : Sign) := x = y ∨ x = mid ∨ y = mid
instance (x y) : Decidable (Close x y) := by unfold Close; infer_instance
lemma Close.symm {x y} (h : Close x y) : Close y x := by
  rcases h with rfl|h|h
  · exact Or.inl rfl
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)
@[simp] lemma Close.self (x) : Close x x := Or.inl rfl

def Edge (u v : Pair) := Close u.1 v.1 ∧ Close u.2 v.2
instance (u v) : Decidable (Edge u v) := by unfold Edge; infer_instance
def val (x : Sign) : ℤ := if x = pos then 1 else 0
def step (u v : Pair) : ℤ :=
  if u.2 = neg ∨ v.2 = neg then 0 else val v.1 - val u.1
def tip (u : Pair) : ℤ := if u = (pos,pos) then 1 else 0
def live (u : Pair) : Prop := u ≠ (mid,mid)
instance (u) : Decidable (live u) := by unfold live; infer_instance

lemma turn_step : ∀ u v : Pair, live u → live v → Edge u v →
    step u v + step u.swap v.swap = tip v - tip u := by
  decide +kernel

def pot (u : Pair) : ℤ := if u = (mid,pos) then -1 else 0

lemma step_nonneg : ∀ u v : Pair, live u → live v → Edge u v →
    u.1 ≠ neg → v.1 ≠ neg → step u v = pot v - pot u := by
  decide +kernel

lemma step_nonpos (u v : Pair) (hu : u.1 ≠ pos) (hv : v.1 ≠ pos) :
    step u v = 0 := by simp [step,val,hu,hv]

lemma side : ∀ x y a b : Sign,
    Close x y → Close a b → Close x a → Close y b → Close x b → Close a y →
    (x ≠ neg ∧ y ≠ neg ∧ a ≠ neg ∧ b ≠ neg) ∨
    (x ≠ pos ∧ y ≠ pos ∧ a ≠ pos ∧ b ≠ pos) := by
  decide +kernel

lemma square_step (u v w z : Pair) (a : live u) (b : live v)
    (c : live w) (d : live z) (e : Edge u v) (f : Edge w z) (g : Edge u w)
    (h : Edge v z) (i : Close u.1 z.1) (j : Close w.1 v.1) :
    step u v + step v z = step u w + step w z := by
  rcases side _ _ _ _ e.1 f.1 g.1 h.1 i j with ⟨A,B,C,D⟩|⟨A,B,C,D⟩
  · rw [step_nonneg u v a b e A B, step_nonneg v z b d h B D,
      step_nonneg u w a c g A C, step_nonneg w z c d f C D]
    omega
  · rw [step_nonpos u v A B, step_nonpos v z B D,
      step_nonpos u w A C, step_nonpos w z C D]

def walk (h : ℕ) (p : ℕ → Pair) : ℤ :=
  ∑ i ∈ range h, step (p i) (p (i+1))

open scoped Classical
noncomputable def signal (h : ℕ) (p : ℕ → Pair) : Sign :=
  if ∃ i < h, ¬ live (p i) then mid
  else if (walk h p + tip (p 0)) % 2 = 0 then neg else pos

def TurnPath (h : ℕ) (p : ℕ → Pair) : Prop :=
  (∀ i, p (i+h) = (p i).swap) ∧ ∀ i, Edge (p i) (p (i+1))

lemma live_all {h : ℕ} {p : ℕ → Pair} (path : TurnPath h p) (hh : 0 < h)
    (none : ¬∃ i < h, ¬ live (p i)) : ∀ i ≤ h, live (p i) := by
  intro i hi
  rcases hi.eq_or_lt with rfl|hlt
  · have h₀ : live (p 0) := by exact not_not.mp fun k => none ⟨0, by omega,k⟩
    have e := path.1 0
    simp only [zero_add] at e
    rw [e]
    simpa [live,Prod.ext_iff, and_comm] using h₀
  · exact not_not.mp fun k => none ⟨i,hlt,k⟩

lemma compare {h : ℕ} {p r : ℕ → Pair} (hh : 0 < h)
    (hp : TurnPath h p) (hr : TurnPath h r)
    (s : ∀ i ≤ h, Edge (p i) (r i))
    (d : ∀ i < h, Close (p i).1 (r (i+1)).1 ∧ Close (r i).1 (p (i+1)).1) :
    Close (signal h p) (signal h r) := by
  by_cases a : ∃ i < h, ¬ live (p i)
  · exact Or.inr (Or.inl (if_pos a))
  by_cases b : ∃ i < h, ¬ live (r i)
  · exact Or.inr (Or.inr (if_pos b))
  have l := live_all hp hh a
  have k := live_all hr hh b
  have y : walk h p - walk h r = step (p 0) (r 0) - step (p h) (r h) := by
    unfold walk
    rw [← sum_sub_distrib, ← sum_range_sub' (fun i => step (p i) (r i)) h]
    apply sum_congr rfl
    intro i hi
    have t := mem_range.mp hi
    have := square_step _ _ _ _ (l i t.le) (l (i+1) t) (k i t.le) (k (i+1) t)
      (hp.2 i) (hr.2 i) (s i t.le) (s (i+1) t) (d i t).1 (d i t).2
    omega
  have z := turn_step _ _ (l 0 hh.le) (k 0 hh.le) (s 0 hh.le)
  rw [← hp.1, ← hr.1, zero_add] at z
  have u : (walk h p + tip (p 0)) % 2 = (walk h r + tip (r 0)) % 2 := by omega
  exact Or.inl (by simp [signal,a,b,u])

lemma shift {h : ℕ} {p : ℕ → Pair} (hh : 0 < h) (hp : TurnPath h p) :
    signal h (fun i => p (i+1)) = signal h p := by
  have last := hp.1 0
  simp only [zero_add] at last
  have fin : live (p h) ↔ live (p 0) := by
    rw [last]; simp [live,Prod.ext_iff,and_comm]
  have ex : (∃ i < h, ¬ live (p (i+1))) ↔ ∃ i < h, ¬ live (p i) := by
    constructor
    · rintro ⟨i,t,l⟩
      by_cases e : i+1 = h
      · rw [e,fin] at l
        exact ⟨0,hh,l⟩
      · exact ⟨i+1,by omega,l⟩
    · rintro ⟨i,t,l⟩
      cases i with
      | zero => exact ⟨h-1,by omega,by rwa [Nat.sub_add_cancel hh,fin]⟩
      | succ i => exact ⟨i,by omega,l⟩
  unfold signal
  simp only [ex]
  split
  · rfl
  next none =>
    have l := live_all hp hh none
    have e := turn_step _ _ (l 0 hh.le) (l 1 hh) (hp.2 0)
    rw [← hp.1, ← hp.1, zero_add, Nat.add_comm 1 h] at e
    have a := sum_range_succ' (fun i => step (p i) (p (i+1))) h
    rw [sum_range_succ] at a
    dsimp at a
    unfold walk
    dsimp
    split <;> split <;> first | rfl | exfalso; omega

lemma fixed {h : ℕ} {p : ℕ → Pair} (hh : 0 < h)
    (s : Sign) (e : ∀ i, p i = (s,s)) : signal h p = s := by
  cases s <;> simp [signal,walk,e,step,tip,live]
  exact ⟨0,hh⟩
end NecklaceHalves

namespace NecklaceHalves
open Sign
open scoped Classical
variable {α : Type}
noncomputable section

def Adj (v : α → ℝ) (m : ℕ) (q r : ℝ) : Prop :=
  ∀ l : List α, l.length ≤ m →
    ¬ (q < (l.map v).sum ∧ (l.map v).sum < r) ∧
    ¬ (r < (l.map v).sum ∧ (l.map v).sum < q)
lemma Adj.self (v : α → ℝ) (m : ℕ) (q : ℝ) : Adj v m q q :=
  fun _ _ => ⟨fun h => (lt_asymm h.1 h.2), fun h => (lt_asymm h.1 h.2)⟩

lemma Near.symm {l r : List α} (hn : Near l r) : Near r l := by
  rcases hn with rfl | ⟨i,j,x,y,u,a,b⟩
  · exact .inl rfl
  · exact .inr ⟨j,i,y,x,u,b,a⟩

lemma align {n : ℕ} {l r : List α} (hn : 0 < n) (h : l.length = n) (e : Near l r) :
    ∃ (i j : ℕ) (x y : α) (u : List α), l.rotate i = x::u ∧ r.rotate j = y::u := by
  rcases e with rfl|e
  · cases l with
    | nil => simp at h; omega
    | cons x u => exact ⟨0,0,x,x,u,by simp⟩
  · exact e

def pair (h : ℕ) (s : List α → Sign) (l : List α) (i : ℕ) : Pair :=
  (s (win h l i), s (win h l (i+h)))

def base (v : α → ℝ) (q : ℝ) (l : List α) : Sign :=
  if Hit v q l then mid else if (l.map v).sum < q then neg else pos

def shade (v : α → ℝ) (m : ℕ) : ℕ → ℝ → List α → Sign
  | 0, q, l => base v q l
  | a+1, q, l => signal (m * 2^a) (pair (m * 2^a) (shade v m a q) l)

variable {v : α → ℝ} {m a : ℕ} {q z : ℝ}

def Secure (v : α → ℝ) (m a : ℕ) : Prop :=
  (∀ (l : List α), l.length = m*2^a → ∀ q i,
    shade v m a q (l.rotate i) = shade v m a q l) ∧
  (∀ (l r : List α), l.length = m*2^a → r.length = m*2^a → Near l r →
    ∀ q z, Adj v m q z → Close (shade v m a q l) (shade v m a z r))

lemma core (hv : ∀ x, 0 ≤ v x) (u : List α) (x : α) (q : ℝ) :
    (base v q (x :: u) = neg → (u.map v).sum < q) ∧
    (base v q (x :: u) = pos → q < (u.map v).sum) := by
  have e : ((x :: u).map v).sum = v x + (u.map v).sum := by simp
  have hx := hv x
  unfold base
  split
  · simp
  next nh =>
    split
    · next h => exact ⟨fun _ => by linarith, fun h' => nomatch h'⟩
    next ge =>
      refine ⟨(fun h' => nomatch h'), fun _ => ?_⟩
      by_contra! h
      exact nh ⟨le_of_not_gt ge,Or.inr ⟨x,by simp,by linarith⟩⟩

lemma secure_zero (hv : ∀ x, 0 ≤ v x) (hm : 0 < m) : Secure v m 0 := by
  have rot (l : List α) (q : ℝ) (i : ℕ) :
      shade v m 0 q (l.rotate i) = shade v m 0 q l := by
    have e := ((l.rotate_perm i).map v).sum_eq
    have f : Hit v q (l.rotate i) ↔ Hit v q l := by simp only [Hit,e,List.mem_rotate]
    by_cases h : Hit v q l
    · simp only [shade,base, if_pos h,if_pos (f.mpr h)]
    · simp only [shade,base, if_neg h,if_neg (mt f.mp h), e]
  refine ⟨fun l _ => rot l, ?_⟩
  intro l r hl _ hn q z hz
  simp only [pow_zero,mul_one] at hl
  obtain ⟨i,j,x,y,u,hx,hy⟩ := align hm hl hn
  rw [←rot l q i, ←rot r z j, hx, hy, shade, shade]
  have hu : u.length ≤ m := by
    have h := congrArg List.length hx
    simp only [List.length_rotate,List.length_cons,hl] at h
    omega
  obtain ⟨f,g⟩ := hz u hu
  obtain ⟨a,b⟩ := core hv u x q
  obtain ⟨c,d⟩ := core hv u y z
  cases e : base v q (x::u) <;> cases e' : base v z (y::u) <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
          | exact (f ⟨b e,c e'⟩).elim | exact (g ⟨d e',a e⟩).elim


lemma pair_path (hm : 0 < m) (sec : Secure v m a) (q : ℝ)
    {l : List α} (hl : l.length = m * 2^a + m * 2^a) :
    TurnPath (m * 2^a) (pair (m*2^a) (shade v m a q) l) := by
  have hh : 0 < m*2^a := by positivity
  refine ⟨fun i => ?_,fun i => ?_⟩
  · simp [pair,win_period hl]
  · unfold Edge pair
    rw [show i+1+m*2^a = i+m*2^a+1 by omega]
    exact ⟨sec.2 _ _ (win_len hl _) (win_len hl _) (win_step hl hh i) _ _ (Adj.self v m q),
      sec.2 _ _ (win_len hl _) (win_len hl _) (win_step hl hh _) _ _ (Adj.self v m q)⟩

lemma sec_next (hm : 0 < m) (sec : Secure v m a) : Secure v m (a+1) := by
  let h := m * 2^a
  have hh : 0 < h := by unfold h; positivity
  have sz : m * 2^(a+1) = h+h := by unfold h; ring
  have rot (l : List α) (hl : l.length = h+h) (q : ℝ) (i : ℕ) :
      shade v m (a+1) q (l.rotate i) = shade v m (a+1) q l := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← List.rotate_rotate l i 1]
      apply Eq.trans _ ih
      let p := pair h (shade v m a q) (l.rotate i)
      have e : pair h (shade v m a q) ((l.rotate i).rotate 1) = fun t => p (t+1) := by
        funext t
        simp only [pair,win,p,List.rotate_rotate]
        rw [show i + 1 + t = i + (t+1) by omega, show i + 1 + (t+h) = i + (t+1+h) by omega]
      change signal h (pair h (shade v m a q) ((l.rotate i).rotate 1)) = signal h p
      rw [e]
      exact shift hh (pair_path hm sec q (by simp only [List.length_rotate]; exact hl))
  unfold Secure
  rw [sz]
  refine ⟨rot,?_⟩
  intro l r hl hr hn q z hz
  obtain ⟨i,j,x,y,u,hx,hy⟩ := align (by omega) hl hn
  rw [←rot l hl q i, ←rot r hr z j,hx,hy,shade,shade]
  have lx : (x::u).length = h+h := by rw [←hx,List.length_rotate,hl]
  have ly : (y::u).length = h+h := lx
  refine NecklaceHalves.compare hh (pair_path hm sec q lx) (pair_path hm sec z ly) ?_ ?_
  · intro k _
    exact ⟨sec.2 _ _ (win_len lx _) (win_len ly _) (win_near x y u lx k) _ _ hz,
      sec.2 _ _ (win_len lx _) (win_len ly _) (win_near x y u lx (k+h)) _ _ hz⟩
  · intro k hk
    obtain ⟨f,g⟩ := win_square x y u lx hh k hk
    exact ⟨sec.2 _ _ (win_len lx _) (win_len ly _) f _ _ hz,
      (sec.2 _ _ (win_len lx _) (win_len ly _) (Near.symm g) _ _ hz).symm⟩

lemma secure (hv : ∀ x, 0 ≤ v x) (hm : 0 < m) (a : ℕ) : Secure v m a := by
  induction a with
  | zero => exact secure_zero hv hm
  | succ a ih => exact sec_next hm ih


lemma middle (v : α → ℝ) (m a : ℕ) (q : ℝ) (l : List α)
    (hl : l.length = m*2^a) (e : shade v m a q l = mid) : Tree v m q a l := by
  induction a generalizing l with
  | zero =>
    refine Tree.leaf (by simpa using hl) ?_
    rw [shade,base] at e
    split at e
    · assumption
    · split at e <;> contradiction
  | succ a ih =>
    let h := m*2^a
    rw [show m * 2^(a+1) = h+h by unfold h; ring] at hl
    rw [shade,signal] at e
    split at e
    next enabled =>
      obtain ⟨i,_,t⟩ := enabled
      have s : pair h (shade v m a q) l i = (mid,mid) := not_not.mp t
      have f := Tree.node (ih _ (win_len hl i) (congrArg Prod.fst s))
        (ih _ (win_len hl (i+h)) (congrArg Prod.snd s))
      rw [win_join hl] at f
      have g := Tree.rot f (l.length - i)
      rw [List.rotate_rotate, Nat.add_sub_of_le (by omega : i ≤ l.length), List.rotate_length] at g
      exact g
    · split at e <;> contradiction

lemma uniform (v : α → ℝ) (hm : 0 < m) (q : ℝ) (s : Sign)
    (e : ∀ l : List α, l.length = m → base v q l = s)
    (a : ℕ) (l : List α) (hl : l.length = m*2^a) : shade v m a q l = s := by
  induction a generalizing l with
  | zero => exact e l (by simpa using hl)
  | succ a ih =>
    rw [show m * 2^(a+1) = m*2^a+m*2^a by ring] at hl
    rw [shade]
    apply fixed (by positivity)
    intro i
    exact Prod.ext (ih _ (win_len hl i)) (ih _ (win_len hl (i+m*2^a)))


lemma records [Fintype α] (v : α → ℝ) (m : ℕ) :
    ∃ S : Finset ℝ, ∀ l : List α, l.length ≤ m → (l.map v).sum ∈ S := by
  induction m with
  | zero =>
    refine ⟨{0},fun l hl => ?_⟩
    rw [List.eq_nil_of_length_eq_zero (by omega : l.length = 0)]
    simp
  | succ m ih =>
    obtain ⟨S,s⟩ := ih
    refine ⟨insert 0 (Finset.univ.biUnion fun x => S.image fun y => v x + y), ?_⟩
    intro l hl
    cases l with
    | nil => simp
    | cons x l =>
      simp only [List.map_cons,List.sum_cons]
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨x,Finset.mem_univ _,Finset.mem_image.mpr ⟨_,s l (by simp at hl;exact hl),rfl⟩⟩)

lemma find_level [Fintype α] (hv : ∀ x, 0 ≤ v x) (hm : 0 < m) (a : ℕ)
    (l : List α) (hl : l.length = m*2^a) : ∃ q, Tree v m q a l := by
  obtain ⟨S,hs⟩ := records v m
  have h0 : (0:ℝ) ∈ S := by simpa using hs [] (by simp)
  have hS : S.Nonempty := ⟨0,h0⟩
  let z := S.max' hS + 1
  have hz : 0 < z := by
    have := S.le_max' 0 h0
    unfold z
    linarith
  have large : shade v m a z l = neg := by
    refine uniform v hm z neg ?_ a l hl
    intro w hw
    have t : (w.map v).sum < z :=
      lt_of_le_of_lt (S.le_max' _ (hs w hw.le)) (by unfold z; linarith)
    simp [base,Hit,not_le_of_gt t,t]
  have small : shade v m a (-1) l = pos := by
    refine uniform v hm (-1) pos ?_ a l hl
    intro w _
    have u (r : List α) : 0 ≤ (r.map v).sum := by
      induction r with
      | nil => simp
      | cons x r ih => simpa only [List.map_cons,List.sum_cons] using add_nonneg (hv x) ih
    have n : ¬Hit v (-1) w := by
      rintro ⟨_,e|⟨x,hx,e⟩⟩
      · linarith [u w]
      · obtain ⟨s,t,rfl⟩ := List.append_of_mem hx
        simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at e
        linarith [u s,u t]
    rw [base,if_neg n,if_neg (by linarith [u w] : ¬(w.map v).sum < -1)]
  let B := insert (-1:ℝ) (insert z S)
  let P := B.filter fun q => shade v m a q l = pos
  have hp : P.Nonempty := ⟨-1,Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,small⟩⟩
  let x := P.max' hp
  have xP : x ∈ P := P.max'_mem hp
  obtain ⟨xb,xs⟩ := Finset.mem_filter.mp xP
  have xz : x < z := by
    have ne : x ≠ z := by intro e; rw [e,large] at xs; contradiction
    have h : x ∈ insert (-1:ℝ) (insert z S) := xb
    rcases Finset.mem_insert.mp h with e|h
    · linarith
    rcases Finset.mem_insert.mp h with e|h
    · contradiction
    · exact lt_of_le_of_lt (S.le_max' _ h) (by unfold z; linarith)
  let R := B.filter fun q => x < q
  have hr : R.Nonempty := ⟨z, Finset.mem_filter.mpr
    ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),xz⟩⟩
  let y := R.min' hr
  obtain ⟨yb,xy⟩ := Finset.mem_filter.mp (show y ∈ R from R.min'_mem hr)
  have adj : Adj v m x y := by
    intro w wh
    refine ⟨fun p => ?_,fun p => (not_lt_of_ge xy.le) (p.1.trans p.2)⟩
    exact (not_le_of_gt p.2) (R.min'_le _ (Finset.mem_filter.mpr
      ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hs w wh)), p.1⟩))
  have near := (secure hv hm a).2 l l hl hl (Or.inl rfl) x y adj
  have ne : shade v m a y l ≠ pos := fun k =>
    (not_le_of_gt xy) (P.le_max' _ (Finset.mem_filter.mpr ⟨yb,k⟩))
  refine ⟨y,middle v m a y l hl ?_⟩
  rw [xs] at near
  unfold Close at near
  exact (near.resolve_left (Ne.symm ne)).resolve_left (by decide)

end
end NecklaceHalves

theorem necklace_halves_common_level {α : Type} [Fintype α] {m : ℕ}
    (v : α → ℝ) (hm : 0 < m) (a : ℕ) (l : List α) (hv : ∀ x, 0 ≤ v x)
    (hl : l.length = m*2^a) : ∃ q : ℝ, NecklaceHalves.Tree v m q a l := by
  exact NecklaceHalves.find_level hv hm a l hl
