import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# prefix_two_sparse_star_finite_failures

Topic: combinatorics   Node: f780322f1853

Provenance: original. Related work: OP-4561, IN-2935 and IN-3175. Experiments 82044, 82048, 82057, 90741 and 90747. The interval model is from arXiv:2202.02217 §4. The repeated insertion is the integer specialization of prefix_two_sparse_star_interval_lower, with unequal endpoint weights allowed on the old word.

A star word of length n on k leaves gives each step t from 0 to n−1 a leaf index less than k and two independently chosen integer weights a(t), b(t) in {3,4,5}. Choose signs ±1 and integer positions at the hub and all k leaves, with unrestricted starting positions. At each step the hub adds the sign times a(t), the named leaf subtracts the sign times b(t), and all other leaves stay fixed. A cap bounds every forward difference between two times up to and including n from above. Write Universal k H G if every such word of arbitrary finite length admits positions with hub cap H and leaf caps G. Then Universal fails at each of (3,14,14), (4,15,15), (5,16,16), (6,16,16). Also the statement Terminal is false, where Terminal says that every length-37 word on two leaves admits positions with cap 14 at every coordinate and with every difference from an earlier time to the terminal time at most 9 at the hub and at most 7 on each leaf.
-/

set_option maxHeartbeats 1000000

namespace PBHarvest

def Run (n k : ℕ) (H G : ℤ) (e a b : ℕ → ℕ)
    (s x : ℕ → ℤ) (y : ℕ → ℕ → ℤ) : Prop :=
    (∀ t < n, s t = 1 ∨ s t = -1) ∧
    (∀ t < n, x (t+1) = x t + s t * (a t : ℤ)) ∧
    (∀ t < n, ∀ i < k, y i (t+1) = y i t - if e t = i then s t * (b t : ℤ) else 0) ∧
    ∀ u v : ℕ, u < v → v ≤ n →
      x v - x u ≤ H ∧ ∀ i < k, y i v - y i u ≤ G

def Fits (n k : ℕ) (H G : ℤ) (e a b : ℕ → ℕ) :=
  ∃ s x y, Run n k H G e a b s x y

def Terminal :=
  ∀ e a b : ℕ → ℕ,
    (∀ t < 37, e t < 2 ∧ 3 ≤ a t ∧ a t ≤ 5 ∧ 3 ≤ b t ∧ b t ≤ 5) →
    ∃ s x y, Run 37 2 14 14 e a b s x y ∧
      ∀ t < 37, x 37 - x t ≤ 9 ∧ ∀ i < 2, y i 37 - y i t ≤ 7

def Universal (k : ℕ) (H G : ℤ) :=
  ∀ (n : ℕ) (e a b : ℕ → ℕ),
    (∀ t < n, e t < k ∧ 3 ≤ a t ∧ a t ≤ 5 ∧ 3 ≤ b t ∧ b t ≤ 5) →
    Fits n k H G e a b

end PBHarvest

namespace PBHarvest

private lemma wave_triple (a b c d : ℤ)
    (h₁ : |b - a| = 5) (h₂ : |c - b| = 4) (h₃ : |d - c| = 5)
    (hac : c - a < 9) (hca : a - c < 9) (hbd : d - b < 9) (hdb : b - d < 9) :
    d - c = b - a ∧ 5 * (c - a) = b - a := by
  rcases (abs_eq (by decide : (0 : ℤ) ≤ 5)).mp h₁ with h₁ | h₁ <;>
    rcases (abs_eq (by decide : (0 : ℤ) ≤ 4)).mp h₂ with h₂ | h₂ <;>
    rcases (abs_eq (by decide : (0 : ℤ) ≤ 5)).mp h₃ with h₃ | h₃ <;> omega

lemma wave (x : ℕ → ℤ)
    (h : ∀ i < 9, |x (i+1) - x i| = if i%2=0 then 5 else 4) :
    ∃ p ≤ 9, ∃ q ≤ 9, 9 ≤ x q - x p := by
  by_contra! hn
  have small (i j : ℕ) (hi : i ≤ 9) (hj : j ≤ 9) : x j - x i < 9 :=
    hn i hi j hj
  have h₀ : |x 1 - x 0| = 5 := h 0 (by decide)
  have a := wave_triple (x 0) (x 1) (x 2) (x 3)
    h₀ (h 1 (by decide)) (h 2 (by decide))
    (small 0 2 (by decide) (by decide)) (small 2 0 (by decide) (by decide))
    (small 1 3 (by decide) (by decide)) (small 3 1 (by decide) (by decide))
  have b := wave_triple (x 2) (x 3) (x 4) (x 5)
    (h 2 (by decide)) (h 3 (by decide)) (h 4 (by decide))
    (small 2 4 (by decide) (by decide)) (small 4 2 (by decide) (by decide))
    (small 3 5 (by decide) (by decide)) (small 5 3 (by decide) (by decide))
  have c := wave_triple (x 4) (x 5) (x 6) (x 7)
    (h 4 (by decide)) (h 5 (by decide)) (h 6 (by decide))
    (small 4 6 (by decide) (by decide)) (small 6 4 (by decide) (by decide))
    (small 5 7 (by decide) (by decide)) (small 7 5 (by decide) (by decide))
  have d := wave_triple (x 6) (x 7) (x 8) (x 9)
    (h 6 (by decide)) (h 7 (by decide)) (h 8 (by decide))
    (small 6 8 (by decide) (by decide)) (small 8 6 (by decide) (by decide))
    (small 7 9 (by decide) (by decide)) (small 9 7 (by decide) (by decide))
  have he : 5 * (x 9 - x 0) = 9 * (x 1 - x 0) := by
    linarith only [a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2]
  rcases (abs_eq (by decide : (0 : ℤ) ≤ 5)).mp h₀ with hpos | hneg
  · linarith only [he, hpos, small 0 9 (by decide) (by decide)]
  · linarith only [he, hneg, small 9 0 (by decide) (by decide)]

end PBHarvest

namespace PBHarvest

lemma peel (k : ℕ) (H G : ℤ) (h : Universal (k+1) H G) :
    Universal k (H+G-18) G := by
  intro n e a b he
  let E := fun t : ℕ => if t % 10 = 9 then e (t / 10) else k
  let W : ℕ → ℕ := fun t => if t % 10 % 2 = 0 then 5 else 4
  let A := fun t : ℕ => if t % 10 = 9 then a (t / 10) else W t
  let B := fun t : ℕ => if t % 10 = 9 then b (t / 10) else W t
  have valid : ∀ t < 10*n+9, E t < k+1 ∧ 3 ≤ A t ∧ A t ≤ 5 ∧ 3 ≤ B t ∧ B t ≤ 5 := by
    intro t ht
    by_cases ht9 : t % 10 = 9
    · simp only [E,A,B,if_pos ht9]
      have hh := he (t / 10) (by omega)
      exact ⟨Nat.lt_succ_of_lt hh.1, hh.2⟩
    · simp only [E,A,B,if_neg ht9,W]
      split <;> simp
  obtain ⟨s,x,y,hs,hx,hy,bd⟩ := h (10*n+9) E A B valid
  have fresh (t j : ℕ) (hj : j < 9) :
      E (10*t+j) = k ∧ A (10*t+j) = B (10*t+j) ∧
      A (10*t+j) = if j % 2 = 0 then 5 else 4 := by
    have hm : (10*t+j) % 10 = j := by omega
    simp only [E,A,B,W,hm,if_neg (ne_of_lt hj)]
    exact ⟨trivial,trivial,trivial⟩
  have old (t : ℕ) :
      E (10*t+9) = e t ∧ A (10*t+9) = a t ∧ B (10*t+9) = b t := by
    have hm : (10*t+9) % 10 = 9 := by omega
    have hd : (10*t+9) / 10 = t := by omega
    simp only [E,A,B,hm,hd]
    exact ⟨rfl,rfl,rfl⟩
  let X := fun t : ℕ => x (10*t) + y k (10*t)
  have keep (t : ℕ) (ht : t ≤ n) (j : ℕ) (hj : j ≤ 9) :
      x (10*t+j) + y k (10*t+j) = X t ∧
      ∀ i < k, y i (10*t+j) = y i (10*t) := by
    induction j with
    | zero => simp [X]
    | succ j ih =>
      obtain ⟨ihx,ihy⟩ := ih (by omega)
      have htj : 10*t+j < 10*n+9 := by omega
      obtain ⟨hE,hAB,_⟩ := fresh t j hj
      rw [← Nat.add_assoc]
      constructor
      · rw [hx _ htj,hy _ htj k (by omega),hE,if_pos rfl,hAB]
        linarith only [ihx]
      · intro i hi
        rw [hy _ htj i (by omega),hE,if_neg (ne_of_gt hi),sub_zero,ihy i hi]
  have span (t : ℕ) (ht : t ≤ n) :
      ∃ p ≤ 9, ∃ q ≤ 9, 9 ≤ x (10*t+q) - x (10*t+p) := by
    refine wave (fun j => x (10*t+j)) ?_
    intro j hj
    have htj : 10*t+j < 10*n+9 := by omega
    change |x (10*t+(j+1)) - x (10*t+j)| = _
    rw [← Nat.add_assoc,hx _ htj,add_sub_cancel_left,abs_mul,(fresh t j hj).2.2]
    rcases hs _ htj with hsign|hsign <;> rw [hsign] <;> split <;> norm_num
  refine ⟨fun t => s (10*t+9), X, fun i t => y i (10*t), ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact hs _ (by omega)
  · intro t ht
    have ht9 : 10*t+9 < 10*n+9 := by omega
    have hne : e t ≠ k := ne_of_lt (he t ht).1
    have hk := (keep t ht.le 9 le_rfl).1
    change x (10*(t+1)) + y k (10*(t+1)) = X t + s (10*t+9) * (a t : ℤ)
    rw [show 10*(t+1) = 10*t+9+1 by omega,hx _ ht9,hy _ ht9 k (by omega),
      (old t).1,if_neg hne,(old t).2.1]
    linarith only [hk]
  · intro t ht i hi
    have ht9 : 10*t+9 < 10*n+9 := by omega
    change y i (10*(t+1)) = y i (10*t) -
      if e t = i then s (10*t+9) * (b t : ℤ) else 0
    rw [show 10*(t+1) = 10*t+9+1 by omega,hy _ ht9 i (by omega),
      (old t).1,(old t).2.2,(keep t ht.le 9 le_rfl).2 i hi]
  · intro u v huv hv
    constructor
    · obtain ⟨p,hp,q,hq,hlo⟩ := span u (by omega)
      obtain ⟨r,hr,w,hw,hhi⟩ := span v hv
      have hub := (bd (10*u+p) (10*v+w) (by omega) (by omega)).1
      have leaf := (bd (10*u+q) (10*v+r) (by omega) (by omega)).2 k (by omega)
      have ku := (keep u (by omega) q hq).1
      have kv := (keep v hv r hr).1
      linarith only [hub,leaf,hlo,hhi,ku,kv]
    · intro i hi
      exact (bd (10*u) (10*v) (by omega) (by omega)).2 i (by omega)

end PBHarvest

namespace PBHarvest

abbrev Load := ℕ × ℕ × ℕ
abbrev Table := List (ℕ × List Load)

def label (l : Table) (t : ℕ) : ℕ := (l[t]?.getD (0,[])).1 / 100 - 1
def hub (l : Table) (t : ℕ) : ℕ := (l[t]?.getD (0,[])).1 / 10 % 10
def leaf (l : Table) (t : ℕ) : ℕ := (l[t]?.getD (0,[])).1 % 10
def row (l : Table) : ℕ → List Load
  | 0 => [(0,0,0)]
  | t+1 => (l[t]?.getD (0,[])).2

def valid (l : Table) (k : ℕ) : Bool :=
  (List.range l.length).all fun t => decide
    (label l t < k ∧ 3 ≤ hub l t ∧ hub l t ≤ 5 ∧ 3 ≤ leaf l t ∧ leaf l t ≤ 5)

lemma legal {l : Table} {k : ℕ} (ok : valid l k = true) :
    ∀ t < l.length, label l t < k ∧ 3 ≤ hub l t ∧ hub l t ≤ 5 ∧ 3 ≤ leaf l t ∧ leaf l t ≤ 5 :=
  fun t ht => of_decide_eq_true (List.all_eq_true.mp ok t (List.mem_range.mpr ht))

def goes (H G : ℕ) (next : List Load) (x y z : ℕ) : Bool :=
  decide (H < x ∨ G < y ∨ G < z) ||
    next.any fun u => decide (u.1 ≤ x ∧ u.2.1 ≤ y ∧ u.2.2 ≤ z)

def okay (l : Table) (H G : ℕ) : Bool :=
  (List.range l.length).all fun t => (row l t).all fun u =>
    let a := hub l t
    let b := if label l t = 0 then leaf l t else 0
    let c := if label l t = 1 then leaf l t else 0
    goes H G (row l (t+1)) (u.1+a) (u.2.1-b) (u.2.2-c) &&
    goes H G (row l (t+1)) (u.1-a) (u.2.1+b) (u.2.2+c)

def Witness (x : ℕ → ℤ) (t u : ℕ) := ∃ i ≤ t, (u : ℤ) ≤ x t - x i

variable {x y z : ℕ → ℤ} {t u a H G : ℕ}

lemma Witness.down (h : Witness x t u) (ha : a ≤ u) : Witness x t a := by
  obtain ⟨i,hi,e⟩ := h
  exact ⟨i,hi,by omega⟩

lemma Witness.rise (h : Witness x t u) (step : x (t+1) = x t + (a : ℤ)) :
    Witness x (t+1) (u+a) := by
  obtain ⟨i,hi,e⟩ := h
  exact ⟨i,by omega,by omega⟩

lemma Witness.fall (h : Witness x t u) (step : x (t+1) = x t - (a : ℤ)) :
    Witness x (t+1) (u-a) := by
  obtain ⟨i,hi,e⟩ := h
  by_cases ha : a ≤ u
  · exact ⟨i,by omega,by omega⟩
  · exact ⟨t+1,le_rfl,by omega⟩

lemma Witness.bound (h : Witness x t u) (cap : ∀ i < t, x t - x i ≤ (H : ℤ)) :
    u ≤ H := by
  obtain ⟨i,hi,e⟩ := h
  rcases hi.eq_or_lt with hi|hi
  · subst i; omega
  · have := cap i hi
    omega

lemma keep {v w : ℕ} {next : List Load}
    (bd : ∀ i < t, x t - x i ≤ (H : ℤ) ∧ y t - y i ≤ (G : ℤ) ∧ z t - z i ≤ (G : ℤ))
    (ok : goes H G next u v w = true)
    (hx : Witness x t u) (hy : Witness y t v) (hz : Witness z t w) :
    ∃ r ∈ next, Witness x t r.1 ∧ Witness y t r.2.1 ∧ Witness z t r.2.2 := by
  have A := hx.bound (fun i hi => (bd i hi).1)
  have B := hy.bound (fun i hi => (bd i hi).2.1)
  have C := hz.bound (fun i hi => (bd i hi).2.2)
  simp only [goes, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at ok
  rcases ok with bad|⟨r,hr,hu,hv,hw⟩
  · omega
  · exact ⟨r,hr,hx.down hu,hy.down hv,hz.down hw⟩

lemma attain {l : Table} (ok : okay l H G = true)
    {s : ℕ → ℤ} {Y : ℕ → ℕ → ℤ}
    (r : Run l.length 2 H G (label l) (hub l) (leaf l) s x Y) :
    ∀ t ≤ l.length, ∃ u ∈ row l t, Witness x t u.1 ∧
      Witness (Y 0) t u.2.1 ∧ Witness (Y 1) t u.2.2 := by
  obtain ⟨hs,hx,hy,bd⟩ := r
  intro t ht
  induction t with
  | zero =>
    refine ⟨(0,0,0),by simp [row],?_,?_,?_⟩ <;> exact ⟨0,le_rfl,by simp⟩
  | succ t ih =>
    obtain ⟨u,hu,wx,wy,wz⟩ := ih (by omega)
    have ht' : t < l.length := ht
    have h := List.all_eq_true.mp (List.all_eq_true.mp ok t (List.mem_range.mpr ht')) u hu
    have hgo := Bool.and_eq_true_iff.mp h
    have bounds (i : ℕ) (hi : i < t+1) : x (t+1) - x i ≤ (H : ℤ) ∧
        Y 0 (t+1) - Y 0 i ≤ (G : ℤ) ∧ Y 1 (t+1) - Y 1 i ≤ (G : ℤ) :=
      ⟨(bd _ _ hi ht).1,(bd _ _ hi ht).2 0 (by decide),(bd _ _ hi ht).2 1 (by decide)⟩
    have A := hx t ht'
    have B := hy t ht' 0 (by decide)
    have C := hy t ht' 1 (by decide)
    rcases hs t ht' with hsig|hsig
    · refine keep bounds hgo.1 (wx.rise ?_) (wy.fall ?_) (wz.fall ?_)
      · simpa [hsig] using A
      · by_cases l0 : label l t = 0 <;> simpa [hsig,l0] using B
      · by_cases l1 : label l t = 1 <;> simpa [hsig,l1] using C
    · refine keep bounds hgo.2 (wx.fall ?_) (wy.rise ?_) (wz.rise ?_)
      · simpa [hsig,sub_eq_add_neg] using A
      · by_cases l0 : label l t = 0 <;> simpa [hsig,l0] using B
      · by_cases l1 : label l t = 1 <;> simpa [hsig,l1] using C

lemma failed (l : Table) (H G : ℕ) (h : valid l 1 = true) (ok : okay l H G = true)
    (empty : row l l.length = []) : ¬ Universal 1 H G := by
  intro all
  obtain ⟨s,x,y,hs,hx,hy,bd⟩ := all l.length (label l) (hub l) (leaf l) (legal h)
  let Y := fun i : ℕ => if i = 0 then y 0 else fun _ : ℕ => (0 : ℤ)
  have run : Run l.length 2 H G (label l) (hub l) (leaf l) s x Y := by
    refine ⟨hs,hx,?_,?_⟩
    · intro t ht i hi
      by_cases hz : i = 0
      · subst i; exact hy t ht 0 (by decide)
      · have : label l t ≠ i := by have := (legal h t ht).1; omega
        simp [Y,hz,this]
    · intro u v huv hv
      refine ⟨(bd u v huv hv).1,?_⟩
      intro i hi
      by_cases hz : i = 0
      · subst i; exact (bd u v huv hv).2 0 (by decide)
      · simp [Y,hz]
  obtain ⟨u,hu,_⟩ := attain ok run l.length le_rfl
  simp [empty] at hu

def tab614 : List (ℕ × List Load) :=
  [(155,[(0,5,0),(5,0,0)]),
   (133,[(0,8,0),(2,3,0),(3,2,0)]),
   (153,[(0,5,0)]),
   (155,[(0,10,0),(5,0,0)]),
   (135,[(2,5,0)]),
   (153,[(0,8,0)]),
   (153,[(0,11,0),(5,5,0)]),
   (135,[(2,10,0),(3,6,0)]),
   (155,[(0,11,0)]),
   (153,[(0,14,0),(5,8,0)]),
   (133,[(2,11,0)]),
   (155,[])]

def tab615 : List (ℕ × List Load) :=
  [(155,[(0,5,0),(5,0,0)]),
   (133,[(0,8,0),(2,3,0),(3,2,0)]),
   (153,[(0,5,0)]),
   (155,[(0,10,0),(5,0,0)]),
   (135,[(0,15,0),(2,5,0)]),
   (153,[(0,8,0)]),
   (153,[(0,11,0),(5,5,0)]),
   (135,[(2,10,0),(3,6,0)]),
   (155,[(0,11,0)]),
   (153,[(0,14,0),(5,8,0)]),
   (133,[(2,11,0)]),
   (155,[])]

def tab816 : List (ℕ × List Load) :=
  [(155,[(0,5,0),(5,0,0)]),
   (143,[(0,8,0),(1,3,0),(4,2,0)]),
   (155,[(0,7,0),(5,3,0),(6,0,0)]),
   (144,[(0,11,0),(1,7,0),(2,4,0),(4,3,0)]),
   (155,[(0,8,0),(5,6,0),(6,2,0),(7,0,0)]),
   (144,[(0,12,0),(1,10,0),(2,6,0),(3,4,0)]),
   (154,[(0,8,0),(6,6,0),(7,2,0),(8,0,0)]),
   (134,[(0,12,0),(3,4,0)]),
   (155,[(0,9,0),(5,7,0),(8,0,0)]),
   (145,[(0,14,0),(1,12,0),(4,4,0)]),
   (155,[(0,9,0),(6,7,0)]),
   (155,[(0,14,0),(1,12,0),(5,4,0)]),
   (144,[(0,16,0),(1,8,0)]),
   (154,[(0,12,0),(6,4,0)]),
   (134,[(0,16,0),(3,8,0)]),
   (155,[(0,13,0),(5,11,0),(8,3,0)]),
   (145,[(1,16,0),(4,8,0)]),
   (155,[(0,13,0),(6,11,0)]),
   (144,[(2,15,0),(4,9,0)]),
   (155,[(0,14,0),(7,10,0)]),
   (144,[(3,14,0),(4,10,0)]),
   (155,[(0,15,0),(8,9,0)]),
   (143,[(4,12,0)]),
   (155,[])]

def tab616 : List (ℕ × List Load) :=
  [(155,[(0,5,0),(5,0,0)]),
   (133,[(0,8,0),(2,3,0),(3,2,0)]),
   (153,[(0,5,0)]),
   (155,[(0,10,0),(5,0,0)]),
   (135,[(0,15,0),(2,5,0)]),
   (154,[(0,9,0)]),
   (154,[(0,13,0),(5,5,0)]),
   (135,[(2,10,0),(3,8,0)]),
   (155,[(0,13,0)]),
   (153,[(0,16,0),(5,10,0)]),
   (133,[(2,13,0)]),
   (155,[])]

def tab1414 : List (ℕ × List Load) :=
  [(255,[(0,0,5),(5,0,0)]),
   (155,[(0,5,0),(5,0,5),(10,0,0)]),
   (153,[(0,3,5),(0,8,0),(5,2,0),(10,0,5)]),
   (255,[(0,2,5),(5,0,10),(5,3,0),(10,2,0)]),
   (253,[(0,0,13),(0,2,8),(0,3,3),(5,2,2),(10,0,7),(10,3,0)]),
   (155,[(0,5,13),(0,7,2),(5,0,3),(5,8,0),(10,0,2)]),
   (255,[(0,0,8),(0,7,7),(0,8,5),(5,0,7),(5,7,0),(10,0,0)]),
   (254,[(0,0,11),(0,7,4),(5,0,4),(5,7,3),(5,8,1),(10,0,3),(10,7,0)]),
   (154,[(0,4,4),(0,11,3),(0,12,1),(5,0,11),(5,3,4),(5,4,3),(5,11,0),(10,0,4),(10,3,3),(10,4,1)]),
   (255,[(0,3,9),(0,4,8),(0,11,5),(5,0,9),(5,3,8),(5,4,0),(10,0,6),(10,3,0)]),
   (155,[(0,5,9),(0,8,8),(0,9,0),(5,0,8),(5,5,6),(5,6,5),(5,8,0),(10,0,0)]),
   (255,[(0,0,13),(0,5,11),(0,6,10),(0,8,5),(5,0,5),(5,5,4),(5,8,3),(5,9,0),(10,0,3),(10,5,1),(10,6,0)]),
   (254,[(0,0,9),(0,5,8),(0,8,7),(0,9,4),(5,0,7),(5,5,5),(5,6,4),(5,8,1),(10,0,1),(10,5,0)]),
   (155,[(0,5,7),(0,10,5),(0,11,4),(0,13,1),(5,0,8),(5,3,7),(5,4,4),(5,5,1),(5,10,0),(10,0,5),(10,1,4),(10,3,1)]),
   (155,[(0,5,8),(0,8,7),(0,9,4),(0,10,1),(5,0,7),(5,5,5),(5,6,4),(5,8,1),(10,0,1),(10,5,0)]),
   (255,[(0,0,12),(0,5,10),(0,6,9),(0,8,6),(5,0,6),(5,5,3),(5,8,2),(5,9,0),(10,0,2),(10,5,0)]),
   (255,[(0,0,11),(0,5,8),(0,8,7),(0,9,5),(5,0,7),(5,5,5),(5,6,4),(5,8,1),(10,0,1),(10,5,0)]),
   (154,[(0,4,7),(0,9,5),(0,10,4),(0,12,1),(5,0,11),(5,1,8),(5,4,1),(5,9,0),(10,0,7),(10,1,5),(10,2,4)]),
   (154,[(0,4,11),(0,5,8),(0,8,1),(0,13,0),(5,0,7),(5,5,5),(5,6,4),(10,0,1),(10,5,0)]),
   (255,[(0,0,12),(0,5,10),(0,6,9),(0,8,6),(0,13,5),(5,0,6),(5,5,3),(5,8,0),(10,0,2),(10,5,0)]),
   (255,[(0,0,11),(0,5,8),(0,8,5),(5,0,7),(5,5,5),(5,6,4),(5,8,1),(5,13,0),(10,0,1),(10,5,0)]),
   (253,[(0,0,10),(0,5,8),(0,6,7),(0,8,4),(0,13,3),(5,0,4),(5,5,3),(5,8,2),(10,5,2),(10,6,1),(10,8,0)]),
   (155,[(0,5,4),(0,10,3),(0,13,2),(5,0,8),(5,1,7),(5,3,4),(5,8,3),(5,10,2),(5,11,1),(5,13,0),(10,0,3),(10,3,2)]),
   (154,[(0,4,8),(0,5,7),(0,7,4),(0,12,3),(0,14,2),(5,1,4),(5,4,3),(5,7,2),(10,0,4),(10,6,2),(10,7,1),(10,9,0)]),
   (155,[(0,6,4),(0,9,3),(0,12,2),(5,0,7),(5,2,4),(5,7,3),(5,9,2),(5,12,1),(5,14,0),(10,0,3),(10,2,2)]),
   (153,[(0,3,7),(0,5,4),(0,10,3),(0,12,2),(5,3,3),(5,5,2),(10,0,4),(10,9,1),(10,11,0)]),
   (155,[(0,8,3),(0,10,2),(5,0,4),(5,5,3),(5,7,2),(5,14,1),(10,0,2)]),
   (255,[(0,0,9),(0,5,8),(0,7,7),(0,14,6),(5,0,7),(5,8,0),(10,0,0)]),
   (254,[(0,0,11),(0,8,4),(5,0,4),(5,7,3),(5,14,2),(10,0,3),(10,8,0)]),
   (153,[(0,3,4),(0,10,3),(5,0,11),(5,3,3),(5,11,0),(10,0,4)]),
   (155,[(0,5,11),(0,8,3),(5,0,4),(5,5,3),(10,0,3),(10,6,0)]),
   (155,[(0,5,4),(0,10,3),(5,0,11),(5,3,3),(5,11,0),(10,0,3)]),
   (154,[(0,4,11),(0,7,3),(5,1,4),(5,4,3),(10,0,3),(10,7,0)]),
   (155,[(0,6,4),(0,9,3),(5,0,11),(5,2,3),(5,12,0),(10,0,3)]),
   (153,[(0,3,11),(0,5,3),(5,3,3),(10,0,3),(10,9,0)]),
   (155,[(0,8,3),(5,0,3),(5,14,0)]),
   (255,[(0,0,8),(0,14,5),(5,8,0),(10,0,0)])]

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 4096 in
lemma last_failure : ¬ Terminal := by
  intro h
  have valid2 : valid tab1414 2 = true := by decide +kernel
  have ok : okay tab1414 14 14 = true := by decide +kernel
  have final : (row tab1414 37).all (fun u =>
      decide (9 < u.1 ∨ 7 < u.2.1 ∨ 7 < u.2.2)) = true := by decide +kernel
  obtain ⟨s,x,y,run,endcap⟩ := h (label tab1414) (hub tab1414) (leaf tab1414) (legal valid2)
  obtain ⟨u,hu,hx,hy,hz⟩ := attain ok run 37 le_rfl
  have bad : 9 < u.1 ∨ 7 < u.2.1 ∨ 7 < u.2.2 :=
    of_decide_eq_true (List.all_eq_true.mp final u hu)
  have hx9 : u.1 ≤ 9 := hx.bound (fun i hi => (endcap i hi).1)
  have hy7 : u.2.1 ≤ 7 := hy.bound (fun i hi => (endcap i hi).2 0 (by decide))
  have hz7 : u.2.2 ≤ 7 := hz.bound (fun i hi => (endcap i hi).2 1 (by decide))
  exact bad.elim (not_lt.mpr hx9) (fun a => a.elim (not_lt.mpr hy7) (not_lt.mpr hz7))

end PBHarvest

open PBHarvest
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

theorem prefix_two_sparse_star_finite_failures :
    ¬ Universal 3 14 14 ∧ ¬ Universal 4 15 15 ∧ ¬ Universal 5 16 16 ∧
      ¬ Universal 6 16 16 ∧ ¬ Terminal := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_,last_failure⟩
  · apply failed tab614 6 14 (by decide +kernel) (by decide +kernel) (by rfl)
    exact peel 1 _ _ (peel 2 _ _ h)
  · apply failed tab615 6 15 (by decide +kernel) (by decide +kernel) (by rfl)
    exact peel 1 _ _ (peel 2 _ _ (peel 3 _ _ h))
  · apply failed tab816 8 16 (by decide +kernel) (by decide +kernel) (by rfl)
    exact peel 1 _ _ (peel 2 _ _ (peel 3 _ _ (peel 4 _ _ h)))
  · apply failed tab616 6 16 (by decide +kernel) (by decide +kernel) (by rfl)
    exact peel 1 _ _ (peel 2 _ _ (peel 3 _ _ (peel 4 _ _ (peel 5 _ _ h))))
