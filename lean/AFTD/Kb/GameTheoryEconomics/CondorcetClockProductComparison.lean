import AFTD.Prelude

/-!
# condorcet_clock_product_comparison

Topic: social_choice   Node: c644eecbeab8

Provenance: helper lemma. OP-4157, IN-2704. Independent time comparison for the competing-clock construction. See state/campaigns/condorcet_four_tools/clock_band.md. Experiments 77016, 77018, 77019 and 77023. This compares product functionals for general speeds.

Take any finite family of clock columns, tick size h in (0,1], and masses x in a product of intervals [L,1]. Let a reference inactive mass b between zero and x be nonincreasing in each own coordinate, with the update (1−h)x+h b(x) nondecreasing in each own coordinate and staying in the box. If actual masses z lie between zero and x and x advances by (1−h)x+h z, consider the sum over ticks of h times the difference of the two products of x and z, plus the product of the terminal x. This total is at least the one from always using the reference if z is everywhere at least b(x). It is at most the reference total when z is everywhere at most b(x).
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

open Finset
namespace ClockBand
noncomputable section
set_option maxHeartbeats 2000000

variable {ι : Type}

lemma products (s : Finset ι) (x y p q : ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hp : ∀ i, 0 ≤ p i) (hpq : ∀ i, p i ≤ q i)
    (hpx : ∀ i, p i ≤ x i) (hqy : ∀ i, q i ≤ y i)
    (diff : ∀ i, y i - x i = c * (q i - p i)) :
    c * ((∏ i ∈ s, q i) - ∏ i ∈ s, p i) ≤ (∏ i ∈ s, y i) - ∏ i ∈ s, x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    have r := prod_le_prod (s:=s) (fun j _ => hp j) (fun j _ => hpx j)
    have l := prod_le_prod (s:=s) (fun j _ => hp j) (fun j _ => hpq j)
    have u := mul_le_mul_of_nonneg_left r (mul_nonneg hc (sub_nonneg.mpr (hpq i)))
    have v := mul_le_mul_of_nonneg_right (hqy i) (mul_nonneg hc (sub_nonneg.mpr l))
    have w := mul_le_mul_of_nonneg_left ih (((hp i).trans (hpq i)).trans (hqy i))
    have e := congrArg (fun a => a * ∏ j ∈ s, x j) (diff i)
    linarith only [u,v,w,e]

def shift (h : ℝ) (x p : ι → ℝ) (i : ι) := (1-h)*x i + h*p i

structure Good (h : ℝ) (L : ι → ℝ) (b : (ι → ℝ) → ι → ℝ) : Prop where
  pos : 0 < h
  small : h ≤ 1
  low : ∀ i, 0 ≤ L i
  floor : ∀ x, L ≤ x → x ≤ 1 → ∀ i, 0 ≤ b x i ∧ b x i ≤ x i
  keep : ∀ x, L ≤ x → x ≤ 1 → L ≤ shift h x (b x)
  localStep : ∀ x y i, L ≤ x → x ≤ 1 → L ≤ y → y ≤ 1 → x i ≤ y i →
    b y i ≤ b x i ∧ shift h x (b x) i ≤ shift h y (b y) i

variable {h : ℝ} {L : ι → ℝ} {b : (ι → ℝ) → ι → ℝ}
variable (D : Good h L b)
include D
lemma shrink (x m : ι → ℝ) (hm : m ≤ x) : m ≤ shift h x m ∧ shift h x m ≤ x := by
  constructor <;> intro i <;> unfold shift
  · nlinarith only [mul_nonneg (sub_nonneg.mpr D.small) (sub_nonneg.mpr (hm i))]
  · nlinarith only [mul_nonneg D.pos.le (sub_nonneg.mpr (hm i))]

lemma between {x : ι → ℝ} (l : L ≤ x) (u : x ≤ 1) :
    b x ≤ shift h x (b x) ∧ shift h x (b x) ≤ x :=
  shrink D x (b x) fun i => (D.floor x l u i).2
lemma mono {x y : ι → ℝ} (l : L ≤ x) (m : x ≤ y) (u : y ≤ 1) :
    b y ≤ b x ∧ shift h x (b x) ≤ shift h y (b y) :=
  ⟨fun i => (D.localStep x y i l (m.trans u) (l.trans m) u (m i)).1,
   fun i => (D.localStep x y i l (m.trans u) (l.trans m) u (m i)).2⟩

lemma carry {x y p q : ι → ℝ} (l : L ≤ x) (m : x ≤ y) (u : y ≤ 1)
    (bp : p ≤ b y) (qy : q ≤ y) (dx : ∀ i, y i - x i = h*(q i - p i)) :
    (fun i => p i + (b x i - b y i)) ≤ b (shift h y (b y)) := by
  let Y := shift h y (b y)
  have yg : L ≤ Y := D.keep y (l.trans m) u
  have hy : Y ≤ y := (between D (l.trans m) u).2
  intro i
  change p i + (b x i - b y i) ≤ b Y i
  rcases le_total (Y i) (x i) with e|e
  · have f := (D.localStep Y x i yg (hy.trans u) l (m.trans u) e).1
    linarith [bp i]
  · have r := (D.localStep x Y i l (m.trans u) yg (hy.trans u) e).2
    have s : Y i - x i ≤ h * (b y i - p i) := by
      unfold Y shift
      linarith only [dx i,mul_le_mul_of_nonneg_left (qy i) D.pos.le]
    apply le_of_mul_le_mul_left _ D.pos
    change (1-h)*x i + h*b x i ≤ (1-h)*Y i + h*b Y i at r
    nlinarith only [r,s,mul_nonneg D.pos.le (sub_nonneg.mpr e)]

variable [Fintype ι]

def credit (h : ℝ) (b : (ι → ℝ) → ι → ℝ) : ℕ → (ι → ℝ) → ℝ
  | 0, x => ∏ i, x i
  | n+1, x => h*((∏ i, x i) - ∏ i, b x i) + credit h b n (shift h x (b x))

lemma slope (n : ℕ) {x y p q : ι → ℝ} (l : L ≤ x) (m : x ≤ y) (u : y ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (pq : p ≤ q) (bp : p ≤ b y) (qy : q ≤ y)
    (dx : ∀ i, y i - x i = h*(q i - p i)) :
    h*((∏ i, q i) - ∏ i, p i) ≤ credit h b n y - credit h b n x := by
  induction n generalizing x y p q with
  | zero =>
    have pp (i : ι) : p i ≤ x i := by
      linarith only [dx i,qy i,mul_nonneg (sub_nonneg.mpr D.small) (sub_nonneg.mpr (pq i))]
    exact products univ x y p q D.pos.le hp pq pp qy dx
  | succ n ih =>
    have xp := m.trans u
    have yl := l.trans m
    let P (i : ι) := p i + (b x i - b y i)
    let Q := shift h q p
    have m' := (mono D l m u).1
    have s := (mono D l m u).2
    have p0 (i : ι) : 0 ≤ P i := add_nonneg (hp i) (sub_nonneg.mpr (m' i))
    have diff (i : ι) : shift h y (b y) i - shift h x (b x) i = h*(Q i - P i) := by
      unfold Q P shift
      linear_combination (1-h)*(dx i)
    have qp : P ≤ Q := by
      intro i
      have e := diff i
      apply le_of_mul_le_mul_left _ D.pos
      linarith only [e,s i]
    have bb : P ≤ b (shift h y (b y)) := carry D l m u bp qy dx
    have qq : Q ≤ shift h y (b y) := by
      intro i
      exact add_le_add (mul_le_mul_of_nonneg_left (qy i) (sub_nonneg.mpr D.small))
        (mul_le_mul_of_nonneg_left (bp i) D.pos.le)
    have v := ih (D.keep x l xp) s ((between D yl u).2.trans u) p0 qp bb qq diff
    have p1 : p ≤ P := fun i => le_add_of_nonneg_right (sub_nonneg.mpr (m' i))
    have p2 : P ≤ b x := fun i => by unfold P; linarith only [bp i]
    have a := products univ (b y) (b x) p P (show (0:ℝ) ≤ 1 by norm_num) hp
      p1 bp p2 (fun i => by unfold P; ring)
    have q0 := (shrink D q p pq).1
    have q1 : Q ≤ q := (shrink D q p pq).2
    have q2 : Q ≤ x := by
      intro i
      unfold Q shift
      linarith only [qy i,dx i]
    have c := products univ x y Q q (show (0:ℝ) ≤ 1 by norm_num)
      (fun i => (hp i).trans (q0 i)) q1 q2 qy (fun i => by unfold Q shift; linarith only [dx i])
    rw [credit,credit]
    linarith only [v,mul_le_mul_of_nonneg_left a D.pos.le,mul_le_mul_of_nonneg_left c D.pos.le]

lemma tick {x z : ι → ℝ} (l : L ≤ x) (u : x ≤ 1) (hz : ∀ i, 0 ≤ z i)
    (m : z ≤ x) (ok : L ≤ shift h x z) (n : ℕ) :
    let c := h*((∏ i, x i) - ∏ i, z i) + credit h b n (shift h x z)
    (b x ≤ z → credit h b (n+1) x ≤ c) ∧ (z ≤ b x → c ≤ credit h b (n+1) x) := by
  dsimp only
  have g := between D l u
  have t := shrink D x z m
  rw [credit]
  constructor
  · intro r
    have e : shift h x (b x) ≤ shift h x z := fun i =>
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (r i) D.pos.le)
    have v := slope D n (D.keep x l u) e (t.2.trans u) (fun i => (D.floor x l u i).1)
      r (mono D ok t.2 u).1 t.1 (fun i => by unfold shift; ring)
    linarith only [v]
  · intro r
    have e : shift h x z ≤ shift h x (b x) := fun i =>
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (r i) D.pos.le)
    have v := slope D n ok e (g.2.trans u) hz r
      (r.trans (mono D (D.keep x l u) g.2 u).1) g.1 (fun i => by unfold shift; ring)
    linarith only [v]

def stream (h : ℝ) (x z : ℕ → ι → ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ range n, h * ((∏ i, x j i) - ∏ i, z j i)) + ∏ i, x n i

omit D in
lemma split_stream (x z : ℕ → ι → ℝ) (n : ℕ) :
    stream h x z (n+1) = h*((∏ i, x 0 i) - ∏ i, z 0 i) +
      stream h (fun t => x (t+1)) (fun t => z (t+1)) n := by
  simp only [stream, sum_range_succ']
  ring

lemma compare_all (n : ℕ) (x z : ℕ → ι → ℝ)
    (xl : ∀ j ≤ n, L ≤ x j) (xu : ∀ j ≤ n, x j ≤ 1)
    (zp : ∀ j < n, ∀ i, 0 ≤ z j i) (zx : ∀ j < n, z j ≤ x j)
    (move : ∀ j < n, x (j+1) = shift h (x j) (z j)) :
    ((∀ j < n, b (x j) ≤ z j) → credit h b n (x 0) ≤ stream h x z n) ∧
    ((∀ j < n, z j ≤ b (x j)) → stream h x z n ≤ credit h b n (x 0)) := by
  induction n generalizing x z with
  | zero => simp [credit,stream]
  | succ n ih =>
    have r0 : 0 < n+1 := Nat.zero_lt_succ _
    have bound : L ≤ shift h (x 0) (z 0) := by rw [← move 0 r0]; exact xl 1 (by omega)
    have a := tick D (xl 0 r0.le) (xu 0 r0.le) (zp 0 r0) (zx 0 r0) bound n
    have tail := ih (fun t => x (t+1)) (fun t => z (t+1))
      (fun j h => xl _ (Nat.succ_le_succ h)) (fun j h => xu _ (Nat.succ_le_succ h))
      (fun j h => zp _ (Nat.succ_lt_succ h)) (fun j h => zx _ (Nat.succ_lt_succ h))
      (fun j h => move _ (Nat.succ_lt_succ h))
    rw [split_stream]
    dsimp only at a tail
    rw [← move 0 r0] at a
    constructor
    · intro lb
      exact (a.1 (lb 0 r0)).trans
        (add_le_add le_rfl (tail.1 fun j h => lb _ (Nat.succ_lt_succ h)))
    · intro ub
      exact le_trans (add_le_add le_rfl (tail.2 fun j h => ub _ (Nat.succ_lt_succ h)))
        (a.2 (ub 0 r0))

end
end ClockBand

theorem condorcet_clock_product_comparison {ι : Type} [Fintype ι]
    {h : ℝ} {L : ι → ℝ} {b : (ι → ℝ) → ι → ℝ}
    (D : ClockBand.Good h L b) (n : ℕ) (x z : ℕ → ι → ℝ)
    (xl : ∀ j ≤ n, L ≤ x j) (xu : ∀ j ≤ n, x j ≤ 1)
    (zp : ∀ j < n, ∀ i, 0 ≤ z j i) (zx : ∀ j < n, z j ≤ x j)
    (move : ∀ j < n, x (j+1) = ClockBand.shift h (x j) (z j)) :
    ((∀ j < n, b (x j) ≤ z j) → ClockBand.credit h b n (x 0) ≤ ClockBand.stream h x z n) ∧
    ((∀ j < n, z j ≤ b (x j)) → ClockBand.stream h x z n ≤ ClockBand.credit h b n (x 0)) := by
  exact ClockBand.compare_all D n x z xl xu zp zx move
