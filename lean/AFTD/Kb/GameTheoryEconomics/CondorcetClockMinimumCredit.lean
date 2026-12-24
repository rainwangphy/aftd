import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockProductComparison
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration

/-!
# condorcet_clock_minimum_credit

Topic: social_choice   Node: 2b633456647a

Provenance: helper lemma. OP-4157, IN-2704. First conclusion of condorcet_clock_mixed_envelope with a strengthened constant and weaker hypotheses. See state/campaigns/condorcet_four_tools/clock_band.md and experiment 77114.

For four columns starting at one, a tick size h in (0,1/4], no-ring values x between .58 and one and inactive masses z between zero and x, suppose x moves a fraction h toward z each tick. Assume x−z is bounded above by (1−w/.42)(.999−.461w/.42) where w=1−x. The cumulative h times the difference of the products of x and z, plus the terminal product of x, is at least 62711768229/125000000000. There is no monotonicity requirement on z.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

open Finset ClockQuad ClockBand
namespace ClockRace
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

abbrev Profile := Fin 4 → ℝ
def state (x : ℝ) : ℝ := 1-H*x
def inactive (x : ℝ) : ℝ := state x - shape x 1
def norm (r : ℝ) := (1-r)/H
def floor (r : Profile) (i : Fin 4) := inactive (norm (r i))
def low : Profile := fun _ => 58/100

lemma tangent (x d v : ℝ) (hx : 0 ≤ x) (hd : 0 ≤ d) (hv : 0 ≤ v) :
    let t := x+d+v
    let a := t-H*x
    let b := a*t-shape x t
    0 ≤ t^2*(tail (x+d) t-tail x t+
      H*d*(a*t+b)*(a^2*t^2+b^2)) := by
  dsimp only [tail,H,shape]
  ring_nf
  positivity

lemma terminal (x v : ℝ) (hx : 0 ≤ x) (hv : 0 ≤ v) :
    tail x (x+v) ≤ (x+v-H*x)^4*(x+v)^3 := by
  unfold tail H
  apply sub_nonneg.mp
  ring_nf
  positivity

lemma fact (x : ℝ) : state (norm x) = x := by
  unfold state norm H
  ring

lemma rev (x : ℝ) : norm (state x) = x := by
  unfold state norm H
  ring

lemma goodInput (a : ℝ) (lo : 58/100 ≤ a) (hi : a ≤ 1) :
    0 ≤ inactive (norm a) ∧ inactive (norm a) ≤ a := by
  unfold inactive
  rw [fact]
  have p : 0 ≤ norm a := by unfold norm H; linarith
  have q : norm a ≤ 1 := by unfold norm H; linarith
  unfold norm shape H
  unfold norm H at p q
  constructor
  · nlinarith [sq_nonneg (a-1), mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)]

lemma order (a b : ℝ) (lo : 58/100 ≤ a) (hi : b ≤ 1) (ab : a ≤ b) :
    inactive (norm b) ≤ inactive (norm a) ∧
    inactive (norm a) - inactive (norm b) ≤ 3*(b-a) := by
  unfold inactive
  rw [fact,fact]
  unfold shape norm H
  have m := mul_nonneg (sub_nonneg.mpr ab) (show 0 ≤ a+b-116/100 by linarith)
  have n := mul_nonneg (sub_nonneg.mpr ab) (show 0 ≤ 2-(a+b) by linarith)
  constructor <;> linarith only [m,n,ab]

lemma law (h : ℝ) (hp : 0 < h) (hs : 4*h ≤ 1) : Good h low floor := by
  have step (a b : ℝ) (lo : 58/100 ≤ a) (hi : b ≤ 1) (ab : a ≤ b) :
      (1-h)*a+h*inactive (norm a) ≤ (1-h)*b+h*inactive (norm b) := by
    have p := mul_le_mul_of_nonneg_left (order a b lo hi ab).2 hp.le
    linarith only [p,mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ab)]
  refine ⟨hp,by linarith,fun i => by norm_num [low],?_,?_,?_⟩
  · exact fun x l u i => goodInput (x i) (l i) (u i)
  · intro x l u i
    have e := step (58/100) (x i) le_rfl (u i) (l i)
    have f : inactive (norm (58/100)) = 58/100 := by
      norm_num [inactive,norm,state,shape,H]
    rw [f] at e
    change 58/100 ≤ (1-h)*x i+h*inactive (norm (x i))
    linarith only [e]
  · exact fun x y i l _ _ u a =>
      ⟨(order (x i) (y i) (l i) (u i) a).1,step (x i) (y i) (l i) (u i) a⟩

lemma fastest (h : ℝ) (hp : 0 < h) (hs : 4*h ≤ 1) (n : ℕ)
    (x : ℝ) (hx : 0 ≤ x) (ex : x ≤ 1) :
    tail x 1 ≤ credit h floor n (fun _ => state x) := by
  induction n generalizing x with
  | zero =>
    have t := terminal x (1-x) hx (sub_nonneg.mpr ex)
    rw [credit]
    simpa [state,show x+(1-x)=1 by ring] using t
  | succ n ih =>
    let d := h*shape x 1/H
    have stateBox : 58/100 ≤ state x ∧ state x ≤ 1 := by
      unfold state H
      constructor <;> linarith
    have l : low ≤ (fun _ => state x) := fun _ => stateBox.1
    have s : (fun _ : Fin 4 => state x) ≤ 1 := fun _ => stateBox.2
    have f : floor (fun _ => state x) = fun _ => inactive x := by
      ext i
      simp [floor,rev]
    have t : shift h (fun _ : Fin 4 => state x) (fun _ => inactive x) =
        (fun _ => state (x+d)) := by
      ext i
      unfold shift inactive state d H
      ring
    have L := (law h hp hs).keep _ l s
    rw [f,t] at L
    have q : 58/100 ≤ state (x+d) := L 0
    have ed : x+d ≤ 1 := by unfold state H at q; linarith
    have hd : 0 ≤ d := by
      have a : 0 ≤ 999*1-461*x := by linarith
      have b : 0 ≤ 1-x := by linarith
      unfold d H shape
      positivity
    have b := ih (x+d) (add_nonneg hx hd) ed
    rw [credit,f,t]
    refine le_trans ?_ (add_le_add le_rfl b)
    simp only [prod_const,card_univ,Fintype.card_fin]
    have r := tangent x d (1-(x+d)) hx hd (sub_nonneg.mpr ed)
    simp only [show x+d+(1-(x+d))=1 by ring,one_pow,one_mul,mul_one] at r
    have vv : H*d = h*(state x-inactive x) := by
      unfold d H inactive
      ring
    rw [vv] at r
    change 0 ≤ tail (x+d) 1 - tail x 1 +
      h*(state x-inactive x)*(state x+inactive x)*((state x)^2+(inactive x)^2) at r
    linarith only [r]
end
end ClockRace

theorem condorcet_clock_minimum_credit
    (h : ℝ) (pos : 0 < h) (small : 4*h ≤ 1) (n : ℕ)
    (x z : ℕ → Fin 4 → ℝ)
    (start : ∀ i, x 0 i = 1)
    (bounds : ∀ j ≤ n, ∀ i, 58/100 ≤ x j i ∧ x j i ≤ 1 ∧
      0 ≤ z j i ∧ z j i ≤ x j i ∧
      x j i-z j i ≤ ClockQuad.shape ((1-x j i)/ClockQuad.H) 1)
    (nextTick : ∀ j < n, ∀ i, x (j+1) i = (1-h)*x j i + h*z j i) :
    62711768229/125000000000 ≤
      (∑ j ∈ range n, h*((∏ i, x j i) - ∏ i, z j i)) + ∏ i, x n i := by
  have g := condorcet_clock_product_comparison (ClockRace.law h pos small) n x z
    (fun j e i => (bounds j e i).1) (fun j e i => (bounds j e i).2.1)
    (fun j e i => (bounds j e.le i).2.2.1) (fun j e i => (bounds j e.le i).2.2.2.1)
    (fun j e => funext (nextTick j e))
  have c : ∀ j < n, ClockRace.floor (x j) ≤ z j := by
    intro j e i
    unfold ClockRace.floor ClockRace.inactive
    rw [ClockRace.fact]
    unfold ClockRace.norm
    linarith only [(bounds j e.le i).2.2.2.2]
  refine le_trans ?_ (g.1 c)
  have eq : x 0 = fun _ => ClockRace.state 0 := funext fun i => by simp [start,ClockRace.state]
  rw [eq]
  refine le_trans ?_ (ClockRace.fastest h pos small n 0 le_rfl zero_le_one)
  norm_num [ClockQuad.tail]
