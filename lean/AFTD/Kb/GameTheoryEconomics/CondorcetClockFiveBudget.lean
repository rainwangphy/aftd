import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementFive
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSpreadPerspective
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints
import AFTD.Kb.GameTheoryEconomics.CondorcetClockElapsedFloor
import AFTD.Kb.GameTheoryEconomics.CondorcetClockScaledSuffix

/-!
# condorcet_clock_five_budget

Topic: social_choice   Node: a0eef66228bb

Provenance: helper lemma. OP-4157, IN-2737. Private drift with a third moment of the retirement times. See state/campaigns/condorcet_four_tools/clock_five.md and experiments 77978, 77983, 78024.

For a cyclic trilinear price it suffices to check the private terminal budget at triples of the five explicit moment vectors. The conclusion holds on their entire convex hull.
-/

namespace ClockFive
open ClockExit ClockEcho Finset ClockMean
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 20000

def X (q : ℝ) (u : Row) := 1-elapsed q*u 1
def B (q : ℝ) (u : Row) := X q u-(1-elapsed q)*u 2
def band (q : ℝ) (u : Row) := L ≤ X q u ∧ X q u ≤ 1

def represented (q : ℝ) (u : Row) :=
  ∃ f : Row, (∀ i, 0 ≤ f i) ∧ (∑ i, f i) = 1 ∧
    ∀ j, ∑ i, f i * point q i j = u j

def loss (Y x y z : ℝ) :=
  let m := (Y+x+y+z)/4
  R m 1 - strength m 1*((Y-m)^2+(x-m)^2+(y-m)^2+(z-m)^2)

def charge (Y w r g d x y z a b c : ℝ) :=
  let P := x*y*z
  let Q := a*b*c
  let E := P-Q
  let T := joint x y z a b c
  g*(Y*P-d-21/1000000000)-K w*E +
      r*(28/25*(4/5*(T-Q)-4/25*E)-(4/5+13/10*w)*Q)

abbrev Plane := Row → Row → Row → ℝ
def cycles (f : Plane) := ∀ a b c, f a b c = f b c a
def straight (f : Plane) := ∀ b c : Row, ∃ v : Row, ∀ a, f a b c = ∑ i, v i * a i

def budget (q Y w r g d : ℝ) (F : Plane) (a b c : Row) :=
  charge Y w r g d (X q a) (X q b) (X q c) (B q a) (B q b) (B q c) -
    g*loss Y (X q a) (X q b) (X q c) - ClockEcho.J w * F a b c

lemma loss_form (Y x y z : ℝ) :
    loss Y x y z = varianceLoss ((Y+y+z)/3)
      ((Y-(Y+y+z)/3)^2+(y-(Y+y+z)/3)^2+(z-(Y+y+z)/3)^2) ((Y+x+y+z)/4) := by
  unfold loss varianceLoss
  dsimp only
  ring

lemma loss_line {x Y y z : ℝ} (xl : L ≤ x) (xu : x ≤ 1) (yl : L ≤ y) (yu : y ≤ 1)
    (zl : L ≤ z) (zu : z ≤ 1) (hl : L ≤ Y) (hu : Y ≤ 1) :
    ∃ l : ℝ, ∀ a : ℝ, L ≤ a → a ≤ 1 → loss Y x y z + (a-x)*l ≤ loss Y a y z := by
  let v := (Y+y+z)/3
  let m := (Y+x+y+z)/4
  let t := (Y-v)^2+(y-v)^2+(z-v)^2
  refine ⟨varianceSlope v t m/4, ?_⟩
  intro a al au
  have h := variance_support (a:=m) (b:=(Y+a+y+z)/4) (v:=v) t
    (by unfold m; linarith) (by unfold m; linarith) (by linarith) (by linarith)
    (by unfold v; linarith)
  rw [loss_form,loss_form]
  change varianceLoss v t m + (a-x)*(varianceSlope v t m/4) ≤ _
  rw [show (a-x)*(varianceSlope v t m/4)=((Y+a+y+z)/4-m)*varianceSlope v t m by
    unfold m; ring]
  exact h

lemma point_band {q : ℝ} (ql : 0 < q) (qh : q < 1) (i : Fin 5) :
    band q (point q i) := by
  obtain ⟨_,zp,_,_,e,_⟩ := limits ql qh
  have f : elapsed q*scale q = 21/50 := mul_div_cancel₀ _ zp.ne'
  fin_cases i <;> norm_num [band,X,point,obs,e,f,L] <;> constructor <;> linarith

lemma mean_linear {q : ℝ} {a f : Row} (e : ∀ j, ∑ i, f i * point q i j = a j)
    (v : Row) : ∑ i, f i * (∑ j, v j * point q i j) = ∑ j, v j * a j := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← e j,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma charge_form (Y w r g d y z b c : ℝ) :
    ∃ l m n : ℝ, ∀ x a, charge Y w r g d x y z a b c = l+m*x+n*a := by
  let F := fun x a => charge Y w r g d x y z a b c
  refine ⟨F 0 0,F 1 0-F 0 0,F 0 1-F 0 0,?_⟩
  intro x a
  dsimp only [F,charge,joint,ClockEcho.cross]
  ring

lemma extend {q Y w r g d : ℝ} {F : Plane}
    (ql : 0 < q) (qh : q < 1) (yl : L ≤ Y) (yu : Y ≤ 1) (gn : 0 ≤ g)
    (lin : straight F) {a b c : Row} (ha : band q a) (hb : band q b) (hc : band q c)
    (pa : represented q a)
    (check : ∀ i, 0 ≤ budget q Y w r g d F (point q i) b c) :
    0 ≤ budget q Y w r g d F a b c := by
  obtain ⟨f,nn,sm,rep⟩ := pa
  obtain ⟨v,eq⟩ := lin b c
  obtain ⟨l,t⟩ := loss_line ha.1 ha.2 hb.1 hb.2 hc.1 hc.2 yl yu
  obtain ⟨u,m,n,h⟩ := charge_form Y w r g d (X q b) (X q c) (B q b) (B q c)
  have e : ∑ i, f i * X q (point q i) = X q a := by
    simp only [X,mul_sub,mul_one,sum_sub_distrib,sm,
      mul_left_comm (f _) (elapsed q),← mul_sum,rep]
  have z : ∑ i, f i * B q (point q i) = B q a := by
    simp only [B,mul_sub,sum_sub_distrib,e,mul_left_comm (f _) (1-elapsed q),← mul_sum,rep]
  have s := mean_linear rep v
  have sum (i : Fin 5) : 0 ≤ f i * (u+m*X q (point q i)+n*B q (point q i)-
      g*(loss Y (X q a) (X q b) (X q c)+(X q (point q i)-X q a)*l)-
      ClockEcho.J w*(∑ j, v j * point q i j)) := by
    have h0 := check i
    rw [budget,h,eq] at h0
    have k := point_band ql qh i
    apply mul_nonneg (nn i)
    linarith only [h0,mul_le_mul_of_nonneg_left (t _ k.1 k.2) gn]
  have total := sum_nonneg (s:=univ) (fun i _ => sum i)
  have id (i : Fin 5) : f i * (u+m*X q (point q i)+n*B q (point q i)-
      g*(loss Y (X q a) (X q b) (X q c)+(X q (point q i)-X q a)*l)-
      ClockEcho.J w*(∑ j, v j * point q i j)) =
      f i*u+m*(f i*X q (point q i))+n*(f i*B q (point q i))-
      g*(f i*loss Y (X q a) (X q b) (X q c)+(f i*X q (point q i)-f i*X q a)*l)-
      ClockEcho.J w*(f i*(∑ j, v j * point q i j)) := by ring
  simp only [id,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,
    e,z,s,sm,one_mul,sub_self,zero_mul,add_zero] at total
  rw [budget,h,eq]
  exact total

lemma cycle_budget {F : Plane} (cy : cycles F) (q Y w r g d : ℝ) :
    cycles (budget q Y w r g d F) := by
  intro a b c
  have u : loss Y (X q a) (X q b) (X q c) = loss Y (X q b) (X q c) (X q a) := by
    dsimp only [loss]; ring
  rw [budget,budget,cy a,u]
  dsimp only [charge,joint,ClockEcho.cross]
  ring

end
end ClockFive

open ClockFive ClockMean
set_option maxHeartbeats 6000000

theorem condorcet_clock_five_budget
    (q Y w r g d : ℝ) (F : Plane)
    (ql : 0 < q) (qh : q < 1) (yl : L ≤ Y) (yu : Y ≤ 1) (gn : 0 ≤ g)
    (lin : straight F) (cy : cycles F)
    (check : ∀ i j k, 0 ≤ budget q Y w r g d F (point q i) (point q j) (point q k))
    (a b c : Row) (ha : band q a) (hb : band q b) (hc : band q c)
    (pa : represented q a) (pb : represented q b) (pc : represented q c) :
    0 ≤ budget q Y w r g d F a b c := by
  have rot := cycle_budget cy q Y w r g d
  refine extend ql qh yl yu gn lin ha hb hc pa fun i => ?_
  rw [rot]
  refine extend ql qh yl yu gn lin hb hc (point_band ql qh i) pb fun j => ?_
  rw [rot]
  refine extend ql qh yl yu gn lin hc (point_band ql qh i) (point_band ql qh j) pc fun k => ?_
  exact check k i j
