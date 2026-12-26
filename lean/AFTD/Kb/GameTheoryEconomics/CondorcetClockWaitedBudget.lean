import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSideBudget
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFloorVectors
import AFTD.Kb.GameTheoryEconomics.CondorcetClockWaitingSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockScaledSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementFive
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFiveBudget
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints

/-!
# condorcet_clock_waited_budget

Topic: social_choice   Node: e6f0a223b70d

Provenance: helper lemma. Serves OP-4157 (IN-2762). See state/campaigns/condorcet_four_tools/clock_floor.md, experiments 78627-78662.

Terminal reduction with the scaled tail loss and the waiting payment. To the scaled terminal budget of condorcet_clock_side_budget add the price g times e .58^2 D ((x/s-.58)+(y/t-.58)+(z/u-.58)), where x, y, z are the private survivals, s, t, u are the larger of one and the private inactive mass over .58, D=stu and e is any real number. Let S be a set of moment vectors with survival in [.58,1] and inactive mass at most survival. If this budget is nonnegative at all triples of vectors of S, then it is nonnegative at every triple of admissible vectors each of which is a finite average of vectors of S lying on one side of inactive mass .58. The price is linear in each argument and cyclic, and the common inactive mass C is at most the common survival Y in [.58,1].
-/

namespace ClockFloor
open ClockFive ClockEcho ClockMean Finset
noncomputable section
set_option maxHeartbeats 4000000

/-- The waiting payment at area `e`, for survivals x, y, z and inactive masses a, b, c of the private inputs. -/
def waitPay (e x y z a b c : ℝ) :=
  e*((29/50)^2*((ClockMean.sc a*ClockMean.sc b*ClockMean.sc c)*
    ((x/ClockMean.sc a-29/50)+(y/ClockMean.sc b-29/50)+(z/ClockMean.sc c-29/50))))

/-- The scaled terminal budget with the waiting payment credited at the price `g`. -/
def waitedBudget (q C Y w r g d e : ℝ) (F : Plane) (a b c : Row) :=
  scaledBudget q C Y w r g d F a b c +
    g*waitPay e (X q a) (X q b) (X q c) (B q a) (B q b) (B q c)

lemma wait_line (s : Bool) (e y z b c : ℝ) : ∃ l m n : ℝ, ∀ x a, (if s then a ≤ L else L ≤ a) →
    waitPay e x y z a b c = l+m*x+n*a := by
  obtain ⟨α,β,hsc⟩ := sc_side s
  let U := ClockMean.sc b*ClockMean.sc c
  let V := ClockMean.sc b*ClockMean.sc c*((y/ClockMean.sc b-29/50)+(z/ClockMean.sc c-29/50)-29/50)
  refine ⟨e*(29/50)^2*(α*V),e*(29/50)^2*U,e*(29/50)^2*(β*V),fun x a h => ?_⟩
  have q1 : ClockMean.sc a*(x/ClockMean.sc a) = x := mul_div_cancel₀ _ (scale_pos a).ne'
  have q2 := hsc a h
  unfold waitPay
  linear_combination (e*(29/50)^2*U)*q1+(e*(29/50)^2*V)*q2

lemma waited_extend {q C Y w r g d e : ℝ} {F : Plane} {S : Set Row} (yl : L ≤ Y) (yu : Y ≤ 1) (cy : C ≤ Y)
    (gn : 0 ≤ g) (lin : straight F) {a b c : Row} (hS : ∀ p ∈ S, okRow q p) (ha : okRow q a) (hb : okRow q b)
    (hc : okRow q c) (pa : sideHull q S a)
    (check : ∀ p ∈ S, 0 ≤ waitedBudget q C Y w r g d e F p b c) :
    0 ≤ waitedBudget q C Y w r g d e F a b c := by
  obtain ⟨n,f,p,nn,sm,mem,rep,side⟩ := pa
  have ex : ∑ i, f i*X q (p i) = X q a := by
    simp only [X,mul_sub,mul_one,sum_sub_distrib,sm,mul_left_comm (f _) (elapsed q),← mul_sum,rep]
  have z : ∑ i, f i*B q (p i) = B q a := by
    simp only [B,mul_sub,sum_sub_distrib,ex,mul_left_comm (f _) (1-elapsed q),← mul_sum,rep]
  obtain ⟨s,hs⟩ : ∃ s : Bool, ∀ i, if s then B q (p i) ≤ L else L ≤ B q (p i) := by
    rcases side with h|h
    · exact ⟨true,by simpa using h⟩
    · exact ⟨false,by simpa using h⟩
  have as : if s then B q a ≤ L else L ≤ B q a := by
    have c1 : ∑ i, f i*L = L := by rw [← sum_mul,sm,one_mul]
    cases s
    · simp only [Bool.false_eq_true,if_false] at hs ⊢
      exact c1.symm.trans_le ((sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i) (nn i)).trans_eq z)
    · simp only [if_true] at hs ⊢
      rw [← z]; refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i) (nn i)).trans_eq c1
  obtain ⟨v,eq⟩ := lin b c
  obtain ⟨l,m,k,at0,below⟩ := scaled_line (C := C) s yl yu cy ha.1.1 ha.1.2 ha.2 as hb.1.1 hb.1.2 hb.2 hc.1.1 hc.1.2 hc.2
  obtain ⟨u1,u2,u3,h⟩ := charge_form Y w r g d (X q b) (X q c) (B q b) (B q c)
  obtain ⟨o1,o2,o3,hw⟩ := wait_line s e (X q b) (X q c) (B q b) (B q c)
  have s1 : ∑ i, f i*(∑ j, v j*p i j) = ∑ j, v j*a j := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← rep j,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have sum (i : Fin n) : 0 ≤ f i*(u1+u2*X q (p i)+u3*B q (p i)-g*(l+m*X q (p i)+k*B q (p i))-
      ClockEcho.J w*(∑ j, v j*p i j)+g*(o1+o2*X q (p i)+o3*B q (p i))) := by
    have h0 := check _ (mem i)
    have o := hS _ (mem i)
    rw [waitedBudget,scaledBudget,h,eq,hw _ _ (hs i)] at h0
    apply mul_nonneg (nn i)
    linarith only [h0,mul_le_mul_of_nonneg_left (below _ _ o.1.1 o.1.2 o.2 (hs i)) gn]
  have total := sum_nonneg (s := univ) (fun i _ => sum i)
  have id (i : Fin n) : f i*(u1+u2*X q (p i)+u3*B q (p i)-g*(l+m*X q (p i)+k*B q (p i))-
      ClockEcho.J w*(∑ j, v j*p i j)+g*(o1+o2*X q (p i)+o3*B q (p i))) =
      f i*(u1-g*l+g*o1)+(u2-g*m+g*o2)*(f i*X q (p i))+(u3-g*k+g*o3)*(f i*B q (p i))-
      ClockEcho.J w*(f i*(∑ j, v j*p i j)) := by ring
  simp only [id,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,ex,z,s1,sm,one_mul] at total
  rw [waitedBudget,scaledBudget,h,eq,← at0,hw _ _ as]
  linarith only [total]

lemma cycle_waited {F : Plane} (cy : cycles F) (q C Y w r g d e : ℝ) :
    cycles (waitedBudget q C Y w r g d e F) := by
  intro a b c
  rw [waitedBudget,waitedBudget,cycle_scaled cy q C Y w r g d a b c]
  unfold waitPay
  ring
end
end ClockFloor

open ClockFive ClockFloor ClockMean

theorem condorcet_clock_waited_budget (q C Y w r g d e : ℝ) (F : Plane) (S : Set Row)
    (yl : L ≤ Y) (yu : Y ≤ 1) (cy : C ≤ Y) (gn : 0 ≤ g) (lin : straight F) (cyc : cycles F)
    (hS : ∀ p ∈ S, L ≤ X q p ∧ X q p ≤ 1 ∧ B q p ≤ X q p)
    (check : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, 0 ≤ waitedBudget q C Y w r g d e F a b c)
    (a b c : Row) (ha : okRow q a) (hb : okRow q b) (hc : okRow q c)
    (pa : sideHull q S a) (pb : sideHull q S b) (pc : sideHull q S c) :
    0 ≤ waitedBudget q C Y w r g d e F a b c := by
  have rot := cycle_waited cyc q C Y w r g d e
  have hS' : ∀ p ∈ S, okRow q p := fun p h => ⟨⟨(hS p h).1,(hS p h).2.1⟩,(hS p h).2.2⟩
  refine waited_extend yl yu cy gn lin hS' ha hb hc pa fun i hi => ?_
  rw [rot]
  refine waited_extend yl yu cy gn lin hS' hb hc (hS' i hi) pb fun j hj => ?_
  rw [rot]
  refine waited_extend yl yu cy gn lin hS' hc (hS' i hi) (hS' j hj) pc fun k hk => ?_
  exact check k hk i hi j hj
