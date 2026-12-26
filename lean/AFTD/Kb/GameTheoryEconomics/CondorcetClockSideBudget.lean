import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFloorVectors
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFiveBudget
import AFTD.Kb.GameTheoryEconomics.CondorcetClockTerminalSix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSpreadPerspective
import AFTD.Kb.GameTheoryEconomics.CondorcetClockScaledSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementFive
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints

/-!
# condorcet_clock_side_budget

Topic: social_choice   Node: 6bc90585be9a

Provenance: helper lemma. Serves OP-4157 (IN-2762). See state/campaigns/condorcet_four_tools/clock_floor.md, experiments 78627-78646.

Terminal reduction with the scaled tail loss. The terminal budget of the private comparison now charges the variance-corrected loss of the four survivals, each divided by the larger of one and its inactive mass over .58, times the product of these divisors. Let S be a set of moment vectors with survival in [.58,1] and inactive mass at most survival. If the budget is nonnegative at all triples of vectors of S, then it is nonnegative at every triple of admissible vectors each of which is a finite average of vectors of S lying on one side of inactive mass .58. The price is linear in each argument and cyclic, and the common inactive mass C is at most the common survival Y.
-/

namespace ClockFloor
open ClockFive ClockEcho ClockMean Finset
noncomputable section
set_option maxHeartbeats 4000000

lemma sc_side (s : Bool) : ∃ l m : ℝ, ∀ a, (if s then a ≤ L else L ≤ a) → ClockMean.sc a = l+m*a := by
  have lp : 0 < L := by norm_num [L]
  cases s
  · refine ⟨0,1/L,fun a h => ?_⟩
    simp only [Bool.false_eq_true,if_false] at h
    unfold ClockMean.sc
    rw [max_eq_right ((one_le_div lp).mpr h)]; ring
  · refine ⟨1,0,fun a h => ?_⟩
    simp only [if_true] at h
    unfold ClockMean.sc
    rw [max_eq_left ((div_le_one lp).mpr h)]; ring

lemma scaled_line (s : Bool) {C Y x a y z b c : ℝ} (yl : L ≤ Y) (yu : Y ≤ 1) (cy : C ≤ Y)
    (xl : L ≤ x) (xu : x ≤ 1) (ax : a ≤ x) (hs : if s then a ≤ L else L ≤ a)
    (y0 : L ≤ y) (y1 : y ≤ 1) (by' : b ≤ y) (z0 : L ≤ z) (z1 : z ≤ 1) (cz : c ≤ z) :
    ∃ l m n : ℝ, l+m*x+n*a = scaledLoss C Y x y z a b c ∧
      ∀ e f, L ≤ e → e ≤ 1 → f ≤ e → (if s then f ≤ L else L ≤ f) →
        l+m*e+n*f ≤ scaledLoss C Y e y z f b c := by
  obtain ⟨α,β,hsc⟩ := sc_side s
  obtain ⟨Y',hY⟩ : ∃ v, v = Y/ClockMean.sc C := ⟨_,rfl⟩
  obtain ⟨y',hy⟩ : ∃ v, v = y/ClockMean.sc b := ⟨_,rfl⟩
  obtain ⟨z',hz⟩ : ∃ v, v = z/ClockMean.sc c := ⟨_,rfl⟩
  have Yl : L ≤ Y' := hY ▸ scale_lo yl cy
  have Yu : Y' ≤ 1 := hY ▸ scale_hi (c := C) yu
  have yl' : L ≤ y' := hy ▸ scale_lo y0 by'
  have yu' : y' ≤ 1 := hy ▸ scale_hi (c := b) y1
  have zl' : L ≤ z' := hz ▸ scale_lo z0 cz
  have zu' : z' ≤ 1 := hz ▸ scale_hi (c := c) z1
  obtain ⟨v,hv⟩ : ∃ v, v = (Y'+y'+z')/3 := ⟨_,rfl⟩
  obtain ⟨t,ht⟩ : ∃ t, t = (Y'-v)^2+(y'-v)^2+(z'-v)^2 := ⟨_,rfl⟩
  have form (e f : ℝ) : scaledLoss C Y e y z f b c = ClockMean.sc C*(ClockMean.sc f*ClockMean.sc b*ClockMean.sc c)*
      varianceLoss v t ((3*v+e/ClockMean.sc f)/4) := by
    unfold scaledLoss
    rw [← hY,← hy,← hz,loss_form,← hv,← ht]
    congr 2; rw [hv]; ring
  obtain ⟨M,hM⟩ : ∃ M, M = (3*v+x/ClockMean.sc a)/4 := ⟨_,rfl⟩
  have K0 : 0 ≤ ClockMean.sc C*(ClockMean.sc b*ClockMean.sc c) :=
    mul_nonneg (scale_pos C).le (mul_nonneg (scale_pos b).le (scale_pos c).le)
  obtain ⟨K,hK⟩ : ∃ K, K = ClockMean.sc C*(ClockMean.sc b*ClockMean.sc c) := ⟨_,rfl⟩
  rw [← hK] at K0
  let V := varianceLoss v t M
  let S := varianceSlope v t M
  have xx := scale_lo xl ax
  have xy := scale_hi (c := a) xu
  have line (e f : ℝ) (h : if s then f ≤ L else L ≤ f) :
      K*(α*(V-M*S)+3/4*v*α*S)+K*S/4*e+K*β*(V-M*S+3/4*v*S)*f =
      K*(ClockMean.sc f*(V+((3*v+e/ClockMean.sc f)/4-M)*S)) := by
    have q1 : ClockMean.sc f*(e/ClockMean.sc f) = e := mul_div_cancel₀ _ (scale_pos f).ne'
    have q2 := hsc f h
    linear_combination (-(K*S/4))*q1-(K*(V-M*S+3/4*v*S))*q2
  refine ⟨K*(α*(V-M*S)+3/4*v*α*S),K*S/4,K*β*(V-M*S+3/4*v*S),?_,?_⟩
  · rw [line x a hs,form,← hM,sub_self,zero_mul,add_zero,hK]; ring
  · intro e f el eu fe hf
    rw [line e f hf,form]
    have u := variance_support (a := M) (b := (3*v+e/ClockMean.sc f)/4) (v := v) t
      (by rw [hM,hv]; linarith) (by rw [hM,hv]; linarith)
      (by have := scale_lo el fe; rw [hv]; linarith) (by have := scale_hi (c := f) eu; rw [hv]; linarith)
      (by rw [hv]; linarith)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u (scale_pos f).le) K0).trans (le_of_eq ?_)
    rw [hK]; ring

lemma side_extend {q C Y w r g d : ℝ} {F : Plane} {S : Set Row} (yl : L ≤ Y) (yu : Y ≤ 1) (cy : C ≤ Y)
    (gn : 0 ≤ g) (lin : straight F) {a b c : Row} (hS : ∀ p ∈ S, okRow q p) (ha : okRow q a) (hb : okRow q b)
    (hc : okRow q c) (pa : sideHull q S a)
    (check : ∀ p ∈ S, 0 ≤ scaledBudget q C Y w r g d F p b c) :
    0 ≤ scaledBudget q C Y w r g d F a b c := by
  obtain ⟨n,f,p,nn,sm,mem,rep,side⟩ := pa
  have e : ∑ i, f i*X q (p i) = X q a := by
    simp only [X,mul_sub,mul_one,sum_sub_distrib,sm,mul_left_comm (f _) (elapsed q),← mul_sum,rep]
  have z : ∑ i, f i*B q (p i) = B q a := by
    simp only [B,mul_sub,sum_sub_distrib,e,mul_left_comm (f _) (1-elapsed q),← mul_sum,rep]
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
  have s1 : ∑ i, f i*(∑ j, v j*p i j) = ∑ j, v j*a j := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← rep j,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have sum (i : Fin n) : 0 ≤ f i*(u1+u2*X q (p i)+u3*B q (p i)-g*(l+m*X q (p i)+k*B q (p i))-
      ClockEcho.J w*(∑ j, v j*p i j)) := by
    have h0 := check _ (mem i)
    have o := hS _ (mem i)
    rw [scaledBudget,h,eq] at h0
    apply mul_nonneg (nn i)
    linarith only [h0,mul_le_mul_of_nonneg_left (below _ _ o.1.1 o.1.2 o.2 (hs i)) gn]
  have total := sum_nonneg (s := univ) (fun i _ => sum i)
  have id (i : Fin n) : f i*(u1+u2*X q (p i)+u3*B q (p i)-g*(l+m*X q (p i)+k*B q (p i))-
      ClockEcho.J w*(∑ j, v j*p i j)) = f i*(u1-g*l)+(u2-g*m)*(f i*X q (p i))+(u3-g*k)*(f i*B q (p i))-
      ClockEcho.J w*(f i*(∑ j, v j*p i j)) := by ring
  simp only [id,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,e,z,s1,sm,one_mul] at total
  rw [scaledBudget,h,eq,← at0]
  linarith only [total]

lemma cycle_scaled {F : Plane} (cy : cycles F) (q C Y w r g d : ℝ) :
    cycles (scaledBudget q C Y w r g d F) := by
  intro a b c
  have u : scaledLoss C Y (X q a) (X q b) (X q c) (B q a) (B q b) (B q c) =
      scaledLoss C Y (X q b) (X q c) (X q a) (B q b) (B q c) (B q a) := by
    dsimp only [scaledLoss,ClockFive.loss]; ring
  rw [scaledBudget,scaledBudget,cy a,u]
  dsimp only [charge,joint,ClockEcho.cross]
  ring
end
end ClockFloor


open ClockFive ClockFloor ClockMean

theorem condorcet_clock_side_budget (q C Y w r g d : ℝ) (F : Plane) (S : Set Row)
    (yl : L ≤ Y) (yu : Y ≤ 1) (cy : C ≤ Y) (gn : 0 ≤ g) (lin : straight F) (cyc : cycles F)
    (hS : ∀ p ∈ S, L ≤ X q p ∧ X q p ≤ 1 ∧ B q p ≤ X q p)
    (check : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, 0 ≤ scaledBudget q C Y w r g d F a b c)
    (a b c : Row) (ha : okRow q a) (hb : okRow q b) (hc : okRow q c)
    (pa : sideHull q S a) (pb : sideHull q S b) (pc : sideHull q S c) :
    0 ≤ scaledBudget q C Y w r g d F a b c := by
  have rot := cycle_scaled cyc q C Y w r g d
  have hS' : ∀ p ∈ S, okRow q p := fun p h => ⟨⟨(hS p h).1,(hS p h).2.1⟩,(hS p h).2.2⟩
  refine side_extend yl yu cy gn lin hS' ha hb hc pa fun i hi => ?_
  rw [rot]
  refine side_extend yl yu cy gn lin hS' hb hc (hS' i hi) pb fun j hj => ?_
  rw [rot]
  refine side_extend yl yu cy gn lin hS' hc (hS' i hi) (hS' j hj) pc fun k hk => ?_
  exact check k hk i hi j hj
