import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockQuarticAtomCover
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFiveBudget
import AFTD.Kb.GameTheoryEconomics.CondorcetClockResidueSign
import AFTD.Kb.GameTheoryEconomics.CondorcetClockLateRulesOfSigns
import AFTD.Kb.GameTheoryEconomics.CondorcetClockTangentChord
import AFTD.Kb.GameTheoryEconomics.CondorcetClockTangentBudget
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementFive
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints
import AFTD.Kb.GameTheoryEconomics.CondorcetClockTangentVertices
import AFTD.Kb.GameTheoryEconomics.CondorcetClockOrderedAtoms
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementChords
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration
import AFTD.Kb.GameTheoryEconomics.CondorcetClockQuinticFloor
import AFTD.Kb.GameTheoryEconomics.CondorcetClockReverseBound
import AFTD.Kb.GameTheoryEconomics.CondorcetClockScaledSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMixedEnvelope
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoBox
import AFTD.Kb.GameTheoryEconomics.CondorcetClockForwardGap
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFivePrice
import AFTD.Kb.GameTheoryEconomics.CondorcetClockWaitingSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSpreadPerspective
import AFTD.Kb.GameTheoryEconomics.CondorcetClockReverseArc
import AFTD.Kb.GameTheoryEconomics.CondorcetClockQuarticPrice
import AFTD.Kb.GameTheoryEconomics.CondorcetClockElapsedFloor
import AFTD.Kb.Tcs.G

/-!
# condorcet_clock_quartic_payment

Topic: social_choice   Node: dac7bd4347d1

Provenance: helper lemma. OP-4157, IN-2762. Private comparison with one shared clock. See state/campaigns/condorcet_four_tools/twenty.md and tangent/layout.md. Exact comparison experiments 78866, 78936, 79121, 79173, 79188 and 79270.

For any triple of private rows, the selected common inactivity endpoint tests suffice to pay the terminal charge at every possible intermediate common inactivity.
-/

section
namespace ClockEdge
open ClockMean ClockFive ClockTangent
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

def profit (Y x y z a b g t C : ℝ) :=
  a+(Y-C)*b - g*bill C Y t (ClockWait.area Y (min C L) (1/4)) x y z

lemma one_of_low {u : ℝ} (h : u ≤ L) : sc u = 1 :=
  max_eq_left ((div_le_one (by norm_num [L])).mpr h)
lemma sc_of_high {u : ℝ} (h : L ≤ u) : sc u = u/L :=
  max_eq_right ((one_le_div (by norm_num [L])).mpr h)

lemma low_line (Y x y z a b g t : ℝ) {u v : ℝ} (hu : u ≤ L) (hv : v ≤ L) (s : ℝ)
    (m : ClockTangent.mix s u v ≤ L) :
    profit Y x y z a b g t (ClockTangent.mix s u v) =
      ClockTangent.mix s (profit Y x y z a b g t u) (profit Y x y z a b g t v) := by
  simp only [profit,bill,one_of_low hu,one_of_low hv,one_of_low m,min_eq_left hu,
    min_eq_left hv,min_eq_left m,ClockWait.area,ClockEcho.bend,ClockEcho.waitCost]
  unfold ClockTangent.mix
  ring

lemma swap_loss (y x a b : ℝ) : loss y x a b = loss x y a b := by
  unfold loss
  dsimp only
  rw [add_comm y x]
  ring

lemma scaled_chord {Y C x y z : ℝ} (hy : L ≤ Y) (yu : Y ≤ 1) (lc : L ≤ C) (cy : C ≤ Y)
    (sx : L ≤ x ∧ x ≤ 1) (sy : L ≤ y ∧ y ≤ 1) (sz : L ≤ z ∧ z ≤ 1) :
    (Y-L)*(sc C*loss (Y/sc C) x y z) ≤
      (Y-C)*loss Y x y z+(C-L)*(Y/L*loss L x y z) := by
  have pos : 0 < L := by norm_num [L]
  obtain ⟨l,h⟩ := loss_line (scale_lo hy cy) (scale_hi yu) sy.1 sy.2 sz.1 sz.2 sx.1 sx.2
  have hn := mul_le_mul_of_nonneg_left (h Y hy yu) (sub_nonneg.mpr cy)
  have hl := mul_le_mul_of_nonneg_left (h L le_rfl (hy.trans yu))
    (mul_nonneg (sub_nonneg.mpr lc) (div_nonneg (pos.le.trans hy) pos.le))
  rw [swap_loss] -- the first term
  rw [swap_loss Y x,swap_loss L x]
  have eq : sc C * (Y/sc C) = Y := mul_div_cancel₀ _ (scale_pos _).ne'
  have aff : (Y-L)*sc C = (Y-C)+(C-L)*(Y/L) := by
    rw [sc_of_high lc]; field_simp; ring
  have lin : (Y-C)*(Y-Y/sc C)+(C-L)*(Y/L)*(L-Y/sc C) = 0 := by
    rw [show (Y-C)*(Y-Y/sc C)+(C-L)*(Y/L)*(L-Y/sc C) =
        (Y-L)*Y-((Y-C)+(C-L)*(Y/L))*(Y/sc C) by
         field_simp; ring,← aff,mul_assoc,eq,sub_self]
  rw [← mul_assoc,aff]
  linarith only [hn,hl,congrArg (· * l) lin]

lemma high_line {Y C x y z g t : ℝ} (a b : ℝ) (hy : L ≤ Y) (yu : Y ≤ 1) (lc : L ≤ C)
    (cy : C ≤ Y) (sx : L ≤ x ∧ x ≤ 1) (sy : L ≤ y ∧ y ≤ 1) (sz : L ≤ z ∧ z ≤ 1)
    (hg : 0 ≤ g) (ht : t ≤ 1) :
    (Y-C)*profit Y x y z a b g t L + (C-L)*profit Y x y z a b g t Y ≤
      (Y-L)*profit Y x y z a b g t C := by
  have yz : 0 < Y := lt_of_lt_of_le (by norm_num [L]) hy
  have h := scaled_chord hy yu lc cy sx sy sz
  simp only [profit,bill,ClockTangent.mix,min_eq_right lc,min_eq_right hy,min_self,one_of_low le_rfl,
    sc_of_high hy,div_one,one_mul,show Y/(Y/L)=L by field_simp]
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hg (sub_nonneg.mpr ht))]

lemma sufficient {Y C x y z g t B : ℝ} (a b : ℝ) (hy : L < Y) (yu : Y ≤ 1) (bc : B ≤ C)
    (cy : C ≤ Y) (sx : L ≤ x ∧ x ≤ 1) (sy : L ≤ y ∧ y ≤ 1) (sz : L ≤ z ∧ z ≤ 1)
    (hg : 0 ≤ g) (ht : t ≤ 1)
    (endY : 0 ≤ profit Y x y z a b g t Y)
    (ok : (B ≤ L ∧ 0 ≤ profit Y x y z a b g t B ∧ 0 ≤ profit Y x y z a b g t L) ∨
      (L ≤ B ∧ 0 ≤ (Y-B)*profit Y x y z a b g t L + (B-L)*profit Y x y z a b g t Y)) :
    0 ≤ profit Y x y z a b g t C := by
  have above (lc : L ≤ C) := high_line a b hy.le yu lc cy sx sy sz hg ht
  rcases ok with ⟨bl,bb,h⟩|⟨lb,h⟩
  · rcases le_total C L with cl|lc
    · obtain ⟨s,sl,su,e⟩ := ClockMean.lin bc cl
      have eq : C = ClockTangent.mix s B L := e
      rw [eq,low_line _ _ _ _ _ _ _ _ bl le_rfl _ (eq ▸ cl)]
      exact mix_nn sl su bb h
    exact nonneg_of_mul_nonneg_right ((add_nonneg (mul_nonneg (sub_nonneg.mpr cy) h)
      (mul_nonneg (sub_nonneg.mpr lc) endY)).trans (above lc)) (sub_pos.mpr hy)
  · rcases cy.eq_or_lt with rfl|cy'
    · exact endY
    have pos := sub_pos.mpr (bc.trans_lt cy')
    have we : 0 ≤ (Y-C)*profit Y x y z a b g t L + (C-L)*profit Y x y z a b g t Y := by
      apply nonneg_of_mul_nonneg_right _ pos
      linarith only [mul_nonneg (sub_nonneg.mpr cy'.le) h,
        mul_nonneg (mul_nonneg (sub_nonneg.mpr bc) (sub_nonneg.mpr hy.le)) endY]
    exact nonneg_of_mul_nonneg_right (we.trans (above (lb.trans bc))) (sub_pos.mpr hy)

end
end ClockEdge
end

section
namespace ClockTangent
open ClockFive ClockEcho
open ClockMean (L)
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

def monoRows (i : Fin 8) : Prop := i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 7
def flatRows (i : Fin 8) : Prop := i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 5
def fiveRows (i : Fin 8) : Prop := monoRows i ∨ i = 5

def selected (q t U : ℝ) (s : Fin 8 → Prop) : Set Row :=
  {a | ∃ (R : ℝ) (i : Fin 8), s i ∧ ends q t U R i = a}

def sortedPay (q t U : ℝ) (s : Fin 8 → Prop) (F : Plane) : Prop :=
  ∀ i j k, s i → s j → s k → i ≤ j → j ≤ k → ∀ R S T : ℝ,
    0 ≤ F (ends q t U R i) (ends q t U S j) (ends q t U T k)

def allPay (S : Set Row) (F : Plane) : Prop := ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, 0 ≤ F a b c

def raiseV : Row := ![0,0,1,0,0]
def shiftV : Row := ![0,0,1,-1,0]
def raiseN : Row := ![0,0,0,1,0]

def slopeFloor (q ρ : ℝ) (b c : Row) :=
  -(14/25-3/5*ρ)*(1-elapsed q)*ClockFive.B q b*ClockFive.B q c

lemma slope_bound {w r ρ : ℝ} (wl : 0 ≤ w) (wh : w ≤ ClockQuad.H)
    (rl : 0 ≤ r) (rm : r ≤ ρ) (rh : ρ ≤ 1) :
    (14/25-3/5*ρ)*J w ≤ K w - r*(668/625+13/10*w) := by
  have aux (s t : ℝ) (sp : 0 ≤ s) (tp : 0 ≤ t) :
      let m := s+t
      let a := (m-ClockQuad.H*s)*m
      let b := a - t*(999/1000*m-461/1000*s)
      let D := 4*(a^2+a*b+b^2)-56/25*m^4
      let E := a^2+2*a*b+3*b^2
      0 ≤ E - 14/25*D ∧ 0 ≤ E - (668/625*m+13/10*ClockQuad.H*s)*m^3 + 1/25*D := by
    dsimp only [ClockQuad.H]
    constructor <;> ring_nf <;> positivity
  have s : 0 ≤ w/ClockQuad.H := by unfold ClockQuad.H; positivity
  have t : 0 ≤ 1-w/ClockQuad.H := by unfold ClockQuad.H at *; linarith
  have h := aux (w/ClockQuad.H) (1-w/ClockQuad.H) s t
  simp only [show w/ClockQuad.H + (1-w/ClockQuad.H) = 1 by ring] at h
  unfold ClockQuad.H at h
  have h₀ : 0 ≤ K w - 14/25*J w := by
    unfold K J cap ClockQuad.H
    dsimp only
    linarith only [h.1]
  have h₁ : 0 ≤ K w - (668/625+13/10*w) + 1/25*J w := by
    unfold K J cap ClockQuad.H
    dsimp only
    linarith only [h.2]
  have more : 0 ≤ 668/625+13/10*w := by positivity
  linarith only [mul_nonneg (sub_nonneg.mpr rh) h₀, mul_nonneg (rl.trans rm) h₁,
    mul_nonneg (sub_nonneg.mpr rm) more]

lemma charge_inactive {Y w r g j x y z a a' b c ρ : ℝ}
    (rl : 0 ≤ r) (ha : a' ≤ a) (hb : 0 ≤ b ∧ b ≤ y) (hc : 0 ≤ c ∧ c ≤ z)
    (hs : (14/25-3/5*ρ)*J w ≤ K w - r*(668/625+13/10*w)) :
    (a-a')*b*c*((14/25-3/5*ρ)*J w) ≤
      charge Y w r g j x y z a b c - charge Y w r g j x y z a' b c := by
  have h : 0 ≤ y*z+y*c+z*b-3*b*c := by
    linarith only [mul_le_mul hb.2 hc.2 hc.1 (hb.1.trans hb.2),
      mul_le_mul_of_nonneg_right hb.2 hc.1,mul_le_mul_of_nonneg_left hc.2 hb.1]
  have d := sub_nonneg.mpr ha
  have e := mul_le_mul_of_nonneg_left hs (mul_nonneg (mul_nonneg d hb.1) hc.1)
  dsimp only [charge,joint,ClockEcho.cross]
  linarith only [e,mul_nonneg (mul_nonneg rl d) h]

lemma pay_shift {q C Y w r g j θ e ρ : ℝ} {G : Plane} (lin : straight G)
    {A V N V' N' R : ℝ} {b c : Row} (lo : N' ≤ N) (hi : N-N' ≤ V'-V)
    (z : elapsed q ≤ 1) (rl : 0 ≤ r) (jn : 0 ≤ J w)
    (hs : (14/25-3/5*ρ)*J w ≤ K w - r*(668/625+13/10*w))
    (hb : 0 ≤ ClockFive.B q b ∧ ClockFive.B q b ≤ X q b)
    (hc : 0 ≤ ClockFive.B q c ∧ ClockFive.B q c ≤ X q c)
    (hv : slopeFloor q ρ b c ≤ G raiseV b c)
    (hd : slopeFloor q ρ b c ≤ G shiftV b c)
    (ok : 0 ≤ pay q C Y w r g j θ e G (obs A V' N' R) b c) :
    0 ≤ pay q C Y w r g j θ e G (obs A V N R) b c := by
  have dg' : G (obs A V' N' R) b c - G (obs A V N R) b c =
      (V'-V-(N-N'))*G raiseV b c + (N-N')*G shiftV b c := by
    obtain ⟨v,p⟩ := lin b c
    simp [p,obs,raiseV,shiftV,Fin.sum_univ_succ] <;> ring
  have diff : (V'-V)*slopeFloor q ρ b c ≤ G (obs A V' N' R) b c - G (obs A V N R) b c := by
    rw [dg']
    linarith only [mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hi),
      mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr lo)]
  have eqB : ClockFive.B q (obs A V N R) - ClockFive.B q (obs A V' N' R) =
      (1-elapsed q)*(V'-V) := by simp [ClockFive.B,X,obs] <;> ring
  have inc : ClockFive.B q (obs A V' N' R) ≤ ClockFive.B q (obs A V N R) := by
    rw [← sub_nonneg,eqB]
    exact mul_nonneg (sub_nonneg.mpr z) ((sub_nonneg.mpr lo).trans hi)
  have h := charge_inactive (Y:=Y) (g:=g) (j:=j) (x:=X q (obs A V N R)) rl inc hb hc hs
  rw [eqB] at h
  have eqX : X q (obs A V' N' R) = X q (obs A V N R) := rfl
  unfold slopeFloor at diff
  unfold pay at ok ⊢
  rw [eqX] at ok
  linarith only [h,mul_le_mul_of_nonneg_left diff jn,ok]

lemma pay_raise {q C Y w r g j θ e : ℝ} {G : Plane} (lin : straight G)
    {A V N N' R : ℝ} {b c : Row}
    (h : 0 ≤ J w*((N'-N)*G raiseN b c))
    (ok : 0 ≤ pay q C Y w r g j θ e G (obs A V N' R) b c) :
    0 ≤ pay q C Y w r g j θ e G (obs A V N R) b c := by
  have dif : G (obs A V N' R) b c = G (obs A V N R) b c + (N'-N)*G raiseN b c := by
    obtain ⟨v,p⟩ := lin b c
    simp [p,obs,raiseN,Fin.sum_univ_succ] <;> ring
  have eqX : X q (obs A V N' R) = X q (obs A V N R) := rfl
  have eqB : ClockFive.B q (obs A V N' R) = ClockFive.B q (obs A V N R) := rfl
  unfold pay at ok ⊢
  rw [eqX,eqB,dif] at ok
  linarith only [ok,h]

lemma pay_swap {G : Plane} (sw : ∀ a b c, G a b c = G b a c) (q C Y w r g j θ e : ℝ)
    (a b c : Row) : pay q C Y w r g j θ e G a b c = pay q C Y w r g j θ e G b a c := by
  have u : bill C Y θ e (X q a) (X q b) (X q c) = bill C Y θ e (X q b) (X q a) (X q c) := by
    dsimp only [bill,loss,mix]; ring
  rw [pay,pay,sw a b c,u]
  dsimp only [charge,joint,ClockEcho.cross]
  ring

lemma unsort_pay {q t U : ℝ} {s : Fin 8 → Prop} {F : Plane} (cyc : cycles F)
    (sw : ∀ a b c, F a b c = F b a c) (ok : sortedPay q t U s F) :
    allPay (selected q t U s) F := by
  have rot {a b c} (h : 0 ≤ F a b c) : 0 ≤ F b c a := h.trans_eq (cyc a b c)
  have flip {a b c} (h : 0 ≤ F a b c) : 0 ≤ F b a c := h.trans_eq (sw a b c)
  rintro _ ⟨x,i,hi,rfl⟩ _ ⟨y,j,hj,rfl⟩ _ ⟨z,k,hk,rfl⟩
  rcases le_total i j with ij|ji
  · rcases le_total j k with jk|kj
    · exact ok i j k hi hj hk ij jk x y z
    rcases le_total i k with ik|ki
    · exact rot (flip (ok i k j hi hk hj ik kj x z y))
    · exact rot (ok k i j hk hi hj ki ij z x y)
  · rcases le_total i k with ik|ki
    · exact flip (ok j i k hj hi hk ji ik y x z)
    rcases le_total j k with jk|kj
    · exact rot (rot (ok j k i hj hk hi jk ki y z x))
    · exact flip (rot (ok k j i hk hj hi kj ji z y x))

lemma spread_pay {S T : Set Row} {F : Plane} (cyc : cycles F)
    (st : S ⊆ T) (ok : allPay S F)
    (step : ∀ b ∈ T, ∀ c ∈ T, (∀ a ∈ S, 0 ≤ F a b c) → ∀ a ∈ T, 0 ≤ F a b c) :
    allPay T F := by
  have rot {a b c} (h : 0 ≤ F a b c) : 0 ≤ F b c a := h.trans_eq (cyc a b c)
  intro a ha b hb c hc
  refine step b hb c hc ?_ a ha
  intro i hi
  refine rot (step i (st hi) b hb ?_ c hc)
  intro k hk
  exact rot (step k (st hk) i (st hi) (fun j hj => ok j hj k hk i hi) b hb)

lemma selected_sub {q t U : ℝ} {s : Fin 8 → Prop} :
    selected q t U s ⊆ corners q t U := by
  rintro _ ⟨R,i,_,rfl⟩
  exact ⟨R,i,rfl⟩

lemma pay_segment {q C Y w r g j θ e : ℝ} {G : Plane} (lin : straight G)
    (yl : L ≤ Y) (yu : Y ≤ 1) (cy : C ≤ Y) (gn : 0 ≤ g) (tl : 0 ≤ θ) (tu : θ ≤ 1)
    {b c : Row} (hb : band q b) (hc : band q c)
    {x y z R : ℝ} (f : ℝ → ℝ) (aff : ∀ s, mix s (f x) (f y) = f (mix s x y))
    (l : x ≤ z) (h : z ≤ y) (hx : band q (obs x (f x) 0 R)) (hy : band q (obs y (f y) 0 R))
    (a : 0 ≤ pay q C Y w r g j θ e G (obs x (f x) 0 R) b c)
    (d : 0 ≤ pay q C Y w r g j θ e G (obs y (f y) 0 R) b c) :
    0 ≤ pay q C Y w r g j θ e G (obs z (f z) 0 R) b c := by
  obtain ⟨s,ls,hs,eq⟩ := ClockMean.lin l h
  have id : mix s x y = z := eq.symm
  have E : blend s (obs x (f x) 0 R) (obs y (f y) 0 R) =
      obs (mix s x y) (mix s (f x) (f y)) 0 R := by
    funext i
    fin_cases i <;> simp [blend,obs,mix] <;> ring
  rw [aff,id] at E
  rw [← E]
  exact (pay_mix lin yl yu cy gn tl tu hx hy hb hc ls hs a d).2

theorem terminal_mono {q t U C Y w r g j θ e ρ : ℝ} {G : Plane}
    (yl : L ≤ Y) (yu : Y ≤ 1) (cy : C ≤ Y) (gn : 0 ≤ g) (tl : 0 ≤ θ) (tu : θ ≤ 1)
    (lin : straight G) (per : cycles G) (sw : ∀ a b c, G a b c = G b a c)
    (safe : ∀ a ∈ corners q t U, band q a)
    (wl : 0 ≤ w) (wh : w ≤ ClockQuad.H) (rl : 0 ≤ r) (rm : r ≤ ρ) (rh : ρ ≤ 1)
    (z : elapsed q ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) (tk : t/2 ≤ dg q)
    (m0 : 0 ≤ line (dg q) (tilt q) (frontier q))
    (n0 : 0 ≤ plane t (frontier q) (line (dg q) (tilt q) (frontier q)))
    (bounds : ∀ a ∈ corners q t U, 0 ≤ ClockFive.B q a ∧ ClockFive.B q a ≤ X q a)
    (slopes : ∀ b ∈ corners q t U, ∀ c ∈ corners q t U,
      slopeFloor q ρ b c ≤ G raiseV b c ∧ slopeFloor q ρ b c ≤ G shiftV b c)
    (bend : ∀ b ∈ selected q t U fiveRows, ∀ c ∈ selected q t U fiveRows, 0 ≤ G raiseN b c)
    (ok : sortedPay q t U monoRows (pay q C Y w r g j θ e G)) :
    ∀ a ∈ corners q t U, ∀ b ∈ corners q t U, ∀ c ∈ corners q t U,
      0 ≤ pay q C Y w r g j θ e G a b c := by
  have cyc := pay_cyclic per q C Y w r g j θ e
  have first := unsort_pay cyc (pay_swap sw q C Y w r g j θ e) ok
  have jn := (ClockEcho.gains w wl wh).1
  have ss : selected q t U monoRows ⊆ selected q t U fiveRows := by
    rintro _ ⟨R,i,h,rfl⟩
    exact ⟨R,i,Or.inl h,rfl⟩
  have second : allPay (selected q t U fiveRows) (pay q C Y w r g j θ e G) := by
    refine spread_pay cyc ss first ?_
    rintro b hb c hc h _ ⟨R,i,hi,rfl⟩
    rcases hi with v|rfl
    · exact h _ ⟨R,i,v,rfl⟩
    · have end7 := h _ ⟨R,7,by simp [monoRows],rfl⟩
      exact pay_raise lin (N:=0)
        (mul_nonneg jn (mul_nonneg (sub_nonneg.mpr n0) (bend b hb c hc))) end7
  refine spread_pay cyc selected_sub second ?_
  rintro b hb c hc h _ ⟨R,i,rfl⟩
  have take (l : Fin 8) (hl : fiveRows l) := h (ends q t U R l) ⟨R,l,hl,rfl⟩
  have safe' (l : Fin 8) := safe (ends q t U R l) ⟨R,l,rfl⟩
  have hs := slope_bound wl wh rl rm rh
  obtain ⟨hv,hd⟩ := slopes b hb c hc
  have move {A V N V' N' : ℝ} (lo : N' ≤ N) (hi : N-N' ≤ V'-V)
      (p : 0 ≤ pay q C Y w r g j θ e G (obs A V' N' R) b c) :
      0 ≤ pay q C Y w r g j θ e G (obs A V N R) b c :=
    pay_shift lin lo hi z rl jn hs (bounds b hb) (bounds c hc) hv hd p
  fin_cases i
  · exact take 0 (by simp [fiveRows,monoRows])
  · exact take 1 (by simp [fiveRows,monoRows])
  · have half : 0 ≤ t/2 := by linarith
    have mid := pay_segment (R:=R) lin yl yu cy gn tl tu (safe b hb) (safe c hc)
      (fun x => x) (by intros; rfl) half tk (safe' 0) (safe' 1)
      (take 0 (by simp [fiveRows,monoRows])) (take 1 (by simp [fiveRows,monoRows]))
    exact move (V:=0) half le_rfl mid
  · exact take 3 (by simp [fiveRows,monoRows])
  · exact move (V:=0) (N:=0) (N':=0) (V':=line (dg q) (tilt q) (frontier q))
      le_rfl (by linarith only [m0]) (take 5 (by simp [fiveRows]))
  · exact take 5 (by simp [fiveRows])
  · let m := line (dg q) (tilt q) (frontier q)
    have a : plane t (frontier q) 0 - plane t (frontier q) m = (1-t)^2*m := by
      unfold plane; ring
    have h1 : (1-t)^2 ≤ 1 := by nlinarith only [t0,mul_nonneg t0 (sub_nonneg.mpr t1)]
    have l : plane t (frontier q) m ≤ plane t (frontier q) 0 := by
      rw [← sub_nonneg,a]
      exact mul_nonneg (sq_nonneg _) m0
    have u : plane t (frontier q) 0 - plane t (frontier q) m ≤ m-0 := by
      rw [a,sub_zero]
      exact mul_le_of_le_one_left m0 h1
    exact move l u (take 7 (by simp [fiveRows,monoRows]))
  · exact take 7 (by simp [fiveRows,monoRows])

theorem terminal_flat {q t U C Y w r g j θ e : ℝ} {G : Plane}
    (yl : L ≤ Y) (yu : Y ≤ 1) (cy : C ≤ Y) (gn : 0 ≤ g) (tl : 0 ≤ θ) (tu : θ ≤ 1)
    (lin : straight G) (per : cycles G) (sw : ∀ a b c, G a b c = G b a c)
    (safe : ∀ a ∈ corners q t U, band q a)
    (t0 : 0 ≤ t/2) (tf : t/2 ≤ frontier q) (ku : dg q ≤ U) (uf : U ≤ frontier q)
    (zero : ∀ b c, G raiseN b c = 0)
    (ok : sortedPay q t U flatRows (pay q C Y w r g j θ e G)) :
    ∀ a ∈ corners q t U, ∀ b ∈ corners q t U, ∀ c ∈ corners q t U,
      0 ≤ pay q C Y w r g j θ e G a b c := by
  have cyc := pay_cyclic per q C Y w r g j θ e
  have first := unsort_pay cyc (pay_swap sw q C Y w r g j θ e) ok
  refine spread_pay cyc selected_sub first ?_
  rintro b hb c hc h _ ⟨R,i,rfl⟩
  have take (l : Fin 8) (hl : flatRows l) := h (ends q t U R l) ⟨R,l,hl,rfl⟩
  have safe' (l : Fin 8) := safe (ends q t U R l) ⟨R,l,rfl⟩
  have drop (A V N : ℝ) (p : 0 ≤ pay q C Y w r g j θ e G (obs A V 0 R) b c) :
      0 ≤ pay q C Y w r g j θ e G (obs A V N R) b c :=
    pay_raise lin (by simp [zero b c]) p
  fin_cases i
  · exact take 0 (by simp [flatRows])
  · exact take 1 (by simp [flatRows])
  · exact drop (t/2) 0 (t/2)
      (pay_segment (R:=R) lin yl yu cy gn tl tu (safe b hb) (safe c hc)
        (fun _ => 0) (fun s => mix_both s 0) t0 tf (safe' 0) (safe' 4)
        (take 0 (by simp [flatRows])) (take 4 (by simp [flatRows])))
  · have eq : line (dg q) (tilt q) (dg q) = dg q := by simp [line]
    apply drop U (line (dg q) (tilt q) U) (U-line (dg q) (tilt q) U)
    exact pay_segment (R:=R) lin yl yu cy gn tl tu (safe b hb) (safe c hc)
      (line (dg q) (tilt q)) (by intros; unfold line mix; ring) ku uf
      (by rw [eq]; exact safe' 1) (safe' 5)
      (by rw [eq]; exact take 1 (by simp [flatRows])) (take 5 (by simp [flatRows]))
  · exact take 4 (by simp [flatRows])
  · exact take 5 (by simp [flatRows])
  · exact drop (frontier q) 0 (plane t (frontier q) 0) (take 4 (by simp [flatRows]))
  · let m := line (dg q) (tilt q) (frontier q)
    exact drop (frontier q) m (plane t (frontier q) m) (take 5 (by simp [flatRows]))

lemma slope_pairs {q t U ρ : ℝ} {G : Plane}
    (per : cycles G) (sw : ∀ a b c, G a b c = G b a c)
    (sv : ∀ i j : Fin 8, i ≤ j → ∀ R S : ℝ,
      let b := ends q t U R i
      let c := ends q t U S j
      slopeFloor q ρ b c ≤ G raiseV b c ∧ slopeFloor q ρ b c ≤ G shiftV b c)
    (sn : ∀ i j : Fin 8, fiveRows i → fiveRows j → i ≤ j → ∀ R S : ℝ,
      0 ≤ G raiseN (ends q t U R i) (ends q t U S j)) :
    (∀ b ∈ corners q t U, ∀ c ∈ corners q t U,
      slopeFloor q ρ b c ≤ G raiseV b c ∧ slopeFloor q ρ b c ≤ G shiftV b c) ∧
    (∀ b ∈ selected q t U fiveRows, ∀ c ∈ selected q t U fiveRows, 0 ≤ G raiseN b c) := by
  have sym (a b c) : G a b c = G a c b := by rw [per a b c,per b c a,sw c a b]
  have flip (b c) : slopeFloor q ρ b c = slopeFloor q ρ c b := by unfold slopeFloor; ring
  constructor
  · rintro _ ⟨R,i,rfl⟩ _ ⟨S,j,rfl⟩
    rcases le_total i j with h|h
    · exact sv i j h R S
    · rw [sym raiseV,sym shiftV,flip]
      exact sv j i h S R
  · rintro _ ⟨R,i,hi,rfl⟩ _ ⟨S,j,hj,rfl⟩
    rcases le_total i j with h|h
    · exact sn i j hi hj h R S
    · rw [sym raiseN]
      exact sn j i hj hi h S R

end
end ClockTangent
end

section
namespace ClockGrid
open LateSign ClockEcho ClockCurve ClockExit Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

lemma offer_one : (one : ℝ) = 1 := by norm_num [one,cst]

lemma offer_cap (Y : ℝ) : cap0 Y = cap (1-Y) := by
  simp only [cap0,capF,cap,ClockQuad.H,one,cst]
  push_cast
  ring

lemma offer_coeff (Y : ℝ) : coeff0 Y = coeff Y := by
  simp only [coeff0,accel0,coeff,accel,epsScale,ClockQuad.H,one,cst]
  push_cast
  ring

lemma offer_den (D j Y : ℝ) :
    scaledArc D j Y = (D-coeff Y*j)*(D+j/2)+bow*j^2 := by
  rw [scaledArc,offer_coeff]
  simp only [bow,cst]
  push_cast
  ring

/-- The three polynomial signs give the arc estimate without a division by the cut gap. -/
lemma scaled_priced (Z k D n Y z a g : ℝ)
    (zu : Z < 1) (zp : 0 < Z) (kp : 0 < k)
    (zn : Z*k = n) (zd : (1-Z)*k = D) (ya : Y = 1-Z*a)
    (zl : 0 ≤ z) (zh : z ≤ 1)
    (h0 : 0 ≤ cst 4 0*D-(one-z)*n)
    (h1 : 0 ≤ cst 1 1*D-coeff0 Y*((one-z)*n))
    (h2 : 0 ≤ n*scaledArc D ((one-z)*n) Y*((one-z)*a-g) -
      k*(cst 1000001 999999*cap0 Y*((one-z)*n)*(D+cst 1 1*((one-z)*n))+
        cst 1 999999999999*scaledArc D ((one-z)*n) Y)) :
    priced Z Y z (z*a+g) := by
  have c4 : (cst 4 0 : ℝ) = 4 := by norm_num [cst]
  have c2 : (cst 1 1 : ℝ) = 1/2 := by norm_num [cst]
  have ce : (cst 1000001 999999 : ℝ) = epsScale := by norm_num [epsScale,cst]
  have cm : (cst 1 999999999999 : ℝ) = 1/1000000000000 := by norm_num [cst]
  simp only [offer_one,c4,c2,ce,cm,offer_coeff,offer_cap] at h0 h1 h2
  let t := (1-z)*Z/(1-Z)
  let j := (1-z)*n
  let W := scaledArc D j Y
  have hp := sub_pos.mpr zu
  have dp : 0 < D := by rw [← zd]; exact mul_pos hp kp
  have tl : 0 ≤ t := div_nonneg (mul_nonneg (sub_nonneg.mpr zh) zp.le) hp.le
  have tj : t*D = j := by
    rw [← zd,← mul_assoc]
    unfold t j
    rw [div_mul_cancel₀ _ hp.ne',mul_assoc,zn]
  have th : t ≤ 4 := le_of_mul_le_mul_right (by rw [tj]; exact sub_nonneg.mp h0) dp
  have hz : 1/2 ≤ 1-coeff Y*t := by
    apply le_of_mul_le_mul_right _ dp
    rw [sub_mul,one_mul,mul_assoc,tj]
    change 0 ≤ 1/2*D-coeff Y*j at h1
    linarith only [h1]
  have pp := pivot_pos tl hz
  have w : W = D^2*pivotDen Y t := by
    unfold W
    rw [offer_den,← tj,pivotDen]
    ring
  have wp : 0 < W := by rw [w]; exact mul_pos (pow_pos dp 2) pp
  have ar : (arcTop Y t-Y)*W = epsScale*cap (1-Y)*j*(D+1/2*j) := by
    rw [w,← tj,arcTop,add_sub_cancel_left]
    field_simp
  have pay : k*(epsScale*cap (1-Y)*j*(D+1/2*j)+1/1000000000000*W) ≤
      n*W*((1-z)*a-g) := sub_nonneg.mp h2
  rw [← ar,← zn] at pay
  refine ⟨zl,zh,Or.inr ⟨th,hz,?_⟩⟩
  change (z*a+g)*Z+1/1000000000000 ≤ 1-arcTop Y t
  apply le_of_mul_le_mul_left _ (mul_pos kp wp)
  linear_combination pay + (k*W)*ya

lemma price_at_cut (m : Tile) (s : Cut) (u v Y : ℝ)
    (ql : 1/5 ≤ qAt m u) (qh : qAt m u < 1)
    (eqY : Y = 1-elapsed (qAt m u)*act m (qAt m u) (dAt m v))
    (band0 : m.band = 0) (ml : 0 ≤ (mark s : ℝ)) (mu : (mark s : ℝ) ≤ 1)
    (arc : ∀ i : ℕ, i < 3 → 0 ≤ arcCheck m s u v i) :
    priced (elapsed (qAt m u)) Y (mark s)
      (mark s*act m (qAt m u) (dAt m v)+gapAt s u v) := by
  let q := qAt m u
  let d := dAt m v
  obtain ⟨kp,zp,zu,_,zn,_⟩ := ClockFive.limits (q:=q) (by unfold q; linarith) qh
  have ek : kF q = dg q := by
    simp only [kF,nF,H,liveF,hF,dg,one,cst]; push_cast; ring
  have en : elapsed q*kF q = nF q := by
    rw [ek,zn]
    simp only [nF,H,one,cst]; push_cast; ring
  have ed : (1-elapsed q)*kF q = liveF q := by
    rw [sub_mul,one_mul,en,kF,add_sub_cancel_left]
  have ac : act m q d = kF q*interp d (extraF q) one := by
    simp only [act,band0,lowF,interp,offer_one]
    ring
  have ey : lowY q d = Y := by
    change Y = 1-elapsed q*act m q d at eqY
    rw [eqY,ac,← mul_assoc,en,lowY]
    simp only [offer_one]
  have a0 := arc 0 (by decide)
  have a1 := arc 1 (by decide)
  have a2 := arc 2 (by decide)
  change lowY (qAt m u) (dAt m v) = Y at ey
  simp only [arcCheck,ey] at a0 a1 a2
  exact scaled_priced (elapsed q) (kF q) (liveF q) (nF q) Y (mark s) (act m q d)
    (gapAt s u v) zu zp (by rw [ek]; exact kp) en ed eqY ml mu a0 a1 a2

lemma dform_qder (a b c v : ℝ) : dform a b c v = qder a b c v := by
  simp only [dform,qder,pw_real,cst]; push_cast; ring

lemma pieceF_piece (a b c l r x y : ℝ) :
    pieceF a b c l r x y = piece a b c l r x y := by
  simp only [pieceF,dform_qder,pw_real,piece,ClockExit.sec]
  ring

lemma accum_range (f : ℕ → ℝ) (n : ℕ) : accum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [accum,cst]
  | succ n ih => rw [accum,ih,sum_range_succ]

lemma mesh_end (m : Sheet) :
    mesh m (m.cuts.length+1) = ⟨100000000000,fun _ _ => 0⟩ := by
  rw [mesh,Nat.add_sub_cancel,List.getD_eq_default _ _ le_rfl]

lemma mesh_inside (m : Sheet) (j : ℕ) (h : j < m.cuts.length) :
    mesh m (j+1) ∈ m.cuts := by
  rw [mesh,Nat.add_sub_cancel,List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

lemma amount_offer (m : Sheet) (u v Y : ℝ)
    (ql : 1/5 ≤ qAt m.t u) (qh : qAt m.t u < 1)
    (eqY : Y = 1-elapsed (qAt m.t u)*act m.t (qAt m.t u) (dAt m.t v))
    (band0 : m.cuts ≠ [] → m.t.band = 0)
    (inc : ∀ j < m.cuts.length+1, (xi m j : ℝ) ≤ xi m (j+1))
    (arc : ∀ s ∈ m.cuts, ∀ i : ℕ, i < 3 → 0 ≤ arcCheck m.t s u v i)
    (a b c : ℝ) :
    offer (elapsed (qAt m.t u)) Y a b c (amount m u v a b c) := by
  let Z := elapsed (qAt m.t u)
  let A := act m.t (qAt m.t u) (dAt m.t v)
  have zp : 0 < Z := (ClockFive.limits (q:=qAt m.t u) (by linarith) qh).2.1
  have ea : (1-Y)/Z = A := by
    change Y = 1-Z*A at eqY
    rw [div_eq_iff zp.ne']
    linarith only [eqY]
  have start : (xi m 0 : ℝ) = 0 := by simp [xi,cst]
  have finish : (xi m (m.cuts.length+1) : ℝ) = 1 := by
    norm_num [xi,mesh_end,mark,cst]
  have last : eta m u v (m.cuts.length+1) = 0 := by
    norm_num [eta,mesh_end,gapAt,height,interp,cst]
  have ordered (i j : ℕ) (ij : i ≤ j) (hj : j ≤ m.cuts.length+1) :
      (xi m i : ℝ) ≤ xi m j := by
    induction j, ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (inc j (by omega))
  have pr (j : ℕ) (hj : j ≤ m.cuts.length+1) :
      priced Z Y (xi m j) (xi m j*A+eta m u v j) := by
    have bl : 0 ≤ (xi m j : ℝ) := start.symm.le.trans (ordered 0 j (Nat.zero_le _) hj)
    have bu : (xi m j : ℝ) ≤ 1 := (ordered _ _ hj le_rfl).trans_eq finish
    rcases hj.eq_or_lt with h|h
    · subst j
      exact ⟨bl,bu,Or.inl (by simp only [last,add_zero,ea,le_refl])⟩
    cases j with
    | zero =>
      exact ⟨bl,bu,Or.inl (by simp [eta,cst,ea])⟩
    | succ j =>
      have mem := mesh_inside m j (by omega)
      have ne : m.cuts ≠ [] := by intro e; simp [e] at mem
      exact price_at_cut m.t (mesh m (j+1)) u v Y ql qh eqY (band0 ne) bl bu
        (arc _ mem)
  refine ⟨m.cuts.length+1,xi m,fun j => xi m j*A+eta m u v j,start,finish,inc,pr,?_⟩
  change (1-Y)/Z*qder a b c 1 - ∑ j ∈ range (m.cuts.length+1),
    piece a b c (xi m j) (xi m (j+1)) (xi m j*A+eta m u v j)
      (xi m (j+1)*A+eta m u v (j+1)) ≤ amount m u v a b c
  rw [ea]
  simp only [amount,accum_range,pieceF_piece,dform_qder,offer_one,A,le_refl]

end
end ClockGrid
end

section
namespace ClockGrid
open LateSign ClockEcho ClockTangent
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

/-- Adjacent bands agree at the two junctions, so the choice of a tile at a junction is free. -/
lemma common_location {A k F : ℝ} (al : 0 ≤ A) (af : A ≤ F) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ 3 ∧
      (d ≤ 1 → A = interp d F k) ∧
      (1 ≤ d → d ≤ 2 → A = interp (d-1) k (21/50)) ∧
      (2 ≤ d → A = 21/50*(3-d)) := by
  rcases le_total k A with ka|ak
  · obtain ⟨s,sl,su,e⟩ := ClockMean.lin ka af
    refine ⟨1-s,by linarith,by linarith,?_,?_,?_⟩
    · intro _; rw [e,interp]; ring
    · intro h _
      have z : s = 0 := by linarith
      rw [e,z,interp]; ring
    · intro h; linarith
  rcases le_total (21/50) A with ha|ah
  · obtain ⟨s,sl,su,e⟩ := ClockMean.lin ha ak
    refine ⟨2-s,by linarith,by linarith,?_,?_,?_⟩
    · intro h
      have z : s = 1 := by linarith
      rw [e,z,interp]; ring
    · intro _ _; rw [e,interp]; ring
    · intro h
      have z : s = 0 := by linarith
      rw [e,z]; ring
  obtain ⟨s,sl,su,e⟩ := ClockMean.lin al ah
  refine ⟨3-s,by linarith,by linarith,?_,?_,?_⟩
  · intro h; linarith
  · intro _ h
    have z : s = 1 := by linarith
    rw [e,z,interp]; ring
  · intro _; rw [e]; ring

lemma act_band0 (m : Tile) (q d : ℝ) (hm : m.band = 0) :
    act m q d = interp d (frontier q) (dg q) := by
  simp only [act,hm,lowF_eq,kF_eq]
lemma act_band1 (m : Tile) (q d : ℝ) (hm : m.band = 1) :
    act m q d = interp (d-1) (dg q) (21/50) := by
  have h : (H : ℝ) = 21/50 := by norm_num [H,cst]
  simp only [act,hm,kF_eq,one_eq,h]
lemma act_band2 (m : Tile) (q d : ℝ) (hm : m.band = 2) :
    act m q d = 21/50*(3-d) := by
  norm_num [act,hm,H,cst]

lemma location {q Y : ℝ} (ql : 1/5 ≤ q) (qh : q < 1)
    (yl : ClockGuard.bound q ≤ Y) (yu : Y ≤ 1) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ 3 ∧ ∀ m : Tile, m.band ≤ 2 →
      (m.band : ℝ) ≤ d → d ≤ (m.band : ℝ)+1 → Y = 1-elapsed q*act m q d := by
  let A := (1-Y)/elapsed q
  have zp := (ClockFive.limits (show 0 < q by linarith) qh).2.1
  have al : 0 ≤ A := div_nonneg (sub_nonneg.mpr yu) zp.le
  have af : A ≤ frontier q := by
    rw [← frontier_eq ql qh] at yl
    exact (div_le_iff₀ zp).mpr (by linarith)
  have ay : Y = 1-elapsed q*A := by
    unfold A
    rw [mul_div_cancel₀ _ zp.ne',sub_sub_cancel]
  obtain ⟨d,dl,du,h0,h1,h2⟩ := common_location (k:=dg q) al af
  refine ⟨d,dl,du,?_⟩
  intro m mb lo hi
  suffices A = act m q d by rw [← this]; exact ay
  have tri : m.band = 0 ∨ m.band = 1 ∨ m.band = 2 := by omega
  rcases tri with h|h|h
  · rw [act_band0 m q d h]
    exact h0 (by norm_num [h] at hi; exact hi)
  · rw [act_band1 m q d h]
    norm_num [h] at lo hi
    exact h1 lo hi
  · rw [act_band2 m q d h]
    exact h2 (by norm_num [h] at lo; exact lo)

lemma strict_floor {q Y : ℝ} (ql : 1/5 ≤ q) (qh : q < 1)
    (yl : ClockGuard.bound q ≤ Y) : ClockMean.L < Y := by
  have qp : 0 < q := by linarith
  obtain ⟨gl,gu,_⟩ := ClockGuard.zone qp.le qh.le
  have x : 0 < ClockGuard.lift q := by
    apply mul_pos qp
    linarith only [gu,mul_pos qp gl]
  unfold ClockMean.L
  unfold ClockGuard.bound at yl
  linarith only [yl,x]

lemma capped_interval {Y : ℝ} (yl : ClockMean.L ≤ Y) (yu : Y ≤ 1) :
    0 ≤ Y-cap (1-Y) ∧ Y-cap (1-Y) ≤ ClockMean.L := by
  let t := (Y-ClockMean.L)/(21/50)
  have t0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr yl) (by norm_num)
  have t1 : t ≤ 1 := by unfold t ClockMean.L; linarith
  have e : Y-cap (1-Y) = ClockMean.L-59/500*t-461/1000*t^2 := by
    unfold t cap ClockQuad.H ClockMean.L
    ring
  rw [e]
  unfold ClockMean.L
  constructor
  · nlinarith only [t1,mul_nonneg t0 (sub_nonneg.mpr t1)]
  · linarith only [t0,sq_nonneg t]

lemma common_interval (m : Tile) {q d Y C : ℝ} (ql : 1/5 ≤ q) (qh : q < 1)
    (yl : ClockGuard.bound q ≤ Y) (yu : Y ≤ 1)
    (mb : m.band ≤ 2) (dl : (m.band : ℝ) ≤ d) (du : d ≤ (m.band : ℝ)+1)
    (eqY : Y = 1-elapsed q*act m q d) (speed : Y-C ≤ cap (1-Y))
    (past : (Y-C)/(1-elapsed q) ≤ (1-Y)/elapsed q) :
    let B := Y-readF m q d/kF q
    ClockMean.L < Y ∧ 0 ≤ B ∧ B ≤ C ∧
      (m.band ≠ 2 → B ≤ ClockMean.L) ∧ (m.band = 2 → ClockMean.L ≤ B) := by
  intro B
  have ly := strict_floor ql qh yl
  have kp := kpos ql qh
  refine ⟨ly,?_⟩
  by_cases hm : m.band = 0
  · have be : B = Y-cap (1-Y) := by
      unfold B
      simp only [readF,hm,lowY_eq ql qh m hm d,← eqY,offer_cap]
      rw [mul_div_cancel_left₀ _ kp.ne']
    rw [be]
    have v := capped_interval ly.le yu
    exact ⟨v.1,by linarith only [speed],fun _ => v.2,by intro h; omega⟩
  obtain ⟨_,zp,zu,_,_,f⟩ := ClockFive.limits (show 0 < q by linarith) qh
  have tri : m.band = 1 ∨ m.band = 2 := by omega
  have rem : readF m q d/kF q = (1-elapsed q)*act m q d := by
    have r : readF m q d = liveF q*act m q d := by
      rcases tri with h|h <;> simp only [readF,h]
    rw [div_eq_iff kp.ne',r,liveF_eq,kF_eq,← f]
    ring
  have bc : B ≤ C := by
    have aa : (1-Y)/elapsed q = act m q d := by
      rw [div_eq_iff zp.ne']; linarith only [eqY]
    rw [aa,div_le_iff₀ (sub_pos.mpr zu)] at past
    unfold B
    rw [rem]
    linarith only [past]
  have be : B = 1-act m q d := by unfold B; rw [rem,eqY]; ring
  refine ⟨?_,bc,?_⟩
  · rw [be]
    rcases tri with h|h
    · rw [act_band1 m q d h,interp]
      norm_num [h] at dl
      obtain ⟨k0,k1⟩ := dg_bound (show 0 ≤ q by linarith) qh.le
      linarith only [k1,mul_nonneg (sub_nonneg.mpr k0) (sub_nonneg.mpr dl)]
    · rw [act_band2 m q d h]
      norm_num [h] at dl
      linarith
  rcases tri with h|h
  · refine ⟨fun _ => ?_,by intro b; omega⟩
    rw [be,act_band1 m q d h,interp]
    unfold ClockMean.L
    have k0 := (dg_bound (show 0 ≤ q by linarith) qh.le).1
    have d0 : 0 ≤ 2-d := by norm_num [h] at du; linarith
    linarith only [mul_nonneg (sub_nonneg.mpr k0) d0]
  · refine ⟨fun ne => (ne h).elim,fun _ => ?_⟩
    rw [be,act_band2 m q d h]
    unfold ClockMean.L
    norm_num [h] at dl
    linarith

lemma elapsed_antitone {q r : ℝ} (ql : 1/5 ≤ q) (qr : q ≤ r) (rh : r ≤ 1) :
    elapsed r ≤ elapsed q := by
  have k0 := (dg_bound (show 0 ≤ q by linarith) (qr.trans rh)).1
  have kp : 0 < dg q := by linarith
  have km : dg q ≤ dg r := by unfold dg; nlinarith
  unfold elapsed
  rw [div_le_div_iff₀ (kp.trans_le km) kp]
  exact mul_le_mul (by linarith) km kp.le (by linarith)

lemma speed_floor {q r w : ℝ} (ql : 1/5 ≤ q) (qr : q ≤ r) (rh : r ≤ 1)
    (wl : min (6/25) ((elapsed q+1/500)/(29/10)) ≤ w) :
    min (6/25) ((elapsed r+1/500)/(29/10)) ≤ w := by
  refine le_trans (min_le_min le_rfl ?_) wl
  linarith only [elapsed_antitone ql qr rh]

end
end ClockGrid
end

section
namespace ClockGrid
open LateSign ClockEcho ClockFive ClockTangent
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

variable {q t : ℝ}

lemma half_dg (ql : 1/5 ≤ q) (qh : q < 1) (tu : t ≤ 3/20) : t/2 ≤ dg q := by
  linarith only [tu,(dg_bound (show 0 ≤ q by linarith) qh.le).1]

lemma dg_frontier (ql : 1/5 ≤ q) (qh : q < 1) : dg q ≤ frontier q := by
  have qp : 0 < q := by linarith
  have kp := (ClockFive.limits qp qh).1
  have gp := (ClockGuard.zone qp.le qh.le).1
  unfold ClockTangent.frontier
  linarith only [mul_pos kp (mul_pos qp gp)]

lemma frontier_time (ql : 1/5 ≤ q) (qh : q < 1) :
    elapsed q*frontier q ≤ 21/50 := by
  have h := frontier_eq ql qh
  unfold ClockGuard.bound at h
  linarith only [h,(ClockGuard.zone (show 0 ≤ q by linarith) qh.le).2.2.1]

lemma line_nonneg (ql : 1/5 ≤ q) (qh : q < 1) :
    0 ≤ line (dg q) (tilt q) (frontier q) := by
  have f := (ClockFive.limits (show 0 < q by linarith) qh).1.le.trans (dg_frontier ql qh)
  refine (condorcet_clock_tangent_chord q (frontier q) 0 ql qh f (frontier_eq ql qh).symm.le ?_).2
  rw [mul_zero]
  have h := frontier_time ql qh
  unfold cap ClockQuad.H
  exact mul_nonneg (by linarith only [h]) (by linarith only [h])

lemma plane_nonneg (ql : 1/5 ≤ q) (qh : q < 1) (_tl : 0 ≤ t) (tu : t ≤ 3/20) :
    0 ≤ plane t (frontier q) (line (dg q) (tilt q) (frontier q)) := by
  let m := line (dg q) (tilt q) (frontier q)
  have kf := dg_frontier ql qh
  have mk : m ≤ dg q :=
    sub_le_self _ (mul_nonneg (tilt_nonneg ql qh) (sub_nonneg.mpr kf))
  have mu := mk.trans (dg_bound (show 0 ≤ q by linarith) qh.le).2
  change 0 ≤ plane t (frontier q) m
  unfold plane
  linarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr mu),
    mul_nonneg (show 0 ≤ 1-2*t by linarith) (sub_nonneg.mpr (mk.trans kf))]

lemma cross_interval (ql : 1/5 ≤ q) (qh : q < 1) (tl : 0 ≤ t) (tu : t ≤ 3/20) :
    dg q ≤ crossAt q t ∧ crossAt q t ≤ dg q+t/2 := by
  have th : t < 1 := by linarith
  have dp := denom_pos ql qh th
  have vp := (live_pos ql).le
  have kp := (ClockFive.limits (show 0 < q by linarith) qh).1
  have ku := (dg_bound (show 0 ≤ q by linarith) qh.le).2
  have hc : (cst 1 1 : ℝ) = 1/2 := by norm_num [cst]
  have vl : liveF q ≤ denomF q t := by
    rw [denomF,one_eq,hc,← tilt_eq ql qh]
    exact le_add_of_nonneg_right
      (mul_nonneg (by linarith) (mul_nonneg (tilt_nonneg ql qh) vp))
  have e := join_eq ql qh th
  rw [joinF,kF_eq,one_eq,hc] at e
  constructor
  · apply le_of_mul_le_mul_left _ dp
    linarith only [e,mul_nonneg (mul_nonneg tl (sub_nonneg.mpr ku)) vp]
  · apply le_of_mul_le_mul_left _ dp
    linarith only [e,mul_le_mul_of_nonneg_left vl tl,mul_nonneg (mul_nonneg tl kp.le) vp]

lemma cross_low (ql : 1/5 ≤ q) (qh : q < 1) (tl : 0 ≤ t) (tu : t ≤ 3/20) :
    dg q ≤ crossAt q t := (cross_interval ql qh tl tu).1

/-- The small angle places the intersection below the frontier, including near q=1. -/
lemma cross_high (ql : 1/5 ≤ q) (qh : q < 1) (tl : 0 ≤ t) (tu : t ≤ 1/1000000) :
    crossAt q t ≤ frontier q := by
  have qp : 0 ≤ q := by linarith
  have gl : 3/1000000+(1-q)/2 ≤ ClockGuard.g q := by
    unfold ClockGuard.g
    linarith only [qh,sq_nonneg (1-q),mul_nonneg qp (sq_nonneg (1-q))]
  have qg : 3/1000000 ≤ q*ClockGuard.g q := by
    linarith only [qh,mul_le_mul_of_nonneg_left gl qp,
      mul_nonneg (sub_nonneg.mpr ql) (sub_nonneg.mpr qh.le)]
  have kl := (dg_bound qp qh.le).1
  refine (cross_interval ql qh tl (show t ≤ 3/20 by linarith)).2.trans ?_
  unfold ClockTangent.frontier
  linarith only [tu, mul_le_mul kl qg (by norm_num) (by linarith only [kl])]

lemma safe_rows (ql : 1/5 ≤ q) (qh : q < 1) (tl : 0 ≤ t) (tu : t ≤ 3/20) :
    ∀ a ∈ corners q t (crossAt q t), band q a := by
  obtain ⟨kp,zp,zu,_,e,_⟩ := ClockFive.limits (show 0 < q by linarith) qh
  have tk := half_dg ql qh tu
  have kf := dg_frontier ql qh
  obtain ⟨kl,ku⟩ := cross_interval ql qh tl tu
  have kt : elapsed q*dg q ≤ 21/50 := by linarith
  have ut : elapsed q*crossAt q t ≤ 21/50 := by
    linarith only [e,ql,tu,mul_le_mul_of_nonneg_left ku zp.le,
      mul_le_mul_of_nonneg_right zu.le tl]
  have ht := (mul_le_mul_of_nonneg_left tk zp.le).trans kt
  have row {A : ℝ} (al : 0 ≤ A) (au : elapsed q*A ≤ 21/50) (V N R : ℝ) :
      band q (obs A V N R) := by
    change ClockMean.L ≤ 1-elapsed q*A ∧ 1-elapsed q*A ≤ 1
    unfold ClockMean.L
    exact ⟨by linarith only [au],sub_le_self _ (mul_nonneg zp.le al)⟩
  have last := row (kp.le.trans kf) (frontier_time ql qh)
  let m := line (dg q) (tilt q) (frontier q)
  let v := line (dg q) (tilt q) (crossAt q t)
  rintro _ ⟨R,i,rfl⟩
  fin_cases i
  · exact row (A:=0) le_rfl (by norm_num) 0 0 R
  · exact row kp.le kt (dg q) 0 R
  · exact row (by linarith : 0 ≤ t/2) ht 0 (t/2) R
  · exact row (kp.le.trans kl) ut v (crossAt q t-v) R
  · exact last 0 0 R
  · exact last m 0 R
  · exact last 0 (plane t (frontier q) 0) R
  · exact last m (plane t (frontier q) m) R

lemma bounds_rows (ql : 1/5 ≤ q) (qh : q < 1) (tl : 0 ≤ t) (tu : t ≤ 3/20) :
    ∀ a ∈ corners q t (crossAt q t), 0 ≤ B q a ∧ B q a ≤ X q a := by
  have qp : 0 < q := by linarith
  obtain ⟨kp,zp,zu,_,_,_⟩ := ClockFive.limits qp qh
  have h := sub_pos.mpr zu
  have ku := (dg_bound qp.le qh.le).2
  have gl := (ClockGuard.zone qp.le qh.le).2.2.1
  have tz : elapsed q ≤ (1-elapsed q)*tilt q := by
    have e : (1-elapsed q)*tilt q =
        elapsed q*(269/500+461/1000*(q+ClockGuard.lift q))/(21/50) := by
      unfold tilt
      field_simp
    rw [e]
    linarith only [zp,mul_nonneg zp.le (add_nonneg qp.le gl)]
  have bound {A V : ℝ} (vl : 0 ≤ V) (vu : elapsed q*A+(1-elapsed q)*V ≤ 1) (N R : ℝ) :
      0 ≤ B q (obs A V N R) ∧ B q (obs A V N R) ≤ X q (obs A V N R) := by
    change 0 ≤ 1-elapsed q*A-(1-elapsed q)*V ∧ 1-elapsed q*A-(1-elapsed q)*V ≤ 1-elapsed q*A
    exact ⟨by linarith only [vu],sub_le_self _ (mul_nonneg h.le vl)⟩
  have onLine {A : ℝ} (ka : dg q ≤ A) (vl : 0 ≤ line (dg q) (tilt q) A) :=
    bound (A:=A) vl (by
      unfold line
      linarith only [ku,mul_le_mul_of_nonneg_right tz (sub_nonneg.mpr ka)])
  have tk := half_dg ql qh tu
  have kl := cross_low ql qh tl tu
  have ul : 0 ≤ line (dg q) (tilt q) (crossAt q t) := by
    rw [cross_eq ql qh (show t < 1 by linarith),seam]
    exact div_nonneg (sub_nonneg.mpr (tk.trans kl)) (by linarith)
  have last := onLine (dg_frontier ql qh) (line_nonneg ql qh)
  have zero := bound (A:=frontier q) (V:=0) le_rfl (by linarith only [frontier_time ql qh])
  let m := line (dg q) (tilt q) (frontier q)
  let v := line (dg q) (tilt q) (crossAt q t)
  rintro _ ⟨R,i,rfl⟩
  fin_cases i
  · exact bound (A:=0) (V:=0) le_rfl (by norm_num) 0 R
  · exact bound (A:=dg q) kp.le (by linarith only [ku]) 0 R
  · exact bound (A:=t/2) (V:=0) le_rfl
      (by linarith only [tu,mul_le_mul_of_nonneg_right zu.le tl]) (t/2) R
  · exact onLine kl ul (crossAt q t-v) R
  · exact zero 0 R
  · exact last 0 R
  · exact zero (plane t (frontier q) 0) R
  · exact last (plane t (frontier q) m) R

end
end ClockGrid
end

section
namespace ClockGrid
open LateSign ClockFive ClockEcho ClockTangent ClockExit
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

lemma ends_form (q t U : ℝ) (i : Fin 8) :
    ∃ (x y z : ℝ), ∀ R, ends q t U R i = obs x y z R := by
  fin_cases i <;> simp [ends] <;> exact ⟨_,_,_,fun _ => rfl⟩

lemma obs_prefix (x y z R : ℝ) (j : Fin 5) (hj : j.val < 4) :
    obs x y z 0 j = obs x y z R j := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> simp [obs]

lemma row_prefix_four (q t : ℝ) (i : Fin 8) (R : ℝ) (j : Fin 5) (hj : j.val < 4) :
    rowAt q t i j = ends q t (crossAt q t) R i j := by
  obtain ⟨x,y,z,h⟩ := ends_form q t (crossAt q t) i
  rw [rowAt,h 0,h R]
  exact obs_prefix x y z R j hj

lemma row_prefix (m : Sheet) (q t : ℝ) (i : Fin 8) (R : ℝ) (j : Fin 5) (hj : j.val < size m) :
    rowAt q t i j = ends q t (crossAt q t) R i j := by
  have n : size m ≤ 4 := by unfold size; split <;> decide
  exact row_prefix_four q t i R j (lt_of_lt_of_le hj n)

lemma Valid.smul2 {n : ℕ} {F : Plane} (h : Valid n F) (s : ℝ) (a b c : Row) :
    F a (fun j => s*b j) (fun j => s*c j) = s^2*F a b c := by
  have sc (a b c : Row) : F (fun j => s*a j) b c = s*F a b c := by
    obtain ⟨u,e⟩ := h.lin b c
    simp only [e,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h.cy a,sc,h.cy b,sc,h.cy c]
  ring

variable {m : Sheet} {q t u v Y : ℝ}

lemma cost_flat (h : shape m) (hf : m.compact = false) (u v Y : ℝ) (b c : Row) :
    cost m u v Y raiseN b c = 0 := by
  have g := cost_good h u v Y
  have hz : cost m u v Y raiseN b c = cost m u v Y (fun _ => 0) b c := by
    apply g.eq
    intro i hi
    simp [size,hf] at hi
    have e : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases e with rfl|rfl|rfl <;> rfl
  obtain ⟨d,p⟩ := g.lin b c
  rw [hz,p]
  simp

lemma curv_rows (h : shape m) (eq : qAt m.t u = q) (he : (angle m : ℝ) = t)
    (hl : 1/5 ≤ q) (hu : q < 1) (th : t < 1) (yp : 0 < Y)
    (p : ℕ) (hcurve : ∀ i j l : Fin 8, i ≤ j → j ≤ l → 0 ≤ curveF m u v i j l p) :
    ∀ a ∈ corners q t (crossAt q t), ∀ b ∈ corners q t (crossAt q t),
      ∀ c ∈ corners q t (crossAt q t), 0 ≤ curv m u v Y p a b c := by
  have good := raw_good h u v p
  have ok : sortedPay q t (crossAt q t) (fun _ => True) (curv m u v Y p) := by
    intro i j l _ _ _ ij jl R S T
    have sign := hcurve i j l ij jl
    change 0 ≤ rawB m u v p (basisF (qAt m.t u) (angle m) i)
      (basisF (qAt m.t u) (angle m) j) (basisF (qAt m.t u) (angle m) l) at sign
    rw [eq,he,basis_eq hl hu th i,basis_eq hl hu th j,basis_eq hl hu th l,good.smul3] at sign
    have nn := nonneg_of_mul_nonneg_right sign (pow_pos (axis_pos hl hu th) 3)
    rw [good.all_eq (row_prefix m q t i R) (row_prefix m q t j S) (row_prefix m q t l T)] at nn
    exact div_nonneg nn yp.le
  have f := curv_good h u v Y p
  have all := unsort_pay f.cy f.sw ok
  have sub : corners q t (crossAt q t) ⊆ selected q t (crossAt q t) (fun _ => True) := by
    rintro _ ⟨R,i,rfl⟩
    exact ⟨R,i,trivial,rfl⟩
  exact fun a ha b hb c hc => all a (sub ha) b (sub hb) c (sub hc)

lemma target_pair (h : shape m) (hl : 1/5 ≤ q) (hu : q < 1) (th : t < 1)
    (u v : ℝ) (a : Row) (i j : Fin 8) (R S : ℝ) :
    target m u v a (basisF q t i) (basisF q t j) =
      axis q t ^ 2 * target m u v a (ends q t (crossAt q t) R i) (ends q t (crossAt q t) S j) := by
  have g := target_good h u v
  rw [basis_eq hl hu th i,basis_eq hl hu th j,g.smul2]
  exact congrArg (axis q t ^ 2 * ·) (g.all_eq (fun _ _ => rfl)
    (row_prefix m q t i R) (row_prefix m q t j S))

lemma inert_row (hl : 1/5 ≤ q) (hu : q < 1) (th : t < 1) (i : Fin 8) (R : ℝ) :
    inert q t i = kF q*axis q t*ClockFive.B q (ends q t (crossAt q t) R i) := by
  rw [inert_eq hl hu th i,globalF]
  simp only [ClockFive.B,ClockFive.X,row_prefix_four q t i R 1 (by decide),
    row_prefix_four q t i R 2 (by decide)]

lemma slope_clear {k A Y D z b c T : ℝ} (kp : 0 < k) (ap : 0 < A) (yp : 0 < Y)
    (hs : 0 ≤ k^4*(A^2*T) + (14/25*(k*Y)-3/5*D)*(z*k)*(k*A*b)*(k*A*c)) :
    -(14/25-3/5*(D/k/Y))*z*b*c ≤ T/Y := by
  apply sub_nonneg.mp
  refine nonneg_of_mul_nonneg_right ?_ (mul_pos (mul_pos (pow_pos kp 4) (pow_pos ap 2)) yp)
  refine hs.trans_eq ?_
  field_simp <;> ring

lemma cost_slope (h : shape m) (eq : qAt m.t u = q) (he : (angle m : ℝ) = t)
    (hl : 1/5 ≤ q) (hu : q < 1) (th : t < 1) (yp : 0 < Y)
    (hy : Y = 1-elapsed q*act m.t q (dAt m.t v))
    (i j : Fin 8) (R S : ℝ) (p : ℕ) (hp : p ≠ 2) (sign : 0 ≤ slopeF m u v i j p) :
    let b := ends q t (crossAt q t) R i
    let c := ends q t (crossAt q t) S j
    slopeFloor q (readF m.t q (dAt m.t v)/kF q/Y) b c ≤ cost m u v Y (diff p) b c := by
  have byq := bandY_eq hl hu m.t (dAt m.t v)
  rw [← hy] at byq
  have live : liveF q = (1-elapsed q)*kF q := by
    rw [liveF_eq,kF_eq]
    exact (ClockFive.limits (show 0 < q by linarith) hu).2.2.2.2.2.symm
  have c1 : (cst 56 99 : ℝ) = 14/25 := by norm_num [cst]
  have c2 : (cst 60 99 : ℝ) = 3/5 := by norm_num [cst]
  simp only [slopeF,hp,if_false,eq,he,pw_real] at sign
  rw [target_pair h hl hu th u v (diff p) i j R S,byq,live,c1,c2,
    inert_row hl hu th i R,inert_row hl hu th j S] at sign
  exact slope_clear (kpos hl hu) (axis_pos hl hu th) yp sign

lemma cost_slopes (h : shape m) (eq : qAt m.t u = q) (he : (angle m : ℝ) = t)
    (hl : 1/5 ≤ q) (hu : q < 1) (th : t < 1) (yp : 0 < Y)
    (hy : Y = 1-elapsed q*act m.t q (dAt m.t v))
    (h01 : ∀ i j : Fin 8, i ≤ j → 0 ≤ slopeF m u v i j 0 ∧ 0 ≤ slopeF m u v i j 1)
    (h2 : ∀ i j : Fin 8, fiveRows i → fiveRows j → i ≤ j → 0 ≤ slopeF m u v i j 2) :
    (∀ b ∈ corners q t (crossAt q t), ∀ c ∈ corners q t (crossAt q t),
      slopeFloor q (readF m.t q (dAt m.t v)/kF q/Y) b c ≤ cost m u v Y raiseV b c ∧
      slopeFloor q (readF m.t q (dAt m.t v)/kF q/Y) b c ≤ cost m u v Y shiftV b c) ∧
    (∀ b ∈ selected q t (crossAt q t) fiveRows, ∀ c ∈ selected q t (crossAt q t) fiveRows,
      0 ≤ cost m u v Y raiseN b c) := by
  have d0 : (diff 0 : Row) = raiseV := by
    funext i; fin_cases i <;> norm_num [diff,obsF,raiseV,one_eq,zero_eq]
  have d1 : (diff 1 : Row) = shiftV := by
    funext i; fin_cases i <;> norm_num [diff,obsF,shiftV,one_eq,zero_eq]
  have d2 : (diff 2 : Row) = raiseN := by
    funext i; fin_cases i <;> norm_num [diff,obsF,raiseN,one_eq,zero_eq]
  have g := cost_good h u v Y
  refine slope_pairs g.cy g.sw ?_ ?_
  · intro i j ij R S
    have a := cost_slope h eq he hl hu th yp hy i j R S 0 (by decide) (h01 i j ij).1
    have b := cost_slope h eq he hl hu th yp hy i j R S 1 (by decide) (h01 i j ij).2
    rw [d0] at a
    rw [d1] at b
    exact ⟨a,b⟩
  · intro i j hi hj ij R S
    have a := h2 i j hi hj ij
    simp only [slopeF,if_true,eq,he,d2] at a
    rw [target_pair h hl hu th u v raiseN i j R S] at a
    exact div_nonneg (nonneg_of_mul_nonneg_right a (pow_pos (axis_pos hl hu th) 2)) yp.le

end
end ClockGrid
end

section
namespace ClockGrid
open LateSign ClockFive ClockExit ClockTangent ClockEcho
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

lemma quarter_eq (Y C : ℝ) : quarter Y C = ClockWait.area Y C (1/4) := by
  have a : accel0 Y = accel Y := by
    simp only [accel0,accel,ClockQuad.H,one_eq,cst]; push_cast; ring
  simp only [quarter,a,offer_cap,ClockWait.area,ClockEcho.bend,ClockEcho.waitCost,one_eq,half_eq,cst]
  push_cast; ring

lemma lossF_eq (r Y x y z : ℝ) : lossF r (r*Y) (r*x) (r*y) (r*z) = r^7*loss Y x y z := by
  rw [lossF,real_score,real_del]
  simp only [LateSign.sc,pw_real,cst]; push_cast; ring

lemma jointF_eq (r x y z a b c : ℝ) :
    jointF one (r*x) (r*y) (r*z) (r*a) (r*b) (r*c) = r^3*joint x y z a b c := by
  simp only [jointF,one_eq,ClockEcho.joint,ClockEcho.cross,pw_real,cst]; push_cast; ring

lemma KF_eq (w : ℝ) : KF one w = K w := by
  rw [one_eq]; simpa using real_KF 1 w one_ne_zero
lemma JF_eq (w : ℝ) : JF one w = J w := by
  rw [one_eq]; simpa using real_JF 1 w one_ne_zero
lemma gap_eq (br : Bool) (w : ℝ) : gapF br one w = ClockQuad.β-cut br-w := by
  rw [one_eq]; simpa using real_gap br 1 w
lemma gain_eq (br : Bool) (w g : ℝ) (wh : w ≤ 21/50) :
    gain w g = (ClockQuad.β-cut br-w)*credit w g br := by
  have hc : capF one w = cap w := by rw [one_eq]; simpa using real_cap 1 w
  rw [gain,velocity,hc,KF_eq,JF_eq,credit,mul_div_cancel₀ _ (gap_pos br w wh).ne',one_eq]

def atEnd (Y B : ℝ) : ℕ → ℝ
  | 0 => Y
  | 1 => ClockMean.L
  | _ => B
def lowerC (m : Tile) (q d Y : ℝ) := Y-readF m q d/kF q

lemma cor_eq (m : Sheet) (q d Y r x y z : ℝ) (e : ℕ) (ql : 1/5 ≤ q) (qh : q < 1)
    (low : m.theta ≠ 0 → m.t.band = 0) (yl : ClockMean.L ≤ Y)
    (hy : Y = 1-elapsed q*act m.t q d)
    (l : e ≠ 0 → atEnd Y (lowerC m.t q d Y) e ≤ ClockMean.L) :
    correction m q d r (r*x) (r*y) (r*z) (decide (e ≤ 1)) =
      kF q*r^7*(part m*ClockWait.area Y (min (atEnd Y (lowerC m.t q d Y) e) ClockMean.L) (1/4)*
        ClockMean.L^2*((x-ClockMean.L)+(y-ClockMean.L)+(z-ClockMean.L))) := by
  by_cases h : m.theta = 0
  · simp [correction,h,part,cst,zero_eq]
  have a := low h
  have b : lowY q d = Y := (lowY_eq ql qh m.t a d).trans hy.symm
  have j : (if decide (e ≤ 1) then (L:ℝ) else Y-cap0 Y) =
      min (atEnd Y (lowerC m.t q d Y) e) ClockMean.L := by
    match e with
    | 0 => simp [atEnd,low_eq,min_eq_right yl]
    | 1 => simp [atEnd,low_eq]
    | i+2 =>
      rw [min_eq_left (l (by omega))]
      simp only [atEnd,lowerC,readF,a,b,mul_div_cancel_left₀ _ (kpos ql qh).ne']
      simp
  simp only [correction,h,↓reduceIte,b,j]
  simp only [low_eq,quarter_eq,pw_real]
  ring

def money (m : Sheet) (q d Y r x y z : ℝ) (e : ℕ) :=
  let M := axis q (angle m)
  let s := kF q*scoreF m.t.br r (M*bandY m.t q d) x y z+
    correction m q d r x y z (decide (e ≤ 1))
  if e = 0 then
    s+(one-part m)*(kF q*lossF r (M*bandY m.t q d) x y z-
      bandY m.t q d*cst 50 28*lossF r (r*L) x y z)
  else s

def net (m : Sheet) (C Y x y z : ℝ) :=
  Y*(x*y*z)-delta m.t.br-21/1000000000-bill C Y (part m)
    (ClockWait.area Y (min C ClockMean.L) (1/4)) x y z

lemma money_eq (m : Sheet) (q d Y x y z : ℝ) (e : ℕ) (ql : 1/5 ≤ q) (qh : q < 1)
    (low : m.theta ≠ 0 → m.t.band = 0) (yl : ClockMean.L ≤ Y)
    (hy : Y = 1-elapsed q*act m.t q d)
    (l : e ≠ 0 → atEnd Y (lowerC m.t q d Y) e ≤ ClockMean.L) :
    let r := globalF q (angle m)
    money m q d Y r (r*x) (r*y) (r*z) e =
      kF q*r^7*net m (atEnd Y (lowerC m.t q d Y) e) Y x y z := by
  intro r
  have byy : bandY m.t q d = kF q*Y := by rw [bandY_eq ql qh,←hy]
  have my : axis q (angle m)*bandY m.t q d = r*Y := by rw [byy]; unfold r globalF; ring
  simp only [money,my,real_score,cor_eq m q d Y r x y z e ql qh low yl hy l,lossF_eq,one_eq,low_eq]
  rw [byy]
  by_cases h : e = 0
  · subst e
    have p : 0 < Y := lt_of_lt_of_le (by norm_num [ClockMean.L]) yl
    have eq : Y/(Y/ClockMean.L) = ClockMean.L := by field_simp
    have inv : (cst 50 28:ℝ) = 1/ClockMean.L := by norm_num [cst,ClockMean.L]
    simp only [atEnd,if_true,LateSign.sc,inv,net,ClockTangent.bill,ClockEdge.sc_of_high yl,eq,ClockTangent.mix]
    ring
  · simp only [h,↓reduceIte,LateSign.sc,net,ClockTangent.bill,ClockEdge.one_of_low (l h),div_one,ClockTangent.mix]
    ring

end
end ClockGrid
end

section
namespace ClockGrid
open LateSign ClockFive ClockExit ClockTangent ClockEcho
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def payment (q Y w γ θ : ℝ) (br : Bool) (G : Plane) (C : ℝ) (a b c : Row) :=
  pay q C Y w ((Y-C)/Y) (credit w γ br) (delta br) θ
    (ClockWait.area Y (min C ClockMean.L) (1/4)) G a b c

def startPay (q Y w γ : ℝ) (br : Bool) (G : Plane) (a b c : Row) :=
  charge Y w 0 (credit w γ br) (delta br) (X q a) (X q b) (X q c) (B q a) (B q b) (B q c)
    -J w*G a b c

def addPay (q Y w : ℝ) (a b c : Row) :=
  let x := X q a
  let y := X q b
  let z := X q c
  let r := B q a
  let s := B q b
  let t := B q c
  mixT w (x*y*z) (r*s*t) (joint x y z r s t)/Y

lemma payment_affine (q Y w γ θ : ℝ) (br : Bool) (G : Plane) (C : ℝ) (a b c : Row) :
    payment q Y w γ θ br G C a b c = ClockEdge.profit Y (X q a) (X q b) (X q c)
      (startPay q Y w γ br G a b c) (addPay q Y w a b c) (credit w γ br) θ C := by
  simp only [payment,pay,ClockEdge.profit,startPay,addPay,charge,mixT,cst]
  push_cast
  ring

lemma payment_at {q Y w γ θ B0 C : ℝ} {br : Bool} {G : Plane} {a b c : Row}
    (hy : ClockMean.L < Y) (yu : Y ≤ 1) (bc : B0 ≤ C) (cy : C ≤ Y)
    (sx : band q a) (sy : band q b) (sz : band q c)
    (hg : 0 ≤ credit w γ br) (ht : θ ≤ 1)
    (ey : 0 ≤ payment q Y w γ θ br G Y a b c)
    (ends :
      (B0 ≤ ClockMean.L ∧ 0 ≤ payment q Y w γ θ br G B0 a b c ∧
       0 ≤ payment q Y w γ θ br G ClockMean.L a b c) ∨
      (ClockMean.L ≤ B0 ∧ 0 ≤ (Y-B0)*payment q Y w γ θ br G ClockMean.L a b c +
        (B0-ClockMean.L)*payment q Y w γ θ br G Y a b c)) :
    0 ≤ payment q Y w γ θ br G C a b c := by
  simp only [payment_affine] at ey ends ⊢
  exact ClockEdge.sufficient _ _ hy yu bc cy sx sy sz hg ht ey ends

lemma mixT_eq (r w x y z a b c : ℝ) :
    mixT w (r*x*(r*y)*(r*z)) (r*a*(r*b)*(r*c)) (r^3*joint x y z a b c) =
      r^3*mixT w (x*y*z) (a*b*c) (joint x y z a b c) := by
  unfold mixT
  ring

def payScale (m : Sheet) (q Y w : ℝ) :=
  (ClockQuad.β-cut m.t.br-w)*Y*kF q^2*globalF q (angle m)^7

lemma payScale_pos {q w Y : ℝ} (m : Sheet) (ql : 1/5 ≤ q) (qh : q < 1) (th : (angle m:ℝ) < 1)
    (yp : 0 < Y) (wh : w ≤ 21/50) : 0 < payScale m q Y w := by
  have a := kpos ql qh
  have b := axis_pos ql qh th
  have c := gap_pos m.t.br w wh
  unfold payScale globalF
  positivity

def testPay (m : Sheet) (u v w q Y C : ℝ) (i j l : Fin 8) :=
  let row := rowAt q (angle m)
  payment q Y w (gammaAt m.t u) (part m) m.t.br (cost m u v Y) C (row i) (row j) (row l)

lemma scaledTarget {m : Sheet} (h : shape m) (u v q Y : ℝ) (i j l : Fin 8)
    (ql : 1/5 ≤ q) (qh : q < 1) (th : (angle m:ℝ) < 1) (yp : 0 < Y) :
    let t := angle m
    let row := basisF q t
    let a := rowAt q t
    pw (kF q) 9*pw (axis q t) 4*target m u v (row i) (row j) (row l) =
      kF q^2*globalF q t^7*Y*cost m u v Y (a i) (a j) (a l) := by
  dsimp only
  simp only [basis_eq ql qh th,(target_good h u v).smul3,pw_real,globalF,cost]
  field_simp

def amountDue (m : Tile) (q d _Y : ℝ) (e : ℕ) :=
  match e with
  | 0 => (zeroF:ℝ)
  | 1 => bandY m q d-kF q*L
  | _ => readF m q d

lemma due_eq (m : Tile) (q d Y : ℝ) (e : ℕ) (kp : 0 < kF q) (byy : bandY m q d = kF q*Y) :
    amountDue m q d Y e = kF q*(Y-atEnd Y (lowerC m q d Y) e) := by
  match e with
  | 0 => simp [amountDue,atEnd,zero_eq]
  | 1 => rw [amountDue,atEnd,byy,low_eq]; ring
  | _+2 => rw [amountDue,atEnd,lowerC,sub_sub_cancel,mul_div_cancel₀ _ kp.ne'] <;> omega

set_option maxHeartbeats 600000

lemma scalar_payment (D g k Y r N C T K J G x y z a b c : ℝ) (yp : 0 < Y) :
    D*g*(k*Y*(k*r^7*N)) + D*
      (k*r^4*(k*(Y-C)*(r^3*T)-k*Y*K*(r*x*(r*y)*(r*z)-r*a*(r*b)*(r*c))) -
        J*(k^2*r^7*Y*G)) =
    D*Y*k^2*r^7*(g*N-K*(x*y*z-a*b*c)+(Y-C)/Y*T-J*G) := by
  field_simp
  ring

lemma payment_repr (m : Sheet) (q w Y C γ : ℝ) (G : Plane) (a b c : Row) :
    payment q Y w γ (part m) m.t.br G C a b c =
      credit w γ m.t.br*net m C Y (X q a) (X q b) (X q c) -
      K w*(X q a*X q b*X q c-B q a*B q b*B q c) +
      (Y-C)/Y*mixT w (X q a*X q b*X q c) (B q a*B q b*B q c)
        (joint (X q a) (X q b) (X q c) (B q a) (B q b) (B q c)) - J w*G a b c := by
  simp only [payment,pay,charge,net,mixT,cst]
  push_cast
  ring

lemma edge_body (m : Sheet) (u v w q Y : ℝ) (i j l : Fin 8) (e : ℕ)
    (ql : 1/5 ≤ q) (qh : q < 1) (th : (angle m:ℝ) < 1) (eq : qAt m.t u = q) :
  let d := dAt m.t v
  let a := rowAt q (angle m)
  let X' := fun i => X q (a i)
  let B' := fun i => B q (a i)
  let r := globalF q (angle m)
  let k := kF q
  let t := (angle m : ℝ)
  edgeF m u v w i j l e =
    gain w (gammaAt m.t u)*(bandY m.t q d*money m q d Y r (r*X' i) (r*X' j) (r*X' l) e) +
    gapF m.t.br one w *
    (k*pw r 4*(amountDue m.t q d Y e*mixT w (r*X' i*(r*X' j)*(r*X' l)) (r*B' i*(r*B' j)*(r*B' l))
      (jointF one (r*X' i) (r*X' j) (r*X' l) (r*B' i) (r*B' j) (r*B' l))-
      bandY m.t q d*KF one w*(r*X' i*(r*X' j)*(r*X' l)-r*B' i*(r*B' j)*(r*B' l))) -
      JF one w*(pw k 9*pw (axis q t) 4*target m u v (basisF q t i) (basisF q t j) (basisF q t l))) := by
  intro d a X' B' r k t
  unfold edgeF
  rw [eq]
  dsimp only
  simp only [alive_eq ql qh th,inert_eq ql qh th] <;> rfl

lemma edge_eq {m : Sheet} (h : shape m) (u v w q Y : ℝ) (i j l : Fin 8) (e : ℕ)
    (ql : 1/5 ≤ q) (qh : q < 1) (th : (angle m:ℝ) < 1) (wh : w ≤ 21/50)
    (low : m.theta ≠ 0 → m.t.band = 0) (yl : ClockMean.L ≤ Y)
    (eq : qAt m.t u = q) (hy : Y = 1-elapsed q*act m.t q (dAt m.t v))
    (cl : e ≠ 0 → atEnd Y (lowerC m.t q (dAt m.t v) Y) e ≤ ClockMean.L) :
    edgeF m u v w i j l e =
      payScale m q Y w*testPay m u v w q Y (atEnd Y (lowerC m.t q (dAt m.t v) Y) e) i j l := by
  have yp : 0 < Y := lt_of_lt_of_le (by norm_num [ClockMean.L]) yl
  have byy : bandY m.t q (dAt m.t v) = kF q*Y := by rw [bandY_eq ql qh,show 1-elapsed q*act m.t q (dAt m.t v) = Y from hy.symm]
  have gm := money_eq m q (dAt m.t v) Y (X q (rowAt q (angle m) i)) (X q (rowAt q (angle m) j)) (X q (rowAt q (angle m) l)) e ql qh low yl hy cl
  have uR := scaledTarget h u v q Y i j l ql qh th yp
  have body := edge_body m u v w q Y i j l e ql qh th eq
  dsimp only at body gm uR
  rw [body]
  rw [gm,uR,due_eq _ _ _ _ _ (kpos ql qh) byy,byy,gain_eq m.t.br _ _ wh,
    gap_eq,KF_eq,JF_eq,jointF_eq,mixT_eq,pw_real]
  simp only [payScale,testPay,payment_repr m]
  exact scalar_payment _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ yp

end
end ClockGrid
end

section
namespace ClockGrid
open LateSign ClockFive ClockExit ClockTangent ClockEcho
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

def edgeCount (m : Sheet) : ℕ := if m.t.band = 2 then 2 else 3

lemma edge_pay {m : Sheet} (h : shape m) (u v w q Y C : ℝ) (i j l : Fin 8)
    (ql : 1/5 ≤ q) (qh : q < 1) (th : (angle m:ℝ) < 1) (wh : w ≤ 21/50)
    (low : m.theta ≠ 0 → m.t.band = 0) (yl : ClockMean.L < Y) (yu : Y ≤ 1) (cy : C ≤ Y)
    (eq : qAt m.t u = q) (hy : Y = 1-elapsed q*act m.t q (dAt m.t v))
    (bc : lowerC m.t q (dAt m.t v) Y ≤ C)
    (lb : m.t.band ≠ 2 → lowerC m.t q (dAt m.t v) Y ≤ ClockMean.L)
    (ub : m.t.band = 2 → ClockMean.L ≤ lowerC m.t q (dAt m.t v) Y)
    (gn : 0 ≤ credit w (gammaAt m.t u) m.t.br) (pt : (part m : ℝ) ≤ 1)
    (s : ∀ i : Fin 8, band q (rowAt q (angle m) i))
    (checks : ∀ e < edgeCount m, 0 ≤ endF m u v w i j l e) :
    0 ≤ testPay m u v w q Y C i j l := by
  let B0 := lowerC m.t q (dAt m.t v) Y
  have yp : 0 < Y := lt_of_lt_of_le (by norm_num [ClockMean.L]) yl.le
  have kp := kpos ql qh
  have ep := payScale_pos m ql qh th yp wh
  have f := edge_eq h u v w q Y i j l
  have h0 : edgeF m u v w i j l 0 = payScale m q Y w*testPay m u v w q Y Y i j l :=
    f 0 ql qh th wh low yl.le eq hy (by simp)
  have h1 : edgeF m u v w i j l 1 = payScale m q Y w*testPay m u v w q Y ClockMean.L i j l :=
    f 1 ql qh th wh low yl.le eq hy (fun _ => le_rfl)
  have zero := checks 0 (by unfold edgeCount; split <;> decide)
  simp only [endF,ne_eq,not_true_eq_false,and_false,↓reduceIte,h0] at zero
  have one' := checks 1 (by unfold edgeCount; split <;> decide)
  refine payment_at yl yu bc cy (s i) (s j) (s l) gn pt (nonneg_of_mul_nonneg_right zero ep) ?_
  by_cases h2 : m.t.band = 2
  · refine Or.inr ⟨ub h2,?_⟩
    have rd : readF m.t q (dAt m.t v) = kF q*(Y-B0) := by
      unfold B0 lowerC; rw [sub_sub_cancel,mul_div_cancel₀ _ kp.ne']
    simp only [endF,h2,ne_eq,one_ne_zero,not_false_eq_true,and_self,↓reduceIte,
      eq,h0,h1,bandY_eq ql qh,← hy,low_eq,rd] at one'
    apply nonneg_of_mul_nonneg_right _ (mul_pos kp ep)
    change 0 ≤ kF q*payScale m q Y w*((Y-B0)*testPay m u v w q Y ClockMean.L i j l+
      (B0-ClockMean.L)*testPay m u v w q Y Y i j l)
    linarith only [one']
  · have h3 : edgeF m u v w i j l 2 = payScale m q Y w*testPay m u v w q Y B0 i j l :=
      f 2 ql qh th wh low yl.le eq hy (fun _ => lb h2)
    have two := checks 2 (by simp [edgeCount,h2])
    simp only [endF,h2,false_and,↓reduceIte,h3,h1] at one' two
    exact Or.inl ⟨lb h2,nonneg_of_mul_nonneg_right two ep,nonneg_of_mul_nonneg_right one' ep⟩

lemma neglect (q t S : ℝ) (i : Fin 8) (j : Fin 5) (hj : j.val < 4) :
    ends q t (crossAt q t) S i j = rowAt q t i j := by
  exact (row_prefix_four q t i S j hj).symm

lemma exactly (q t S : ℝ) (i : Fin 8) :
    X q (ends q t (crossAt q t) S i) = X q (rowAt q t i) ∧
    B q (ends q t (crossAt q t) S i) = B q (rowAt q t i) := by
  simp only [B,X,neglect q t S i 1 (by decide),neglect q t S i 2 (by decide),and_self]

lemma pay_zero {m : Sheet} (h : shape m) (u v w q Y C : ℝ) (i j l : Fin 8)
    (R S T : ℝ) :
    let t := (angle m : ℝ)
    let r := ends q t (crossAt q t)
    payment q Y w (gammaAt m.t u) (part m) m.t.br (cost m u v Y) C
      (r R i) (r S j) (r T l) = testPay m u v w q Y C i j l := by
  intro t r
  have g (s : ℝ) (i : Fin 8) (k : Fin 5) (hk : k.val < size m) :
      r s i k = rowAt q t i k := by
    exact neglect q t s i k (lt_of_lt_of_le hk (by unfold size; split <;> decide))
  have c := (cost_good h u v Y).all_eq (g R i) (g S j) (g T l)
  dsimp only [testPay,payment,pay]
  rw [c,(exactly q t R i).1,(exactly q t R i).2,(exactly q t S j).1,(exactly q t S j).2,
    (exactly q t T l).1,(exactly q t T l).2]

end
end ClockGrid
end

open ClockGrid LateSign ClockFive ClockExit ClockTangent ClockEcho in
theorem condorcet_clock_quartic_payment {m : Sheet} (h : shape m) (u v w q Y C : ℝ) (i j l : Fin 8)
    (ql : 1/5 ≤ q) (qh : q < 1) (th : (angle m:ℝ) < 1) (wh : w ≤ 21/50)
    (low : m.theta ≠ 0 → m.t.band = 0) (yl : ClockMean.L < Y) (yu : Y ≤ 1) (cy : C ≤ Y)
    (eq : qAt m.t u = q) (hy : Y = 1-elapsed q*act m.t q (dAt m.t v))
    (bc : lowerC m.t q (dAt m.t v) Y ≤ C)
    (lb : m.t.band ≠ 2 → lowerC m.t q (dAt m.t v) Y ≤ ClockMean.L)
    (ub : m.t.band = 2 → ClockMean.L ≤ lowerC m.t q (dAt m.t v) Y)
    (gn : 0 ≤ credit w (gammaAt m.t u) m.t.br) (pt : (part m : ℝ) ≤ 1)
    (s : ∀ i : Fin 8, band q (rowAt q (angle m) i))
    (checks : ∀ e < edgeCount m, 0 ≤ endF m u v w i j l e) :
    0 ≤ testPay m u v w q Y C i j l := by
  exact ClockGrid.edge_pay h u v w q Y C i j l ql qh th wh low yl yu cy eq hy bc lb ub gn pt s checks
