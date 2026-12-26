import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockTangentVertices
import AFTD.Kb.GameTheoryEconomics.CondorcetClockTangentChord
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFiveReduction
import AFTD.Kb.GameTheoryEconomics.CondorcetClockWaitingSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementFive
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFiveBudget
import AFTD.Kb.GameTheoryEconomics.CondorcetClockQuinticFloor
import AFTD.Kb.GameTheoryEconomics.CondorcetClockScaledSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSpreadPerspective

/-!
# condorcet_clock_tangent_budget

Topic: social_choice   Node: ef6482c52440

Provenance: helper lemma. OP-4157, IN-2762. Private drift for one shared input. See state/campaigns/condorcet_four_tools/tangent.md and experiments 78712, 78723, 78792.

Testing the private terminal budget at every triple from a set of safe moment rows suffices on the separately filled set of rows, for every convex combination of the common scaled loss and the unscaled loss with a waiting payment.
-/

namespace ClockTangent
open ClockFive ClockEcho ClockMean Finset
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

def ends (q t U : ℝ) (r : ℝ) : Fin 8 → Row :=
  let k := dg q
  let b := tilt q
  let f := frontier q
  let m := line k b f
  ![obs 0 0 0 r, obs k k 0 r, obs (t/2) 0 (t/2) r, obs U (line k b U) (U-line k b U) r,
    obs f 0 0 r, obs f m 0 r, obs f 0 (plane t f 0) r, obs f m (plane t f m) r]

def corners (q t U : ℝ) := {p : Row | ∃ (r : ℝ) (i : Fin 8), ends q t U r i = p}

def filled (S : Set Row) (u : Row) : Prop :=
  ∀ P : Row → Prop, (∀ r, solid (fun a b c => P (obs a b c r))) →
    (∀ p ∈ S, P p) → P u

lemma inside {q t U : ℝ} (ql : 1/5 ≤ q) (qh : q < 1)
    (tl : 0 < t) (th : t < 1) (joint : line (dg q) (tilt q) U = seam t U)
    (A V N R : ℝ) (v0 : 0 ≤ V) (va : V ≤ A) (low : ClockGuard.bound q ≤ 1-elapsed q*A)
    (speed : (1-elapsed q)*V ≤ ClockEcho.cap (elapsed q*A))
    (n0 : 0 ≤ N) (na : N ≤ A-V) (nt : N ≤ plane t A V) :
    filled (corners q t U) (obs A V N R) := by
  intro P cv ok
  obtain ⟨af,vc⟩ := condorcet_clock_tangent_chord q A V ql qh va low speed
  have tested (i : Fin 8) := ok (ends q t U R i) ⟨R,i,rfl⟩
  exact condorcet_clock_tangent_vertices _ (cv R) _ _ _ _ _ tl th (tilt_nonneg ql qh) joint
    (tested 0) (tested 1) (tested 2) (tested 3) (tested 4) (tested 5) (tested 6) (tested 7)
    A V N v0 va af vc n0 na nt

def blend (t : ℝ) (a b : Row) : Row := fun j => mix t (a j) (b j)

lemma fill {P : Row → Prop} {S : Set Row} {a : Row} (pa : filled S a)
    (closed : ∀ (a b : Row) (t : ℝ), 0 ≤ t → t ≤ 1 → P a → P b → P (blend t a b))
    (ok : ∀ b ∈ S, P b) : P a := by
  apply pa P _ ok
  intro r u v w x y z t lt ht h e
  have eq : blend t (obs u v w r) (obs x y z r) =
      obs (mix t u x) (mix t v y) (mix t w z) r := by
    funext i
    fin_cases i <;> simp [blend,obs,mix] <;> ring
  rw [← eq]
  exact closed _ _ t lt ht h e

lemma linear_mix {F : Plane} (lin : straight F) (a b c d : Row) (s : ℝ) :
    F (blend s a b) c d = mix s (F a c d) (F b c d) := by
  obtain ⟨v,e⟩ := lin c d
  simp only [e,blend,mix,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

lemma fill_three {P : Row → Row → Row → Prop} {S : Set Row}
    (cy : ∀ a b c, P a b c → P b c a)
    (closed : ∀ (c d a b : Row) (t : ℝ), 0 ≤ t → t ≤ 1 → P a c d → P b c d → P (blend t a b) c d)
    (ok : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, P a b c)
    {a b c : Row} (ha : filled S a) (hb : filled S b) (hc : filled S c) : P a b c := by
  refine fill (P:=fun x => P x b c) ha (closed b c) fun u hu => cy _ _ _ ?_
  refine fill (P:=fun x => P x u b) hc (closed u b) fun v hv => cy _ _ _ ?_
  exact fill (P:=fun x => P x v u) hb (closed v u) fun w hw => ok w hw v hv u hu

lemma mix_nn {t x y : ℝ} (tl : 0 ≤ t) (th : t ≤ 1) (xl : 0 ≤ x) (yl : 0 ≤ y) :
    0 ≤ mix t x y := add_nonneg (mul_nonneg (sub_nonneg.mpr th) xl) (mul_nonneg tl yl)

lemma linear_fill {F : Plane} {S : Set Row} (lin : straight F) (cy : cycles F)
    (ok : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, 0 ≤ F a b c)
    {a b c : Row} (ha : filled S a) (hb : filled S b) (hc : filled S c) : 0 ≤ F a b c := by
  refine fill_three (P:=fun x y z => 0 ≤ F x y z) (fun x y z h => (cy x y z) ▸ h) ?_ ok ha hb hc
  intro u v x y t tl th p r
  rw [linear_mix lin]; exact mix_nn tl th p r

def bill (C Y θ e x y z : ℝ) :=
  mix θ (ClockMean.sc C*loss (Y/ClockMean.sc C) x y z)
    (loss Y x y z-e*L^2*((x-L)+(y-L)+(z-L)))

def pay (q C Y w r g j θ e : ℝ) (G : Plane) (a b c : Row) :=
  charge Y w r g j (X q a) (X q b) (X q c) (B q a) (B q b) (B q c) -
    g*bill C Y θ e (X q a) (X q b) (X q c) - ClockEcho.J w*G a b c

lemma mix_mono {t x y v w : ℝ} (l : 0 ≤ t) (u : t ≤ 1) (a : x ≤ v) (b : y ≤ w) :
    mix t x y ≤ mix t v w :=
  add_le_add (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr u)) (mul_le_mul_of_nonneg_left b l)

lemma mix_both (s x : ℝ) : mix s x x = x := by unfold mix; ring

lemma mix_band {x y : ℝ} (a : L ≤ x ∧ x ≤ 1) (b : L ≤ y ∧ y ≤ 1)
    {s : ℝ} (l : 0 ≤ s) (u : s ≤ 1) : L ≤ mix s x y ∧ mix s x y ≤ 1 :=
  ⟨(mix_both s L).symm.le.trans (mix_mono l u a.1 b.1),
    (mix_mono l u a.2 b.2).trans_eq (mix_both s 1)⟩

lemma mix_loss {x y z d Y s : ℝ} (a : L ≤ x ∧ x ≤ 1) (b : L ≤ y ∧ y ≤ 1)
    (c : L ≤ z ∧ z ≤ 1) (v : L ≤ d ∧ d ≤ 1) (yl : L ≤ Y) (yu : Y ≤ 1)
    (l : 0 ≤ s) (u : s ≤ 1) :
    loss Y (mix s x y) z d ≤ mix s (loss Y x z d) (loss Y y z d) := by
  obtain ⟨ml,mh⟩ := mix_band a b l u
  obtain ⟨t,h⟩ := loss_line ml mh c.1 c.2 v.1 v.2 yl yu
  have k := mix_mono l u (h x a.1 a.2) (h y b.1 b.2)
  apply le_trans _ k
  unfold mix; exact le_of_eq (by ring)

lemma mix_bill {x y z d Y C θ s : ℝ} (e : ℝ) (a : L ≤ x ∧ x ≤ 1) (b : L ≤ y ∧ y ≤ 1)
    (c : L ≤ z ∧ z ≤ 1) (v : L ≤ d ∧ d ≤ 1) (yl : L ≤ Y) (yu : Y ≤ 1) (cy : C ≤ Y)
    (tl : 0 ≤ θ) (tu : θ ≤ 1) (l : 0 ≤ s) (u : s ≤ 1) :
    bill C Y θ e (mix s x y) z d ≤ mix s (bill C Y θ e x z d) (bill C Y θ e y z d) := by
  have h := mul_le_mul_of_nonneg_left (mix_loss a b c v (scale_lo yl cy) (scale_hi yu) l u)
    (scale_pos C).le
  have k := mix_loss a b c v yl yu l u
  unfold bill
  unfold mix at *
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr tu),mul_le_mul_of_nonneg_left k tl]

end
end ClockTangent

namespace ClockTangent
open ClockFive ClockEcho ClockMean Finset
noncomputable section
set_option maxHeartbeats 5000000

lemma pay_mix {q C Y w r g j θ e : ℝ} {G : Plane} (lin : straight G)
    (yl : L ≤ Y) (yu : Y ≤ 1) (cy : C ≤ Y) (gn : 0 ≤ g) (tl : 0 ≤ θ) (tu : θ ≤ 1)
    {a b c d : Row} (pa : band q a) (pb : band q b) (pc : band q c) (pd : band q d)
    {t : ℝ} (lt : 0 ≤ t) (ht : t ≤ 1)
    (a0 : 0 ≤ pay q C Y w r g j θ e G a c d) (b0 : 0 ≤ pay q C Y w r g j θ e G b c d) :
    band q (blend t a b) ∧ 0 ≤ pay q C Y w r g j θ e G (blend t a b) c d := by
  have ex : X q (blend t a b) = mix t (X q a) (X q b) := by unfold X blend mix; ring
  have eb : B q (blend t a b) = mix t (B q a) (B q b) := by unfold ClockFive.B blend mix X; ring
  constructor
  · unfold band; rw [ex]; exact mix_band pa pb lt ht
  have z := mix_nn lt ht a0 b0
  obtain ⟨u,v,s,h⟩ := charge_form Y w r g j (X q c) (X q d) (B q c) (B q d)
  have m := mul_le_mul_of_nonneg_left (mix_bill e pa pb pc pd yl yu cy tl tu lt ht) gn
  unfold pay at z ⊢
  rw [linear_mix lin,ex,eb,h]
  rw [h,h] at z
  unfold mix at z m ⊢
  linarith only [z,m]

lemma pay_cyclic {G : Plane} (cy : cycles G) (q C Y w r g j θ e : ℝ) :
    cycles (pay q C Y w r g j θ e G) := by
  intro a b c
  have u : bill C Y θ e (X q a) (X q b) (X q c) = bill C Y θ e (X q b) (X q c) (X q a) := by
    dsimp only [bill,loss,mix]; ring
  rw [pay,pay,cy a,u]
  dsimp only [charge,joint,ClockEcho.cross]
  ring

end
end ClockTangent

open ClockTangent ClockFive ClockMean
set_option maxHeartbeats 6000000

theorem condorcet_clock_tangent_budget
    (q C Y w r g j θ e : ℝ) (G : Plane) (S : Set Row)
    (yl : L ≤ Y) (yu : Y ≤ 1) (cy : C ≤ Y) (gn : 0 ≤ g) (tl : 0 ≤ θ) (tu : θ ≤ 1)
    (lin : straight G) (per : cycles G)
    (safe : ∀ a ∈ S, band q a)
    (ok : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, 0 ≤ pay q C Y w r g j θ e G a b c)
    {a b c : Row} (ha : filled S a) (hb : filled S b) (hc : filled S c) :
    0 ≤ pay q C Y w r g j θ e G a b c := by
  let P (x y z : Row) := band q x ∧ band q y ∧ band q z ∧ 0 ≤ pay q C Y w r g j θ e G x y z
  have cyc (x y z) (h : P x y z) : P y z x :=
    ⟨h.2.1,h.2.2.1,h.1,h.2.2.2.trans_eq (pay_cyclic per q C Y w r g j θ e x y z)⟩
  have mid (x y u v : Row) (t : ℝ) (lt : 0 ≤ t) (ht : t ≤ 1) (p : P u x y) (s : P v x y) :
      P (blend t u v) x y := by
    obtain ⟨l,h⟩ := pay_mix lin yl yu cy gn tl tu p.1 s.1 p.2.1 p.2.2.1 lt ht p.2.2.2 s.2.2.2
    exact ⟨l,p.2.1,p.2.2.1,h⟩
  exact (fill_three (P:=P) cyc mid (fun x hx y hy z hz =>
    ⟨safe x hx,safe y hy,safe z hz,ok x hx y hy z hz⟩) ha hb hc).2.2.2
