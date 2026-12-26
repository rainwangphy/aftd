import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFiveReduction
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMixedEnvelope

/-!
# condorcet_clock_tangent_vertices

Topic: social_choice   Node: a606a8e08dfc

Provenance: helper lemma. OP-4157, IN-2762. Private drift for one shared input. See state/campaigns/condorcet_four_tools/tangent.md and experiments 78712, 78723, 78792.

A convex predicate in the three moments (A,V,N) holds on the region 0 ≤ V ≤ A ≤ F, V ≤ k−β(A−k), 0 ≤ N ≤ min(A−V,t²+(1−2t)A−(1−t)²V) if it holds at the eight indicated points. The slope β is nonnegative and 0<t<1. The intersection U of the two upper edges may lie beyond F.
-/

namespace ClockTangent
open ClockFive
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

def mix (t a b : ℝ) := (1-t)*a+t*b

def flat (P : ℝ → ℝ → Prop) : Prop :=
  ∀ a b c d t, 0 ≤ t → t ≤ 1 → P a b → P c d → P (mix t a c) (mix t b d)

def solid (P : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ a b c d e f t, 0 ≤ t → t ≤ 1 → P a b c → P d e f →
    P (mix t a d) (mix t b e) (mix t c f)

lemma level {P : ℝ → ℝ → ℝ → Prop} (cv : solid P) {f : ℝ → ℝ → ℝ}
    (lin : ∀ a b c d t, mix t (f a b) (f c d) = f (mix t a c) (mix t b d)) :
    flat fun a b => P a b (f a b) := by
  intro a b c d t tl th p q
  simpa only [lin] using cv _ _ _ _ _ _ t tl th p q

lemma along {P : ℝ → ℝ → Prop} (cv : flat P) {f : ℝ → ℝ}
    (lin : ∀ x y t, mix t (f x) (f y) = f (mix t x y))
    {a b x : ℝ} (u : P a (f a)) (v : P b (f b)) (l : a ≤ x) (h : x ≤ b) : P x (f x) := by
  obtain ⟨t,tl,th,e⟩ := ClockMean.lin l h
  have m := cv _ _ _ _ t tl th u v
  rwa [lin,show mix t a b = x from e.symm] at m

lemma vertical {P : ℝ → ℝ → Prop} (cv : flat P) {x a b v : ℝ}
    (u : P x a) (w : P x b) (l : a ≤ v) (h : v ≤ b) : P x v := by
  obtain ⟨t,tl,th,e⟩ := ClockMean.lin l h
  have m := cv _ _ _ _ t tl th u w
  rwa [show mix t x x = x by unfold mix; ring, show mix t a b = v from e.symm] at m

lemma climb {P : ℝ → ℝ → ℝ → Prop} (cv : solid P) {x y a b v : ℝ}
    (u : P x y a) (w : P x y b) (l : a ≤ v) (h : v ≤ b) : P x y v := by
  obtain ⟨t,tl,th,e⟩ := ClockMean.lin l h
  have m := cv _ _ _ _ _ _ t tl th u w
  rwa [show mix t x x = x by unfold mix; ring, show mix t y y = y by unfold mix; ring,
    show mix t a b = v from e.symm] at m

def line (k β x : ℝ) := k-β*(x-k)
def seam (t x : ℝ) := (x-t/2)/(1-t/2)
def plane (t x v : ℝ) := t^2+(1-2*t)*x-(1-t)^2*v

lemma roof {P : ℝ → ℝ → Prop} (cv : flat P) {k β a b x v : ℝ}
    (pa : P 0 0) (pk : P k k) (pb : P b (line k β b))
    (xl : 0 ≤ x) (xh : x ≤ b) (vx : v ≤ x) (vc : v ≤ line k β x)
    (v0 : P x a) (av : a ≤ v) : P x v := by
  rcases le_total x k with h|h
  · exact vertical cv v0 (along (f:=fun u => u) cv (by intros; rfl) pa pk xl h) av vx
  · have z : P k (line k β k) := by simpa [line] using pk
    exact vertical cv v0 (along (f:=line k β) cv (by intros; unfold line mix; ring) z pb h xh) av vc

lemma seam_eq {t x : ℝ} (tl : 0 < t) (th : t < 1) :
    plane t x (seam t x) = x-seam t x := by
  have e := div_mul_cancel₀ (x-t/2) (show 1-t/2 ≠ 0 by linarith)
  unfold plane seam
  linear_combination 2*t*e

lemma base {P : ℝ → ℝ → ℝ → Prop} (cv : solid P) {k β F A V : ℝ}
    (p0 : P 0 0 0) (pk : P k k 0) (pf : P F 0 0) (pm : P F (line k β F) 0)
    (v0 : 0 ≤ V) (va : V ≤ A) (af : A ≤ F) (vc : V ≤ line k β A) : P A V 0 := by
  have cf : flat (fun x y => P x y 0) := level (f:=fun _ _ => 0) cv (by intros; unfold mix; ring)
  exact roof cf p0 pk pm (v0.trans va) af va vc
    (along (f:=fun _ => 0) cf (by intros; unfold mix; ring) p0 pf (v0.trans va) af) v0

lemma lower {P : ℝ → ℝ → ℝ → Prop} (cv : solid P) {k β t U A V : ℝ}
    (th : t < 1) (joint : line k β U = seam t U)
    (p0 : P 0 0 0) (pk : P k k 0) (pc : P (t/2) 0 (t/2))
    (pu : P U (line k β U) (U-line k β U))
    (v0 : 0 ≤ V) (va : V ≤ A) (au : A ≤ U) (vc : V ≤ line k β A)
    (sv : seam t A ≤ V) : P A V (A-V) := by
  let Q := fun x y => P x y (x-y)
  have cf : flat Q := level (f:=fun x y => x-y) cv (by intros; unfold mix; ring)
  have o : Q 0 0 := by simpa [Q] using p0
  have j : Q k k := by simpa [Q] using pk
  have d : Q (t/2) 0 := by simpa [Q] using pc
  have h : Q U (line k β U) := pu
  rcases le_total A (t/2) with e|e
  · exact roof cf o j h (v0.trans va) au va vc
      (along (f:=fun _ => 0) cf (by intros; unfold mix; ring) o d (v0.trans va) e) v0
  · have i : Q (t/2) (seam t (t/2)) := by simpa [seam] using d
    have z : Q U (seam t U) := joint ▸ h
    exact roof cf o j h (v0.trans va) au va vc
      (along (f:=seam t) cf (by intros; unfold seam mix; ring) i z e au) sv

lemma higher {P : ℝ → ℝ → ℝ → Prop} (cv : solid P) {k β t F U A V : ℝ}
    (tl : 0 < t) (th : t < 1) (joint : line k β U = seam t U)
    (pc : P (t/2) 0 (t/2)) (pu : P U (line k β U) (U-line k β U))
    (pf : P F 0 (plane t F 0)) (pm : P F (line k β F) (plane t F (line k β F)))
    (v0 : 0 ≤ V) (af : A ≤ F) (vc : V ≤ line k β A)
    (vs : V ≤ seam t A) : P A V (plane t A V) := by
  let Q := fun x y => P x y (plane t x y)
  have cf : flat Q := level (f:=plane t) cv (by intros; unfold mix plane; ring)
  have i : Q (t/2) (seam t (t/2)) := by
    unfold Q; rw [seam_eq tl th]; simpa [seam] using pc
  have d : Q (t/2) 0 := by simpa [seam] using i
  have u : Q U (seam t U) := by unfold Q; rw [seam_eq tl th,← joint]; exact pu
  have j : Q U (line k β U) := by rw [joint]; exact u
  have l : t/2 ≤ A := by
    have e := v0.trans vs
    unfold seam at e
    have := (le_div_iff₀ (show 0 < 1-t/2 by linarith)).mp e
    linarith
  have b : Q A 0 := along (f:=fun _ => 0) cf (by intros; unfold mix; ring) d pf l af
  rcases le_total A U with a|a
  · exact vertical cf b (along (f:=seam t) cf (by intros; unfold mix seam; ring) i u l a) v0 vs
  · exact vertical cf b (along (f:=line k β) cf (by intros; unfold mix line; ring) j pm a af) v0 vc

end
end ClockTangent

open ClockTangent
set_option maxHeartbeats 4500000

theorem condorcet_clock_tangent_vertices
    (P : ℝ → ℝ → ℝ → Prop) (cv : solid P) (k β t F U : ℝ)
    (tl : 0 < t) (th : t < 1) (bp : 0 ≤ β) (joint : line k β U = seam t U)
    (p0 : P 0 0 0) (pk : P k k 0) (pc : P (t/2) 0 (t/2))
    (pu : P U (line k β U) (U-line k β U))
    (pf : P F 0 0) (pm : P F (line k β F) 0)
    (pf' : P F 0 (plane t F 0)) (pm' : P F (line k β F) (plane t F (line k β F)))
    (A V N : ℝ) (v0 : 0 ≤ V) (va : V ≤ A) (af : A ≤ F) (vc : V ≤ line k β A)
    (n0 : 0 ≤ N) (na : N ≤ A-V) (nt : N ≤ plane t A V) : P A V N := by
  have b := base cv p0 pk pf pm v0 va af vc
  rcases le_total V (seam t A) with z|z
  · exact climb cv b (higher cv tl th joint pc pu pf' pm' v0 af vc z) n0 nt
  · have u : A ≤ U := by
      by_contra! bad
      have s : seam t U < seam t A :=
        (div_lt_div_iff_of_pos_right (by linarith : 0 < 1-t/2)).mpr (by linarith)
      have l : line k β A ≤ line k β U := by
        unfold line; exact sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) bp) _
      exact (not_lt.mpr (z.trans (vc.trans (l.trans_eq joint)))) s
    exact climb cv b (lower cv th joint p0 pk pc pu v0 va u vc z) n0 na
