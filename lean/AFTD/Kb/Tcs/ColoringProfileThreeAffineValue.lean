import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileThreeNested
import AFTD.Kb.Tcs.ColoringProfileTripleEval
import AFTD.Kb.Tcs.ColoringProfileTripleScalar
import AFTD.Kb.Tcs.ColoringProfileRunningToNested
import AFTD.Kb.GameTheoryEconomics.Strict

/-!
# coloring_profile_three_affine_value

Topic: information   Node: 385069c09aca

Provenance: helper lemma. OP-4256, IN-3087. Prescribed unequal channel sizes, toward coloring_profile_nested_shared_optimum. Growth formula from arXiv:2612.27023 Theorem IV.13, bounded-size regime in arXiv:2612.29650 Theorem 11. Reuse the row deletion at a first zero from OP-3937 and the three-row integer exchange from OP-4256. Retain the threshold terms in the exchange and rounding argument for three rows. Compare the two ordered loads to the affine tests. Dilate the three intercepts at a smaller activity to gain strictness.

For a natural n let R,S,T be finite subsets of Fin n with |R|≤|S|≤|T|. Take real numbers z>0 with |T|z<1, E≥0, c≥1, A and L with L≤1−|T|z. Assume E+jz≤(1−|R|z+jz)(A+c jz) for every natural j≤|R| and A+c jz≤(1−|S|z+jz)(L+jz) for every natural j≤|S|. For 0<q<1 any real set function W on subsets of Fin n satisfying the signed vertex recurrence Rec on the three rows at qz has W(R∪S∪T)>qE.
-/

namespace ColorThreshold
noncomputable section
open ColoringTri
set_option maxHeartbeats 1600000

-- Threshold version of the three-row comparison. Retain the
-- polynomial error terms in the exchange and the two load changes.
private lemma lowerStep {x a c p q r B : ℝ} (hx : 0 < x) (hc : 0 ≤ c)
    (hB : 0 ≤ B) (xc : c+1 < x) (hz : ColoringTri.F x 0 a c c p q r < B)
    (hm : 0 ≤ x*(a-c)-q*r) (hu : x*(a-c)-q*r ≤ x)
    (hs : x-p ≤ c*p+c*(c+1)^2) :
    ColoringTri.G x (p+0+c+c) (q+0+a+c) (r+0+a+c) c (a-1) < B := by
  apply lt_of_mul_lt_mul_left _ hx.le
  rw [lowerValue]
  have h := mul_le_mul_of_nonneg_right
    (show x-p-c*p ≤ c*(c+1)^2 by linarith only [hs]) (sub_nonneg.mpr hu)
  have k := mul_nonneg (mul_nonneg hc (sq_nonneg (c+1))) hm
  have gap := mul_lt_mul_of_pos_left hz (show 0 < x-c-1 by linarith only [xc])
  linarith only [h,k,gap,mul_nonneg (show 0 ≤ c+1 by linarith only [hc]) hB]

private lemma raiseStep {x p c a t u B : ℝ} (hc : 1 ≤ c) (hp : 2 ≤ p)
    (hB : 0 ≤ B) (bp : B < x*p)
    (hs : c*p+c*(c+1)^2 < x-p)
    (hd : x*(ColoringTri.G x (p+0+c+c) t u c a-B) < x*(c*p)-c*B) :
    ColoringTri.G x (p+0+c+c) t u (c+1) a < B := by
  have cp : 0 < c*p := mul_pos (by linarith) (by linarith)
  have l : c*(p+c^2+2*c) < x-p-c := by linarith only [hs]
  have e : 0 < c := by linarith
  have f : 0 < p := by linarith
  have h : 0 < x-p-c := lt_trans (by positivity) l
  have hx : 0 < x := by linarith
  have j : 2*p+c ≤ (p-1)*(p+c^2+2*c) := by
    have z := mul_nonneg (show 0 ≤ p-2 by linarith) (show 0 ≤ p+c^2+2*c-1 by
      linarith only [hp,hc,sq_nonneg c])
    have w := mul_nonneg (show 0 ≤ c-1 by linarith) (show 0 ≤ c+2 by linarith)
    linarith only [z,w]
  have k : 2*c*p+c^2 ≤ (p-1)*(x-p-c) := by
    linarith only [mul_le_mul_of_nonneg_left j e.le,
      mul_le_mul_of_nonneg_left l.le (show 0 ≤ p-1 by linarith)]
  have vp : 0 < x-p-c+1 := by linarith only [h]
  have upper : B ≤ x*(c*p) :=
    bp.le.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left f.le hc) hx.le)
  have bound : (ColoringTri.G x (p+0+c+c) t u c a-B) * (x-p-c+1) + B < x*c*p := by
    apply lt_of_mul_lt_mul_left _ hx.le
    have b := mul_lt_mul_of_pos_right hd vp
    have spare := mul_nonneg (show 0 ≤ x-(x-p-c+1) by linarith only [hp,hc])
      (sub_nonneg.mpr upper)
    have credit := mul_nonneg (mul_nonneg (sub_nonneg.mpr hc) vp.le) hB
    linarith only [b,spare,credit]
  apply lt_of_mul_lt_mul_left _ h.le
  rw [raiseValue]
  linarith only [bound,mul_le_mul_of_nonneg_left k hx.le]

private lemma thresholdTriangle {x h a b c p q r B : ℝ} (hx : 0 < x)
    (hB : 0 ≤ B) (hh : h = 0 ∨ 1 ≤ h)
    (hab : a = b ∨ b+1 ≤ a) (hbc : b = c ∨ c+1 ≤ b) (hc : 1 ≤ c)
    (hp : p = 0 ∨ p = 1 ∨ 2 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hs : p+h+b+c < x) (hz : ColoringTri.F x h a b c p q r < B)
    (move : 1 ≤ p → b+1 ≤ a → 0 ≤ x*(1-a+c)+q*(r-p+1)) :
    let s := p+h+b+c
    let t := q+h+a+c
    let u := r+h+a+b
    ColoringTri.G x s t u (h+b) (h+a) < B ∨
      (h=0 ∧ b=c ∧ c+1 ≤ a ∧ 2 ≤ p ∧
        (ColoringTri.G x s t u c (a-1) < B ∨ ColoringTri.G x s t u (c+1) a < B)) := by
  dsimp only
  by_cases d : ColoringTri.G x (p+h+b+c) (q+h+a+c) (r+h+a+b) (h+b) (h+a) < B
  · exact Or.inl d
  right
  have hd := mul_le_mul_of_nonneg_left (le_of_not_gt d) hx.le
  have he := firstValue x h a b c p q r
  have hb : c ≤ b := by rcases hbc with e|e <;> linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hp0 : 0 ≤ p := by rcases hp with e|e|e <;> linarith
  have hh0 : 0 ≤ h := by rcases hh with e|e <;> linarith
  have hw : 0 ≤ x*(c^2*b+p*q*(b-c)+c*x*h) := by
    have := sub_nonneg.mpr hb
    positivity
  have gap := mul_lt_mul_of_pos_left hz
    (show 0 < x-c by linarith only [hs,hb0,hp0,hh0])
  have big : x*(c^2*b+p*q*(b-c)+c*x*h) + c*B < c*p*(x*(a-b)-q*r) := by
    linarith only [he,hd,gap]
  have strong : 0 < c*p*(x*(a-b)-q*r) := by
    linarith only [big,hw,mul_nonneg hc0.le hB]
  have m : 0 < x*(a-b)-q*r :=
    pos_of_mul_pos_right strong (mul_nonneg hc0.le hp0)
  have hp1 : 1 ≤ p := by
    rcases hp with e|e|e
    · rw [e,mul_zero,zero_mul] at strong
      exact (lt_irrefl _ strong).elim
    · exact e.ge
    · linarith
  have ab : b+1 ≤ a := by
    rcases hab with e|e
    · rw [e,sub_self,mul_zero] at m
      linarith only [m,mul_nonneg hq hr]
    · exact e
  have mu : x*(a-c)-q*r ≤ x := by
    linarith only [move hp1 ab,mul_nonneg hq (sub_nonneg.mpr hp1)]
  have bc : b = c := by
    rcases hbc with e|e
    · exact e
    · linarith only [mu,m,mul_le_mul_of_nonneg_left e hx.le]
  subst b
  have limB : x*(c^2+x*h)+B < x*p := by
    have z : 0 < p*(x*(a-c)-q*r)-x*(c^2+x*h)-B := by
      apply pos_of_mul_pos_right _ hc0.le
      linarith only [big]
    linarith only [z,mul_le_mul_of_nonneg_left mu hp0]
  have limit : c^2+x*h < p := by
    apply lt_of_mul_lt_mul_left _ hx.le
    linarith only [limB,hB]
  have h0 : h = 0 := by
    rcases hh with e|e
    · exact e
    · linarith only [limit,hs,hc,e,mul_le_mul_of_nonneg_left e hx.le,sq_nonneg c]
  subst h
  have hp2 : 2 ≤ p := by
    have s : 1 ≤ c^2 := by nlinarith only [hc]
    rcases hp with e|e|e
    · linarith only [e,s,limit]
    · linarith only [e,s,limit]
    · exact e
  refine ⟨rfl,rfl,ab,hp2,?_⟩
  by_cases small : x-p ≤ c*p+c*(c+1)^2
  · exact Or.inl (lowerStep hx hc0.le hB (by linarith only [hs,hc,hp2]) hz m.le mu small)
  · right
    apply raiseStep hc hp2 hB (by linarith only [limB,show 0 ≤ x*c^2 by positivity])
      (lt_of_not_ge small)
    rw [zero_add,zero_add] at he
    linarith only [he,gap,mul_le_mul_of_nonneg_left mu (mul_nonneg hc0.le hp0),
      show 0 ≤ x*c^3 by positivity]

def Good (s t u : ℕ) (x B : ℝ) : Prop :=
  ∃ i k : ℕ, i ≤ k ∧ i ≤ s ∧ k ≤ t ∧ k ≤ u ∧ ColoringTri.G x s t u i k < B

def Reach (s t u : ℕ) (x B : ℝ) : Prop :=
  Good s t u x B ∨ Good t s u x B ∨ Good u s t x B

variable {s t u h a b c p q r : ℕ} {x B : ℝ}

lemma Good.flip (H : Good s t u x B) : Good s u t x B := by
  obtain ⟨i,k,d,e,f,g,h⟩ := H
  exact ⟨i,k,d,e,g,f,by simpa only [ColoringTri.G,mul_comm (x-u+k) (x-t+k)] using h⟩

lemma Reach.swap (H : Reach s t u x B) : Reach t s u x B := by
  rcases H with h|h|h
  · exact .inr (.inl h)
  · exact .inl h
  exact .inr (.inr h.flip)

lemma Reach.flip (H : Reach s t u x B) : Reach s u t x B := by
  rcases H with h|h|h
  · exact .inl h.flip
  · exact .inr (.inr h)
  exact .inr (.inl h)

lemma Good.shift (st : s ≤ t) (H : Good t s u x B) : Good s t u x B := by
  obtain ⟨i,k,ik,_,ks,ku,v⟩ := H
  refine ⟨i,k,ik,ik.trans ks,ks.trans st,ku,?_⟩
  have prod := mul_nonneg (mul_nonneg
    (show 0 ≤ (t:ℝ)-s from sub_nonneg.mpr (by exact_mod_cast st))
    (show 0 ≤ (k:ℝ)-i from sub_nonneg.mpr (by exact_mod_cast ik)))
    (show 0 ≤ (u:ℝ)-k from sub_nonneg.mpr (by exact_mod_cast ku))
  unfold ColoringTri.G at v ⊢
  linarith only [prod,v]

structure Minimum (s t u h a b c p q r : ℕ) (x B : ℝ) : Prop where
  hx : 0 < x
  hb : 0 ≤ B
  ls : (s:ℝ) < x
  lt : (t:ℝ) < x
  lu : (u:ℝ) < x
  low : ∀ H A D C P Q R : ℕ, fits s t u H A D C P Q R →
    ColoringTri.F x h a b c p q r ≤ ColoringTri.F x H A D C P Q R
  fit : fits s t u h a b c p q r
  below : ColoringTri.F x h a b c p q r < B

lemma Minimum.swap (w : Minimum s t u h a b c p q r x B) :
    Minimum t s u h b a c q p r x B := by
  refine ⟨w.hx,w.hb,w.lt,w.ls,w.lu,?_,?_,?_⟩
  · intro h a b c p q r ok
    have z := w.low h b a c q p r (by unfold fits at *; omega)
    unfold ColoringTri.F at *
    linarith only [z]
  · have := w.fit
    unfold fits at *
    omega
  have := w.below
  unfold ColoringTri.F at *
  linarith only [this]

lemma Minimum.flip (w : Minimum s t u h a b c p q r x B) :
    Minimum s u t h a c b p r q x B := by
  refine ⟨w.hx,w.hb,w.ls,w.lu,w.lt,?_,?_,?_⟩
  · intro h a b c p q r ok
    have z := w.low h a c b p r q (by unfold fits at *; omega)
    unfold ColoringTri.F at *
    linarith only [z]
  · have := w.fit
    unfold fits at *
    omega
  have := w.below
  unfold ColoringTri.F at *
  linarith only [this]

lemma Minimum.reduce (w : Minimum s t u h a b c p q r x B) (ba : b ≤ a) (cb : c ≤ b) :
    Reach s t u x B := by
  obtain ⟨hx,hB,ls,lt,lu,low,⟨rfl,rfl,rfl⟩,eq⟩ := w
  have goal : ColoringTri.G x (p+h+b+c) (q+h+a+c) (r+h+a+b) (h+b) (h+a) < B ∨
      (h=0 ∧ b=c ∧ c+1 ≤ a ∧ 2 ≤ p ∧
        (ColoringTri.G x (p+h+b+c) (q+h+a+c) (r+h+a+b) c ((a:ℝ)-1) < B ∨
         ColoringTri.G x (p+h+b+c) (q+h+a+c) (r+h+a+b) (c+1) a < B)) := by
    by_cases z : c = 0
    · left
      apply lt_of_mul_lt_mul_left _ hx.le
      have hz := mul_lt_mul_of_pos_left eq hx
      rw [firstValue,z]
      rw [z] at hz
      push_cast at hz ⊢
      linarith only [hz,show 0 ≤ x*(p:ℝ)*q*b by positivity]
    have move : 1 ≤ (p:ℝ) → (b:ℝ)+1 ≤ a → 0 ≤ x*(1-a+c)+(q:ℝ)*(r-p+1) := by
      intro hp hba
      have hp' : 1 ≤ p := by exact_mod_cast hp
      have hba' : b+1 ≤ a := by exact_mod_cast hba
      have m := low h (a-1) b (c+1) (p-1) q (r+1) (by unfold fits; omega)
      rw [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub hp'] at m
      push_cast at m
      unfold ColoringTri.F at m
      linarith only [m]
    have H : h = 0 ∨ 1 ≤ h := by omega
    have A : a = b ∨ b+1 ≤ a := by omega
    have BC : b = c ∨ c+1 ≤ b := by omega
    have P : p = 0 ∨ p = 1 ∨ 2 ≤ p := by omega
    have e := thresholdTriangle hx hB (h:=h) (a:=a) (b:=b) (c:=c) (p:=p) (q:=q) (r:=r)
      (by exact_mod_cast H) (by exact_mod_cast A) (by exact_mod_cast BC)
      (by exact_mod_cast (show 1 ≤ c by omega)) (by exact_mod_cast P)
      (by positivity) (by positivity) (by simpa using ls) eq move
    dsimp only at e
    exact_mod_cast e
  rcases goal with main|⟨hh,bc,ca,pp,left|right⟩
  · left
    refine ⟨h+b,h+a,by omega,by omega,by omega,by omega,?_⟩
    push_cast
    exact main
  · left
    refine ⟨c,a-1,by omega,by omega,by omega,by omega,?_⟩
    rw [Nat.cast_sub (show 1 ≤ a by omega)]
    push_cast
    exact left
  left
  refine ⟨c+1,a,by omega,by omega,by omega,by omega,?_⟩
  push_cast
  exact right

lemma Minimum.solve (w : Minimum s t u h a b c p q r x B) : Reach s t u x B := by
  rcases le_total b a with ba|ab
  · rcases le_total c b with cb|bc
    · exact w.reduce ba cb
    rcases le_total c a with ca|ac
    · exact (w.flip.reduce ca bc).flip
    exact (w.flip.swap.reduce ac ba).swap.flip
  rcases le_total c a with ca|ac
  · exact (w.swap.reduce ab ca).swap
  rcases le_total c b with cb|bc
  · exact (w.swap.flip.reduce cb ac).flip.swap
  exact (w.swap.flip.swap.reduce bc ab).swap.flip.swap

theorem chain (hx : 0 < x) (hu : (u:ℝ) < x) (hb : 0 ≤ B)
    (st : s ≤ t) (tu : t ≤ u) (fit : fits s t u h a b c p q r)
    (lt : ColoringTri.F x h a b c p q r < B) :
    ∃ i k : ℕ, i ≤ k ∧ i ≤ s ∧ k ≤ t ∧ ColoringTri.G x s t u i k < B := by
  classical
  let n := s+t+u+1
  let ok := fun v : Fin 7 → Fin n =>
    fits s t u (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  let score := fun v : Fin 7 → Fin n =>
    ColoringTri.F x (v 0).val (v 1).val (v 2).val (v 3).val (v 4).val (v 5).val (v 6).val
  let all := Finset.univ.filter ok
  have embed (H A D C P Q R : ℕ) (f : fits s t u H A D C P Q R) :
      ∃ v ∈ all, score v = ColoringTri.F x H A D C P Q R := by
    unfold fits at f
    refine ⟨![⟨H,by unfold n; omega⟩,⟨A,by unfold n; omega⟩,⟨D,by unfold n; omega⟩,
      ⟨C,by unfold n; omega⟩,⟨P,by unfold n; omega⟩,⟨Q,by unfold n; omega⟩,
      ⟨R,by unfold n; omega⟩], Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    exact f
  obtain ⟨v,hv,vf⟩ := embed _ _ _ _ _ _ _ fit
  obtain ⟨w,hw,low⟩ := Finset.exists_min_image all score ⟨v,hv⟩
  have hit : score w < B := (low v hv).trans_lt (vf.le.trans_lt lt)
  have tlt : (t:ℝ) < x := lt_of_le_of_lt (by exact_mod_cast tu : (t:ℝ) ≤ u) hu
  have slt : (s:ℝ) < x := lt_of_le_of_lt (by exact_mod_cast st : (s:ℝ) ≤ t) tlt
  have peak : Minimum s t u (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) x B := by
    refine ⟨hx,hb,slt,tlt,hu,?_,(Finset.mem_filter.mp hw).2,hit⟩
    intro H A D C P Q R f
    obtain ⟨v',hv',vf'⟩ := embed _ _ _ _ _ _ _ f
    exact (low v' hv').trans vf'.le
  have sorted : Good s t u x B := by
    rcases peak.solve with g|g|g
    · exact g
    · exact Good.shift st g
    · exact (Good.shift (st.trans tu) g).flip
  obtain ⟨i,k,ik,is',kt,_,g⟩ := sorted
  exact ⟨i,k,ik,is',kt,g⟩

end
end ColorThreshold

namespace ColorThreshold
open Finset ColoringTri ColoringProjection

-- The affine tests compose at ordered loads, in the normalization used
-- by the three-row comparison.
set_option maxHeartbeats 700000 in
lemma nominalGrid {s t u : ℕ} {z E A c L : ℝ}
    (st : s ≤ t) (tu : t ≤ u)
    (zp : 0 < z) (lim : (u:ℝ)*z < 1) (one : 1 ≤ c)
    (small : ∀ j : ℕ, j ≤ s →
      E+(j:ℝ)*z ≤ (1-(s:ℝ)*z+(j:ℝ)*z)*(A+c*((j:ℝ)*z)))
    (large : ∀ j : ℕ, j ≤ t →
      A+c*((j:ℝ)*z) ≤ (1-(t:ℝ)*z+(j:ℝ)*z)*(L+(j:ℝ)*z))
    (target : L ≤ 1-(u:ℝ)*z)
    (i k : ℕ) (ik : i ≤ k) (hi : i ≤ s) (hk : k ≤ t) :
    (z⁻¹)^3 * E ≤ ColoringTri.G z⁻¹ s t u i k := by
  have pt := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr tu : (t:ℝ) ≤ (u:ℝ)) zp.le
  have ps := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr st : (s:ℝ) ≤ (t:ℝ)) zp.le
  have pi : 0 ≤ 1-(s:ℝ)*z+(i:ℝ)*z :=
    add_nonneg (sub_nonneg.mpr (ps.trans (pt.trans lim.le))) (by positivity)
  have pk : 0 ≤ 1-(t:ℝ)*z+(k:ℝ)*z :=
    add_nonneg (sub_nonneg.mpr (pt.trans lim.le)) (by positivity)
  have nk := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ik : (i:ℝ) ≤ (k:ℝ)) zp.le
  have span := le_mul_of_one_le_left (sub_nonneg.mpr nk) one
  have above := (large k hk).trans (mul_le_mul_of_nonneg_left
    (add_le_add target (le_refl ((k:ℝ)*z))) pk)
  have price : A+c*((i:ℝ)*z) ≤
      (1-(t:ℝ)*z+(k:ℝ)*z)*(1-(u:ℝ)*z+(k:ℝ)*z) - (k:ℝ)*z + (i:ℝ)*z := by
    linarith only [above,span]
  have low := (small i hi).trans (mul_le_mul_of_nonneg_left price pi)
  have scaled : ColoringTri.G z⁻¹ s t u i k =
      (z⁻¹)^3 * ((1-(s:ℝ)*z+(i:ℝ)*z) *
        ((1-(t:ℝ)*z+(k:ℝ)*z)*(1-(u:ℝ)*z+(k:ℝ)*z) - (k:ℝ)*z + (i:ℝ)*z)
        - (i:ℝ)*z) := by
    unfold ColoringTri.G
    field_simp
    ring
  rw [scaled]
  exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr low) (by positivity)

lemma nominalCompare {s t u h a b j p q r : ℕ} {z E A c L : ℝ}
    (ord : s ≤ t) (top : t ≤ u)
    (zp : 0 < z) (lim : (u:ℝ)*z < 1) (en : 0 ≤ E) (one : 1 ≤ c)
    (small : ∀ i : ℕ, i ≤ s →
      E+(i:ℝ)*z ≤ (1-(s:ℝ)*z+(i:ℝ)*z)*(A+c*((i:ℝ)*z)))
    (large : ∀ i : ℕ, i ≤ t →
      A+c*((i:ℝ)*z) ≤ (1-(t:ℝ)*z+(i:ℝ)*z)*(L+(i:ℝ)*z))
    (target : L ≤ 1-(u:ℝ)*z) (fit : ColoringTri.fits s t u h a b j p q r) :
    E ≤ ColoringTri.val h a b j p q r z := by
  have hx := inv_pos.mpr zp
  have hu : (u:ℝ) < z⁻¹ := by
    rw [← one_div]
    exact (lt_div_iff₀ zp).mpr lim
  by_contra! bad
  have lt : ColoringTri.F z⁻¹ h a b j p q r < (z⁻¹)^3 * E := by
    rw [ColoringTri.scale _ _ _ _ _ _ _ hx, inv_inv]
    exact mul_lt_mul_of_pos_left bad (pow_pos hx 3)
  have nn : 0 ≤ (z⁻¹)^3 * E := mul_nonneg (pow_pos hx 3).le en
  obtain ⟨i,k,ik,hi,hk,g⟩ := ColorThreshold.chain hx hu nn ord top fit lt
  exact g.not_ge (nominalGrid ord top zp lim one small large target i k ik hi hk)

-- Apply the clique expansion of coloring_profile_triple_eval on the
-- covered part of the alphabet. Letters outside X ∪ Y ∪ Z are absent.
open ColoringThree in
set_option maxHeartbeats 1800000 in
lemma nominalValue {n : ℕ} {X Y Z : Finset (Fin n)} {z : ℝ}
    {W : Finset (Fin n) → ℝ}
    (rW : Rec (insert Z (insert Y {X})) z W) :
    W (X ∪ Y ∪ Z) =
      ColoringTri.val (X ∩ Y ∩ Z).card ((Y ∩ Z) \ X).card
        ((X ∩ Z) \ Y).card ((X ∩ Y) \ Z).card
        (X \ (Y ∪ Z)).card (Y \ (X ∪ Z)).card (Z \ (X ∪ Y)).card z := by
  classical
  have order : insert Z (insert Y {X}) = ({X,Y,Z} : Finset (Finset (Fin n))) := by
    ext D
    simp only [mem_insert,mem_singleton]
    tauto
  rw [order] at rW
  obtain ⟨hem,recW⟩ := rW
  let N (x : Fin n) := (({X,Y,Z} : Finset (Finset (Fin n))).filter (fun I => x ∈ I)).biUnion id
  have step : ∀ (T : Finset (Fin n)) (x : Fin n), x ∉ T →
      W (insert x T) = W T - z * W (T \ N x) := recW
  have near (x y : Fin n) : y ∈ N x ↔
      (x ∈ X ∧ y ∈ X) ∨ (x ∈ Y ∧ y ∈ Y) ∨ (x ∈ Z ∧ y ∈ Z) := by
    simp only [N, mem_biUnion, mem_filter, mem_insert, mem_singleton, id_eq]
    constructor
    · rintro ⟨I, ⟨e,hx⟩, hy⟩
      rcases e with rfl | rfl | rfl <;> tauto
    · rintro (⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩)
      · exact ⟨X, ⟨.inl rfl, a⟩, b⟩
      · exact ⟨Y, ⟨.inr (.inl rfl), a⟩, b⟩
      · exact ⟨Z, ⟨.inr (.inr rfl), a⟩, b⟩
  let P := X \ (Y ∪ Z)
  let Q := Y \ (X ∪ Z)
  let R := Z \ (X ∪ Y)
  let A := (Y ∩ Z) \ X
  let B := (X ∩ Z) \ Y
  let C := (X ∩ Y) \ Z
  let H := X ∩ Y ∩ Z
  have cover : P ∪ Q ∪ R ∪ A ∪ B ∪ C ∪ H = X ∪ Y ∪ Z := by
    ext x
    simp only [P, Q, R, A, B, C, H, mem_sdiff, mem_union, mem_inter]
    tauto
  have p : W P = 1 - (P.card : ℝ)*z := by
    have e := addClass step ∅ P ∅ (by
      intro x y
      simp only [P, mem_sdiff, mem_union, notMem_empty, near]
      tauto)
    simpa only [empty_union, hem, mul_one] using e
  have q : W Q = 1 - (Q.card : ℝ)*z := by
    have e := addClass step ∅ Q ∅ (by
      intro x y
      simp only [Q, mem_sdiff, mem_union, notMem_empty, near]
      tauto)
    simpa only [empty_union, hem, mul_one] using e
  have r : W R = 1 - (R.card : ℝ)*z := by
    have e := addClass step ∅ R ∅ (by
      intro x y
      simp only [R, mem_sdiff, mem_union, notMem_empty, near]
      tauto)
    simpa only [empty_union, hem, mul_one] using e
  have pq := addClass step P Q P (by
    intro x y
    simp only [P, Q, mem_sdiff, mem_union, near]
    tauto)
  have pqr := addClass step (P ∪ Q) R (P ∪ Q) (by
    intro x y
    simp only [P, Q, R, mem_sdiff, mem_union, near]
    tauto)
  have a := addClass step (P ∪ Q ∪ R) A P (by
    intro x y
    simp only [P, Q, R, A, mem_sdiff, mem_union, mem_inter, near]
    tauto)
  have b := addClass step (P ∪ Q ∪ R ∪ A) B Q (by
    intro x y
    simp only [P, Q, R, A, B, mem_sdiff, mem_union, mem_inter, near]
    tauto)
  have c := addClass step (P ∪ Q ∪ R ∪ A ∪ B) C R (by
    intro x y
    simp only [P, Q, R, A, B, C, mem_sdiff, mem_union, mem_inter, near]
    tauto)
  have h := addClass step (P ∪ Q ∪ R ∪ A ∪ B ∪ C) H ∅ (by
    intro x y
    simp only [P, Q, R, A, B, C, H, mem_sdiff, mem_union, mem_inter, notMem_empty, near]
    tauto)
  rw [← cover, h, c, b, a, pqr, pq, p, q, r, hem]
  unfold P Q R A B C H ColoringTri.val
  ring

theorem nominal {n : ℕ} {R S T : Finset (Fin n)}
    {z E A c L : ℝ} {W : Finset (Fin n) → ℝ}
    (ord : R.card ≤ S.card) (top : S.card ≤ T.card)
    (zp : 0 < z) (lim : (T.card:ℝ)*z < 1) (en : 0 ≤ E) (one : 1 ≤ c)
    (small : ∀ j : ℕ, j ≤ R.card →
      E+(j:ℝ)*z ≤ (1-(R.card:ℝ)*z+(j:ℝ)*z)*(A+c*((j:ℝ)*z)))
    (large : ∀ j : ℕ, j ≤ S.card →
      A+c*((j:ℝ)*z) ≤ (1-(S.card:ℝ)*z+(j:ℝ)*z)*(L+(j:ℝ)*z))
    (target : L ≤ 1-(T.card:ℝ)*z)
    (recW : Rec (insert T (insert S {R})) z W) :
    E ≤ W (R ∪ S ∪ T) := by
  rw [nominalValue recW]
  exact nominalCompare ord top zp lim en one small large target (ColoringRows.tripleSize R S T)

end ColorThreshold

namespace ColorThreshold
open Finset ColoringProjection

-- The scaled denominator dominates both the old one and the zero-load
-- denominator. Reserve the latter for the unused fraction of the trial.
lemma strictGrid {s j B H D q : ℝ}
    (q0 : 0 ≤ q) (q1 : q ≤ 1) (j0 : 0 ≤ j) (js : j ≤ s)
    (b0 : 0 ≤ B) (d0 : 0 ≤ D) (h : H ≤ (1-s+j)*B) :
    q*H+(1-q)*D*(1-s) ≤ (1-q*s+q*j)*(q*B+(1-q)*D) := by
  have inc : 1-s+j ≤ 1-q*s+q*j := by
    linarith only [mul_nonneg (sub_nonneg.mpr q1) (sub_nonneg.mpr js)]
  have base : 1-s ≤ 1-q*s+q*j := by linarith only [inc,j0]
  have left := mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_right inc b0)) q0
  have right := mul_le_mul_of_nonneg_left base (mul_nonneg (sub_nonneg.mpr q1) d0)
  linarith only [left,right]

set_option maxHeartbeats 1000000 in
lemma «strict» {n : ℕ} {R S T : Finset (Fin n)}
    {z E A c L : ℝ} {W : Finset (Fin n) → ℝ}
    (ord : R.card ≤ S.card) (top : S.card ≤ T.card)
    (zp : 0 < z) (lim : (T.card:ℝ)*z < 1) (en : 0 ≤ E) (one : 1 ≤ c)
    (small : ∀ j : ℕ, j ≤ R.card →
      E+(j:ℝ)*z ≤ (1-(R.card:ℝ)*z+(j:ℝ)*z)*(A+c*((j:ℝ)*z)))
    (large : ∀ j : ℕ, j ≤ S.card →
      A+c*((j:ℝ)*z) ≤ (1-(S.card:ℝ)*z+(j:ℝ)*z)*(L+(j:ℝ)*z))
    (target : L ≤ 1-(T.card:ℝ)*z) {q : ℝ} (qp : 0 < q) (ql : q < 1)
    (recW : Rec (insert T (insert S {R})) (q*z) W) :
    q*E < W (R ∪ S ∪ T) := by
  have below (u v : ℕ) (uv : u ≤ v) : (u:ℝ)*z ≤ (v:ℝ)*z :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr uv) zp.le
  have sp := sub_pos.mpr ((below _ _ (ord.trans top)).trans_lt lim)
  have tp := sub_pos.mpr ((below _ _ top).trans_lt lim)
  have sm := small 0 (Nat.zero_le _)
  have lg := large 0 (Nat.zero_le _)
  simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero] at sm lg
  have an : 0 ≤ A := by
    by_contra! h
    exact (en.trans sm).not_gt (mul_neg_of_pos_of_neg sp h)
  have ln : 0 ≤ L := by
    by_contra! h
    exact (an.trans lg).not_gt (mul_neg_of_pos_of_neg tp h)
  have cn : 0 ≤ c := zero_le_one.trans one
  have lim' : (T.card:ℝ)*(q*z) < 1 := by
    linarith only [mul_lt_mul_of_pos_left lim qp,ql]
  have extra := mul_pos (mul_pos (sub_pos.mpr ql) tp) sp
  have gain : q*E < q*E+(1-q)*(1-(S.card:ℝ)*z)*(1-(R.card:ℝ)*z) :=
    lt_add_of_pos_right _ extra
  refine gain.trans_le (nominal (A := q*A+(1-q)*(1-(S.card:ℝ)*z))
    (L := q*L+(1-q)) ord top (mul_pos qp zp) lim'
    ((mul_nonneg qp.le en).trans gain.le) one ?_ ?_ ?_ recW)
  · intro j hj
    have grid := strictGrid qp.le ql.le (by positivity : 0 ≤ (j:ℝ)*z)
      (below _ _ hj) (add_nonneg an (mul_nonneg cn (by positivity : 0 ≤ (j:ℝ)*z)))
      tp.le (small j hj)
    linarith only [grid]
  · intro j hj
    have grid := strictGrid qp.le ql.le (by positivity : 0 ≤ (j:ℝ)*z)
      (below _ _ hj) (add_nonneg ln (by positivity : 0 ≤ (j:ℝ)*z)) zero_le_one (large j hj)
    linarith only [grid]
  · linarith only [mul_le_mul_of_nonneg_left target qp.le]

end ColorThreshold

open Finset ColoringProjection in
theorem coloring_profile_three_affine_value {n : ℕ} {R S T : Finset (Fin n)}
    {z E A c L : ℝ} {W : Finset (Fin n) → ℝ}
    (ord : R.card ≤ S.card) (top : S.card ≤ T.card)
    (zp : 0 < z) (lim : (T.card:ℝ)*z < 1) (en : 0 ≤ E) (one : 1 ≤ c)
    (small : ∀ j : ℕ, j ≤ R.card →
      E+(j:ℝ)*z ≤ (1-(R.card:ℝ)*z+(j:ℝ)*z)*(A+c*((j:ℝ)*z)))
    (large : ∀ j : ℕ, j ≤ S.card →
      A+c*((j:ℝ)*z) ≤ (1-(S.card:ℝ)*z+(j:ℝ)*z)*(L+(j:ℝ)*z))
    (target : L ≤ 1-(T.card:ℝ)*z) {q : ℝ} (qp : 0 < q) (ql : q < 1)
    (recW : Rec (insert T (insert S {R})) (q*z) W) :
    q*E < W (R ∪ S ∪ T) := by
  exact ColorThreshold.«strict» ord top zp lim en one small large target qp ql recW
