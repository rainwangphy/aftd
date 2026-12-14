import AFTD.Prelude
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuSeparatedTailCollision
import AFTD.Kb.Tcs.LuPrescribedRootWindow
import AFTD.Kb.Tcs.LuEdgeCycleExactSurvivors
import AFTD.Kb.Tcs.LuPrefixMonicMass
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuShiftFree
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuLinearFraction
import AFTD.Kb.Tcs.LuGirthFactorCriterion
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.LuShiftInjective
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.C

/-!
# lu_shift_from_coefficient_window

Topic: graphs   Node: 9ed8e6c308a9

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Forcing an initial string of successful splits over small fixed fields. See experiment 61088.

Over a finite field with 2 nonzero, let D be monic of degree floor((n−1)/2), with 0<2s≤deg D. If roots in solutions n K (X^(LUCount.c n) D) realize all prescribed top 2s coefficient positions below degree floor(n/2), some root passes the first 2s splits after packing.
-/

namespace LUCover
open Polynomial LUCount LUPoly Finset Classical LUCurve LUShift LUGap LUMark
variable {F : Type} [Field F] {P B G N : F[X]} {r s b : ℕ}
noncomputable section

lemma mul_low {X Y : F[X]} {a c : ℕ}
    (hx : X.natDegree ≤ c) (hy : Low Y a) : Low (X*Y) (c+a) := by
  by_cases z : Y=0
  · intro i hi
    simp [z]
  exact low_of_deg (natDegree_mul_le.trans_lt (Nat.add_lt_add_of_le_of_lt hx (hy.deg z)))

lemma transfer_test (hb : B.degree=↑b) (hgb : r ≤ b) (hg : G.natDegree=r)
    (free : LUShift.Free G N r) (err : Low (G*P-N*B) (b-r)) :
    splitTest B P r := by
  have d := natDegree_eq_of_degree_eq_some hb
  refine ⟨by omega,?_⟩
  intro a j hj jl f g hf hg' hrel
  obtain ⟨u,hu⟩ := hrel
  let H := G*u+N*g
  have hm : Low H (r-j) := by
    by_cases z : H=0
    · intro i hi; simp [z]
    have eq : B*H=G*f-(G*P-N*B)*g := by
      unfold H
      linear_combination -G*hu
    apply LUShift.quotient_bound hb z eq
    refine (degree_sub_le ..).trans_lt (max_lt ?_ ?_)
    · exact (degree_lt_iff_coeff_zero ..).mpr ((mul_low hg.le hf).mono (by omega))
    · by_cases zz : G*P-N*B=0
      · rw [zz,zero_mul,degree_zero]
        exact WithBot.bot_lt_coe _
      exact (degree_lt_iff_coeff_zero ..).mpr
        ((mul_low (err.deg zz).le hg').mono (by omega))
  obtain ⟨he,he'⟩ := free (r-j) j (by omega) H g hm hg' ⟨u,by unfold H;ring⟩
  rw [he',mul_zero,sub_zero] at hu
  refine ⟨?_,he'⟩
  by_contra z
  have h := degree_le_of_dvd (show B ∣ f from ⟨u,hu⟩) z
  rw [hb,degree_eq_natDegree z] at h
  have t : b ≤ f.natDegree := by exact_mod_cast h
  have l := hf.deg z
  omega

lemma model_fraction (h2 : (2:F) ≠ 0) (s : ℕ) (hs : 0 < s) :
    ∃ U V : F[X], U.natDegree=s ∧ U ≠ 0 ∧ V.natDegree < s ∧
      LUShift.Free (subst2 0 U) (subst2 1 V) (2*s) := by
  let w := List.replicate (2*s) (1:F)
  have h : ∀ x ∈ w, x ≠ 0 := by
    intro x hx
    simp [w] at hx
    exact hx.2 ▸ one_ne_zero
  have hw : w.length=2*s := List.length_replicate ..
  let G := C (1:F)*lu_transfer w 0 0
  let N := C (1:F)*lu_transfer w 1 0
  have st : LUFrac.Straight (2*s) G N := hw ▸ LUFrac.straight_word w h 1 one_ne_zero
  have hg : G.degree=↑(2*s) := by rw [←hw];exact (LUFrac.size w h 1 one_ne_zero).1
  have hn : N.degree<G.degree := by
    rw [hg,←hw]
    exact (LUFrac.size w h 1 one_ne_zero).2
  have gz : G ≠ 0 := by intro e;rw [e,degree_zero] at hg;exact WithBot.coe_ne_bot hg.symm
  have free : LUShift.Free G N (2*s) := by
    have ex : LUFrac.Straight (2*s+1) (G*X+N) G := by
      have rem : (G*X+N)%G=N := by
        rw [Polynomial.add_mod,(Polynomial.mod_eq_self_iff gz).mpr hn]
        simp
      have div : (G*X+N)/G=X := by
        apply mul_left_cancel₀ gz
        have e := EuclideanDomain.div_add_mod (G*X+N) G
        rw [rem] at e
        exact add_right_cancel e
      rw [LUFrac.Straight,rem]
      exact ⟨gz,⟨1,one_ne_zero,by simp [div]⟩,st⟩
    have z := LUGap.straight_free ex
    have e : (G*X+N)%G=N := by
      rw [Polynomial.add_mod,(Polynomial.mod_eq_self_iff gz).mpr hn]
      simp
    rwa [e] at z
  obtain ⟨U,eu⟩ := sign_exists h2 (show LUShift.Sign (2*s) G from st.parity.1)
  obtain ⟨V,ev⟩ := sign_exists h2 (show LUShift.Sign (2*s+1) N from st.parity.2)
  rw [show 2*s%2=0 by omega] at eu
  rw [show (2*s+1)%2=1 by omega] at ev
  have uz : U ≠ 0 := by intro e; apply gz; simp [eu,e,subst2]
  have ge := natDegree_eq_of_degree_eq_some hg
  rw [eu,subst2_deg _ uz] at ge
  refine ⟨U,V,by omega,uz,?_,by rwa [←eu,←ev]⟩
  by_cases v : V=0
  · simpa [v] using hs
  rw [hg,ev,←natDegree_lt_iff_degree_lt (subst2_ne 1 v),subst2_deg _ v] at hn
  omega

lemma fit (h2 : (2:F) ≠ 0) {D : F[X]} (hd : D.Monic)
    {n : ℕ} (hD : D.natDegree+c n=n/2) (hs : 0<s) (hr : 2*s ≤ D.natDegree) :
    ∃ L : F[X], L.degree < ↑(n/2) ∧ ∀ Y : F[X], (Y-L).degree < ↑(n/2-2*s) →
      splitTest (subst2 (c n) D) (subst2 (n%2) Y) (2*s) := by
  obtain ⟨U,V,hu,uz,hv,free⟩ := model_fraction h2 s hs
  let W := X^(c n)*V*D
  let L := W/U
  have hw : W.natDegree < U.natDegree+n/2 := by
    have h := natDegree_mul_le (p:=X^(c n)*V) (q:=D)
    have h' := natDegree_mul_le (p:=(X:F[X])^(c n)) (q:=V)
    rw [natDegree_X_pow] at h'
    unfold W
    omega
  refine ⟨L,div_lt uz ((degree_le_natDegree).trans_lt (by exact_mod_cast hw)),?_⟩
  intro Y hy
  have v : Low (U*Y-W) (n/2-s) := by
    have e : U*Y-W=U*(Y-L)-W%U := by unfold L;linear_combination EuclideanDomain.div_add_mod W U
    rw [e]
    have h := mul_low hu.le ((degree_lt_iff_coeff_zero _ _).mp hy)
    have t := degree_mod_lt W uz
    rw [degree_eq_natDegree uz,hu] at t
    apply (degree_lt_iff_coeff_zero ..).mp
    exact (degree_sub_le ..).trans_lt (max_lt
      ((degree_lt_iff_coeff_zero ..).mpr (h.mono (by omega)))
      (t.trans_le (by exact_mod_cast (show s ≤ n/2-s by omega))))
  have hb := degree_eq_natDegree (subst2_ne (c n) hd.ne_zero)
  rw [subst2_deg _ hd.ne_zero] at hb
  apply transfer_test hb (by omega) (by rw [subst2_deg _ uz,hu];omega) free
  have eq : subst2 0 U * subst2 (n%2) Y - subst2 1 V * subst2 (c n) D =
      subst2 (n%2) (U*Y-W) := by
    unfold W subst2
    rcases (show n%2=0 ∨ n%2=1 by omega) with p|p <;>
      simp only [LUCount.c,p,Nat.sub_zero,Nat.sub_self,pow_zero,pow_one,map_sub,map_mul,
        map_one,expand_X] <;> ring
  rw [eq]
  by_cases z : U*Y-W=0
  · intro i hi; simp [z,subst2]
  have t := v.deg z
  apply low_of_deg
  rw [subst2_deg _ z]
  unfold LUCount.c at *
  omega
end
end LUCover

open Polynomial LUCount LUPoly Finset LUMark in
theorem lu_shift_from_coefficient_window {F : Type} [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    {n s : ℕ} {D : F[X]} {K : F} (hd : D.Monic) (hD : D.natDegree+LUCount.c n=n/2)
    (hs : 0 < s) (hr : 2*s ≤ D.natDegree)
    (cover : ∀ L : F[X], L.degree < ↑(n/2) →
      ∃ Y ∈ solutions n K (X^(LUCount.c n)*D), (Y-L).degree < ↑(n/2-2*s)) :
    (cutRoots n K (2*s) D).Nonempty := by
  classical
  obtain ⟨L,hl,h⟩ := LUCover.fit h2 hd hD hs hr
  obtain ⟨Y,hy,e⟩ := cover L hl
  exact ⟨Y,mem_filter.mpr ⟨hy,h Y e⟩⟩
