import AFTD.Prelude
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuExactSplitWindows
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.G

/-!
# lu_parity_split_iff

Topic: graphs   Node: 1f36fea842bf

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Reduction of the full-length prime-denominator test to two ordinary flags of polynomial subspaces.

Over any field let D≠0 and Y be polynomials, and let e,c,r be natural numbers with e+c=1. The first r split tests on X^c D(X²) and X^e Y(X²) hold exactly when the first ceil(r/2) split tests on X^c D and Y and the first floor(r/2) on D and X^e Y both hold.
-/

namespace LUParity
open Polynomial LUCount LUCurve LUGap Classical
variable {F : Type} [Field F] {a b r e c : ℕ} {D Y A B C' G I J : F[X]}

lemma two (P : F[X]) (a : ℕ) (h : Low P a) :
    ∃ U V : F[X], P = subst2 0 U + subst2 1 V ∧ Low U ((a+1)/2) ∧ Low V (a/2) := by
  refine ⟨contract 2 P,contract 2 P.divX,?_,?_,?_⟩
  · ext i
    rw [subst2,subst2,pow_zero,one_mul,pow_one,coeff_add]
    rcases (show ∃ j, i=2*j ∨ i=2*j+1 from ⟨i/2,by omega⟩) with ⟨j,hj|hj⟩
    · rw [hj,coeff_expand (by decide : 0 < 2),if_pos (dvd_mul_right _ _),
        coeff_contract (by decide : 2 ≠ 0),Nat.div_mul_cancel (dvd_mul_right _ _)]
      cases j with
      | zero => simp
      | succ j =>
        rw [show 2*(j+1)=2*j+1+1 by omega,coeff_X_mul,coeff_expand (by decide : 0 < 2),
          if_neg (by omega),add_zero]
    · rw [hj,coeff_expand (by decide : 0 < 2),if_neg (by omega),zero_add,
        coeff_X_mul,coeff_expand (by decide : 0 < 2),if_pos (dvd_mul_right _ _),
        coeff_contract (by decide : 2 ≠ 0),Nat.div_mul_cancel (dvd_mul_right _ _),coeff_divX]
  · intro i hi
    rw [coeff_contract (by decide : 2 ≠ 0)]
    exact h _ (by omega)
  · intro i hi
    rw [coeff_contract (by decide : 2 ≠ 0),coeff_divX]
    exact h _ (by omega)

lemma unique (ha : subst2 0 A + subst2 1 B = subst2 0 I + subst2 1 J) : A=I ∧ B=J := by
  simp only [subst2,pow_zero,one_mul,pow_one] at ha
  have h : B=J := by
    ext i
    have t := congrArg (fun f : F[X] => f.coeff (2*i+1)) ha
    simp only [coeff_add,coeff_X_mul,coeff_expand (by decide : 0 < 2),
      if_neg (show ¬ 2 ∣ 2*i+1 by omega),if_pos (dvd_mul_right 2 i),
      Nat.mul_div_cancel_left _ (by decide : 0 < 2),zero_add] at t
    exact t
  rw [h] at ha
  exact ⟨expand_injective (by decide : 0 < 2) (add_right_cancel ha),h⟩

lemma unique' (he : e+c=1) (ha : subst2 e A + subst2 c B = subst2 e I + subst2 c J) :
    A=I ∧ B=J := by
  rcases (show e=0 ∧ c=1 ∨ e=1 ∧ c=0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact unique ha
  · rw [add_comm,add_comm (subst2 1 I)] at ha
    exact (unique ha).symm

lemma split (he : e+c=1) (P : F[X]) (a : ℕ) (h : Low P a) :
    ∃ U V : F[X], P = subst2 e U + subst2 c V ∧ Low U ((a+c)/2) ∧ Low V ((a+e)/2) := by
  obtain ⟨U,V,hP,hu,hv⟩ := two P a h
  rcases (show e=0 ∧ c=1 ∨ e=1 ∧ c=0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨U,V,hP,hu,hv⟩
  · exact ⟨V,U,hP.trans (add_comm ..),hv,hu⟩

lemma factor (he : e+c=1) (D U V : F[X]) :
    subst2 c D * (subst2 0 U + subst2 1 V) =
    subst2 e (X^c*D*V) + subst2 c (D*U) := by
  rcases (show e=0 ∧ c=1 ∨ e=1 ∧ c=0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [subst2,map_mul,pow_zero,pow_one,map_one,expand_X] <;> ring

lemma divide (he : e+c=1) :
    subst2 c D ∣ subst2 e A + subst2 c B ↔ X^c*D ∣ A ∧ D ∣ B := by
  constructor
  · rintro ⟨P,hP⟩
    obtain ⟨U,V,h,_,_⟩ := two P (P.natDegree+1) (low_of_deg (by omega))
    rw [h,factor he] at hP
    exact ⟨⟨V,(unique' he hP).1⟩,⟨U,(unique' he hP).2⟩⟩
  · rintro ⟨⟨V,rfl⟩,⟨U,rfl⟩⟩
    exact ⟨_,(factor he D U V).symm⟩

lemma relation (he : e+c=1) :
    subst2 c D ∣ (subst2 e A + subst2 c B) - subst2 e Y * (subst2 0 I + subst2 1 J) ↔
      X^c*D ∣ A-Y*I ∧ D ∣ B-X^e*Y*J := by
  rw [←divide he]
  have h := factor (show c+e=1 by omega) Y I J
  rw [h]
  apply Iff.of_eq
  congr 1
  simp only [subst2,map_sub]
  ring

lemma lo (h : Low A a) (u : 2*a+e ≤ b+1) : Low (subst2 e A) b := by
  by_cases ha : A=0
  · simp [ha,subst2,Low]
  apply low_of_deg
  rw [subst2_deg e ha]
  have := h.deg ha
  omega

lemma forward (he : e+c=1) (hd : D ≠ 0)
    (h : splitTest (subst2 c D) (subst2 e Y) r) :
    splitTest (X^c*D) Y ((r+1)/2) ∧ splitTest D (X^e*Y) (r/2) := by
  have u := subst2_deg c hd
  have v : (X^c*D).natDegree=c+D.natDegree := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hd,natDegree_X_pow]
  have hr := h.1
  constructor
  · refine ⟨by omega,?_⟩
    intro a b hab br f g hf hg hdiv
    by_cases hb : b=0
    · subst b
      have eg := hg.zero
      rw [eg,mul_zero,sub_zero] at hdiv
      exact ⟨LUHeads.from_low hf (by rw [degree_eq_natDegree
        (mul_ne_zero (pow_ne_zero _ X_ne_zero) hd)]; congr 1; omega) hdiv,eg⟩
    have h1 := (relation (D:=D) (Y:=Y) (A:=f) (I:=g) (B:=0) (J:=0) he).mpr
      ⟨hdiv,by simp⟩
    have z (i : ℕ) : subst2 i (0:F[X]) = 0 := by simp [subst2]
    rw [z,z,add_zero,add_zero] at h1
    have h2 := h.2 (2*a+e) (2*b-1) (by omega) (by omega) _ _
      (lo hf (by omega)) (lo hg (by omega)) h1
    exact ⟨subst2_inj e (h2.1.trans (z _).symm),subst2_inj 0 (h2.2.trans (z _).symm)⟩
  · refine ⟨by omega,?_⟩
    intro a b hab br f g hf hg hdiv
    have h1 := (relation (D:=D) (Y:=Y) (B:=f) (J:=g) (A:=0) (I:=0) he).mpr
      ⟨by simp,hdiv⟩
    have z (i : ℕ) : subst2 i (0:F[X]) = 0 := by simp [subst2]
    rw [z,z,zero_add,zero_add] at h1
    have h2 := h.2 (2*a+c) (2*b) (by omega) (by omega) _ _
      (lo hf (by omega)) (lo hg (by omega)) h1
    exact ⟨subst2_inj c (h2.1.trans (z _).symm),subst2_inj 1 (h2.2.trans (z _).symm)⟩
end LUParity

open Polynomial LUCount LUGap in
theorem lu_parity_split_iff {F : Type} [Field F] {e c r : ℕ} (he : e+c=1)
    {D Y : F[X]} (hd : D ≠ 0) :
    splitTest (subst2 c D) (subst2 e Y) r ↔
      splitTest (X^c*D) Y ((r+1)/2) ∧ splitTest D (X^e*Y) (r/2) := by
  refine ⟨LUParity.forward he hd,?_⟩
  rintro ⟨u,v⟩
  have a1 := u.1
  have a2 := v.1
  have eq := subst2_deg c hd
  have y : (X^c*D).natDegree=c+D.natDegree := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hd,natDegree_X_pow]
  refine ⟨by omega,?_⟩
  intro a b hab br f g hf hg rel
  obtain ⟨A,B,ef,ha,hb⟩ := LUParity.split he f a hf
  obtain ⟨I,J,eg,hi,hj⟩ := LUParity.two g b hg
  rw [ef,eg,LUParity.relation he] at rel
  have p := u.2 ((a+c)/2) ((b+1)/2) (by omega) (by omega) A I ha hi rel.1
  have q := v.2 ((a+e)/2) (b/2) (by omega) (by omega) B J hb hj rel.2
  simp [ef,eg,p.1,p.2,q.1,q.2,subst2]
