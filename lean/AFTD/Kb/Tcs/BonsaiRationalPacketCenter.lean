import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiRationalCommonParameter

/-!
# bonsai_rational_packet_center

Topic: combinatorics   Node: 72e121b6290a

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2386, experiments 69902 and 69907. Application of bonsai_rational_common_parameter to two pole tests.

Suppose x,y are natural sequences tending to infinity with x eventually at most y. Take rational functions f,g,F,G over the rationals such that eventually f(x)=F(y) and g(x)=G(y). If the two reduced monic denominators of f and g have positive degrees and different next coefficients divided by their own degrees, then x is eventually rational affine in y.
-/

namespace BonsaiCenters
open Polynomial

lemma drop {a b : ℚ[X]} (ha : a.Monic) (hb : b.Monic)
    (e : a.natDegree = b.natDegree) (d : 0<a.natDegree)
    (z : a.nextCoeff ≠ b.nextCoeff) :
    (a-b).natDegree+1 = a.natDegree := by
  have h : (a-b).coeff (a.natDegree-1) ≠ 0 := by
    rw [nextCoeff_of_natDegree_pos d,
      nextCoeff_of_natDegree_pos (show 0 < b.natDegree by omega),←e] at z
    rw [coeff_sub]
    exact sub_ne_zero.mpr z
  have p := le_natDegree_of_ne_zero h
  have nz : a-b ≠ 0 := fun g => h (by rw [g,coeff_zero])
  have u := natDegree_lt_natDegree nz (degree_sub_lt_left
      (by rw [degree_eq_natDegree ha.ne_zero,degree_eq_natDegree hb.ne_zero,e])
      ha.ne_zero (ha.trans hb.symm))
  omega

lemma agree {p q P : ℚ[X]} (hp : p.Monic) (hq : q.Monic)
    (a : 0 < p.natDegree) (b : 0 < q.natDegree)
    (g : 2 ≤ P.natDegree) (u : ∃ Q : ℚ[X], p=Q.comp P) (v : ∃ R : ℚ[X], q=R.comp P) :
    (q.natDegree:ℚ) * p.nextCoeff = (p.natDegree:ℚ)*q.nextCoeff := by
  by_contra z
  have e : (p^q.natDegree).natDegree = (q^p.natDegree).natDegree := by
    rw [natDegree_pow,natDegree_pow,mul_comm]
  have d := drop (hp.pow q.natDegree) (hq.pow p.natDegree) e
    (by rw [natDegree_pow]; positivity) (by
      rw [hp.nextCoeff_pow,hq.nextCoeff_pow,nsmul_eq_mul,nsmul_eq_mul]
      exact z)
  obtain ⟨Q,hQ⟩ := u
  obtain ⟨R,hR⟩ := v
  let i := q.natDegree
  let j := p.natDegree
  have t : p^i - q^j = (Q^i - R^j).comp P := by
    rw [sub_comp,pow_comp,pow_comp,←hQ,←hR]
  have h : P.natDegree ∣ (p^i - q^j).natDegree := by
    rw [t,natDegree_comp]
    exact dvd_mul_left _ _
  have h' : P.natDegree ∣ (p^i).natDegree := by
    rw [natDegree_pow,hQ,natDegree_comp]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  change (p^i - q^j).natDegree + 1 = (p^i).natDegree at d
  rw [←d] at h'
  have := Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right h).mpr h')
  omega

end BonsaiCenters

open Polynomial Filter in
theorem bonsai_rational_packet_center (x y : ℕ → ℕ)
    (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop atTop)
    (small : ∀ᶠ i in atTop, x i ≤ y i)
    (f g F G : RatFunc ℚ)
    (a : 0 < f.denom.natDegree) (b : 0 < g.denom.natDegree)
    (diff : (g.denom.natDegree:ℚ)*f.denom.nextCoeff ≠
      (f.denom.natDegree:ℚ)*g.denom.nextCoeff)
    (hf : ∀ᶠ j in atTop, RatFunc.eval (RingHom.id ℚ) (x j:ℚ) f =
      RatFunc.eval (RingHom.id ℚ) (y j:ℚ) F)
    (hg : ∀ᶠ j in atTop, RatFunc.eval (RingHom.id ℚ) (x j:ℚ) g =
      RatFunc.eval (RingHom.id ℚ) (y j:ℚ) G) :
    ∃ a b : ℚ, ∀ᶠ i in atTop, (x i:ℚ) = a*(y i:ℚ)+b := by
  by_contra h
  obtain ⟨P,d,t⟩ := bonsai_rational_common_parameter x y hx hy small h
  exact diff (BonsaiCenters.agree (RatFunc.monic_denom _) (RatFunc.monic_denom _) a b d
    (t f F hf).2 (t g G hg).2)
