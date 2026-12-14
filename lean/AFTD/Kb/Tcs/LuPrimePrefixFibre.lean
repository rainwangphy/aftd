import AFTD.Prelude
import AFTD.Kb.Tcs.LuParitySplitIff
import AFTD.Kb.Tcs.LuPrefixMonicMass
import AFTD.Kb.Tcs.LuSieveFibreBound
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.C

/-!
# lu_prime_prefix_fibre

Topic: graphs   Node: 023b8986d324

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Flag formulation of the marked-prime method for arbitrary split length, to be summed by lu_full_degree_prime_sum. Experiments 61594 and 61596.

Over a finite field F take an extension E of degree j≥2, x in E of full degree and a nonzero cofactor D of degree <j. For arbitrary n,r,K, the number of passing roots at D times the minimal polynomial of x equals the size of LUFlag.fibre at x. That fibre takes a root Z at X^c D together with y satisfying x^(n mod 2)y(x^floor(n/2)−y)=K. It imposes the two half-length tests after parity separation. Each short relation must hold both at the cofactor with root Z and after evaluation at x with value y, with both root values multiplied by the parity power of the variable for the second test.
-/

namespace LUFlag
open Polynomial Finset Classical LUCount LUPoly LUCurve LUMark LUGap
variable {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
variable {n j r : ℕ} {K : F} {D Q Y Z : F[X]} {x y : E}
noncomputable section

def passes (j r : ℕ) (D Z : F[X]) (x y : E) : Prop :=
  r ≤ D.natDegree+j ∧ ∀ a b : ℕ, a+b=D.natDegree+j → b ≤ r →
    ∀ f g : F[X], Low f a → Low g b → D ∣ f-Z*g → aeval x f = y*aeval x g → f=0 ∧ g=0

lemma equiv (hD : D ≠ 0) (hp : Q=minpoly F x) (hj : Q.natDegree=j) (hQ : Q≠0)
    (hc : IsCoprime D Q) (hz : D ∣ Z-Y) (hy : aeval x Y=y) (r : ℕ) :
    splitTest (D*Q) Y r ↔ passes j r D Z x y := by
  have div (f g : F[X]) : D*Q ∣ f-Y*g ↔ D ∣ f-Z*g ∧ aeval x f = y*aeval x g := by
    have l : D ∣ f-Y*g ↔ D ∣ f-Z*g := by
      have u := dvd_mul_of_dvd_left hz g
      constructor
      · exact fun h => by simpa only [sub_mul,sub_sub_sub_cancel_right] using dvd_sub h u
      · intro h
        have t := dvd_add h u
        rw [sub_mul,←add_sub_assoc,sub_add_cancel] at t
        exact t
    have t : Q ∣ f-Y*g ↔ aeval x f=y*aeval x g := by
      rw [hp,minpoly.dvd_iff,map_sub,map_mul,hy,sub_eq_zero]
    rw [←l,←t]
    exact ⟨fun h => ⟨(dvd_mul_right ..).trans h,(dvd_mul_left ..).trans h⟩,
      fun h => hc.mul_dvd h.1 h.2⟩
  unfold splitTest passes
  rw [natDegree_mul hD hQ,hj]
  simp only [div,and_imp]

lemma coprime (hp : Q ∈ primes F j) (hj : 2 ≤ j) (hd : D ≠ 0) (hs : D.natDegree < j)
    (c : ℕ) : IsCoprime (X^c*D) Q := by
  obtain ⟨hm,hi,hj'⟩ := mem_primes.mp hp
  apply IsCoprime.mul_left
  · apply IsCoprime.pow_left
    apply IsCoprime.symm
    apply hi.coprime_iff_not_dvd.mpr
    intro h
    have := natDegree_le_of_dvd h X_ne_zero
    rw [natDegree_X] at this
    omega
  apply IsCoprime.symm
  exact hi.coprime_iff_not_dvd.mpr fun h => by have := natDegree_le_of_dvd h hd; omega

def fibre (n j r : ℕ) (K : F) (D : F[X]) (x : E) :=
  ((solutions n K (X^(LUCount.c n)*D)) ×ˢ univ).filter fun w : F[X] × E =>
    x^(n%2)*w.2*(x^(n/2)-w.2)=algebraMap F E K ∧
    passes j ((r+1)/2) (X^(LUCount.c n)*D) w.1 x w.2 ∧
    passes j (r/2) D (X^(n%2)*w.1) x (x^(n%2)*w.2)

lemma translate (hp : Q=minpoly F x) (hj : Q.natDegree=j) (hQ : Q≠0)
    (hd : D≠0) (hc : IsCoprime (X^(LUCount.c n)*D) Q)
    (hz : X^(LUCount.c n)*D ∣ Z-Y) (hy : aeval x Y=y) (r : ℕ) :
    splitTest (pack n (D*Q,Y)).1 (pack n (D*Q,Y)).2 r ↔
    passes j ((r+1)/2) (X^(LUCount.c n)*D) Z x y ∧
    passes j (r/2) D (X^(n%2)*Z) x (x^(n%2)*y) := by
  have he : n%2+LUCount.c n=1 := by unfold LUCount.c;omega
  have hz' : D ∣ X^(n%2)*Z-X^(n%2)*Y := by
    rw [←mul_sub]
    exact dvd_mul_of_dvd_right ((dvd_mul_left ..).trans hz) _
  have hy' : aeval x (X^(n%2)*Y)=x^(n%2)*y := by rw [map_mul,map_pow,aeval_X,hy]
  have hc' : IsCoprime D Q := hc.of_isCoprime_of_dvd_left (dvd_mul_left ..)
  have hd' : (X:F[X])^LUCount.c n*D≠0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hd
  change splitTest (subst2 _ (D*Q)) (subst2 _ Y) r ↔ _
  rw [lu_parity_split_iff he (mul_ne_zero hd hQ),←mul_assoc,
      equiv hd' hp hj hQ hc hz hy,equiv hd hp hj hQ hc' hz' hy']

end
end LUFlag

open Polynomial LUMark in
theorem lu_prime_prefix_fibre {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {j : ℕ} (he : Module.finrank F E=j) (hj : 2 ≤ j)
    {D : F[X]} (hd : D≠0) (hs : D.natDegree < j) {x : E}
    (hx : (minpoly F x).natDegree=j) (n r : ℕ) (K : F) :
    (cutRoots n K r (D*minpoly F x)).card = (LUFlag.fibre n j r K D x).card := open Polynomial LUCount LUCurve LUFlag LUPoly Finset Classical LUMark LUGap in by
  classical
  let Q := minpoly F x
  let R := X^(LUCount.c n)*D
  have hint := Algebra.IsIntegral.isIntegral (R:=F) x
  have hQ : Q≠0 := (minpoly.monic hint).ne_zero
  have hR : R≠0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hd
  have h := mul_ne_zero hR hQ
  have hp : Q ∈ primes F j := mem_primes.mpr ⟨minpoly.monic hint,minpoly.irreducible hint,hx⟩
  have hc := coprime hp hj hd hs (LUCount.c n)
  have curve (Y : F[X]) :
      Q ∣ H n K Y ↔ x^(n%2)*aeval x Y*(x^(n/2)-aeval x Y)=algebraMap F E K := by
    simp only [Q,minpoly.dvd_iff,H,map_sub,map_mul,map_pow,aeval_X,aeval_C,sub_eq_zero]
  unfold cutRoots fibre
  rw [←mul_assoc]
  refine card_bij (fun Y _ => (Y%R,aeval x Y)) ?_ ?_ ?_
  · intro Y hY
    obtain ⟨sy,ty⟩ := mem_filter.mp hY
    have hu := ((mem_sol h).mp sy).2
    have s : Y%R ∈ solutions n K R := (mem_sol hR).mpr ⟨degree_mod_lt _ hR,
      H_dvd ((dvd_mul_right ..).trans hu) (dvd_sub_comm.mp (rem Y R))⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨s,mem_univ _⟩,
      (curve Y).mp ((dvd_mul_left ..).trans hu),
      (translate rfl hx hQ hd hc (dvd_sub_comm.mp (rem Y R)) rfl r).mp ty⟩
  · intro Y hY W hW e
    obtain ⟨e1,e2⟩ := Prod.mk.inj e
    have v : Q ∣ Y-W := minpoly.dvd_iff.mpr (by rw [map_sub,e2,sub_self])
    exact short_eq h ((mem_sol h).mp (mem_filter.mp hY).1).1
      ((mem_sol h).mp (mem_filter.mp hW).1).1 (hc.mul_dvd (rem_same e1) v)
  · rintro ⟨Z,y⟩ hh
    obtain ⟨hprod,hy,tt⟩ := mem_filter.mp hh
    obtain ⟨ls,ds⟩ := (mem_sol hR).mp (mem_product.mp hprod).1
    obtain ⟨P,_,hP⟩ := realize_small F x (hx.trans he.symm) y
    have dP : Q ∣ H n K P := (curve P).mpr (by rw [hP];exact hy)
    obtain ⟨W,lw,dw,v1,v2⟩ := crt hR hQ hc ds dP
    have ew : aeval x W=y := by
      have v := minpoly.dvd_iff.mp v2
      rw [map_sub,hP,sub_eq_zero] at v
      exact v.symm
    refine ⟨W,mem_filter.mpr ⟨(mem_sol h).mpr ⟨lw,dw⟩,?_⟩,Prod.ext (eq_rem hR ls v1) ew⟩
    exact (translate rfl hx hQ hd hc v1 ew r).mpr tt
