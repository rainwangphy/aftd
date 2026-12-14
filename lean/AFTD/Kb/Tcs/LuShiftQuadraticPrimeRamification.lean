import AFTD.Prelude
import AFTD.Kb.Tcs.LuManyIrreducibles

/-!
# lu_shift_quadratic_prime_ramification

Topic: graphs   Node: 401ba1ee1e7d

Provenance: helper lemma. For OP-3475, arXiv:2612.15984, Conjecture 1. AFTD complementary factor shift, conditional losses and runs.

Let F be a finite field of order q congruent to one modulo four, with 2 nonzero, and 4K=1 in F. If an irreducible degree-two polynomial D divides Y(X^(q−1)−Y)−K, then D divides both X^q+X and 2Y+1.
-/

namespace LUGap
open Polynomial LUCount
variable {F E : Type} [Field F] [Field E]

lemma nonsplit {q : ℕ} (hq : q % 4 = 1) (h2 : (2:E) ≠ 0)
    (σ : E →+* E) (hs : ∀ z : E, σ z = z^q)
    (x y : E) (hxx : x^(q^2) = x) (hx : x^q ≠ x)
    (hyy : y^(q^2) = y) (hy : 4*y*(x^(q-1)-y)=1) :
    x^q = -x ∧ 2*y = -1 := by
  have x0 : x ≠ 0 := fun e => hx (by rw [e,zero_pow (by omega : q ≠ 0)])
  let z := x^(q-1)
  have xz : z*x=x^q := by rw [show z=x^(q-1) from rfl,← pow_succ, Nat.sub_add_cancel (by omega)]
  have nz : z ≠ 1 := fun e => hx (by rw [←xz,e,one_mul])
  have hz : z^(q+1)=1 := by
    apply mul_right_cancel₀ x0
    rw [one_mul,show z=x^(q-1) from rfl,←pow_mul,←pow_succ,
      show (q-1)*(q+1)+1=q^2 by
        calc
          _ = (q-1+1)^2 := by rw [show q+1=(q-1+1)+1 by omega]; ring
          _ = q^2 := by rw [Nat.sub_add_cancel (by omega)]]
    exact hxx
  let w := 2*y-z
  have hw : w^2=z^2-1 := by
    change 4*y*(z-y)=1 at hy
    unfold w
    linear_combination -hy
  have hz' : σ z*z=1 := by rw [hs,←pow_succ,hz]
  have eq : (σ w*z)^2 = -(w^2) := by
    rw [mul_pow,←map_pow,hw,map_sub,map_pow,map_one]
    linear_combination (σ z*z+1)*hz'
  have sq (a : E) (ha : a^(q^2)=a) : σ (σ a) = a := by rw [hs,hs,←pow_mul,←pow_two,ha]
  have hww : σ (σ w) = w := by
    unfold w z
    rw [map_sub,map_sub,map_mul,map_mul,map_ofNat,map_ofNat,sq y hyy,map_pow,map_pow,sq x hxx]
  have zw : w = 0 := by
    by_contra nw
    have t : (w^2)^(q-1)*z^2 = -1 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 nw)
      rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ q),pow_right_comm,
        ←hs,←mul_pow,eq]
      ring
    have high : (w^2)^((q-1)*((q+1)/2))=1 := by
      have hw2 : w^(q^2)=w := by rw [hs,hs,←pow_mul,←pow_two] at hww;exact hww
      apply mul_right_cancel₀ nw
      rw [one_mul,←pow_mul,←pow_succ,show 2*((q-1)*((q+1)/2))+1=q^2 by
        calc
          _ = (q-1)*(2*((q+1)/2))+1 := by ring
          _ = (q-1)*(q+1)+1 := by rw [show 2*((q+1)/2)=q+1 by omega]
          _ = (q-1+1)^2 := by rw [show q+1=(q-1+1)+1 by omega]; ring
          _ = q^2 := by rw [Nat.sub_add_cancel (by omega)]]
      exact hw2
    have odd : Odd ((q+1)/2) := ⟨q/4,by omega⟩
    have powt := congrArg (fun a : E => a^((q+1)/2)) t
    rw [mul_pow,←pow_mul,high,←pow_mul,show 2*((q+1)/2)=q+1 by omega,hz,
      one_mul,odd.neg_one_pow] at powt
    exact h2 (by linear_combination powt)
  have ne : z = -1 := by
    have h : (z-1)*(z+1)=0 := by rw [zw] at hw;linear_combination -hw
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr nz))
  exact ⟨by rw [←xz,ne,neg_one_mul],(sub_eq_zero.mp zw).trans ne⟩
end LUGap

open Polynomial LUCount in
theorem lu_shift_quadratic_prime_ramification {F : Type} [Field F] [Finite F]
    (h2 : (2:F) ≠ 0) {q : ℕ} (hc : Nat.card F = q) (hq : q % 4 = 1)
    {K : F} (hk : 4*K=1) {D Y : F[X]} (hi : Irreducible D) (hd : D.natDegree=2)
    (dv : D ∣ Y*(X^(q-1)-Y)-C K) :
    D ∣ X^q+X ∧ D ∣ 2*Y+1 := by
  let := Fintype.ofFinite F
  let : Fact (Irreducible D) := ⟨hi⟩
  let x := AdjoinRoot.mk D X
  let y := AdjoinRoot.mk D Y
  let σ := (FiniteField.frobeniusAlgHom F (AdjoinRoot D)).toRingHom
  have hs (a : AdjoinRoot D) : σ a = a^q := by
    rw [←hc,Nat.card_eq_fintype_card]
    rfl
  have ht : (2:AdjoinRoot D) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff (algebraMap F (AdjoinRoot D))
      (algebraMap F (AdjoinRoot D)).injective).mpr h2
  have hxx : x^(q^2)=x := by
    have e : D ∣ X^(Nat.card F ^ 2) - X :=
      hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (by rw [hd])
    rw [hc,←AdjoinRoot.mk_eq_mk,map_pow] at e
    exact e
  have hx : x^q ≠ x := by
    intro e
    have hh : D ∣ X^(Nat.card F ^ 1) - X := by
      rw [hc,pow_one,←AdjoinRoot.mk_eq_mk,map_pow]
      exact e
    have h := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr hh
    rw [hd] at h
    exact absurd h (by decide)
  have hyy : y^(q^2)=y := by
    have he : (FiniteField.frobeniusAlgHom F (AdjoinRoot D)).comp
        (FiniteField.frobeniusAlgHom F (AdjoinRoot D)) = AlgHom.id F (AdjoinRoot D) := by
      apply AdjoinRoot.algHom_ext
      change σ (σ x) = x
      rw [hs,hs,←pow_mul,←pow_two,hxx]
    rw [pow_two,pow_mul,←hs,←hs]
    exact DFunLike.congr_fun he y
  have hy : 4*y*(x^(q-1)-y)=1 := by
    have e := (AdjoinRoot.mk_eq_zero (f:=D)).mpr dv
    simp only [map_sub,map_mul,map_pow,sub_eq_zero] at e
    rw [mul_assoc,show y*(x^(q-1)-y)=AdjoinRoot.mk D (C K) from e]
    simpa only [map_mul,map_ofNat,map_one] using congrArg (AdjoinRoot.mk D) (congrArg C hk)
  obtain ⟨a,b⟩ := LUGap.nonsplit hq ht σ hs x y hxx hx hyy hy
  constructor
  · rw [←AdjoinRoot.mk_eq_zero,map_add,map_pow,show AdjoinRoot.mk D X=x from rfl,a,neg_add_cancel]
  · rw [←AdjoinRoot.mk_eq_zero,map_add,map_mul,map_ofNat,map_one,show AdjoinRoot.mk D Y=y from rfl,b,neg_add_cancel]
