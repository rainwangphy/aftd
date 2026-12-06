import AFTD.Prelude

/-!
# uniform_fork_exceptional_nearest_channel_recovery

Topic: graphs   Node: 4a9e5bf0d205

Provenance: helper lemma. Fixed-core tree reconstruction, arXiv:2612.02091v1, Conjecture 4.4. Structural step for the two-time nearest-layer approach.

For two positive-arm fork substitutions with nonzero edge weights, a vanishing distance-three mixture with the extra token first, early or late forces all three base bivariate response channels to vanish separately. The statement is the polynomial inversion step.
-/

open Polynomial
namespace ForkChannels
variable {R : Type*} [CommRing R] [IsDomain R]

private theorem comp_injective' (M : R[X]) (positive : 0<M.natDegree) :
    Function.Injective (fun P : R[X] => P.comp M) := by
  intro P Q eq
  change P.comp M=Q.comp M at eq
  have z : (P-Q).comp M=0 := by rw [sub_comp,eq,sub_self]
  have d := congrArg natDegree z
  rw [natDegree_comp,natDegree_zero] at d
  have dn : (P-Q).natDegree=0 := (Nat.mul_eq_zero.mp d).resolve_right (Nat.ne_of_gt positive)
  have c := eq_C_of_natDegree_eq_zero dn
  rw [c,C_comp] at z
  exact sub_eq_zero.mp (c.trans z)

theorem two_digits (M P Q : R[X]) (deg : M.natDegree=2)
    (eq : P.comp M + X*(Q.comp M)=0) : P=0 ∧ Q=0 := by
  have inject := comp_injective' M (by omega)
  have zQ : Q=0 := by
    by_contra nq
    have nc : Q.comp M≠0 := fun h => nq (inject (by simpa using h : Q.comp M=(0 : R[X]).comp M))
    have e : P.comp M= -(X*Q.comp M) := by linear_combination eq
    have d:=congrArg natDegree e
    rw [natDegree_comp,natDegree_neg,natDegree_X_mul nc,natDegree_comp,deg] at d
    omega
  rw [zQ,zero_comp,mul_zero,add_zero] at eq
  exact ⟨inject (by simpa using eq : P.comp M=(0 : R[X]).comp M),zQ⟩

noncomputable def lateMap (J : R[X]) : R[X] →+* R[X] := compRingHom J
noncomputable def substituted (J : R[X]) (M F : (R[X])[X]) : (R[X])[X] := (F.map (lateMap J)).comp M
end ForkChannels

open Polynomial ForkChannels in
theorem two_quadratic_substitutions_separate_exceptional_fork_channels
    {K : Type*} [Field K] (J : K[X]) (M N E L : (K[X])[X])
    (j2 : J.natDegree=2) (m2 : M.natDegree=2) (c e : K) (nz:e≠0)
    (data : C (1+X*C c)*(substituted J M N) +
      C (X*C e)*(substituted J M L) +
      X*(C (C e)*((substituted J M N)+(substituted J M E)))=0) :
    N=0 ∧ E=0 ∧ L=0 := by
  let φ:=lateMap J
  have z : ((C (1+X*C c)*(N.map φ)+C (X*C e)*(L.map φ)).comp M+
      X*((C (C e)*((N.map φ)+(E.map φ))).comp M))=0 := by
    simpa only [add_comp,mul_comp,C_comp,substituted,φ] using data
  obtain ⟨h,n⟩ := two_digits M _ _ m2 z
  have pair (k : ℕ) : N.coeff k=0 ∧ L.coeff k=0 := by
    have ck:=congrArg (fun p : (K[X])[X] => p.coeff k) h
    simp only [coeff_add,coeff_C_mul,coeff_map,coeff_zero] at ck
    change (1+X*C c)*(N.coeff k).comp J+(X*C e)*(L.coeff k).comp J=0 at ck
    have t : (N.coeff k).comp J + X*((C c*N.coeff k+C e*L.coeff k).comp J)=0 := by
      simp only [add_comp,mul_comp,C_comp]
      linear_combination ck
    obtain ⟨zn,zl⟩:=two_digits J _ _ j2 t
    rw [zn,mul_zero,zero_add] at zl
    exact ⟨zn,(mul_eq_zero.mp zl).resolve_left (C_ne_zero.mpr nz)⟩
  have n0 : N=0:=Polynomial.ext fun k => by simpa using (pair k).1
  have l0 : L=0:=Polynomial.ext fun k => by simpa using (pair k).2
  have neC : (C (C e) : (K[X])[X])≠0:=C_ne_zero.mpr (C_ne_zero.mpr nz)
  have n := (mul_eq_zero.mp n).resolve_left neC
  rw [n0,Polynomial.map_zero,zero_add] at n
  have ei (k : ℕ) : E.coeff k=0 := by
    have ck:=congrArg (fun p : (K[X])[X] => p.coeff k) n
    simp only [coeff_map,coeff_zero] at ck
    change (E.coeff k).comp J=0 at ck
    exact comp_injective' J (by omega) (by simpa using ck : (E.coeff k).comp J=(0 : K[X]).comp J)
  exact ⟨n0,Polynomial.ext fun k => by simpa using ei k,l0⟩

open Polynomial
namespace ForkActivities
variable {K : Type*} [Field K]
noncomputable def two (h l : K) : K[X] := X*C (h+l)+X^2*C (h*l)
noncomputable def both (g h d e : K) : (K[X])[X] :=
  X*C (C g*(1+X*C e)+C h*(1+X*C d))+X^2*C (C (g*h))
private theorem degree {R : Type*} [CommRing R] [IsDomain R] (a b : R) (non : b≠0) :
    (X*C a+X^2*C b).natDegree=2 := by
  have right : (X^2*C b).natDegree=2 := by rw [natDegree_mul_C non,natDegree_X_pow]
  have left : (X*C a).natDegree≤1 := (natDegree_mul_C_le _ _).trans (by simp)
  rw [natDegree_add_eq_right_of_natDegree_lt (by omega),right]
end ForkActivities

open ForkActivities ForkChannels Polynomial in
theorem uniform_fork_exceptional_nearest_channel_recovery
    {K : Type*} [Field K] (g h d e : K) (ng : g≠0) (nh : h≠0) (nd : d≠0) (ne : e≠0)
    (N E L : (K[X])[X])
    (law :
      C (C g)*(1+C (X*C e)+X*C (C h))*substituted (two d e) (both g h d e) N+
      C (C (g*h))*(X*substituted (two d e) (both g h d e) E+
        C X*substituted (two d e) (both g h d e) L)=0) : N=0 ∧ E=0 ∧ L=0 := by
  apply two_quadratic_substitutions_separate_exceptional_fork_channels (two d e) (both g h d e)
    N E L (degree _ _ (mul_ne_zero nd ne)) (degree _ _ (C_ne_zero.mpr (mul_ne_zero ng nh))) e h nh
  have nz : (C (C g) : (K[X])[X])≠0 := C_ne_zero.mpr (C_ne_zero.mpr ng)
  apply (mul_eq_zero.mp ?_).resolve_left nz
  simp only [map_add,map_mul,map_one] at law ⊢
  linear_combination law
