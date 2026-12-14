import AFTD.Prelude
import AFTD.Kb.Tcs.LuShiftQuadraticPrimeRamification
import AFTD.Kb.Tcs.LuShiftInjective
import AFTD.Kb.Tcs.LuShiftNextDropIff
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuManyIrreducibles

/-!
# lu_shift_peak_exchange_obstruction

Topic: graphs   Node: f01ca847cedd

Provenance: helper lemma. For OP-3475, arXiv:2612.15984, Conjecture 1. AFTD complementary factor shift, conditional losses and runs.

For F of order q ≡ 1 mod 4 with 2 nonzero, 4K=1, u²=−K and 2v=1, at n=2(q−1) pack the pair X^(q−4)(X−1), u+(v−u)X^(q−3). It is a state of degree n−3 followed by degree n−1. For any irreducible quadratic D and Y=u+aX^(q−3)+bX^(q−2) satisfying D | Y(X^(q−1)−Y)−K, one has b=0.
-/

open Polynomial LUShift LUCount in
theorem lu_shift_peak_exchange_obstruction {F : Type} [Field F] [Finite F]
    (h2 : (2:F) ≠ 0) {q : ℕ} (hc : Nat.card F = q) (hq : q % 4 = 1)
    {K : F} (hk : 4*K=1) {u v : F} (hu : u^2 = -K) (hv : 2*v=1) :
    let n := 2*(q-1)
    let w := pack n ((X^(q-4)*(X-1)), C u + C (v-u)*X^(q-3))
    State n K w.1 w.2 ∧ w.1.natDegree=n-3 ∧ (shift n K w).1.natDegree=n-1 ∧
    ∀ D : F[X], Irreducible D → D.natDegree=2 → ∀ a b : F,
      let Y := C u+C a*X^(q-3)+C b*X^(q-2)
      D ∣ Y*(X^(q-1)-Y)-C K → b=0 := by
  intro n w
  have hq5 : 5 ≤ q := by have : 1 < Nat.card F := Finite.one_lt_card;omega
  have hnc : LUCount.c n = 1 := by unfold LUCount.c n;omega
  have hn : n%2 = 0 := by unfold n;omega
  have hn2 : n/2 = q-1 := by unfold n;omega
  have nz : K ≠ 0 := by intro e;rw [e,mul_zero] at hk;exact zero_ne_one hk
  have hv2 : v^2=K := by
    have nn : (4:F) ≠ 0 := by rw [show (4:F)=2*2 by ring]; exact mul_ne_zero h2 h2
    apply mul_left_cancel₀ nn
    linear_combination (2*v+1)*hv-hk
  have nv : v-u ≠ 0 := by
    intro e
    have eq := sub_eq_zero.mp e
    rw [eq,hu] at hv2
    exact (mul_ne_zero h2 nz) (by linear_combination -hv2)
  let R : F[X] := X^(q-4)*(X-1)
  let A : F[X] := C u+C (v-u)*X^(q-3)
  have hm : R.Monic := (monic_X_pow _).mul (by simpa using monic_X_sub_C (1:F))
  have dr : R.natDegree=q-3 := by
    have e : (X-(1:F[X])).natDegree=1 := by simpa using natDegree_X_sub_C (1:F)
    unfold R
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (by simpa using X_sub_C_ne_zero (1:F)),
      e,natDegree_X_pow];omega
  have da : A.natDegree=q-3 := by
    have e : (C (v-u)*X^(q-3)).natDegree=q-3 := by rw [natDegree_C_mul nv,natDegree_X_pow]
    rw [show A=C u+C (v-u)*X^(q-3) from rfl,natDegree_add_eq_right_of_natDegree_lt
      (by rw [natDegree_C,e];omega),e]
  have an : A ≠ 0 := by intro e;rw [e,natDegree_zero] at da;omega
  have dv : X^(LUCount.c n)*R ∣ H n K A := by
    let T := A*X^2-C (v-u)*(A+C u)
    have rt : X-1 ∣ T := by
      rw [←map_one (C : F →+* F[X]),dvd_iff_isRoot]
      simp [IsRoot,T,A]
      linear_combination hu+hv2-v*hv
    have hh : C u ^2= -C K := by rw [←map_pow,hu,map_neg]
    have ha : H n K A = X^(q-3)*T := by
      rw [H,hn,hn2,show q-1=q-3+2 by omega,pow_add,pow_zero]
      unfold T A
      linear_combination -hh
    rw [ha,hnc,pow_one,show R=X^(q-4)*(X-1) from rfl,←mul_assoc,
      ←pow_succ',show q-4+1=q-3 by omega]
    exact mul_dvd_mul_left _ rt
  have hw : State n K w.1 w.2 := by
    apply (pack_state n K (R,A)).mpr
    refine ⟨q-2,by omega,by omega,hm,?_,?_,dv⟩
    · change R.natDegree+LUCount.c n=q-2
      omega
    · change A.degree < ↑(q-2)
      rw [degree_eq_natDegree an,da]
      exact_mod_cast (by omega : q-3 < q-2)
  have db : w.1.natDegree = n-3 := by
    change (subst2 (LUCount.c n) R).natDegree=n-3
    rw [subst2_deg _ hm.ne_zero,hnc,dr]
    unfold n
    omega
  have dp : w.2.natDegree = n-4 := by
    change (subst2 (n%2) A).natDegree=n-4
    rw [subst2_deg _ an,hn,da]
    unfold n
    omega
  refine ⟨hw,db,?_,?_⟩
  · have e : w.1.natDegree+(shift n K w).1.natDegree=n+w.2.natDegree :=
      LUGap.complement_degree hw nz
    omega
  intro D hi hd a b Y h
  have ⟨hx,hy⟩ := lu_shift_quadratic_prime_ramification h2 hc hq hk hi hd h
  let : Fact (Irreducible D) := ⟨hi⟩
  let := Fintype.ofFinite F
  let x := AdjoinRoot.mk D X
  let ι := algebraMap F (AdjoinRoot D)
  let σ := FiniteField.frobeniusAlgHom F (AdjoinRoot D)
  have ne : x ≠ 0 := by
    intro e
    have hle := natDegree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp e) X_ne_zero
    rw [hd,natDegree_X] at hle
    omega
  have sx : σ x = -x := by
    change x^(Fintype.card F) = -x
    rw [←Nat.card_eq_fintype_card,hc]
    rw [←AdjoinRoot.mk_eq_zero,map_add,map_pow] at hx
    exact eq_neg_of_add_eq_zero_left hx
  have y0 : 2*(ι u+ι a*x^(q-3)+ι b*x^(q-2))+1=0 := by
    rw [←AdjoinRoot.mk_eq_zero,map_add,map_mul,map_ofNat,map_one] at hy
    unfold Y at hy
    simp only [map_add,map_mul,map_pow] at hy
    exact hy
  have y1 := congrArg σ y0
  have ea : Even (q-3) := ⟨(q-3)/2,by omega⟩
  have eb : Odd (q-2) := ⟨(q-2)/2,by omega⟩
  have comm (c : F) : σ (ι c) = ι c := σ.commutes c
  simp only [map_zero,map_add,map_one,map_mul,map_ofNat,map_pow,comm,sx,ea.neg_pow,eb.neg_pow] at y1
  by_contra nb
  have hh : (4 : AdjoinRoot D) ≠ 0 := by
    have nn : (4:F) ≠ 0 := by rw [show (4:F)=2*2 by ring];exact mul_ne_zero h2 h2
    simpa only [map_ofNat] using (map_ne_zero_iff ι ι.injective).mpr nn
  exact (mul_ne_zero (mul_ne_zero hh ((map_ne_zero_iff ι ι.injective).mpr nb)) (pow_ne_zero (q-2) ne))
    (by linear_combination y0-y1)
