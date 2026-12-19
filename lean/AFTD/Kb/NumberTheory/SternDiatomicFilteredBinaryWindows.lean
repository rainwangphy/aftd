import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor
import AFTD.Kb.NumberTheory.SternDiatomicDoublePair
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.V

/-!
# stern_diatomic_filtered_binary_windows

Topic: elementary_number_theory   Node: 6ddbd2e74ff7

Provenance: helper lemma. arXiv:2612.26228 §5.1, Conjectures 5.1 and 5.2 (OP-3911). An intermediate step for the dyadic shift problem.

Let H(h,n) be the determinant over the rationals of the n by n matrix with entries s(i+j+h), using zero-based row and column indices for the diatomic sequence s. In LUMoment.hankel s h n the first numerical argument is the shift h and the second is the order n. Write T(h,n) for the analogous determinant with entries s(i+j+h)+s(i+j+h+1)+s(i+j+h+2). For every natural a, positive k, shift h at most 2^(a+1) and order n with either n+h=4·2^a·k or n=4·2^a·k, T(h,n) is nonzero.
-/

namespace DiatomicBinary
open PowerSeries
noncomputable section

lemma constant_norm {B v D : S} (cv : constantCoeff v = 1) (ld : low D 0)
    (he : B^2 = v^2 * rho * D) : B = 0 := by
  have hc : D = C (coeff 0 D) := by
    ext i
    by_cases hi : i=0
    · simp [hi]
    · rw [ld _ (by omega),coeff_C,if_neg hi]
  have oddzero (f : S) : coeff 1 (f^2) = 0 := by
    rw [square,coeff_expand_of_not_dvd _ _ _ (by decide)]
  have he₁ : coeff 1 (v^2 * rho) = 1 := by
    rw [mul_comm,rho,add_mul,add_mul,one_mul,map_add,map_add,oddzero,
      coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply,map_pow,cv]
    simp [coeff_X_pow_mul']
  rw [hc] at he
  have hx := congrArg (coeff 1) he
  rw [oddzero, coeff_mul_C,he₁,one_mul] at hx
  rw [← hx,map_zero,mul_zero] at he
  exact (sq_eq_zero_iff.mp he)

lemma tight_norm (k e : ℕ) (C v N : S) (cv : constantCoeff v = 1)
    (lc : (X:S)^e ∣ C) (ln : low N (8*k+e+e)) (hn : (X:S)^(8*k+e+e) ∣ N)
    (he : C^2 * X^(8*k) = v^2 * rho * N) : C = 0 := by
  obtain ⟨B,rfl⟩ := lc
  obtain ⟨D,rfl⟩ := hn
  have ld : low D 0 := by
    intro i hi
    have := ln (i+(8*k+e+e)) (by omega)
    rwa [coeff_X_pow_mul] at this
  have eq : B^2 = v^2 * rho * D := by
    apply mul_left_cancel₀ (pow_ne_zero (8*k+e+e) (X_ne_zero (R:=F)))
    rw [pow_add,pow_add] at he ⊢
    linear_combination he
  rw [constant_norm cv ld eq,mul_zero]

lemma rigidG (k h n e : ℕ) (hpos : 0 < n) (hbnd : h+2 ≤ 4*k)
    (hn : n + h = 4*k + e) (he : e = 0 ∨ e = h)
    (u v : S) (huv : W R ^ k = u + v*R)
    (hu : low u (4*k)) (hv : low v (4*k-h-2)) (cv : constantCoeff v = 1)
    (C D : S) (lc : low C (n-1)) (ld : low D (4*k+e-1))
    (hap : (X:S)^(4*k+e+n) ∣ C*G+D) : C = 0 := by
  let P := C*G+D
  let Q := P + C
  let U := W R ^ k
  let V := (W R+rho)^k
  have hnrm : U * V = X^(8*k) := by
    dsimp only [U,V]
    rw [← mul_pow,norm_W R eqn,←pow_mul]
  have hV : IsUnit V := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [V,W,init,rho,cR]
  have hvu : IsUnit (v*rho) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,map_mul,cv]
    simp [rho]
  have hU : (X:S)^(8*k) ∣ U := by
    apply cancelUnit hV
    rw [mul_comm V U,hnrm]
  have hshort : low (C*u+v*rho*D) (4*k+n-1) :=
    ((lc.mul hu).mono (by omega)).add (((hv.mul rhoLow).mul ld).mono (by omega))
  have hid : C*u+v*rho*D = C*U + v*rho*P := by
    dsimp only [P,U]
    rw [huv,R]
    linear_combination -C*v*rho*(cancel G)
  have hz : C*u+v*rho*D = 0 := by
    apply hshort.vanish (n:=4*k+n) _ (by omega)
    rw [hid]
    apply dvd_add
    · exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (by omega : 4*k+n ≤ 8*k)) hU) _
    · exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (by omega : 4*k+n ≤ 4*k+e+n)) hap) _
  have heq : v*rho*P = C*U := by
    rw [hid] at hz
    linear_combination hz - cancel (C*U)
  have hdC : (X:S)^e ∣ C := by
    rcases he with he|he
    · rw [he,pow_zero]; exact one_dvd _
    · have hdP : (X:S)^(8*k+e) ∣ P := by
        rw [show 8*k+e=4*k+e+n by omega]; exact hap
      have hd : (X:S)^(8*k+e) ∣ (v*rho*P)*V :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdP _) _
      rw [heq,mul_assoc,hnrm,pow_add,mul_comm C] at hd
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ (X_ne_zero (R:=F)))).mp hd
  have hdP : (X:S)^(8*k+e) ∣ P := by
    apply cancelUnit hvu
    rw [heq,add_comm,pow_add]
    exact mul_dvd_mul hdC hU
  have hdQ : (X:S)^e ∣ Q :=
    dvd_add (dvd_trans (pow_dvd_pow _ (by omega : e ≤ 8*k+e)) hdP) hdC
  have prod : rho*(P*Q) = rho*D^2 + rho*C*D + X*C^2 := by
    dsimp only [Q,P]
    linear_combination C^2*eqnG + rho*C*D*(cancel G)
  have lo : low (rho*(P*Q)) (8*k+e+e) := by
    rw [prod]
    exact (((rhoLow.mul ld.sq).mono (by omega)).add
      (((rhoLow.mul lc).mul ld).mono (by omega))).add ((lowx.mul lc.sq).mono (by omega))
  apply tight_norm k e C v _ cv hdC lo
  · rw [pow_add]; exact dvd_mul_of_dvd_right (mul_dvd_mul hdP hdQ) _
  · have hVU : V = U+v*rho := by
      have hUs : U*(U+v*rho) = u^2+u*v*rho+X*rho*v^2 := by
        dsimp only [U]
        rw [huv]
        linear_combination v^2*eqn + u*v*(cancel R)
      have ht : low (U*(U+v*rho)+X^(8*k)) (8*k) := by
        rw [hUs]
        exact (((hu.sq.mono (by omega)).add
          (((hu.mul hv).mul rhoLow).mono (by omega))).add
          (((lowx.mul rhoLow).mul hv.sq).mono (by omega))).add (lowX _)
      have hd : (X:S)^1 ∣ (U+v*rho)+V := by
        rw [X_pow_dvd_iff]
        intro i hi
        have hk : k ≠ 0 := by omega
        rw [show i=0 by omega,coeff_zero_eq_constantCoeff_apply]
        simp [U,V,W,init,rho,cR,hk,← two_mul,show (2:F)=0 by decide,cv]
      have hz1 : U*(U+v*rho)+X^(8*k) = 0 := by
        apply ht.vanish (n:=8*k+1) _ (by omega)
        rw [← hnrm,← mul_add,pow_add]
        exact mul_dvd_mul hU hd
      apply mul_left_cancel₀ (show U ≠ 0 by
        intro h0
        rw [h0,zero_mul] at hnrm
        exact pow_ne_zero _ X_ne_zero hnrm.symm)
      rw [hnrm]
      linear_combination cancel (X^(8*k)) - hz1
    have heqQ : v*rho*Q = C*V := by
      rw [hVU]
      dsimp only [Q]
      linear_combination heq
    rw [← hnrm]
    calc
      _ = (C*U)*(C*V) := by ring
      _ = _ := by rw [← heq,← heqQ]; ring

end
end DiatomicBinary

namespace DiatomicBinary
open PowerSeries Matrix LUMoment
noncomputable section

lemma row_eq_G {n : ℕ} (v : Fin n → F) (h i : ℕ) :
    coeff (n+h+i) (code v * G) = ∑ j, b (i+j.val+h) * v j := by
  rw [code,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc, show n+h+i=(i+j.val+h+1)+(n-1-j.val) by omega,
    coeff_X_pow_mul, coeff_C_mul,coeffG,mul_comm]

lemma regularG (a k : ℕ) (hk : 1 ≤ k) (h n : ℕ) (hl : h ≤ 2^(a+1))
    (hn : n+h = 4*(2^a*k) ∨ n=4*(2^a*k)) :
    (hankel b h n).det ≠ 0 := by
  intro hz
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hn0 : 0 < n := by
    by_contra hn'
    exact hv (funext fun j => by have := j.isLt; omega)
  let j := 2^a*k
  obtain ⟨e,hne,hee⟩ : ∃ e : ℕ, n+h=4*j+e ∧ (e=0 ∨ e=h) := by
    rcases hn with hn|hn
    · exact ⟨0,hn,.inl rfl⟩
    · exact ⟨h,by rw [hn],.inr rfl⟩
  have hp : 0 < 2^a := pow_pos (by decide) _
  have hj : 2^a ≤ 2^a*k := Nat.le_mul_of_pos_right _ hk
  have hh : 2^(a+1) = 2^a*2 := pow_succ _ _
  let D : S := -mk fun i => if i < n+h then coeff i (code v * G) else 0
  obtain ⟨u,w,huv,hu,hw,_,cw⟩ := dyadic R eqn a k hk
  apply hv
  apply code_inj
  apply rigidG j h n e hn0 (by omega) hne hee u w huv hu (hw.mono (by omega)) cw _ D
  · intro i hi
    rw [read]
    exact Finset.sum_eq_zero fun j _ => if_neg (by omega)
  · intro i hi
    simp [D,if_neg (show ¬i < n+h by omega)]
  · rw [X_pow_dvd_iff]
    intro i hi
    rw [map_add]
    dsimp only [D]
    rw [map_neg,coeff_mk]
    by_cases hil : i < n+h
    · rw [if_pos hil,add_neg_cancel]
    rw [if_neg hil,neg_zero,add_zero]
    let r : Fin n := ⟨i-(n+h),by omega⟩
    rw [show i=n+h+r.val by dsimp [r]; omega,row_eq_G]
    exact congrFun he r

lemma transferG (h n : ℕ) (hf : (hankel b h n).det ≠ 0) :
    (hankel DiatomicBlocks.t h n).det ≠ 0 := by
  let A := hankel (fun j => (half j : ℤ)) h n
  have ce : (Int.castRingHom F).mapMatrix A = hankel b h n := by
    ext i j
    simp [A,hankel,b]
  have ca : A.det ≠ 0 := by
    intro hz
    apply hf
    rw [← ce,← RingHom.map_det,hz,map_zero]
  have cq : hankel DiatomicBlocks.t h n = (2:ℚ) • (Int.castRingHom ℚ).mapMatrix A := by
    ext i j
    simp [A,hankel,DiatomicBlocks.t,DiatomicBlocks.s]
    exact_mod_cast twice (i.val+j.val+h)
  rw [cq,Matrix.det_smul,← RingHom.map_det,Int.coe_castRingHom]
  apply mul_ne_zero (pow_ne_zero _ (by decide))
  change (A.det : ℚ) ≠ 0
  exact_mod_cast ca

end
end DiatomicBinary

theorem stern_diatomic_filtered_binary_windows (a k h n : ℕ) (hk : 1 ≤ k)
    (hl : h ≤ 2^(a+1)) (hn : n+h = 4*(2^a*k) ∨ n=4*(2^a*k)) :
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ) + sternDiatomic (j+1) +
      sternDiatomic (j+2)) h n).det ≠ 0 :=
  DiatomicBinary.transferG _ _ (DiatomicBinary.regularG a k hk h n hl hn)
