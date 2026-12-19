import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicDoublePair
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.C

/-!
# stern_diatomic_hankel_binary_windows

Topic: elementary_number_theory   Node: 2bb9b2f12d4f

Provenance: original. Related work: arXiv:2612.26228 §5.1, Conjectures 5.1 and 5.2 (OP-3911). Uniform nonvanishing on two families of orders at each even dyadic shift, extended to all smaller shifts with the corresponding adjusted orders.

Let H(h,n) be the order-n rational Hankel determinant with entries s(h+i+j) starting at i=j=0, where s is the diatomic sequence. Let a be any natural number and k a positive integer. For every shift h from 0 to 2^(a+1), H(h,n) is nonzero if n+h=4·2^a·k or n=4·2^a·k+2. In particular at the upper endpoint h this covers all odd multiples of h and all 2kh+2.
-/

namespace DiatomicBinary
open PowerSeries
abbrev F := ZMod 2
abbrev S := PowerSeries F
noncomputable section

def low (p : S) (d : ℕ) : Prop := ∀ i, d < i → coeff i p = 0
lemma low.mono {p : S} {d e : ℕ} (hp : low p d) (h : d ≤ e) : low p e :=
  fun i hi => hp i (by omega)
lemma low.add {p q : S} {d : ℕ} (hp : low p d) (hq : low q d) : low (p+q) d := by
  intro i hi
  rw [map_add,hp i hi,hq i hi,add_zero]
lemma low.mul {p q : S} {d e : ℕ} (hp : low p d) (hq : low q e) : low (p*q) (d+e) := by
  intro i hi
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨j,k⟩ h
  have : j+k=i := by simpa using h
  change coeff j p * coeff k q = 0
  by_cases hj : d < j
  · rw [hp j hj,zero_mul]
  · rw [hq k (by omega),mul_zero]
lemma low.sq {p : S} {d : ℕ} (hp : low p d) : low (p^2) (d+d) := by
  rw [pow_two]
  exact hp.mul hp
lemma lowX (i : ℕ) : low (X^i) i := by
  intro n hn
  rw [coeff_X_pow, if_neg hn.ne']
lemma low1 : low 1 0 := by simpa using lowX 0
lemma lowx : low X 1 := by simpa using lowX 1
lemma low.vanish {p : S} {d n : ℕ} (hp : low p d) (hv : (X:S)^n ∣ p) (hl : d < n) :
    p=0 := by
  ext i
  rw [map_zero]
  by_cases h : d < i
  · exact hp i h
  · exact (X_pow_dvd_iff.mp hv) i (by omega)

def rho : S := 1+X+X^2
def init : S := X+X^2+X^3+X^4
lemma rhoLow : low rho 2 := ((low1.mono (by decide : 0 ≤ 2)).add
  (lowx.mono (by decide))).add (lowX 2)
lemma initLow : low init 4 :=
  (((lowx.mono (by decide : 1 ≤ 4)).add ((lowX 2).mono (by decide))).add
    ((lowX 3).mono (by decide))).add (lowX 4)

local instance seriesChar : CharP S 2 := charP_of_injective_ringHom (PowerSeries.C_injective (R:=F)) 2

lemma cancel (x : S) : x+x=0 := by
  rw [← two_mul,show (2:S)=0 by simpa using CharP.cast_eq_zero S 2,zero_mul]

lemma norm_init : init^2 + rho * init + X*rho = X^8 := by
  unfold init rho
  simp only [add_pow_char _ _ 2, ← pow_mul]
  ring_nf
  simp [show (2:S)=0 by simpa using CharP.cast_eq_zero S 2,show (4:S)=0 by
    rw [show (4:S)=2+2 by ring,cancel]]

variable (R : S)
def W : S := init + R

lemma norm_W (hr : R^2 + rho * R = X*rho) :
    W R * (W R + rho) = X^8 := by
  unfold W
  rw [mul_add, ← sq, add_pow_char _ _ 2]
  linear_combination hr + norm_init

lemma decomp (hr : R^2 + rho * R = X*rho) (k : ℕ) (hk : 1 ≤ k) :
    ∃ a b : S, W R ^ k = a + b*R ∧ low a (4*k) ∧ low b (4*k-4) ∧
      constantCoeff a = 0 ∧ constantCoeff b = 1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    exact ⟨init,1,by simp [W],initLow,low1,by simp [init],by simp⟩
  | succ k hk ih =>
    obtain ⟨a,b,he,ha,hb,ca,cb⟩ := ih
    refine ⟨a*init+b*(X*rho),a+b*(init+rho),?_,?_,?_,?_,?_⟩
    · rw [pow_succ,he]
      unfold W
      rw [← hr]
      linear_combination -b*R*(cancel rho)
    · exact ((ha.mul initLow).mono (by omega)).add
        ((hb.mul (lowx.mul rhoLow)).mono (by omega))
    · exact (ha.mono (by omega)).add
        ((hb.mul (initLow.add (rhoLow.mono (by decide)))).mono (by omega))
    · simp [ca]
    · simp [ca,cb,rho,init]

lemma dyadic (hr : R^2 + rho * R = X*rho) (a k : ℕ) (hk : 1 ≤ k) :
    let h := 2^(a+1)
    let j := 2^a*k
    ∃ u v : S, W R ^ j = u + v*R ∧ low u (4*j) ∧ low v (4*j-h-2) ∧
      constantCoeff u = 0 ∧ constantCoeff v = 1 := by
  induction a with
  | zero => simpa [Nat.sub_sub] using decomp R hr k hk
  | succ a ih =>
    dsimp only at ih ⊢
    obtain ⟨u,v,he,hu,hv,cu,cv⟩ := ih
    have hp : 0 < 2^a := pow_pos (by decide) _
    have hj : 2^a ≤ 2^a*k := Nat.le_mul_of_pos_right _ hk
    rw [pow_succ 2 (a+1),pow_succ 2 a,show 2^a*2*k=(2^a*k)*2 by ring,pow_mul,he]
    refine ⟨u^2 + v^2 * (X*rho),v^2 * rho,?_,?_,?_,?_,?_⟩
    · rw [add_pow_char _ _ 2,mul_pow,← hr]
      linear_combination -v^2*R*(cancel rho)
    · exact (hu.sq.mono (by omega)).add ((hv.sq.mul (lowx.mul rhoLow)).mono (by omega))
    · exact (hv.sq.mul rhoLow).mono (by omega)
    · simp [cu]
    · simp [cv,rho]

end
end DiatomicBinary


namespace DiatomicBinary
open PowerSeries

lemma cancelUnit {x y u : S} (h : IsUnit u) (hd : x ∣ u*y) : x ∣ y := by
  obtain ⟨v,hv⟩ := h.exists_left_inv
  simpa [← mul_assoc,hv] using dvd_mul_of_dvd_right hd v

lemma rigid (R : S) (hr : R^2 + rho * R = X*rho) (hc : constantCoeff R = 0)
    (k h n e : ℕ) (hpos : 0 < n) (hbnd : h+2 ≤ 4*k)
    (hn : n + h + 2 = 4*k + e) (he : e = 0 ∨ e = h+2)
    (u v : S) (huv : W R ^ k = u + v*R)
    (hu : low u (4*k)) (hv : low v (4*k-h-2)) (cv : constantCoeff v = 1)
    (C D : S) (lc : low C (n-1)) (ld : low D (4*k+e-1))
    (hap : (X:S)^(4*k+e+n) ∣ C*R+D) : C = 0 := by
  let P := C*R+D
  let Q := P + rho*C
  let U := W R ^ k
  let V := (W R+rho)^k
  have hnrm : U * V = X^(8*k) := by
    dsimp only [U,V]
    rw [← mul_pow,norm_W R hr,←pow_mul]
  have hV : IsUnit V := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [V,W,init,rho,hc]
  have hvu : IsUnit v := by rw [PowerSeries.isUnit_iff_constantCoeff,cv]; exact isUnit_one
  have hU : (X:S)^(8*k) ∣ U := by
    apply cancelUnit hV
    rw [mul_comm V U,hnrm]
  have hshort : low (C*u+v*D) (4*k+n-1) :=
    ((lc.mul hu).mono (by omega)).add ((hv.mul ld).mono (by omega))
  have hid : C*u+v*D = C*U + v*P := by
    dsimp only [P,U]
    rw [huv]
    linear_combination -C*v*(cancel R)
  have hz : C*u+v*D = 0 := by
    apply hshort.vanish (n:=4*k+n) _ (by omega)
    rw [hid]
    apply dvd_add
    · exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (by omega : 4*k+n ≤ 8*k)) hU) _
    · exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (by omega : 4*k+n ≤ 4*k+e+n)) hap) _
  have heq : v*P = C*U := by
    rw [hid] at hz
    linear_combination hz - cancel (C*U)
  have hdC : (X:S)^e ∣ C := by
    rcases he with he|he
    · rw [he,pow_zero]; exact one_dvd _
    · have hdP : (X:S)^(8*k+e) ∣ P := by
        rw [show 8*k+e=4*k+e+n by omega]; exact hap
      have hd : (X:S)^(8*k+e) ∣ (v*P)*V :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdP _) _
      rw [heq,mul_assoc,hnrm,pow_add,mul_comm C] at hd
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ (X_ne_zero (R:=F)))).mp hd
  have hdP : (X:S)^(8*k+e) ∣ P := by
    apply cancelUnit hvu
    rw [heq,add_comm,pow_add]
    exact mul_dvd_mul hdC hU
  have hdQ : (X:S)^e ∣ Q :=
    dvd_add (dvd_trans (pow_dvd_pow _ (by omega : e ≤ 8*k+e)) hdP) (dvd_mul_of_dvd_right hdC _)
  have prod : P*Q = D^2 + rho*C*D + X*rho*C^2 := by
    dsimp only [Q,P]
    rw [← hr]
    linear_combination C*D*(cancel R)
  have lo : low (P*Q) (2*(4*k+e-1)) := by
    rw [prod]
    exact ((ld.sq.mono (by omega)).add (((rhoLow.mul lc).mul ld).mono (by omega))).add
      (((lowx.mul rhoLow).mul lc.sq).mono (by omega))
  have hh0 := lo.vanish (n:=8*k+e+e) (by rw [pow_add]; exact mul_dvd_mul hdP hdQ) (by omega)
  rcases mul_eq_zero.mp hh0 with hp|hq
  · rw [hp,mul_zero] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_right (by
      intro h0; rw [h0,zero_mul] at hnrm; exact pow_ne_zero _ X_ne_zero hnrm.symm)
  · have hswap : P = rho*C := by
      dsimp only [Q] at hq
      linear_combination hq - cancel (rho*C)
    rw [hswap] at heq
    have hzero : C * (v*rho+U) = 0 := by
      linear_combination heq + cancel (C*U)
    apply (mul_eq_zero.mp hzero).resolve_right
    intro hy
    have hk : 0 < k := by omega
    have := congrArg constantCoeff hy
    simp [U,W,init,rho,hc,cv, zero_pow hk.ne'] at this
end DiatomicBinary


namespace DiatomicBinary
open PowerSeries
noncomputable section
def half (j : ℕ) := (sternDiatomic j + sternDiatomic (j+1) + sternDiatomic (j+2))/2

lemma twice (j : ℕ) :
    sternDiatomic j + sternDiatomic (j+1) + sternDiatomic (j+2) = 2*half j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    obtain ⟨k,rfl|rfl⟩ : ∃ k, j = 2*k ∨ j=2*k+1 := ⟨j/2,by omega⟩
    · unfold half
      rw [(stern_diatomic_double_pair k).1,(stern_diatomic_double_pair k).2,
        show 2*k+2=2*(k+1) by omega,(stern_diatomic_double_pair (k+1)).1]
      omega
    · have hk := ih k (by omega)
      unfold half
      rw [(stern_diatomic_double_pair k).2,show 2*k+1+1=2*(k+1) by omega,
        show 2*k+1+2=2*(k+1)+1 by omega,(stern_diatomic_double_pair (k+1)).1,
        (stern_diatomic_double_pair (k+1)).2,show k+1+1=k+2 by omega]
      have hh : sternDiatomic k + sternDiatomic (k+1) + sternDiatomic (k+1) +
          (sternDiatomic (k+1) + sternDiatomic (k+2)) =
          2*(half k + sternDiatomic (k+1)) := by omega
      rw [hh,Nat.mul_div_cancel_left _ (by decide)]

lemma half_even (k : ℕ) : half (2*k) = sternDiatomic (2*k+1) := by
  have he := twice (2*k)
  rw [show 2*k+2=2*(k+1) by omega,(stern_diatomic_double_pair k).1,
    (stern_diatomic_double_pair k).2,(stern_diatomic_double_pair (k+1)).1] at he
  rw [(stern_diatomic_double_pair k).2]
  omega

lemma half_odd (k : ℕ) : half (2*k+1) = half k + sternDiatomic (k+1) := by
  have he := twice (2*k+1)
  have hk := twice k
  rw [(stern_diatomic_double_pair k).2,show 2*k+1+1=2*(k+1) by omega,
    show 2*k+1+2=2*(k+1)+1 by omega,(stern_diatomic_double_pair (k+1)).1,
    (stern_diatomic_double_pair (k+1)).2,show k+1+1=k+2 by omega] at he
  linarith

def b (j : ℕ) : F := half j
def s (j : ℕ) : F := sternDiatomic j
def filt (j : ℕ) : F := b j + b (j+1) + b (j+2)
def G : S := mk fun n => if n=0 then 0 else b (n-1)
def R : S := rho * G

lemma period (j : ℕ) : s j + s (j+1) + s (j+2) = 0 := by
  unfold s
  rw [← Nat.cast_add,←Nat.cast_add,twice,Nat.cast_mul,Nat.cast_ofNat,show (2:F)=0 by decide,zero_mul]

lemma coeffG (j : ℕ) : coeff (j+1) G = b j := by simp [G]
lemma coeffG0 : coeff 0 G = 0 := by simp [G]
lemma square (f : S) : f^2 = PowerSeries.expand 2 (by decide) f := by
  have h : PowerSeries.map (frobenius F 2) (PowerSeries.expand 2 (by decide) f) = f^2 :=
    MvPowerSeries.map_frobenius_expand 2 (by decide)
  rw [← h]
  ext i
  rw [coeff_map, frobenius_def]
  generalize coeff i (PowerSeries.expand 2 _ f) = x
  exact (show ∀ x : F, x^2=x by decide) x

lemma coeffS (j : ℕ) : coeff j (G^2+G) = s j := by
  rw [map_add,square]
  obtain ⟨k,rfl|rfl⟩ : ∃ k, j=2*k ∨ j=2*k+1 := ⟨j/2,by omega⟩
  · rw [coeff_expand_mul]
    cases k with
    | zero => rw [show 2*0=0 by rfl,coeffG0,add_zero]; exact (show s 0=0 by simp [s,sternDiatomic]).symm
    | succ k =>
      rw [coeffG,show 2*(k+1)=2*k+1+1 by omega, coeffG]
      unfold b s
      rw [half_odd,show 2*k+1+1=2*(k+1) by omega,(stern_diatomic_double_pair (k+1)).1,
        Nat.cast_add,← add_assoc, ← two_mul, show (2:F)=0 by decide,zero_mul,zero_add]
  · rw [coeff_expand_of_not_dvd _ _ _ (by omega),zero_add,coeffG]
    unfold b s
    rw [half_even]

lemma eqnG : rho * (G^2+G) = X := by
  unfold rho
  rw [add_mul,add_mul,one_mul]
  ext i
  rw [map_add,map_add,coeffS]
  cases i with
  | zero =>
    simp [s,sternDiatomic]
  | succ i =>
    rw [coeff_succ_X_mul,coeffS]
    cases i with
    | zero => simp [s,sternDiatomic,coeff_X_pow_mul']
    | succ i =>
      rw [coeff_X_pow_mul _ 2 i,coeffS,coeff_X,if_neg (by omega)]
      change s (i+2) + s (i+1) + s i = 0
      linear_combination period i

lemma eqn : R^2 + rho * R = X*rho := by
  unfold R
  rw [← eqnG]
  ring

lemma cR : constantCoeff R = 0 := by
  rw [R,map_mul,←coeff_zero_eq_constantCoeff_apply G,coeffG0,mul_zero]

lemma coeffR (i : ℕ) : coeff (i+3) R = filt i := by
  rw [R,rho,add_mul,add_mul,one_mul,map_add,map_add,
    coeff_succ_X_mul,coeff_X_pow_mul _ 2 (i+1),coeffG (i+2),coeffG (i+1),coeffG i]
  unfold filt
  ring

end
end DiatomicBinary


namespace DiatomicBinary
open PowerSeries Matrix LUMoment
noncomputable section

def code {n : ℕ} (v : Fin n → F) : S :=
  ∑ j : Fin n, X^(n-1-j.val) * C (v j)

lemma read {n : ℕ} (v : Fin n → F) (i : ℕ) :
    coeff i (code v) = ∑ j : Fin n, if n-1-j.val=i then v j else 0 := by
  rw [code,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm, coeff_C_mul_X_pow]
  split_ifs <;> first | rfl | omega

lemma code_inj {n : ℕ} (v : Fin n → F) (hz : code v = 0) : v = 0 := by
  funext i
  have he := read v (n-1-i.val)
  rw [hz,map_zero,Finset.sum_eq_single i] at he
  · simpa using he.symm
  · intro j _ h
    exact if_neg (by intro hj; exact h (Fin.ext (by omega)))
  · simp

lemma row_eq {n : ℕ} (v : Fin n → F) (h i : ℕ) :
    coeff (n+h+2+i) (code v * R) = ∑ j, filt (i+j.val+h) * v j := by
  rw [code,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc, show n+h+2+i=(i+j.val+h+3)+(n-1-j.val) by omega,
    coeff_X_pow_mul, coeff_C_mul,coeffR,mul_comm]

lemma regular (a k : ℕ) (hk : 1 ≤ k) (h n : ℕ) (hl : h ≤ 2^(a+1))
    (hn : n+h+2 = 4*(2^a*k) ∨ n=4*(2^a*k)) :
    (hankel filt h n).det ≠ 0 := by
  intro hz
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hn0 : 0 < n := by
    by_contra hn'
    exact hv (funext fun j => by have := j.isLt; omega)
  let j := 2^a*k
  obtain ⟨e,hne,hee⟩ : ∃ e : ℕ, n+h+2=4*j+e ∧ (e=0 ∨ e=h+2) := by
    rcases hn with hn|hn
    · exact ⟨0,hn,.inl rfl⟩
    · exact ⟨h+2,by rw [hn]; dsimp [j]; omega,.inr rfl⟩
  have hp : 0 < 2^a := pow_pos (by decide) _
  have hj : 2^a ≤ j := Nat.le_mul_of_pos_right _ hk
  have hh : 2^(a+1) = 2^a*2 := pow_succ _ _
  let D : S := -mk fun i => if i < n+h+2 then coeff i (code v * R) else 0
  obtain ⟨u,b,huv,hu,hb,_,cb⟩ := dyadic R eqn a k hk
  apply hv
  apply code_inj
  apply rigid R eqn cR j h n e hn0 (by omega) hne hee u b huv hu (hb.mono (by omega)) cb _ D
  · intro i hi
    rw [read]
    exact Finset.sum_eq_zero fun j _ => if_neg (by omega)
  · intro i hi
    simp [D,if_neg (show ¬i < n+h+2 by omega)]
  · rw [X_pow_dvd_iff]
    intro i hi
    rw [map_add]
    dsimp only [D]
    rw [map_neg,coeff_mk]
    by_cases hil : i < n+h+2
    · rw [if_pos hil,add_neg_cancel]
    rw [if_neg hil,neg_zero,add_zero]
    let r : Fin n := ⟨i-(n+h+2),by omega⟩
    rw [show i=n+h+2+r.val by dsimp [r]; omega,row_eq]
    exact congrFun he r

end
end DiatomicBinary


namespace DiatomicBinary
open Matrix LUMoment
noncomputable section

def filtered (h n : ℕ) : Matrix (Fin n ⊕ Fin 2) (Fin n ⊕ Fin 2) ℤ :=
  fun i j => Sum.elim
    (fun k : Fin n => (half ((finSumFinEquiv i).val + k.val + h) : ℤ))
    (fun k : Fin 2 => (sternDiatomic ((finSumFinEquiv i).val + k.val + h) : ℤ)) j

lemma singular {h n : ℕ}
    (hz : (hankel (fun j => (sternDiatomic j : ℚ)) h (n+2)).det = 0) :
    (filtered h n).det = 0 := by
  let M := hankel (fun j => (sternDiatomic j : ℤ)) h (n+2)
  have hm : M.det = 0 := by
    have hm' : (Int.castRingHom ℚ).mapMatrix M =
        hankel (fun j => (sternDiatomic j : ℚ)) h (n+2) := by
      ext i j
      simp [M,hankel]
    have hh : (M.det : ℚ) = 0 := by
      change (Int.castRingHom ℚ) M.det = _
      rw [RingHom.map_det,hm',hz]
    exact_mod_cast hh
  obtain ⟨v,hv,he⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hm
  have van (j : ℕ) (hj : j < n+2) :
      ∑ i : Fin (n+2), v i * (sternDiatomic (i.val+j+h) : ℤ) = 0 := congrFun he ⟨j,hj⟩
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  refine ⟨fun i => v (finSumFinEquiv i),?_,?_⟩
  · intro he
    apply hv
    funext i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    exact congrFun he j
  · funext j
    cases j with
    | inr j =>
      exact (finSumFinEquiv.sum_comp (fun i : Fin (n+2) =>
        v i * (sternDiatomic (i.val+j.val+h) : ℤ))).trans (van j.val (by omega))
    | inl j =>
      have hvv : (∑ i : Fin (n+2), v i * (half (i.val+j.val+h) : ℤ)) * 2 = 0 := by
        rw [Finset.sum_mul]
        have hel (i : Fin (n+2)) :
            v i * (half (i.val+j.val+h) : ℤ) * 2 =
              v i * (sternDiatomic (i.val+j.val+h) : ℤ) +
              v i * (sternDiatomic (i.val+(j.val+1)+h) : ℤ) +
              v i * (sternDiatomic (i.val+(j.val+2)+h) : ℤ) := by
          rw [←mul_add, ←mul_add,mul_assoc]
          congr 1
          rw [show i.val+(j.val+1)+h=i.val+j.val+h+1 by omega,
            show i.val+(j.val+2)+h=i.val+j.val+h+2 by omega,mul_comm]
          exact_mod_cast (twice (i.val+j.val+h)).symm
        simp_rw [hel,Finset.sum_add_distrib]
        rw [van _ (by omega),van _ (by omega),van _ (by omega)]
        simp
      exact (finSumFinEquiv.sum_comp (fun i : Fin (n+2) =>
        v i * (half (i.val+j.val+h) : ℤ))).trans ((mul_eq_zero.mp hvv).resolve_right (by decide))

lemma pair (h : ℕ) : s h ≠ 0 ∨ s (h+1) ≠ 0 := by
  induction h with
  | zero => right; simp [s,sternDiatomic]
  | succ h ih =>
    by_contra! he
    have hp := period h
    rw [he.1,he.2,add_zero,add_zero] at hp
    exact ih.elim (fun u => u hp) fun u => u he.1

lemma pair_inj (h : ℕ) (x y : F)
    (h₁ : s h * x + s (h+1) * y = 0)
    (h₂ : s (h+1) * x + s (h+2) * y = 0) : x = 0 ∧ y = 0 := by
  have small : ∀ a b c x y : F, (a ≠ 0 ∨ b ≠ 0) → a+b+c=0 →
      a*x+b*y=0 → b*x+c*y=0 → x=0 ∧ y=0 := by decide
  exact small _ _ _ x y (pair h) (period h) h₁ h₂

lemma transfer (h n : ℕ) (hf : (hankel filt h n).det ≠ 0) :
    (hankel (fun j => (sternDiatomic j : ℚ)) h (n+2)).det ≠ 0 := by
  intro hz
  have hd := congrArg (Int.castRingHom F) (singular hz)
  rw [RingHom.map_det,map_zero] at hd
  obtain ⟨v,hv,hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  let w := fun j : Fin n => v (.inl j)
  let x := v (.inr 0)
  let y := v (.inr 1)
  have van (i : ℕ) (hi : i < n+2) :
      (∑ j : Fin n, b (i+j.val+h) * w j) + (s (i+h)*x+s (i+1+h)*y) = 0 := by
    obtain ⟨t,ht⟩ := (finSumFinEquiv (m:=n) (n:=2)).surjective ⟨i,hi⟩
    have he := congrFun hk t
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,
      RingHom.mapMatrix_apply,Matrix.map_apply,filtered,Sum.elim_inl,Sum.elim_inr,
      ht, Int.coe_castRingHom, Int.cast_natCast,Pi.zero_apply] at he
    exact he
  have hw : w = 0 := by
    by_contra hw
    apply hf
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨w,hw,?_⟩
    funext i
    have hp := period (i.val+h)
    have hq := period (i.val+1+h)
    have hs : (∑ j : Fin n, filt (i.val+j.val+h) * w j) = 0 := by
      have hl (j : Fin n) : filt (i.val+j.val+h) * w j =
          b (i.val+j.val+h) * w j + b (i.val+1+j.val+h) * w j + b (i.val+2+j.val+h) * w j := by
        rw [filt,add_mul,add_mul,show i.val+1+j.val+h=i.val+j.val+h+1 by omega,
          show i.val+2+j.val+h=i.val+j.val+h+2 by omega]
      simp_rw [hl,Finset.sum_add_distrib]
      rw [show i.val+h+1=i.val+1+h by omega,show i.val+h+2=i.val+2+h by omega] at hp
      rw [show i.val+1+h+1=i.val+1+1+h by omega,show i.val+1+h+2=i.val+2+1+h by omega] at hq
      linear_combination van i (by omega) + van (i.val+1) (by omega) + van (i.val+2) (by omega)
        - x * hp - y * hq
    exact hs
  have h₁ := van 0 (by omega)
  have h₂ := van 1 (by omega)
  rw [hw] at h₁ h₂
  simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero,zero_add, Nat.add_comm 1 h,
    show 1+1+h=h+2 by omega] at h₁ h₂
  obtain ⟨hx,hy⟩ := pair_inj h x y h₁ h₂
  apply hv
  funext i
  cases i with
  | inl j => exact congrFun hw j
  | inr j => fin_cases j
             · exact hx
             · exact hy

end
end DiatomicBinary

theorem stern_diatomic_hankel_binary_windows (a k h n : ℕ) (hk : 1 ≤ k) (hl : h ≤ 2^(a+1))
    (hn : n+h = 4*(2^a*k) ∨ n=4*(2^a*k)+2) :
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) h n).det ≠ 0 := by
  have hp : 0 < 2^a := pow_pos (by decide) _
  have hj : 2^a ≤ 2^a*k := Nat.le_mul_of_pos_right _ hk
  have hn' : 2 ≤ n := by rw [pow_succ] at hl; omega
  obtain ⟨m,rfl⟩ : ∃ m,n=m+2 := ⟨n-2,by omega⟩
  exact DiatomicBinary.transfer _ m (DiatomicBinary.regular a k hk h m hl (by omega))
