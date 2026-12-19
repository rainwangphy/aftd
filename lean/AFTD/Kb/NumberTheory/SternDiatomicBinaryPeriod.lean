import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicFilteredBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.Tcs.F

/-!
# stern_diatomic_binary_period

Topic: elementary_number_theory   Node: 6b8e949e56b1

Provenance: original. Related work: OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. The paper proves unshifted nonvanishing and checks bounded dyadic shifts. Gives an explicit common period 4·2^a starting at order zero for the two binary filtered Hankel determinant sequences at all shifts h ≤ 2^(a+1).

Write b for half the sum of three consecutive diatomic values reduced modulo two and filt for the sum of three consecutive b values. For every natural a and shift h at most 2^(a+1), singularity at orders n+4·2^a and n is equivalent for the Hankel matrix on b and likewise on filt, for every n including zero.
-/

namespace DiatomicPeriod
open Matrix LUMoment DiatomicBinary PowerSeries
noncomputable section
set_option maxHeartbeats 1350000
set_option maxRecDepth 2600

local instance  aftdLocal_bce3d35d4cdd7a81_0 : CharP S 2 := DiatomicBinary.seriesChar
def Short (p : S) (n : ℕ) := ∀ i, n ≤ i → coeff i p = 0
def Bad (g : S) (l n : ℕ) := ∃ P Q : S, P ≠ 0 ∧ Short P n ∧ Short Q (n+l) ∧
    (X:S)^(2*n+l) ∣ P*g+Q
variable {p q g : S} {m n l d : ℕ}

lemma Short.add (a : Short p n) (b : Short q n) : Short (p+q) n := by
  intro i hi
  rw [map_add,a i hi,b i hi,zero_add]

lemma Short.mono (a : Short p n) (h : n ≤ m) : Short p m := fun i hi => a i (by omega)

lemma Short.mul (a : Short p n) (b : low q m) : Short (q*p) (n+m) := by
  by_cases hn : n=0
  · have hz : p=0 := by ext i;rw [a i (by omega),map_zero]
    intro i _
    rw [hz,mul_zero,map_zero]
  have c : low p (n-1) := fun i hi => a i (by omega)
  intro i hi
  exact (b.mul c) _ (by omega)

lemma Short.cut (a : Short ((X:S)^d*p) (d+n)) : Short p n := by
  intro i hi
  have h := a (i+d) (by omega)
  rw [coeff_X_pow_mul] at h
  exact h

lemma Short.kill (a : Short p n) (h : (X:S)^m ∣ p) (h' : n ≤ m) : p=0 := by
  ext i
  rw [map_zero]
  by_cases hi : i<n
  · exact (X_pow_dvd_iff.mp h) i (by omega)
  exact a i (by omega)

lemma encoded (a : Short p n) : ∃ w : Fin n → F, code w=p := by
  let w : Fin n → F := fun j => coeff (n-1-j.val) p
  refine ⟨w,?_⟩
  ext i
  rw [DiatomicBinary.read]
  by_cases hi : i<n
  · let j : Fin n := ⟨n-1-i,by omega⟩
    have e : n-1-j.val=i := by unfold j; simp;omega
    rw [Finset.sum_eq_single j,if_pos e]
    · simp only [w,e]
    · intro k _ hk
      exact if_neg (fun hh => hk (Fin.ext (by omega)))
    · simp
  rw [a _ (by omega)]
  exact Finset.sum_eq_zero fun j _ => if_neg (by omega)

lemma criterion (f : ℕ → F) (h l : ℕ) (g : S)
    (row : ∀ {n : ℕ} (v : Fin n → F) (i : ℕ),
      coeff (n+l+i) (code v * g) = ∑ j, f (i+j.val+h) * v j) (n : ℕ) :
    (hankel f h n).det=0 ↔ Bad g l n := by
  constructor
  · intro hz
    obtain ⟨v,hv,he⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hz
    let Q : S := -mk fun i => if i < n+l then coeff i (code v * g) else 0
    refine ⟨code v,Q,mt (code_inj v) hv,?_,?_,?_⟩
    · intro i hi
      rw [DiatomicBinary.read]
      exact Finset.sum_eq_zero fun j _ => if_neg (by omega)
    · intro i hi
      simp [Q,if_neg (by omega : ¬ i<n+l)]
    rw [X_pow_dvd_iff]
    intro i hi
    rw [map_add]
    dsimp only [Q]
    rw [map_neg,coeff_mk]
    by_cases hil : i < n+l
    · rw [if_pos hil,add_neg_cancel]
    rw [if_neg hil,neg_zero,add_zero]
    let r : Fin n := ⟨i-(n+l),by omega⟩
    rw [show i=n+l+r.val by dsimp [r]; omega,row]
    exact congrFun he r
  · rintro ⟨P,Q,hP,a,b,hq⟩
    obtain ⟨v,rfl⟩ := encoded a
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨v,?_,?_⟩
    · intro hv
      apply hP
      simp [hv,code]
    funext i
    have e := (X_pow_dvd_iff.mp hq) (n+l+i.val) (by omega)
    rw [map_add,b _ (by omega),add_zero,row] at e
    exact e

lemma transport {A B C D U V : S} (hl : l≤d)
    (a : low A d) (b : low B (d-l)) (c : low C (d+l)) (e : low D d)
    (hu : U=A+B*g) (hv : V=D+B*g)
    (h1 : U*g=D*g+C) (h2 : V*g=A*g+C)
    (prod : U*V=(X:S)^(2*d)) (ord : (X:S)^(2*d) ∣ U) :
    Bad g l (n+d) ↔ Bad g l n := by
  have det : A*D+B*C=(X:S)^(2*d) := by
    rw [← prod,hv,mul_add,←mul_assoc U,mul_right_comm U B,h1,hu]
    linear_combination -B*D*(cancel g)
  constructor
  · rintro ⟨P,Q,hP,p,q,h⟩
    let Y := A*P+B*Q
    let Z := C*P+D*Q
    have ey : Y=U*P+B*(P*g+Q) := by
      dsimp only [Y]
      rw [hu]
      linear_combination -B*P*(cancel g)
    have ez : Y*g+Z = V*(P*g+Q) := by
      dsimp only [Y,Z]
      linear_combination -P*h2-Q*hv
    have hy : (X:S)^(2*d) ∣ Y := by
      rw [ey]
      exact dvd_add (dvd_mul_of_dvd_left ord _)
        (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (by omega : 2*d≤2*(n+d)+l)) h) _)
    have hh : (X:S)^(2*(n+d)+l) ∣ Y*g+Z := by rw [ez]; exact dvd_mul_of_dvd_right h _
    have hz : (X:S)^(2*d) ∣ Z := by
      have h' := dvd_trans (pow_dvd_pow _ (by omega : 2*d≤2*(n+d)+l)) hh
      exact (dvd_add_right (dvd_mul_of_dvd_left hy g)).mp h'
    obtain ⟨y,ry⟩ := hy
    obtain ⟨z,rz⟩ := hz
    have ly : Short Y (2*d+n) :=
      ((p.mul a).mono (by omega)).add ((q.mul b).mono (by omega))
    have lz : Short Z (2*d+(n+l)) :=
      ((p.mul c).mono (by omega)).add ((q.mul e).mono (by omega))
    rw [ry] at ly
    rw [rz] at lz
    rw [ry,rz,mul_assoc,←mul_add,show 2*(n+d)+l=2*d+(2*n+l) by omega,pow_add] at hh
    have hq := (mul_dvd_mul_iff_left (pow_ne_zero _ (X_ne_zero (R:=F)))).mp hh
    refine ⟨y,z,?_,ly.cut,lz.cut,hq⟩
    intro hy0
    rw [hy0,zero_mul,zero_add] at hq
    have hz0 := lz.cut.kill hq (by omega)
    have he : D*Y+B*Z=(X:S)^(2*d)*P := by
      dsimp only [Y,Z]
      linear_combination P*det+B*D*(cancel Q)
    rw [ry,rz,hy0,hz0,mul_zero,mul_zero,mul_zero,add_zero] at he
    exact (mul_ne_zero (pow_ne_zero _ X_ne_zero) hP) he.symm
  · rintro ⟨P,Q,hP,p,q,h⟩
    let Y:=D*P+B*Q
    let Z:=C*P+A*Q
    have ly : Short Y (n+d) :=
      ((p.mul e).mono (by omega)).add ((q.mul b).mono (by omega))
    have lz : Short Z (n+d+l) :=
      ((p.mul c).mono (by omega)).add ((q.mul a).mono (by omega))
    have hh : (X:S)^(2*(n+d)+l) ∣ Y*g+Z := by
      have ez : Y*g+Z=U*(P*g+Q) := by
        dsimp only [Y,Z]
        linear_combination -P*h1-Q*hu
      rw [ez,show 2*(n+d)+l=2*d+(2*n+l) by omega,pow_add]
      exact mul_dvd_mul ord h
    refine ⟨Y,Z,?_,ly,lz,hh⟩
    intro hy
    rw [hy,zero_mul,zero_add] at hh
    have hz:=lz.kill hh (by omega)
    have he : A*Y+B*Z=(X:S)^(2*d)*P := by
      dsimp only [Y,Z]
      linear_combination P*det+A*B*(cancel Q)
    rw [hy,hz,mul_zero,mul_zero,add_zero] at he
    exact (mul_ne_zero (pow_ne_zero _ X_ne_zero) hP) he.symm


lemma both (a : ℕ) : ∃ u v : S, W R ^ (2^a) = u+v*R ∧
    (W R+rho)^(2^a) = u+v*(R+rho) ∧
    low u (4*2^a) ∧ low v (2*2^a-2) := by
  induction a with
  | zero => exact ⟨init,1,by simp [W],by simp [W,add_assoc],initLow,low1⟩
  | succ a ih =>
    obtain ⟨u,v,he,hf,hu,hv⟩:=ih
    have hp : 0 < 2^a := pow_pos (by decide) _
    have square (T : S) (ht : T^2+rho*T=X*rho) :
        (u+v*T)^2=u^2+v^2*(X*rho)+v^2*rho*T := by
      rw [add_pow_char _ _ 2,mul_pow,← ht]
      linear_combination -v^2*T*(cancel rho)
    have hr : (R+rho)^2+rho*(R+rho)=X*rho := by
      rw [add_pow_char _ _ 2]
      linear_combination eqn + rho*(cancel rho)
    rw [pow_succ, pow_mul,pow_mul,he,hf]
    refine ⟨u^2+v^2*(X*rho),v^2*rho,square _ eqn,square _ hr,?_,?_⟩
    · exact (hu.sq.mono (by omega)).add ((hv.sq.mul (lowx.mul rhoLow)).mono (by omega))
    · exact (hv.sq.mul rhoLow).mono (by omega)

lemma period (a h n : ℕ) (hh : h≤2^(a+1)) :
    (Bad G h (n+4*2^a) ↔ Bad G h n) ∧ (Bad R (h+2) (n+4*2^a) ↔ Bad R (h+2) n) := by
  obtain ⟨u,v,he,hf,hu,hv⟩:=both a
  have hp : 0 < 2^a := pow_pos (by decide) _
  rw [pow_succ] at hh
  let U := W R^(2^a)
  let V := (W R+rho)^(2^a)
  have hprod : U*V=(X:S)^(2*(4*2^a)) := by
    dsimp only [U,V]
    rw [←mul_pow,norm_W R eqn,←pow_mul,show 8*2^a=2*(4*2^a) by omega]
  have hV : IsUnit V := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [V,W,init,rho,cR]
  have hU : (X:S)^(2*(4*2^a)) ∣ U := by
    apply cancelUnit hV
    rw [mul_comm V U,hprod]
  have e : V=u+v*rho+v*R := by rw [show V=u+v*(R+rho) from hf];ring
  have lo : low (u+v*rho) (4*2^a) := hu.add ((hv.mul rhoLow).mono (by omega))
  have f : V=u+v*R+v*rho := by rw [e];ring
  constructor
  · apply transport (A:=u) (D:=u+v*rho) (B:=v*rho) (C:=v*X) (U:=U) (V:=V)
      (by omega) hu ((hv.mul rhoLow).mono (by omega)) ((hv.mul lowx).mono (by omega))
      lo _ _ _ _ hprod hU
    · exact he.trans (by rw [R,mul_assoc])
    · rw [e,R,mul_assoc v rho]
    · change W R ^ (2^a)*G=_
      rw [he,R]
      linear_combination v*eqnG - v*rho*(cancel G)
    · rw [f,R]
      linear_combination v*eqnG
  · apply transport (A:=u) (D:=u+v*rho) (B:=v) (C:=v*(X*rho)) (U:=U) (V:=V)
      (by omega) hu (hv.mono (by omega)) ((hv.mul (lowx.mul rhoLow)).mono (by omega))
      lo he e _ _ hprod hU
    · change W R ^ (2^a)*R=_
      rw [he]
      linear_combination v*eqn - v*rho*(cancel R)
    · rw [f]
      linear_combination v*eqn

end
end DiatomicPeriod

theorem stern_diatomic_binary_period (a h n : ℕ) (hh : h ≤ 2^(a+1)) :
    ((LUMoment.hankel DiatomicBinary.b h (n+4*2^a)).det = 0 ↔
     (LUMoment.hankel DiatomicBinary.b h n).det = 0) ∧
    ((LUMoment.hankel DiatomicBinary.filt h (n+4*2^a)).det = 0 ↔
     (LUMoment.hankel DiatomicBinary.filt h n).det = 0) := by
  open DiatomicBinary DiatomicPeriod in
    have q (m : ℕ) := criterion b h h G (fun v i => row_eq_G v h i) m
    have r (m : ℕ) := criterion filt h (h+2) R (fun v i => by
      rw [← Nat.add_assoc]
      exact row_eq v h i) m
    rw [q,q,r,r]
    exact DiatomicPeriod.period a h n hh
