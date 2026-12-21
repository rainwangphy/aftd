import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableCubicEqualitySquare
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G

/-!
# flat_observable_sign_matrix_obstruction

Topic: quantum   Node: d75d5fbcfc52

Provenance: helper lemma. OP-4066. Triangle obstruction helper for signed commutation at r=128. Reuses the integral trace argument in flat_observable_cubic_equality_square.

There are no symmetric complex matrices H,R indexed by a finite type of size 1290, both with unit diagonal, with H having row sum −118, R having only entries 0,1 and every off-diagonal one in R lying in a triangle of ones, and H² equal to 1408 times the identity minus 128 times R plus ten times the all-ones matrix.
-/

open scoped Matrix
open Matrix Finset
namespace FlatSigns
open QUniform
noncomputable section
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Sq (ι : Type) := Matrix ι ι ℂ

lemma parity (H K : Sq ι) (a : ℂ) (ha : a ≠ 0)
    (kp : K*K=K) (hk : H*K=K*H) (hs : H*H*K=a^2 • K) :
    ∃ n : ℕ, (H*K).trace = a*(2*(n:ℂ) - K.trace) := by
  let L := a⁻¹ • (H*K)
  have kk : L*L=K := by
    have h : H*K*(H*K)=a^2 • K := by
      rw [Matrix.mul_assoc,← Matrix.mul_assoc K,← hk,Matrix.mul_assoc H K K,kp,
        ← Matrix.mul_assoc,hs]
    rw [show L=a⁻¹ • (H*K) by rfl,Matrix.smul_mul,Matrix.mul_smul,h,
      ← mul_smul,← mul_smul,← sq,inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 ha),one_smul]
  have kl : K*L=L := by
    rw [← kk,Matrix.mul_assoc,kk,show L=a⁻¹ • (H*K) by rfl,Matrix.smul_mul,
      Matrix.mul_assoc,kp]
  have lk : L*K=L := by
    rw [show L=a⁻¹ • (H*K) by rfl,Matrix.smul_mul,Matrix.mul_assoc,kp]
  have hp : ((2:ℂ)⁻¹ • (L+K))*((2:ℂ)⁻¹ • (L+K)) = (2:ℂ)⁻¹ • (L+K) := by
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
      kk,kl,lk,kp,add_comm K L,← two_smul ℂ (L+K),← mul_smul (2:ℂ)⁻¹ (2:ℂ),
      inv_mul_cancel₀ (by norm_num),one_smul]
  obtain ⟨n,hn⟩ := FlatIntegral.trace_integer _ hp
  rw [trace_smul,trace_add,show L=a⁻¹ • (H*K) by rfl,trace_smul,smul_eq_mul,smul_eq_mul] at hn
  refine ⟨n,?_⟩
  rw [← hn]
  field_simp
  <;> ring

lemma clash (n l : ℕ)
    (he : (1408:ℂ)=32*(2*(n:ℂ)-429)+(Real.sqrt 1408:ℂ)*(2*(l:ℂ)-860)) : False := by
  have h : (1408:ℝ)=32*(2*(n:ℝ)-429)+Real.sqrt 1408*(2*(l:ℝ)-860) := by
    exact_mod_cast he
  by_cases hl : 2*l = 860
  · rw [show 2*(l:ℝ) = 860 by exact_mod_cast hl] at h
    have h1 : 2*(n:ℝ) = 473 := by linarith
    have h2 : 2*n=473 := by exact_mod_cast h1
    omega
  have hi : Irrational (Real.sqrt (1408:ℕ)) := by
    apply irrational_sqrt_natCast_iff.mpr
    rintro ⟨a,ha⟩
    by_cases he : a ≤ 37
    · nlinarith
    · nlinarith
  apply hi.ne_rational (1408-32*(2*(n:ℤ)-429)) (2*(l:ℤ)-860)
  push_cast
  apply (eq_div_iff (show 2*(l:ℝ)-860 ≠ 0 by
    rw [sub_ne_zero];exact_mod_cast hl)).mpr
  linarith

lemma matrices (H R J : Sq ι)
    (r2 : R * R = (3:ℂ) • R) (j2 : J * J = (1290:ℂ) • J)
    (rj : R * J = (3:ℂ) • J) (jr : J * R = (3:ℂ) • J)
    (hr : H * R = R * H) (hj : H * J = (-118:ℂ) • J) (jh : J * H = (-118:ℂ) • J)
    (h2 : H * H = (1408:ℂ) • (1:Sq ι) - (128:ℂ) • R + (10:ℂ) • J)
    (rt : R.trace=1290) (jt : J.trace=1290) (ht : H.trace=1290)
    (hc : Fintype.card ι=1290) : False := by
  let K := (3:ℂ)⁻¹ • R - (1290:ℂ)⁻¹ • J
  let Q := (1 : Sq ι) - (3:ℂ)⁻¹ • R
  have kk : K*K=K := by
    simp only [K,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      r2,j2,rj,jr]
    module
  have qq : Q*Q=Q := by
    simp only [Q,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,r2]
    module
  have hk : H*K=K*H := by
    simp only [K,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,hr,hj,jh]
  have hq : H*Q=Q*H := by
    simp only [Q,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,hr,
      Matrix.mul_one,Matrix.one_mul]
  have hh : H*H*K=(32:ℂ)^2 • K := by
    simp only [K,h2,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,rj,jr,r2,j2]
    module
  have eq : (Real.sqrt 1408:ℂ)^2=1408 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1408)
  have gg : H*H*Q=(Real.sqrt 1408:ℂ)^2 • Q := by
    rw [eq,h2]
    simp only [Q,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,jr,r2]
    module
  have e : (Real.sqrt 1408:ℂ) ≠ 0 := by
    intro h
    rw [h] at eq
    norm_num at eq
  obtain ⟨n,hn⟩ := parity H K 32 (by norm_num) kk hk hh
  obtain ⟨l,hl⟩ := parity H Q _ e qq hq gg
  have tk : K.trace=429 := by
    unfold K
    rw [trace_sub,trace_smul,trace_smul,rt,jt,smul_eq_mul,smul_eq_mul]
    norm_num
  have tq : Q.trace=860 := by
    unfold Q
    rw [trace_sub,trace_one,trace_smul,rt,smul_eq_mul,hc]
    norm_num
  have add : H*K + H*Q = H + (118/1290:ℂ) • J := by
    simp only [K,Q,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,hj]
    module
  have t := congrArg Matrix.trace add
  rw [trace_add,hn,hl,tk,tq,trace_add,ht,trace_smul,jt,smul_eq_mul] at t
  apply clash n l
  rw [t]
  norm_num

lemma triangles (R : Sq ι)
    (bit : ∀ i j, R i j=0 ∨ R i j=1)
    (rd : ∀ i, R i i=1) (rs : ∀ i j, R i j=R j i)
    (re : ∀ i j, i ≠ j → R i j=1 → ∃ k, i≠k ∧ j≠k ∧ R i k=1 ∧ R j k=1)
    (row : ∀ i, ∑ j, R i j = 3) :
    R * R = (3:ℂ) • R := by
  classical
  let N (i : ι) := univ.filter fun j => R i j=1
  have mem (i j : ι) : j ∈ N i ↔ R i j=1 := by simp [N]
  have card (i : ι) : (N i).card=3 := by
    have h : ((N i).card:ℂ) = 3 := by
      rw [← row i,show ((N i).card:ℂ) = ∑ _j ∈ N i, (1:ℂ) by simp]
      simp only [N,Finset.sum_filter]
      exact sum_congr rfl fun j _ => by rcases bit i j with h|h <;> simp [h]
    exact_mod_cast h
  have eq (i j : ι) (e : R i j=1) : N i=N j := by
    by_cases hj : i=j
    · rw [hj]
    obtain ⟨k,a,b,u,v⟩ := re i j hj e
    have cp : ({i,j,k}:Finset ι).card=3 := by simp [hj,a,b]
    have t1 : ({i,j,k}:Finset ι) ⊆ N i := by
      simp [insert_subset_iff,mem,rd,e,u]
    have t2 : ({i,j,k}:Finset ι) ⊆ N j := by
      simp [insert_subset_iff,mem,rd,rs j i,e,v]
    rw [← Finset.eq_of_subset_of_card_le t1 (by rw [card,cp])]
    exact Finset.eq_of_subset_of_card_le t2 (by rw [card,cp])
  ext i j
  have link (k : ι) : R i k * R k j = R i j * R i k := by
    rcases bit i k with hk|hk
    · simp [hk]
    rw [hk,one_mul,mul_one]
    have e := (mem k j).symm.trans ((show j ∈ N k ↔ j ∈ N i by rw [eq i k hk]).trans (mem i j))
    rcases bit k j with h|h
    · rcases bit i j with g|g
      · rw [h,g]
      · rw [e.mpr g,g]
    · rw [h,e.mp h]
  simp only [Matrix.mul_apply,link,← mul_sum,row,Matrix.smul_apply,smul_eq_mul,mul_comm]

lemma obstruction (hc : Fintype.card ι=1290) (H R : Sq ι)
    (hd : ∀ i, H i i=1) (hs : ∀ i j, H i j=H j i) (row : ∀ i, ∑ j, H i j = -118)
    (bit : ∀ i j, R i j=0 ∨ R i j=1) (rd : ∀ i, R i i=1) (rs : ∀ i j, R i j=R j i)
    (re : ∀ i j, i ≠ j → R i j=1 → ∃ k, i≠k ∧ j≠k ∧ R i k=1 ∧ R j k=1)
    (h : ∀ i j, (H*H) i j=(if i=j then 1408 else 0) - 128*R i j+10) : False := by
  let J : Sq ι := Matrix.of fun _ _ => 1
  have jj : J*J=(1290:ℂ) • J := by
    ext i j
    simp [J,Matrix.mul_apply,hc]
  have hj : H*J=(-118:ℂ) • J := by
    ext i j
    simp [J,Matrix.mul_apply,row]
  have jh : J*H=(-118:ℂ) • J := by
    ext i j
    simp [J,Matrix.mul_apply,fun k => hs k j,row]
  have h2 : H*H=(1408:ℂ) • (1:Sq ι)-(128:ℂ) • R+(10:ℂ) • J := by
    ext i j
    simp only [h,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,J,
      Matrix.of_apply,smul_eq_mul]
    split_ifs <;> ring
  have hr : H*R=R*H := by
    have a := Matrix.mul_assoc H H H
    rw [h2] at a
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,
      Matrix.mul_smul,hj,jh,Matrix.mul_one,Matrix.one_mul] at a
    exact (smul_right_injective _ (by norm_num : (128:ℂ) ≠ 0)) (sub_right_inj.mp
      (add_right_cancel a.symm))
  have rj : R*J=(3:ℂ) • J := by
    have a := Matrix.mul_assoc H H J
    rw [h2,hj,Matrix.mul_smul,hj] at a
    simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,jj] at a
    apply sub_eq_zero.mp
    calc
      _ = (128:ℂ)⁻¹ • (((-118:ℂ) • (-118:ℂ) • J) -
        ((1408:ℂ) • J - (128:ℂ) • (R*J) + (10:ℂ) • (1290:ℂ) • J)) := by module
      _ = 0 := by rw [a,sub_self,smul_zero]
  have rowR (i : ι) : ∑ j, R i j=3 := by
    have e := congrFun (congrFun rj i) i
    simpa [J,Matrix.mul_apply] using e
  have jr : J*R=(3:ℂ) • J := by
    ext i j
    simp [J,Matrix.mul_apply,fun k => rs k j,rowR]
  exact matrices H R J (triangles R bit rd rs re rowR) jj rj jr hr hj jh h2
    (by simp [Matrix.trace,rd,hc]) (by simp [J,Matrix.trace,hc])
    (by simp [Matrix.trace,hd,hc]) hc
end
end FlatSigns

theorem flat_observable_sign_matrix_obstruction {ι : Type} [Fintype ι] [DecidableEq ι]
    (hc : Fintype.card ι = 1290) (H R : Matrix ι ι ℂ)
    (hd : ∀ i, H i i = 1) (hs : ∀ i j, H i j = H j i) (row : ∀ i, ∑ j, H i j = -118)
    (bit : ∀ i j, R i j = 0 ∨ R i j = 1) (rd : ∀ i, R i i = 1) (rs : ∀ i j, R i j = R j i)
    (re : ∀ i j, i ≠ j → R i j = 1 → ∃ k, i ≠ k ∧ j ≠ k ∧ R i k = 1 ∧ R j k = 1)
    (h : ∀ i j, (H * H) i j = (if i = j then 1408 else 0) - 128 * R i j + 10) :
    False := by
  exact FlatSigns.obstruction hc H R hd hs row bit rd rs re h
