import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.FlatObservableUnitarySymmetryTrace
import AFTD.Kb.Tcs.QubitSphericalDimensionObstruction
import AFTD.Kb.Tcs.FlatObservableTripleEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.M

/-!
# flat_observable_scalar_compression_bound

Topic: quantum   Node: 502b49fe88fd

Provenance: original. Related work: OP-4066, motivated by arXiv:2610.36076, Theorem 2. Compare the scalar-compression problem for operator systems in arXiv:1802.07394 and arXiv:2612.14414. They ask which dimensions force a code to exist. Flatness here puts an absolute upper bound on code dimension. Experiment 70798.

Let r and m be natural numbers. Let A be m traceless Hermitian complex r by r matrices with trace(A i times A j) equal to the Kronecker delta. Suppose that for some positive real c, for every complex column x of length r the sum over i of (xᴴ A i x)² equals c times (xᴴ x)². Suppose r is at least two and k is a positive integer. Let P be a Hermitian r by r complex matrix with P²=P and trace k. Suppose for each i that P times A i times P equals a times P for some complex scalar a depending on i. Then k² ≤ r and k(m+r+1) ≤ r(r+1).
-/

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatCode
open QUniform FlatAction
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {r m k : ℕ} {A : Fam r m} {c t : ℝ}

lemma real_bounds {n j t : ℝ} (hn : 0 < n) (hj : 0 < j) (ht : 0 < t)
    (hi : 1 ≤ t) (he : j*(t+1) ≤ n) (hp : n ≤ t*(t+3))
    (hm : 2*(t-1)*(2*j*(t+1)^2-n*(t+3)) ≤ n*((t-1)^2+t*(t*(t+3)-n))) :
    j^2 < n+1 := by
  by_contra! hi'
  have hjt : (t+1)^2 ≤ n := by
    apply le_of_mul_le_mul_left _ hn
    calc
      n*(t+1)^2 ≤ j^2*(t+1)^2 := by gcongr; linarith
      _ = (j*(t+1))^2 := by ring
      _ ≤ n^2 := by gcongr
      _ = n*n := sq _
  have hz : 0 < n-t*(n-(t+1)^2) := by
    nlinarith only [hjt,mul_le_mul_of_nonneg_left hp ht.le,ht]
  have h4 : 4*t ≤ n := by nlinarith only [hjt,sq_nonneg (t-1)]
  have a : 0 ≤ t*(n+j*(t+1))-4*(t^2-1) := by
    nlinarith only [mul_le_mul_of_nonneg_left h4 ht.le,show 0 < t*j*(t+1) by positivity]
  linarith only [hz,hm,mul_nonneg a (sub_nonneg.mpr he),
    mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr hi')) (sq_nonneg (t+1))]

lemma count (hr : 2 ≤ r) (hk : 0 < k) (ht : 0 < t)
    (he : (k:ℝ)*(t+1) ≤ r) (hp : (r:ℝ) ≤ t*(t+3))
    (hm : 1 ≤ t → 2*(t-1)*(2*(k:ℝ)*(t+1)^2-r*(t+3)) ≤ r*((t-1)^2+t*(t*(t+3)-r))) :
    k^2 ≤ r := by
  by_cases hi : 1 ≤ t
  · have hb := real_bounds (by exact_mod_cast (show 0<r by omega) : 0<(r:ℝ))
      (by exact_mod_cast hk) ht hi he hp (hm hi)
    have h1 : k^2 < r+1 := by exact_mod_cast hb
    omega
  have hl : r < 4 := by
    have hh : (r:ℝ) < 4 := by nlinarith
    exact_mod_cast hh
  by_cases q : k ≤ 1
  · interval_cases k <;> norm_num <;> omega
  have e : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  have a : 2*(t+1) ≤ (r:ℝ) := (mul_le_mul_of_nonneg_right e (by positivity)).trans he
  nlinarith only [hp,a,show t^2 < t by nlinarith,hi]

lemma hermreal {U V : Mat r} (hu : U.IsHermitian) (hv : V.IsHermitian) :
    ((U*V).trace.re : ℂ) = (U*V).trace := by
  have h : conj (U*V).trace = (U*V).trace := by
    rw [← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,hu.eq,hv.eq,trace_mul_comm]
  apply Complex.ext
  · simp
  have hh := congrArg Complex.im h
  rw [Complex.conj_im] at hh
  rw [Complex.ofReal_im]
  linarith

lemma coord (ha : ∀ i, (A i).IsHermitian) {B : Mat r}
    (bh : B.IsHermitian) (bp : part A B = B) (bn : energy B = r*t) :
    let b := fun i => (A i * B).trace.re
    (∑ i, (b i : ℂ) • A i = B) ∧ (∑ i, b i ^ 2 = (r:ℝ)*t) := by
  have hc (i : Fin m) := hermreal (ha i) bh
  constructor
  · simpa only [part,hc] using bp
  · have eq := FlatThird.test_part ha B
    rw [bp,← ec,bn] at eq
    apply Complex.ofReal_injective
    rw [eq,Complex.ofReal_sum]
    exact sum_congr rfl fun i _ => by
      conv_rhs => rw [← hc i,Complex.normSq_ofReal]
      rw [sq]

lemma psd (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (et : t=c*r)
    (tp : 0 < t) {B : Mat r} (bh : B.IsHermitian) (bp : part A B=B) (bn : energy B=r*t) :
    (B+(t:ℂ) • (1:Mat r)).PosSemidef := by
  obtain ⟨cb,sb⟩ := coord ha bh bp bn
  let b := fun i => (A i * B).trace.re
  let U : Mat r := bh.eigenvectorUnitary
  let d := bh.eigenvalues
  have hu : Uᴴ*U=1 := by
    simpa [U,Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self bh.eigenvectorUnitary
  have ev : B = U * diagonal (fun i => (d i:ℂ)) * Uᴴ := by
    simpa [U,d,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Function.comp_def]
      using bh.spectral_theorem
  have eg : Uᴴ*B*U = diagonal (fun i => (d i:ℂ)) := by
    rw [ev,Matrix.mul_assoc Uᴴ,Matrix.mul_assoc (U * _) Uᴴ U,hu,Matrix.mul_one,
      ← Matrix.mul_assoc,hu,Matrix.one_mul]
  have hrot : ∀ j, (move A U j).IsHermitian := by
    intro j
    change (Uᴴ*A j*U)ᴴ = Uᴴ*A j*U
    simp [(ha j).eq,Matrix.mul_assoc]
  have lb (i : Fin r) : 0 ≤ d i + t := by
    have e : ∑ a, D (move A U) i a * b a = d i := by
      apply Complex.ofReal_injective
      rw [← diagonal_apply_eq (fun j => (d j:ℂ)) i,← eg]
      change ∑ j, (b j:ℂ) • A j = B at cb
      conv_rhs => rw [← cb]
      simp only [Complex.ofReal_sum,Complex.ofReal_mul,de hrot,Matrix.mul_sum,Matrix.sum_mul,
        Matrix.mul_smul,Matrix.smul_mul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,move,mul_comm]
    have g := Finset.sum_mul_sq_le_sq_mul_sq univ (D (move A U) i) b
    rw [e,diagD (moving h U hu) hrot,show ∑ a, b a^2=(r:ℝ)*t from sb,
      ← mul_assoc,← et] at g
    nlinarith
  have z : (diagonal fun j => ((d j+t:ℝ):ℂ)).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun j => by exact ⟨lb j,rfl⟩)
  have zz := z.mul_mul_conjTranspose_same U
  have deq : diagonal (fun j => ((d j+t:ℝ):ℂ)) =
      diagonal (fun i => (d i:ℂ)) + (t:ℂ) • (1:Mat r) := by
    ext i j
    by_cases h : i = j <;> simp [h,diagonal_apply,Matrix.one_apply]
  rw [deq,Matrix.mul_add,Matrix.add_mul,← ev,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,mul_eq_one_comm.mp hu] at zz
  exact zz

lemma cubic (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (et : t=c*r) (tp : 0 < t) (rp : 0 < (r:ℝ)) {B : Mat r} (bh : B.IsHermitian)
    (bp : part A B=B) (bn : energy B=r*t) (bt : B.trace=0) :
    2*(t-1)*(B*B*B).trace.re ≤ r*t*((t-1)^2+t*(t*(t+3)-r)) := by
  let b := fun i => (A i * B).trace.re
  obtain ⟨cb,sb⟩ := coord ha bh bp bn
  change ∑ j, (b j:ℂ) • A j = B at cb
  have e : ∑ i, energy (part A (B * A i)) = t*(t*(t+3)-r) := by
    rw [genR h ha ht hg,bp,bn,bt,map_zero,et]
    ring
  have s : ∑ i, energy ((b i:ℂ) • B) = (r*t)^2 := by
    simp_rw [esc,Complex.normSq_ofReal,← sq,← sum_mul]
    change (∑ i, b i^2) * energy B = _
    rw [show ∑ i, b i^2 = (r:ℝ)*t from sb,bn,sq]
  have eq : ∑ i, (((b i:ℂ) • B)ᴴ * part A (B*A i)).trace = (B*B*B).trace := by
    have e1 (i : Fin m) : (((b i:ℂ) • B)ᴴ * part A (B*A i)).trace =
        (B*B*((b i:ℂ) • A i)).trace := by
      rw [conjTranspose_smul,bh.eq,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,
        trace_smul,← self (A:=A),bp,Matrix.mul_smul,trace_smul,Matrix.mul_assoc]
    simp_rw [e1]
    rw [← trace_sum,← Matrix.mul_sum,cb]
  have he := FlatAction.cs (fun i => (b i:ℂ) • B) (fun i => part A (B*A i))
  rw [eq,s,e] at he
  have hi : (B*B*B).trace.re^2 ≤ ((r:ℝ)*t)^2*(t*(t*(t+3)-r)) := by
    refine le_trans ?_ he
    rw [Complex.normSq_apply,sq]
    nlinarith [sq_nonneg (B*B*B).trace.im]
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)*t by positivity)
  nlinarith only [hi,sq_nonneg ((B*B*B).trace.re-(r:ℝ)*t*(t-1))]

lemma residual {B P : Mat r} (bh : B.IsHermitian)
    (bn : energy B=r*t) (bt : B.trace=0) (ph : P.IsHermitian) (pp : P*P=P)
    (pk : P.trace=k) (be : B*P=(t:ℂ) • P) (tp : 0 < t)
    (ps : (B+(t:ℂ) • (1:Mat r)).PosSemidef) :
    (k:ℝ)*(t+1) ≤ r ∧
    t*(2*(k:ℝ)*(t+1)^2-r*(t+3)) ≤ (B*B*B).trace.re := by
  let M := B + 1 - ((t:ℂ)+1) • P
  have mh : Mᴴ=M := by simp [M,bh.eq,ph.eq]
  have eb : P*B=(t:ℂ) • P := by
    have e := congrArg Matrix.conjTranspose be
    simpa [bh.eq,ph.eq] using e
  have mP : M*P = 0 := by
    rw [show M=B+1-((t:ℂ)+1) • P by rfl,Matrix.sub_mul,Matrix.add_mul,
      Matrix.one_mul,Matrix.smul_mul,pp,be,add_smul,one_smul,sub_self]
  have mm : Mᴴ*M = B*B+B+B+1-((t:ℂ)+1)^2 • P := by
    rw [mh,show M*M = M*(B+1-((t:ℂ)+1) • P) by rfl,
      Matrix.mul_sub,Matrix.mul_smul,mP,smul_zero,sub_zero]
    unfold M
    simp only [Matrix.sub_mul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_one,
      Matrix.one_mul,Matrix.smul_mul,eb]
    module
  have tb : (B*B).trace = (r:ℂ)*t := by
    simpa only [bh.eq,bn,Complex.ofReal_mul,Complex.ofReal_natCast] using (ec B).symm
  have p0 := ep M
  rw [energy,mm,trace_sub,trace_add,trace_add,trace_add,trace_one,Fintype.card_fin,
    trace_smul,smul_eq_mul,bt,pk,tb] at p0
  have pm := (ps.conjTranspose_mul_mul_same Mᴴ).trace_nonneg.1
  rw [conjTranspose_conjTranspose,trace_mul_cycle,mm,Matrix.mul_add,Matrix.mul_smul,
    Matrix.mul_one,trace_add,trace_smul,smul_eq_mul] at pm
  simp only [Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,eb,
    trace_sub,trace_add,trace_one,Fintype.card_fin,trace_smul,smul_eq_mul,tb,bt,pk] at pm
  have ca : 0 ≤ (r:ℝ)*t + r - (t+1)^2*k := by
    rw [← Complex.ofReal_re ((r:ℝ)*t+r-(t+1)^2*k)]
    push_cast
    simpa only [add_zero] using p0
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < t+1 by positivity)
    nlinarith only [ca]
  · simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.add_im,
      Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im,
      Complex.one_re,Complex.one_im,Complex.zero_re,Complex.zero_im,sq] at pm
    nlinarith only [pm]

lemma limit (hr : 2 ≤ r) (hk : 0 < k) (hc : 0 < c) (h : flat A c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    {B P : Mat r} (bh : B.IsHermitian) (bp : part A B=B)
    (bn : energy B=r*t) (bt : B.trace=0) (et : t=c*r)
    (ph : P.IsHermitian) (pp : P*P=P) (pk : P.trace=k) (be : B*P=(t:ℂ) • P) :
    k^2 ≤ r ∧ (k:ℝ)*(t+1) ≤ r := by
  have rp : 0 < (r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have tp : 0 < t := by rw [et]; positivity
  have fp := psd h ha et tp bh bp bn
  obtain ⟨he,lo⟩ := residual bh bn bt ph pp pk be tp fp
  have hi := cubic h ha ht hg et tp rp bh bp bn bt
  have hp : (r:ℝ) ≤ t*(t+3) := by
    have eq := genR h ha ht hg B
    rw [bp,bn,bt,map_zero,mul_zero,add_zero] at eq
    have p : 0 ≤ ∑ i, energy (part A (B*A i)) := sum_nonneg fun _ _ => ep _
    have ep : 0 ≤ t*(t*(t+3)-r) := by
      rw [eq] at p
      rw [et] at p ⊢
      nlinarith only [p]
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left tp).mp ep)
  refine ⟨count hr hk tp he hp ?_,he⟩
  intro e
  apply le_of_mul_le_mul_left _ tp
  linear_combination 2*(t-1)*lo + hi

lemma compress (hr : 2 ≤ r) (hk : 0 < k) (hc : 0 < c) (h : flat A c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    {P : Mat r} (ph : P.IsHermitian) (pp : P*P=P) (pk : P.trace=k)
    (a : Fin m → ℂ) (ac : ∀ i, P*A i*P=a i • P) :
    k^2 ≤ r ∧ (k:ℝ)*(c*r+1) ≤ r ∧ part A P * P = ((k:ℂ)*c) • P := by
  let Z := ∑ i, a i • A i
  have tr (i : Fin m) : (A i*P).trace = (k:ℂ)*a i := by
    calc
      _ = (P*A i*P).trace := by rw [trace_mul_cycle,pp,trace_mul_comm]
      _ = _ := by rw [ac,trace_smul,pk,smul_eq_mul,mul_comm]
  have e1 : part A P = (k:ℂ) • Z := by simp only [part,tr,Z,smul_sum,smul_smul]
  have e2 : avg A P * P = Z*P := by
    simp only [avg,Z,Matrix.sum_mul,Matrix.smul_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc P,ac,Matrix.mul_smul]
  have kn : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have kn' : (k:ℂ)+1 ≠ 0 := by exact_mod_cast (show k+1 ≠ 0 by omega)
  have phz : Zᴴ=Z := by
    have e := part_star ha P
    rw [ph.eq,e1,conjTranspose_smul,Complex.star_def,map_natCast] at e
    exact (smul_right_injective _ kn) e
  have fz : part A Z=Z := by
    have e := part_proj hg P
    rw [e1,part_scale] at e
    exact (smul_right_injective _ kn) e
  have tz : Z.trace = 0 := by simp [Z,trace_sum,ht]
  have pe : Z * P = (c:ℂ) • P := by
    have e := congrArg (fun T : Mat r => T * P) (channel h P)
    rw [Matrix.add_mul,e2,e1,Matrix.smul_mul,pk,Matrix.smul_mul,Matrix.add_mul,pp,
      Matrix.smul_mul,Matrix.one_mul,add_comm (Z * P),
      add_comm P] at e
    apply smul_right_injective _ kn'
    change ((k:ℂ)+1) • (Z*P) = ((k:ℂ)+1) • ((c:ℂ) • P)
    rw [add_smul,one_smul,smul_comm ((k:ℂ)+1) (c:ℂ),add_smul,one_smul,e]
  have tzz : (Z*Z).trace = c := by
    have e := self (A := A) P Z
    rw [e1,fz,trace_mul_comm P,pe,Matrix.smul_mul,trace_smul,trace_smul,
      pk,smul_eq_mul,smul_eq_mul,mul_comm (c:ℂ)] at e
    exact mul_left_cancel₀ kn e
  let B := (r:ℂ) • Z
  have bh : B.IsHermitian := by
    change Bᴴ=B
    simp [B,phz]
  have bn : energy B = r*(c*r) := by
    rw [show B=(r:ℂ) • Z by rfl,esc,energy,phz,tzz]
    simp
    <;> ring
  suffices eh : k^2 ≤ r ∧ (k:ℝ)*(c*r+1) ≤ r by
    refine ⟨eh.1,eh.2,?_⟩
    rw [e1,Matrix.smul_mul,pe,smul_smul]
  apply limit hr hk hc h ha ht hg bh _ bn _ rfl ph pp pk
  · rw [show B=(r:ℂ) • Z by rfl,Matrix.smul_mul,pe,smul_smul]
    push_cast
    rw [mul_comm]
  · rw [show B=(r:ℂ) • Z by rfl,part_scale,fz]
  · simp [B,tz]
end
end FlatCode

theorem flat_observable_scalar_compression_bound {r m k : ℕ} (hr : 2 ≤ r) (hk : 0 < k)
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (hc : 0 < c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2)
    (P : Matrix (Fin r) (Fin r) ℂ) (ph : P.IsHermitian) (pp : P * P = P) (pk : P.trace = k)
    (hp : ∀ i, ∃ a : ℂ, P * A i * P = a • P) :
    k^2 ≤ r ∧ k*(m+r+1) ≤ r*(r+1) := by
  have h : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using hf x
  choose a ea using hp
  obtain ⟨h1,h2,_⟩ := FlatCode.compress hr hk hc h ha ht hg ph pp pk a ea
  refine ⟨h1,?_⟩
  have g : (k:ℝ)*(m+r+1) ≤ (r:ℝ)*(r+1) := by
    rw [QUniform.scale h ht hg]
    linear_combination ((r:ℝ)+1)*h2
  exact_mod_cast g
