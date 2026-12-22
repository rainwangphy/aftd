import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLossConditionalSpectral
import AFTD.Kb.Tcs.QubitFiniteProjectorCubicRule
import AFTD.Kb.Tcs.QubitCompressionLoss
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G

/-!
# qubit_compression_loss_capped_uniform_gain

Topic: quantum   Node: ba90e170fbc9

Provenance: helper lemma. OP-3544. Part of the conditional second-column argument for qubit_compression_loss_critical_dimension_uniform_gain, using arXiv:2612.14414 Eq. (3).

For integers 100000≤n≤N and m≤N take m traceless Hermitian n by n probes. Suppose their trace coefficients define a contraction for the Frobenius norm, S equal to the sum of squares is at most 3I, and tr S≤n−2(N−n). Then some orthonormal two-frame has N times its compression loss at most 3−1/100000.
-/

namespace QBound
open Matrix Finset Complex QSpectral
open scoped ComplexConjugate ComplexOrder
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable {n m : ℕ} {ι : Type} [Fintype ι]
def moment (A B C : Sq n) :=
  A.trace * B.trace * C.trace + A.trace * (C*B).trace +
  B.trace * (C*A).trace + C.trace * (B*A).trace + (C*(B*A)).trace + (B*(C*A)).trace
def cubic (A : Fam n m) :=
  ∑ i, ∑ j, ∑ k, (moment (A i*A j) (A j*A k) (A k*A i)).re
def gram (A : Fam n m) := ∑ i, ∑ j, normSq (A i*A j).trace
def line (X : Sq n) := ∀ A : Sq n, X*A*X=(A*X).trace • X
def design (w : ι → ℝ) (X : ι → Sq n) := ∀ A B C : Sq n,
  (∑ p, (w p:ℂ) * ((A*X p).trace * (B*X p).trace * (C*X p).trace)) = moment A B C

def avg (w : ι → ℝ) (f : ι → ℝ) := ∑ p, w p * f p

lemma plus (w : ι → ℝ) (f g : ι → ℝ) :
    avg w (fun p => f p + g p) = avg w f + avg w g := by
  simp only [avg,mul_add,sum_add_distrib]
lemma minus (w : ι → ℝ) (f g : ι → ℝ) :
    avg w (fun p => f p - g p) = avg w f - avg w g := by
  simp only [avg,mul_sub,sum_sub_distrib]
lemma times (w : ι → ℝ) (r : ℝ) (f : ι → ℝ) :
    avg w (fun p => r * f p) = r * avg w f := by
  simp only [avg,mul_sum,mul_left_comm r]
lemma divide (w : ι → ℝ) (f : ι → ℝ) (r : ℝ) :
    avg w (fun p => f p/r) = avg w f/r := by
  simp only [avg,sum_div,mul_div_assoc]
lemma overSum {α : Type} [Fintype α] (w : ι → ℝ) (f : ι → α → ℝ) :
    avg w (fun p => ∑ i, f p i) = ∑ i, avg w (fun p => f p i) := by
  simp only [avg,mul_sum]
  exact sum_comm

lemma real_trace {A : Sq n} (h : A.IsHermitian) : (A.trace).im=0 := by
  have e : conj A.trace=A.trace := by rw [← star_def,← trace_conjTranspose,h.eq]
  have d := congrArg Complex.im e
  rw [conj_im] at d
  linarith
lemma real_pair {A B : Sq n} (h : A.IsHermitian) (g : B.IsHermitian) :
    (A*B).trace.im=0 := by
  have e : conj (A*B).trace=(A*B).trace := by
    rw [← star_def,← trace_conjTranspose,conjTranspose_mul,h.eq,g.eq,trace_mul_comm]
  have d := congrArg Complex.im e
  rw [conj_im] at d
  linarith

variable {w : ι → ℝ} {X : ι → Sq n}
lemma three (D : design w X) (A B C : Sq n) :
    avg w (fun p => ((A*X p).trace * (B*X p).trace * (C*X p).trace).re) =
      (moment A B C).re := by
  rw [← D]
  simp only [avg,re_sum,Complex.re_ofReal_mul]

lemma two (D : design w X) (h : ∀ p, 0 ≤ w p) (t : ∀ p, 0 < w p → (X p).trace=1)
    (A B : Sq n) :
    avg w (fun p => ((A*X p).trace * (B*X p).trace).re) =
      ((n:ℝ)+2)*((A.trace*B.trace).re + tr (B*A)) := by
  have e : avg w (fun p => ((A*X p).trace * (B*X p).trace).re) =
      avg w (fun p => ((A*X p).trace * (B*X p).trace * ((1:Sq n)*X p).trace).re) := by
    refine sum_congr rfl fun p _ => ?_
    rcases (h p).eq_or_lt with u|u
    · simp [← u]
    simp [t p u]
  rw [e,three D]
  simp [moment,tr,trace_mul_comm A B,Complex.mul_re]
  <;> ring

lemma one (D : design w X) (h : ∀ p, 0 ≤ w p) (t : ∀ p, 0 < w p → (X p).trace=1)
    (A : Sq n) :
    avg w (fun p => tr (A*X p)) = ((n:ℝ)+2)*((n:ℝ)+1)*tr A := by
  have e : avg w (fun p => tr (A*X p)) =
      avg w (fun p => ((A*X p).trace * ((1:Sq n)*X p).trace).re) := by
    refine sum_congr rfl fun p _ => ?_
    rcases (h p).eq_or_lt with u|u
    · simp [← u]
    simp [t p u,tr]
  rw [e,two D h t]
  simp [tr,Complex.mul_re]
  <;> ring

lemma fixed (D : design w X) (h : ∀ p, 0 ≤ w p) (t : ∀ p, 0 < w p → (X p).trace=1)
    (a : ℝ) : avg w (fun _ => a) = ((n:ℝ)+2)*((n:ℝ)+1)*n*a := by
  have e : avg w (fun _ => a) = avg w (fun p => a * tr ((1:Sq n)*X p)) := by
    refine sum_congr rfl fun p _ => ?_
    rcases (h p).eq_or_lt with u|u
    · simp [← u]
    simp [t p u,tr]
  rw [e,times,one D h t]
  simp [tr]
  <;> ring

lemma second (D : design w X) (h : ∀ p, 0 ≤ w p) (t : ∀ p, 0 < w p → (X p).trace=1)
    (u : ∀ p, (X p).PosSemidef) (A : Sq n) (ha : A.IsHermitian) :
    avg w (fun p => tr (A*X p)^2) = ((n:ℝ)+2)*(tr A^2 + tr (A^2)) := by
  have g := two D h t A A
  simpa only [tr,mul_re,real_pair ha (u _).isHermitian,real_trace ha,zero_mul,
    sub_zero,sq] using g

lemma diagonal (D : design w X) (h : ∀ p, 0 ≤ w p) (t : ∀ p, 0 < w p → (X p).trace=1)
    (u : ∀ p, (X p).PosSemidef) (A : Fam n m)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0) :
    avg w (fun p => dVal A (X p)) = ((n:ℝ)+2)*tr (S A) := by
  simp only [dVal,overSum,S,tr,trace_sum,re_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have g := two D h t (A j) (A j)
  simpa only [ht,tr,mul_re,real_pair (ha j) (u _).isHermitian,normSq_apply,
    zero_mul,zero_re,zero_im,sub_zero,add_zero,zero_add] using g

lemma pair (Y : Sq n) (r : line Y) (A B : Sq n) :
    (A*Y*A*(B*Y*B)).trace = (A*B*Y).trace * (B*A*Y).trace := by
  have e : A*Y*A*(B*Y*B) = (A*(Y*(A*B)*Y))*B := by simp only [Matrix.mul_assoc]
  rw [e,r,Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,trace_mul_comm (A*Y) B,
    ← Matrix.mul_assoc]
lemma triple (Y : Sq n) (r : line Y) (A B C : Sq n) :
    (A*Y*A*(B*Y*B)*(C*Y*C)).trace =
      (A*B*Y).trace * (B*C*Y).trace * (C*A*Y).trace := by
  have e : A*Y*A*(B*Y*B)*(C*Y*C)=
      (A*(Y*(A*B)*Y)*(B*C)*Y)*C := by simp only [Matrix.mul_assoc]
  rw [e,r,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,
      trace_smul,smul_eq_mul]
  rw [show A*Y*(B*C)*Y = A*(Y*(B*C)*Y) by simp only [Matrix.mul_assoc],
    r,Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,trace_mul_comm (A*Y) C,
    ← Matrix.mul_assoc]
  ring
lemma square_pairs (Y : Sq n) (r : line Y) (A : Fam n m) :
    tr (M A Y ^ 2) = (2*(n:ℝ)-3)^2 *
    ∑ i, ∑ j, ((A i*A j*Y).trace * (A j*A i*Y).trace).re := by
  let F := fun i => A i * Y * A i
  have g : QSpectral.G A Y^2 = ∑ i, ∑ j, F i*F j := by
    unfold QSpectral.G
    rw [sq,Matrix.sum_mul]
    simp only [Matrix.mul_sum,F]
  rw [QSpectral.M,smul_pow,tr,g,trace_smul,smul_eq_mul,← ofReal_pow,Complex.re_ofReal_mul]
  simp only [F,trace_sum,re_sum,pair _ r]
lemma cube_triples (Y : Sq n) (r : line Y) (A : Fam n m) :
    tr (M A Y ^ 3) = (2*(n:ℝ)-3)^3 *
    ∑ i, ∑ j, ∑ k, ((A i*A j*Y).trace * (A j*A k*Y).trace * (A k*A i*Y).trace).re := by
  let F := fun i => A i * Y * A i
  have g : QSpectral.G A Y^2 = ∑ i, ∑ j, F i*F j := by
    unfold QSpectral.G
    rw [sq,Matrix.sum_mul]
    simp only [Matrix.mul_sum,F]
  have z : QSpectral.G A Y^3 = ∑ i, ∑ j, ∑ k, F i*F j*F k := by
    rw [pow_succ,g]
    simp only [Matrix.sum_mul]
    simp only [QSpectral.G,Matrix.mul_sum,F]
  rw [QSpectral.M,smul_pow,tr,z,trace_smul,smul_eq_mul,← ofReal_pow,Complex.re_ofReal_mul]
  simp only [F,trace_sum,re_sum,triple _ r]
lemma pairs (D : design w X) (h : ∀ p, 0 ≤ w p) (t : ∀ p, 0 < w p → (X p).trace=1)
    (r : ∀ p, line (X p)) (A : Fam n m) (ha : ∀ i, (A i).IsHermitian) :
    avg w (fun p => tr (M A (X p) ^ 2)) =
      (2*(n:ℝ)-3)^2 * (((n:ℝ)+2)*(gram A + tr (S A^2))) := by
  simp only [square_pairs _ (r _) A,times,overSum,two D h t]
  simp only [gram,S,sq (∑ j, A j*A j),tr,Matrix.sum_mul,Matrix.mul_sum,
    trace_sum,re_sum,← sum_add_distrib,mul_sum]

  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have g : ((A i*A j).trace * (A j*A i).trace).re = normSq (A i*A j).trace := by
    have e : conj (A i*A j).trace = (A j*A i).trace := by
      rw [← star_def,← trace_conjTranspose,conjTranspose_mul,(ha i).eq,(ha j).eq]
    rw [← e,mul_conj,ofReal_re]
  have k : (A j*A i*(A i*A j)).trace = (A i*A i*(A j*A j)).trace := by
    rw [Matrix.mul_assoc,trace_mul_comm (A j)]
    simp only [Matrix.mul_assoc]
  rw [g,k,trace_mul_comm (A i*A i)]
lemma triples (D : design w X) (r : ∀ p, line (X p)) (A : Fam n m) :
    avg w (fun p => tr (M A (X p) ^ 3)) =
      (2*(n:ℝ)-3)^3 * cubic A := by
  simp only [cube_triples _ (r _) A,times,overSum,three D,cubic]

def count (r : ℝ) := (r+2)*(r+1)*r
def target (r t a b z : ℝ) :=
  2048 * (t + (4*r-6)*(t/r) + (r^2-4*r+5)*(t/(r*(r+1)))) +
  2*(a-2*t+r) + 2*r^2*(t/(r*(r+1))) -
  (1-4/2048)*((2*r-3)^2*((a+b)/(r*(r+1))) - 8192*((2*r-3)*(t/(r*(r+1)))) -
    (5/8192)*((2*r-3)^3*z/count r) - (2*r-3)^2*((t^2+a)/(r*(r+1)))/(r-1))

def score (A : Fam n m) (Y : Sq n) :=
  limit n (tr (S A)) (tr (S A ^ 2)) (tr (S A * Y)) (dVal A Y)
    (tr (M A Y ^ 2)) (tr (M A Y ^ 3))

lemma total (hn : 2 ≤ n) (D : design w X) (h : ∀ p, 0 ≤ w p)
    (t : ∀ p, 0 < w p → (X p).trace=1) (u : ∀ p, (X p).PosSemidef)
    (r : ∀ p, line (X p)) (A : Fam n m)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0) :
    avg w (fun p => score A (X p)) =
      count n * target n (tr (S A)) (tr (S A^2)) (gram A) (cubic A) := by
  have p : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have nz : (0:ℝ) < n := by linarith
  have k : (0:ℝ)<n-1 := by linarith
  simp only [score,limit,mul_pow,plus,minus,times,divide,one D h t,
    diagonal D h t u A ha ht,second D h t u (S A) (ps A ha).isHermitian,
    pairs D h t r A ha,triples D r A,fixed D h t]
  unfold target count
  field_simp
  <;> ring

lemma num (r t a b z : ℝ) (hr : 100000≤r) (ht : 0≤t) (ht' : t≤r)
    (ha : 0≤a) (ha' : 2*t-r ≤ a) (hb : 0≤b) (hb' : r-5/2*(r-t)≤b) (hz : z≤40*r) :
    target r t a b z ≤ 2048*6*t + 20*(r-t) - r/2 := by
  have rp : 0<r := by linarith
  have sp : 0<r-1 := by linarith
  have cp : 0<2*r-3 := by linarith
  have f : t+(4*r-6)*(t/r)+(r^2-4*r+5)*(t/(r*(r+1))) ≤ 6*t := by
    field_simp
    linarith only [ht,mul_nonneg rp.le ht]
  have d : r^2*(t/(r*(r+1))) ≤ t := by
    field_simp
    <;> linarith only [ht]
  have e : (2*r-3)*(t/(r*(r+1))) ≤ 2 := by
    field_simp
    linarith only [ht,rp,mul_le_mul_of_nonneg_left ht' rp.le]
  have p : (399/100)*(a+b) ≤ (2*r-3)^2*((a+b)/(r*(r+1))) := by
    rw [← mul_div_assoc, mul_comm ((2*r-3)^2), mul_div_assoc, mul_comm (a+b)]
    refine mul_le_mul_of_nonneg_right ?_ (add_nonneg ha hb)
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hr rp.le,rp]
  have u : (2*r-3)^3*z/count r ≤ 320*r := by
    unfold count
    apply (div_le_iff₀ (by positivity)).mpr
    refine le_trans (mul_le_mul_of_nonneg_left hz (pow_nonneg cp.le _)) ?_
    refine le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ cp.le (by linarith : 2*r-3≤2*r) 3) (by positivity)) ?_
    linarith only [sq_nonneg r,pow_nonneg rp.le 3]
  have v : (2*r-3)^2*((t^2+a)/(r*(r+1)))/(r-1) ≤ 4*r+a/100 := by
    rw [← mul_div_assoc,div_div]
    have q : (2*r-3)^2 ≤ 4*(r+1)*(r-1) := by linarith
    have l : t^2≤r^2 := pow_le_pow_left₀ ht ht' _
    apply (div_le_iff₀ (by positivity)).mpr
    refine le_trans (mul_le_mul_of_nonneg_right q (by positivity)) ?_
    have g : 4*(t^2+a) ≤ (4*r+a/100)*r := by
      linarith only [l,ha,mul_le_mul_of_nonneg_right hr ha]
    linarith only [mul_le_mul_of_nonneg_right g (show 0 ≤ (r+1)*(r-1) by positivity)]
  unfold target
  linarith only [f,d,e,p,u,v,hr,ha',hb',ht']

lemma finish_num (N r t a b z : ℝ) (hr : 100000≤r) (ht : 0≤t) (hm : r≤N)
    (trm : 2*(N-r)≤r-t) (ha : 0≤a) (ha' : 2*t-r ≤ a) (hb : 0≤b)
    (hb' : 2*t-N≤b) (hz : z≤40*r) :
    N * target r t a b z ≤ 2048 * (2*(r-1)^2 * (3-1/100000)) := by
  have rp : 0<r := by linarith
  have tn : t≤r := by linarith
  have g := num r t a b z hr ht tn ha ha' hb (by linarith) hz
  refine le_trans (mul_le_mul_of_nonneg_left g (by linarith : 0≤N)) ?_
  have d : N*t ≤ r^2 - r*(r-t)/2 := by
    linarith only [mul_le_mul_of_nonneg_left trm ht, sq_nonneg (r-t)]
  have u : N*(r-t) ≤ 2*r*(r-t) :=
    mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr tn)
  linarith only [d,u,rp,mul_le_mul_of_nonneg_right hr rp.le,
    mul_le_mul_of_nonneg_right hm rp.le,mul_nonneg rp.le (sub_nonneg.mpr tn)]

lemma lower (A : Fam n m) (ha : ∀ i, (A i).IsHermitian) :
    2*tr (S A)-(m:ℝ) ≤ gram A := by
  have e : 2*tr (S A)-(m:ℝ) = ∑ i, (2*tr (A i*A i)-1) := by
    simp [S,tr,Matrix.trace_sum,re_sum,sum_sub_distrib,mul_sum]
  rw [e]
  refine sum_le_sum fun i _ => ?_
  apply le_trans _ (single_le_sum (f:=fun j => normSq (A i*A j).trace)
    (fun j _ => normSq_nonneg _) (mem_univ i))
  unfold tr
  rw [normSq_apply]
  nlinarith [sq_nonneg ((A i*A i).trace.re-1),sq_nonneg (A i*A i).trace.im]

lemma exists_good (w : ι → ℝ) (g : ι → ℝ) (b N : ℝ)
    (h : ∀ p, 0≤w p) (c : ∑ p, w p=N) (n : 0<N) (e : avg w g=N*b) :
    ∃ p, 0 < w p ∧ g p ≤ b := by
  by_contra! t
  have pos : ∃ p, 0 < w p := by
    by_contra! l
    exact n.not_ge (c ▸ sum_nonpos (s:=univ) fun i _ => l i : N≤0)
  obtain ⟨p,hp⟩ := pos
  have u : (∑ p, w p*b) < avg w g := by
    refine sum_lt_sum (fun i _ => ?_) ⟨p,mem_univ p,mul_lt_mul_of_pos_left (t p hp) hp⟩
    rcases (h i).eq_or_lt with d|d
    · simp [← d]
    exact (mul_lt_mul_of_pos_left (t i d) d).le
  rw [← sum_mul,c,e] at u
  exact lt_irrefl _ u

lemma bound (N : ℕ) (hm : n≤N) (em : m≤N) (hn : 100000≤n)
    (A : Fam n m) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (b : proj A) (c : cap A) (trim : 2*((N:ℝ)-n)≤(n:ℝ)-tr (S A))
    (g : cubic A ≤ 40*n) :
    ∃ Q : Matrix (Fin n) (Fin 2) ℂ, Qᴴ*Q=1 ∧
       (N:ℝ)*qubit_compression_loss A Q ≤ 3-1/100000 := by
  obtain ⟨X,w,h,u,t,r,D⟩ := qubit_finite_projector_cubic_rule n
  change design w X at D
  have h₂ : 2 ≤ n := by omega
  have sum := total h₂ D h t u r A ha ht
  have cnt : ∑ p, w p = count n := by
    simpa [avg,count] using fixed D h t 1
  have hr : (100000:ℝ)≤n := by exact_mod_cast hn
  have hn' : (0:ℝ)<n := by linarith
  obtain ⟨p,hp,j⟩ := exists_good _ _ _ _ h cnt (by unfold count; positivity) sum
  have xp : X p*X p=X p := by simpa [t p hp] using r p 1
  obtain ⟨Q,q,f⟩ := spectral A h₂ ha ht b c (X p) (u p) xp (t p hp)
  have l := (ps A ha)
  have s : 0≤tr (S A) := (Complex.nonneg_iff.mp l.trace_nonneg).1
  have a : 0≤tr (S A^2) := (Complex.nonneg_iff.mp (l.pow 2).trace_nonneg).1
  have v : 2*tr (S A)-(n:ℝ) ≤ tr (S A^2) := by
    linarith only [sq_le l.isHermitian,
      sum_nonneg (s:=univ) fun i _ => sq_nonneg ((S A i i).re - 1)]
  have y : 0 ≤ gram A := sum_nonneg fun _ _ => sum_nonneg fun _ _ => normSq_nonneg _
  have d := finish_num N n (tr (S A)) (tr (S A^2)) (gram A) (cubic A) hr s
    (by exact_mod_cast hm) trim a v y (by
      have e : (m:ℝ)≤N := by exact_mod_cast em
      linarith only [e,lower A ha]) g
  have v' := (mul_le_mul_of_nonneg_left (f.trans j) (Nat.cast_nonneg (α:=ℝ) N)).trans d
  refine ⟨Q,q,?_⟩
  have p' : (0:ℝ) < n - 1 := by linarith
  apply le_of_mul_le_mul_left _ (show 0<2048*(2*((n:ℝ)-1)^2) by positivity)
  linarith only [v']

def en (B : Sq n) := tr (Bᴴ*B)
lemma en_nonneg (B : Sq n) : 0 ≤ en B :=
  (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self B).trace_nonneg).1

lemma cross (x y : ℂ) : 2*(x*y).re ≤ normSq x + normSq y := by
  simp only [normSq_apply,mul_re]
  linarith only [sq_nonneg (x.re-y.re),sq_nonneg (x.im+y.im)]

lemma en_bound (B : Sq n) : tr (B*B) ≤ en B := by
  have g : (∑ i, ∑ j, normSq (B i j)) = en B := by
    rw [en,tr,trace_mul_comm,trace,Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [diag_apply,Matrix.mul_apply,Complex.re_sum,conjTranspose_apply,
      star_def,mul_conj,ofReal_re]
  have u := sum_le_sum (s:=univ) fun i _ =>
    sum_le_sum (s:=univ) fun j _ => cross (B i j) (B j i)
  simp only [sum_add_distrib,← mul_sum] at u
  rw [sum_comm (f:=fun i j => normSq (B j i)),g] at u
  have h : tr (B*B) = ∑ i, ∑ j, (B i j * B j i).re := by
    simp only [tr_eq,Matrix.mul_apply,re_sum]
  rw [h]; linarith only [u]

variable (A : Fam n m) (ha : ∀ i, (A i).IsHermitian)
include ha

lemma gram_le (b : proj A) : gram A ≤ tr (S A) := by
  unfold gram
  rw [sum_comm]
  simp only [S,tr,trace_sum,re_sum]
  exact sum_le_sum fun i _ => by simpa only [tr,(ha i).eq] using b (A i)

lemma rows (c : cap A) (Y : Sq n) : ∑ i, en (A i*Y) ≤ 3*en Y := by
  have e := (c.conjTranspose_mul_mul_same Y).trace_nonneg
  have g := (Complex.nonneg_iff.mp e).1
  simp only [mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,S,Matrix.mul_sum,Matrix.sum_mul,
    trace_sum,sub_re,mul_re,show (3:ℂ).re=3 by norm_num,show (3:ℂ).im=0 by norm_num,zero_mul,sub_zero,re_sum] at g
  simp only [en,tr,conjTranspose_mul,(ha _).eq,Matrix.mul_assoc] at g ⊢
  linarith only [g]

lemma sum2 (c : cap A) : en (S A) ≤ 3 * tr (S A) := by
  have h : en (S A)=∑ i, ∑ j, en (A j*A i) := by
    rw [en,(ps A ha).isHermitian.eq]
    simp only [S,tr,Matrix.sum_mul,Matrix.mul_sum,trace_sum,re_sum,en,conjTranspose_mul,
      (ha _).eq]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← Matrix.mul_assoc (A j*A j),trace_mul_cycle (A j*A j) (A i) (A i)]
    <;> simp only [Matrix.mul_assoc]
  rw [h]
  simp only [S,tr,trace_sum,re_sum,mul_sum]
  exact sum_le_sum fun i _ => by simpa only [en,tr,(ha i).eq] using rows A ha c (A i)

lemma sum3 (c : cap A) :
    (∑ i, ∑ j, ∑ k, en (A i*A j*A k)) ≤ 9*tr (S A) := by
  have u (Y : Sq n) : ∑ j, en (Y*A j) ≤ 3*en Y := by
    have z (B : Sq n) : en Bᴴ = en B := by rw [en,en,conjTranspose_conjTranspose,tr,tr,trace_mul_comm]
    have e := rows A ha c Yᴴ
    simp only [← show ∀ i, (Y*A i)ᴴ = A i*Yᴴ by
        intro i; rw [conjTranspose_mul,(ha i).eq],z] at e
    exact e
  have l := sum_le_sum (s:=univ) fun i _ =>
    sum_le_sum (s:=univ) fun j _ => u (A i*A j)
  simp only [← mul_sum] at l
  have p := sum_le_sum (s:=univ) fun i _ => u (A i)
  have f : ∑ i, en (A i) = tr (S A) := by
    simp only [en,S,tr,(ha _).eq,trace_sum,re_sum]
  rw [← mul_sum,f] at p
  linarith only [p,l]

lemma norm_S (c : cap A) : (∑ j, en (A j * S A)) ≤ 9*tr (S A) := by
  linarith only [rows A ha c (S A),sum2 A ha c]

lemma mixed (b : proj A) (c : cap A) :
    (∑ i, ∑ j, ((A i * A j).trace * (A i * (A j * S A)).trace).re) ≤ 5*tr (S A) := by
  have e := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
    cross (A i*A j).trace (A i*(A j*S A)).trace
  simp only [sum_add_distrib,← mul_sum] at e
  rw [sum_comm (f:=fun i j => normSq (A i*(A j*S A)).trace)] at e
  have g : (∑ j, ∑ i, normSq (A i*(A j*S A)).trace) ≤ ∑ j, en (A j*S A) :=
    sum_le_sum fun j _ => b _
  linarith only [e,g,norm_S A ha c,show
    (∑ i, ∑ j, normSq (A i*A j).trace) ≤ tr (S A) from gram_le A ha b]

lemma gram3 (b : proj A) :
    (∑ i, ∑ j, ∑ k, ((A i*A j).trace * (A j*A k).trace * (A k*A i).trace).re) ≤
    tr (S A) := by
  let H := fun i j => (A i*A j).trace
  have r (i j) : conj (H j i) = H i j := by
    rw [show H j i=(A j*A i).trace by rfl,← star_def,← trace_conjTranspose,
      conjTranspose_mul,(ha j).eq,(ha i).eq]
  let Y := fun j => ∑ k, H j k • A k
  have e (i j) : (∑ k, (H i j * H j k * H k i).re) = (H i j * (A i*Y j).trace).re := by
    simp only [Y,Matrix.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul,
      mul_sum,re_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_assoc,trace_mul_comm (A i) (A k)]
  have y (j) : en (Y j) = ∑ i, (H i j * (A i*Y j).trace).re := by
    have h : (Y j)ᴴ = ∑ i, H i j • A i := by
      simp only [Y,conjTranspose_sum,conjTranspose_smul,star_def,r,(ha _).eq]
    rw [en,h,tr]
    simp only [Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul,re_sum]
  have f (j) : en (Y j) ≤ ∑ i, normSq (H i j) := by
    have g := sum_le_sum (s:=univ) fun i _ => cross (H i j) (A i*Y j).trace
    rw [← mul_sum,← y j,sum_add_distrib] at g
    have g' : (∑ i, normSq (A i*Y j).trace) ≤ en (Y j) := b (Y j)
    linarith only [g,g']
  apply le_trans _ (gram_le A ha b)
  change (∑ i, ∑ j, ∑ k, (H i j * H j k * H k i).re) ≤ ∑ i, ∑ j, normSq (H i j)
  simp only [e]
  rw [sum_comm,sum_comm (f:=fun i j => normSq (H i j))]
  exact sum_le_sum fun j _ => (y j).symm.le.trans (f j)

lemma mixed3 (b : proj A) (c : cap A) :
    (∑ i, ∑ j, ∑ k, ((A i*A j).trace * (A k*A i*(A j*A k)).trace).re) ≤
    5*tr (S A) := by
  refine le_trans (le_of_eq ?_) (mixed A ha b c)
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [S,Matrix.mul_sum,trace_sum,mul_sum,re_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_assoc,trace_mul_comm (A k)]
  simp only [Matrix.mul_assoc]

lemma triple_same (c : cap A) :
    (∑ i, ∑ j, ∑ k, tr (A j*A k*(A k*A i*(A i*A j)))) ≤ 9*tr (S A) := by
  have z (i j k) :
      tr (A j*A k*(A k*A i*(A i*A j))) = tr (A i*A i*(A j*A j*(A k*A k))) := by
    unfold tr
    rw [Matrix.mul_assoc,trace_mul_comm (A j)]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm (A k)]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm (A k)]
    simp only [Matrix.mul_assoc]
  have d : (∑ i, ∑ j, ∑ k, tr (A i*A i*(A j*A j*(A k*A k)))) =
      tr (S A*(S A*S A)) := by
    simp only [S,Matrix.sum_mul]
    simp only [Matrix.mul_sum,tr,trace_sum,re_sum]
  have f : tr (S A*(S A*S A)) = ∑ j, en (A j * S A) := by
    have g (j) : en (A j * S A) = tr (S A * (A j*A j) * S A) := by
      rw [en,conjTranspose_mul,(ps A ha).isHermitian.eq,(ha j).eq]
      simp only [Matrix.mul_assoc]
    simp only [g,tr,← re_sum,← trace_sum,← Matrix.sum_mul,← Matrix.mul_sum]
    rw [← Matrix.mul_assoc]
    rfl
  simp only [z,d,f]
  exact norm_S A ha c

lemma triple_flip (c : cap A) :
    (∑ i, ∑ j, ∑ k, tr (A k*A i*(A j*A k*(A i*A j)))) ≤ 9*tr (S A) := by
  have z (i j k) :
      tr (A k*A i*(A j*A k*(A i*A j))) = tr ((A i*A j*A k)*(A i*A j*A k)) := by
    unfold tr
    rw [Matrix.mul_assoc,trace_mul_comm (A k)]
    simp only [Matrix.mul_assoc]
  refine le_trans ?_ (sum3 A ha c)
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
  rw [z]
  apply en_bound

omit ha in
lemma cycle_sum (f : Fin m → Fin m → Fin m → ℝ) :
    (∑ i, ∑ j, ∑ k, f j k i) = ∑ i, ∑ j, ∑ k, f i j k := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma contraction (b : proj A) (c : cap A) : cubic A ≤ 34*tr (S A) := by
  let F := fun i j k => ((A i*A j).trace * (A k*A i*(A j*A k)).trace).re
  have f : (∑ i, ∑ j, ∑ k, F i j k) ≤ 5*tr (S A) := mixed3 A ha b c
  have g : (∑ i, ∑ j, ∑ k, ((A j*A k).trace * (A k*A i*(A i*A j)).trace).re)
      ≤ 5*tr (S A) := by
    have e (i j k) : ((A j*A k).trace * (A k*A i*(A i*A j)).trace).re = F j k i := by
      rw [trace_mul_comm (A k*A i)]
    simp only [e,cycle_sum F]
    exact f
  have q : (∑ i, ∑ j, ∑ k, F k i j) ≤ 5*tr (S A) := by
    rw [cycle_sum (fun i j k => F j k i),cycle_sum F]
    exact f
  have s := triple_same A ha c
  have l := triple_flip A ha c
  have k := gram3 A ha b
  unfold tr at s l k f g q ⊢
  unfold F at q f
  simp only [cubic,moment,add_re,sum_add_distrib]
  linarith only [f,g,q,s,l,k]

lemma gain (N : ℕ) (hm : n≤N) (em : m≤N) (hn : 100000≤n)
    (ht : ∀ i, (A i).trace=0) (b : proj A) (c : cap A)
    (trim : 2*((N:ℝ)-n)≤(n:ℝ)-tr (S A)) :
    ∃ Q : Matrix (Fin n) (Fin 2) ℂ, Qᴴ*Q=1 ∧
       (N:ℝ)*qubit_compression_loss A Q ≤ 3-1/100000 := by
  apply bound N hm em hn A ha ht b c trim
  have u : (n:ℝ) ≤ N := by exact_mod_cast hm
  linarith only [u,trim,contraction A ha b c,Nat.cast_nonneg (α:=ℝ) n]
end
end QBound

open scoped ComplexOrder in
theorem qubit_compression_loss_capped_uniform_gain {n m : ℕ}
    (N : ℕ) (hm : n≤N) (em : m≤N) (hn : 100000≤n)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (ha : ∀ i, (A i).IsHermitian)
    (ht : ∀ i, (A i).trace=0)
    (b : ∀ Y : Matrix (Fin n) (Fin n) ℂ,
      (∑ j, Complex.normSq (A j*Y).trace) ≤ (Y.conjTranspose*Y).trace.re)
    (c : ((3:ℂ) • (1:Matrix (Fin n) (Fin n) ℂ)-(∑ j, A j*A j)).PosSemidef)
    (trim : 2*((N:ℝ)-n)≤(n:ℝ)-(∑ j, A j*A j).trace.re) :
    ∃ Q : Matrix (Fin n) (Fin 2) ℂ, Q.conjTranspose * Q=1 ∧
       (N:ℝ)*qubit_compression_loss A Q ≤ 3-1/100000 := by
  exact QBound.gain A ha N hm em hn ht b c trim
