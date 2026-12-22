import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLossCappedUniformGain
import AFTD.Kb.Tcs.QubitCompressionLossCriticalDimensionUniformBound
import AFTD.Kb.Tcs.QubitCompressionLossCommutingFamilyGe
import AFTD.Kb.Tcs.QubitCompressionLossOffDiagonalUpperBound
import AFTD.Kb.Tcs.QubitCompressionLossConditionalSpectral
import AFTD.Kb.Tcs.QubitCompressionLoss
import AFTD.Kb.Tcs.G

/-!
# qubit_compression_loss_critical_dimension_uniform_gain

Topic: quantum   Node: e09b74d7de43

Provenance: original. Related work: OP-3544, extending the objective of arXiv:2612.14414 Eq. (3) to the critical n−1 probes. The prior qubit_compression_loss_critical_dimension_uniform_bound gives a coefficient tending to 3. The second-column experiments are 72211 and 72216.

For every integer n≥3 and every family A indexed by Fin (n−1) of complex Hermitian n by n matrices with trace zero and trace(A i * A j) equal to 1 if i=j and 0 otherwise, there exists a complex n by two matrix Q satisfying QᴴQ=I such that n times qubit_compression_loss A Q is at most 3−1/100000.
-/

namespace QTrim
open Matrix Complex Finset QSpectral QBound
open scoped ComplexConjugate ComplexOrder
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable {n m r : ℕ}

abbrev Rec (n r : ℕ) := Matrix (Fin n) (Fin r) ℂ

lemma orth (A : Fam n m) (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j, (A i*A j).trace = if i=j then 1 else 0) : proj A := by
  intro Y
  let d := fun i => (A i*Y).trace
  let B := ∑ i, d i • A i
  have e (i) : (A i*B).trace=d i := by
    simp [B,Matrix.mul_sum,Matrix.trace_sum,Matrix.mul_smul,Matrix.trace_smul,hg,mul_ite]
  have z (Z : Sq n) (h : ∀ i, (A i*Z).trace = d i) :
      (Bᴴ*Z).trace = ↑(∑ i, normSq (d i)) := by
    simp only [B,conjTranspose_sum,conjTranspose_smul,(ha _).eq,
      Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul,star_def,h,
      ← normSq_eq_conj_mul_self,ofReal_sum]
  have w : (Yᴴ*B).trace = ↑(∑ i, normSq (d i)) := by
    have k := congrArg (star : ℂ → ℂ) (z Y (fun _ => rfl))
    simpa only [← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,
      star_def,conj_ofReal] using k
  have p := en_nonneg (Y-B)
  rw [en,tr,conjTranspose_sub,sub_mul,mul_sub,mul_sub,trace_sub,trace_sub,trace_sub,
    w,z B e,z Y (fun _ => rfl)] at p
  simp only [sub_re,ofReal_re] at p
  change ∑ i, normSq (d i) ≤ (Yᴴ*Y).trace.re
  linarith only [p]

def remove (A : Sq n) := A - (A.trace / (n:ℂ)) • (1:Sq n)
lemma trace_remove (hn : 0<n) (A : Sq n) : (remove A).trace=0 := by
  have z : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  simp [remove,trace_sub,trace_smul,Matrix.trace_one,div_mul_cancel₀ _ z]

lemma en_remove (hn : 0<n) (A : Sq n) : en (remove A) ≤ en A := by
  let B := remove A
  let t := (A.trace/(n:ℂ)) • (1 : Sq n)
  have p : A = B+t := (sub_add_cancel _ _).symm
  have z : (Bᴴ*t).trace=0 := by
    simp only [t,Matrix.mul_smul,Matrix.mul_one,trace_smul,trace_conjTranspose,B,
      trace_remove hn,star_zero,smul_zero]
  have w : (tᴴ*B).trace=0 := by
    simp only [t,conjTranspose_smul,conjTranspose_one,Matrix.smul_mul,
      Matrix.one_mul,trace_smul,B,trace_remove hn,smul_zero]
  have a : en A = en B + en t := by
    calc
      en A = en (B+t) := congrArg en p
      _ = _ := by simp only [en,tr,conjTranspose_add,add_mul,mul_add,trace_add,
          z,w,add_zero,zero_add,add_re]
  rw [a]
  exact le_add_of_nonneg_right (en_nonneg t)

lemma herm_remove {A : Sq n} (h : A.IsHermitian) : (remove A).IsHermitian := by
  have t : star A.trace = A.trace := by rw [← trace_conjTranspose,h.eq]
  change (remove A)ᴴ = remove A
  rw [remove,conjTranspose_sub,h.eq,conjTranspose_smul,conjTranspose_one,
     star_div₀,t,star_natCast]

lemma proj_remove (hn : 0<n) (A : Fam n m) (b : proj A) :
    proj (fun j => remove (A j)) := by
  intro Y
  have e (j) : (remove (A j) * Y).trace = (A j * remove Y).trace := by
    simp only [remove,mul_sub,sub_mul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,trace_sub,trace_smul,smul_eq_mul]
    ring
  simp only [e]
  exact (b _).trans (en_remove hn Y)

lemma cost_remove (hn : 0<n) (A : Fam n m) (ha : ∀ j, (A j).IsHermitian) :
    tr (S (fun j => remove (A j))) ≤ tr (S A) := by
  simp only [tr,S,trace_sum,re_sum]
  refine sum_le_sum fun i _ => ?_
  have h := en_remove hn (A i)
  rwa [en,en,(herm_remove (ha i)).eq,(ha i).eq] at h

lemma remove_loss (A : Fam n m) (Q : Rec n 2) (hq : Qᴴ*Q=1) :
    qubit_compression_loss (fun j => remove (A j)) Q = qubit_compression_loss A Q := by
  have g (B : Sq 2) (a : ℂ) :
      B - a • (1:Sq 2) - (((B-a • (1:Sq 2)).trace/2) • (1:Sq 2)) =
      B - (B.trace/2) • (1:Sq 2) := by
    have h : (B-a • (1:Sq 2)).trace/2 = B.trace/2-a := by
      simp [trace_smul,trace_sub]
      <;> ring
    rw [h,sub_smul]
    abel
  have e (B : Sq n) : Qᴴ*remove B*Q = Qᴴ*B*Q - (B.trace/(n:ℂ)) • (1:Sq 2) := by
    rw [remove,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,hq]
  simp only [qubit_compression_loss,e,g]

def pull (U : Rec n r) (A : Sq n) := Uᴴ*A*U

lemma proj_pull (A : Fam n m) (b : proj A) (U : Rec n r) (hu : Uᴴ*U=1) :
    proj (fun j => pull U (A j)) := by
  intro Y
  have e (j) : (pull U (A j)*Y).trace = (A j*(U*Y*Uᴴ)).trace := by
    unfold pull
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm Uᴴ]
    simp only [Matrix.mul_assoc]
  simp only [e]
  have f : (U*Y*Uᴴ)ᴴ*(U*Y*Uᴴ)=U*(Yᴴ*Y)*Uᴴ := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul]
  apply le_trans (b _)
  rw [f,tr,tr,trace_mul_cycle,hu,Matrix.one_mul]

lemma lift (A : Fam n m) (U : Rec n r) (hu : Uᴴ*U=1) (Q : Rec r 2) (hq : Qᴴ*Q=1) :
    (U*Q)ᴴ*(U*Q)=1 ∧ qubit_compression_loss A (U*Q) =
      qubit_compression_loss (fun j => remove (pull U (A j))) Q := by
  rw [remove_loss _ Q hq]
  constructor
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ U,hu,Matrix.one_mul,hq]
  simp only [qubit_compression_loss,pull,conjTranspose_mul,Matrix.mul_assoc]

lemma shrunk (A : Sq n) (h : A.IsHermitian) (U : Rec n r) (hu : Uᴴ*U=1) :
    tr (pull U A * pull U A) ≤ tr (pull U (A*A)) := by
  have g : (1-U*Uᴴ).PosSemidef := by
    have d := Matrix.posSemidef_conjTranspose_mul_self (1-U*Uᴴ)
    rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose] at d
    rwa [show (1-U*Uᴴ)*(1-U*Uᴴ)=1-U*Uᴴ by
      rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc,
        ← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul,sub_self,sub_zero]] at d
  have z := (Complex.nonneg_iff.mp (g.conjTranspose_mul_mul_same (A*U)).trace_nonneg).1
  simp only [conjTranspose_mul,h.eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.mul_assoc,
    trace_sub,sub_re] at z
  simpa only [tr,pull,Matrix.mul_assoc] using sub_nonneg.mp z

lemma cost_pull (A : Fam n m) (h : ∀ i, (A i).IsHermitian)
    (U : Rec n r) (hu : Uᴴ*U=1) :
    tr (S (fun i => pull U (A i))) ≤ tr (pull U (S A)) := by
  have e := sum_le_sum (s:=univ) fun i _ => shrunk (A i) (h i) U hu
  simpa only [tr,S,pull,Matrix.mul_sum,Matrix.sum_mul,trace_sum,re_sum] using e

def cut (x : Fin (n+1)) : Rec (n+1) n :=
    Matrix.of fun i j => if i=x.succAbove j then 1 else 0

lemma cut_iso (x : Fin (n+1)) : (cut x)ᴴ*cut x=1 := by
  ext i j
  simp [cut,Matrix.mul_apply,ite_mul,Matrix.one_apply,eq_comm]

lemma cut_cost (x : Fin (n+1)) (B : Sq (n+1)) :
    tr (pull (cut x) B) = tr B - (B x x).re := by
  have z (i) : pull (cut x) B i i = B (x.succAbove i) (x.succAbove i) := by
    simp [pull,cut,Matrix.mul_apply,ite_mul,mul_ite]
  rw [tr_eq,tr_eq,Fin.sum_univ_succAbove (fun i => (B i i).re) x]
  simp only [z]
  ring

lemma big (A : Fam n m) (h : ∀ i, (A i).IsHermitian) (c : ¬cap A) :
    ∃ U : Sq n, Uᴴ*U=1 ∧ ∃ x : Fin n, 3 < (S (QAverage.act A U) x x).re := by
  obtain ⟨U,hu,e⟩ := in1920c_simdiag (m:=1) n (fun _ => S A) (fun _ => (ps A h).isHermitian)
    (fun _ _ => rfl)
  obtain ⟨v,d⟩ := e 0
  let B := QAverage.act A U
  have hd : S B = Matrix.diagonal v := (rot_s A hu).symm.trans d
  refine ⟨U,hu,?_⟩
  by_contra! g
  have q : cap B := by
    rw [cap,hd,show (3:ℂ) • (1 : Sq n) - Matrix.diagonal v =
      Matrix.diagonal (fun i => 3-v i) by
        ext i j; by_cases z : i=j <;> simp [z,Matrix.diagonal_apply,Matrix.one_apply]]
    apply Matrix.PosSemidef.diagonal
    intro i
    have f := g i
    change (S B i i).re ≤ 3 at f
    have p := (Complex.nonneg_iff.mp ((ps B (fun j => rotH (h j) U)).diag_nonneg (i:=i))).2
    rw [hd,diagonal_apply_eq] at f p
    apply Complex.nonneg_iff.mpr
    change (0 ≤ (3-v i).re ∧ _)
    constructor
    · simpa using f
    · simp [show (v i).im=0 by exact p.symm]
  have inv : U*Uᴴ=1 := mul_eq_one_comm.mp hu
  have z : QAverage.act B Uᴴ = A := by
    funext i
    simp only [B,QAverage.act,conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ,inv,Matrix.one_mul,Matrix.mul_one]
  exact c (z ▸ rot_cap B q (U:=Uᴴ) (by rw [conjTranspose_conjTranspose,inv]))

lemma trim (N : ℕ) (hn : 150000 ≤ N) (em : m≤N) (hm : n≤N)
    (A : Fam n m) (h : ∀ i, (A i).IsHermitian) (t : ∀ i, (A i).trace=0)
    (b : proj A) (p : 2*((N:ℝ)-n)≤(n:ℝ)-tr (S A)) :
    ∃ Q : Rec n 2, Qᴴ*Q=1 ∧ (N:ℝ)*qubit_compression_loss A Q ≤ 3-1/100000 := by
  have z : (150000:ℝ) ≤ N := by exact_mod_cast hn
  induction n with
  | zero =>
    have v : 0≤tr (S A) := (Complex.nonneg_iff.mp (ps A h).trace_nonneg).1
    push_cast at p
    linarith
  | succ n ih =>
    have v : 0≤tr (S A) := (Complex.nonneg_iff.mp (ps A h).trace_nonneg).1
    have l : 100000 ≤ n+1 := by
      have y : (100000:ℝ) ≤ ((n+1:ℕ):ℝ) := by linarith
      exact_mod_cast y
    by_cases c : cap A
    · exact qubit_compression_loss_capped_uniform_gain N hm em l A h t b c p
    obtain ⟨U,hu,x,d⟩ := big A h c
    let B := QAverage.act A U
    have hb : ∀ i, (B i).IsHermitian := fun i => rotH (h i) U
    have u := cut_iso x
    have np : 0<n := by omega
    let C := fun i => pull (cut x) (B i)
    have hc : ∀ i, (C i).IsHermitian := fun i =>
      Matrix.isHermitian_conjTranspose_mul_mul _ (hb i)
    let D := fun i => remove (C i)
    have hd : ∀ i, (D i).IsHermitian := fun i => herm_remove (hc i)
    have pr : proj D := proj_remove np C
      (proj_pull B (rot_p A b hu) (cut x) u)
    have s : tr (S B) = tr (S A) := by
      rw [show S B = rot U (S A) from (rot_s A hu).symm,rot_tr hu]
    have j : tr (S D) ≤ tr (S A) - 3 := by
      refine le_trans (cost_remove np C hc) ((cost_pull B hb _ u).trans ?_)
      rw [cut_cost,s]
      exact sub_le_sub_left d.le _
    have trm : 2*((N:ℝ)-n)≤(n:ℝ)-tr (S D) := by
      push_cast at p
      linarith only [p,j]
    obtain ⟨Q,q,f⟩ := ih (by omega) D hd (fun _ => trace_remove np _) pr trm
    obtain ⟨w,e⟩ := lift B (cut x) u Q q
    obtain ⟨g,y⟩ := QAverage.liftQ A U hu _ w
    refine ⟨_,g,?_⟩
    rw [y,e]
    exact f

lemma small (n : ℕ) (hn : 3≤n) (hmax : n≤150000)
    (A : Fam n (n-1)) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i*A j).trace = if i=j then 1 else 0) :
    ∃ Q : Rec n 2, Qᴴ*Q=1 ∧ (n:ℝ)*qubit_compression_loss A Q ≤ 3-1/100000 := by
  obtain ⟨Q,q,f⟩ := qubit_compression_loss_critical_dimension_uniform_bound n hn A ha ht
    (fun i => by simpa using hg i i)
  have u : (3:ℝ) ≤ n := by exact_mod_cast hn
  have v : (n:ℝ) ≤ 150000 := by exact_mod_cast hmax
  have p : (0:ℝ)<n := by linarith
  have r : (0:ℝ)<n-1 := by linarith
  refine ⟨Q,q,(mul_le_mul_of_nonneg_left f p.le).trans ?_⟩
  field_simp
  linarith only [u,mul_le_mul_of_nonneg_right v p.le]
end
end QTrim

theorem qubit_compression_loss_critical_dimension_uniform_gain (n : ℕ) (hn : 3≤n)
    (A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i*A j).trace = if i=j then 1 else 0) :
    ∃ Q : Matrix (Fin n) (Fin 2) ℂ, Q.conjTranspose * Q=1 ∧
       (n:ℝ)*qubit_compression_loss A Q ≤ 3-1/100000 := by
  rcases le_total n 150000 with h|h
  · exact QTrim.small n hn h A ha ht hg
  apply QTrim.trim n h (by omega) le_rfl A ha ht (QTrim.orth A ha hg)
  simp [QSpectral.tr,QSpectral.S,Matrix.trace_sum,hg,Nat.cast_sub (by omega : 1 ≤ n)]
