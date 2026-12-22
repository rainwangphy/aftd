import AFTD.Prelude
import AFTD.Kb.Tcs.QubitPlanePackingFullBlockObstruction
import AFTD.Kb.Tcs.QubitSymmetricTracelessMomentMap
import AFTD.Kb.Tcs.QubitSymmetricSupportFourthMomentDeficit
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G

/-!
# not_qubit_plane_packing_all_columns

Topic: quantum   Node: 18c565fda37d

Provenance: original. Related work: OP-3544, testing a simultaneous bound for coordinate two-planes in the critical case of arXiv:2612.14414 Eq. (3). Adding a contrast to a single full block in experiment 72288.

It is false that for every n≥4 and every n−1 trace-orthonormal traceless Hermitian n by n matrices, some unitary basis and permutation σ without fixed points have total at most 2 for the sum over columns i and conjugated probes B of |B_ii−B_{σ(i)σ(i)}|²/2 + 2|B_{iσ(i)}|².
-/

namespace QPack
open Matrix Finset Complex QSymm
open scoped ComplexConjugate ComplexOrder
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

abbrev Ten := Matrix (Fin 10) (Fin 10) ℂ
abbrev Isom := Matrix (Fin 10) (QSymm.J 2) ℂ
def c : ℂ := (Real.sqrt (10/21) : ℂ)
lemma cc : normSq c=10/21 := by
  rw [c,normSq_ofReal,Real.mul_self_sqrt (by norm_num)]
lemma sq_c : c*c=10/21 := by
  rw [c,← ofReal_mul,Real.mul_self_sqrt (by norm_num)];norm_num

def contrast (T : Isom) : Ten := c • (T*Tᴴ-(3/10:ℂ) • (1:Ten))
def embed (T : Isom) (j : Labs 2) := T * F 2 j * Tᴴ
def mixFam (T : Isom) : Option (Labs 2) → Ten :=
  fun j => Option.elim j (contrast T) (embed T)
lemma trace_T (T : Isom) (h : Tᴴ*T=1) : (T*Tᴴ).trace=3 := by
  rw [trace_mul_comm,h]; norm_num [QSymm.J]
lemma ortho_contrast (T : Isom) (h : Tᴴ*T=1) (j : Labs 2) :
    (contrast T*embed T j).trace = 0 := by
  have e : T*Tᴴ*embed T j=embed T j := by
    simp only [embed,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Tᴴ T,h,Matrix.one_mul]
  rw [contrast,Matrix.smul_mul,sub_mul,e,Matrix.smul_mul,Matrix.one_mul,trace_smul,
    trace_sub,trace_smul,embed,QSymm.tr T h,ht (by decide : 0<2)]
  simp
lemma contrast_unit (T : Isom) (h : Tᴴ*T=1) : (contrast T*contrast T).trace = 1 := by
  have e : T*Tᴴ*(T*Tᴴ)=T*Tᴴ := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Tᴴ T,h,Matrix.one_mul]
  simp only [contrast,Matrix.smul_mul,Matrix.mul_smul,sub_mul,mul_sub,e,Matrix.one_mul,
    Matrix.mul_one,trace_smul,trace_sub,trace_T T h,smul_eq_mul,Matrix.trace_one,
    Fintype.card_fin,← mul_assoc c c,sq_c]
  <;> norm_num
lemma herm_mix (T : Isom) (i : Option (Labs 2)) : (mixFam T i).IsHermitian := by
  cases i with
  | none =>
    change (contrast T)ᴴ = contrast T
    simp [contrast,c]
  | some i => exact Matrix.isHermitian_mul_mul_conjTranspose T (hermF i)
lemma trace_mix (T : Isom) (h : Tᴴ*T=1) (i : Option (Labs 2)) : (mixFam T i).trace=0 := by
  cases i with
  | none =>
    change (contrast T).trace=0
    simp only [contrast,trace_smul,trace_sub,trace_T T h,smul_eq_mul,trace_one,
      Fintype.card_fin]
    <;> norm_num
  | some i => exact (QSymm.tr T h _).trans (ht (by decide) i)
lemma gram_mix (T : Isom) (h : Tᴴ*T=1) (i j : Option (Labs 2)) :
    (mixFam T i * mixFam T j).trace = if i=j then 1 else 0 := by
  cases i with
  | none =>
    cases j
    · exact contrast_unit T h
    · exact ortho_contrast T h _
  | some i =>
    cases j with
    | none =>
      rw [trace_mul_comm]
      exact ortho_contrast T h _
    | some j =>
      simp only [mixFam,Option.elim_some,embed,QSymm.comp T h,QSymm.tr T h,hg (by decide : 0<2),
        Option.some.injEq]

def sc (Y : Rect 2 10) : Ten := c • (G Y-(3/10:ℂ) • (1:Ten))
lemma adj (Y : Rect 2 10) (i j : Fin 10) (ne : i≠j) :
    normSq (sc Y i i-sc Y j j)/2+2*normSq (sc Y i j) =
     (10/21)*((mass Y i-mass Y j)^2/2 + 2*normSq (G Y i j)) := by
  have e : sc Y i i-sc Y j j = c*(↑(mass Y i-mass Y j):ℂ) := by
    simp [sc,diagG,mul_sub]
  have d : sc Y i j = c*G Y i j := by simp [sc,ne,Matrix.one_apply]
  rw [e,d,normSq_mul,normSq_mul,cc,normSq_ofReal]
  ring
lemma paired (Y : Rect 2 10) (i j : Fin 10) (ne : i≠j) :
    4/7 * (mass Y i+mass Y j)^2 ≤
    cost (C Y) i j + (normSq (sc Y i i-sc Y j j)/2+2*normSq (sc Y i j)) := by
  have hm : 0<2 := by decide
  rw [adj Y i j ne]
  simp only [cost,normSq_sub,sum_add_distrib,← sum_div,sum_sub_distrib,← mul_sum,
    sqii hm Y i,sqii hm Y j,mix hm Y i j,sqij hm Y i j]
  norm_num [b]
  linarith only [cs Y i j]

lemma packed (T : Isom) (h : Tᴴ*T=1) (e : Fin 9 ≃ Option (Labs 2))
    (U : Ten) (hu : Uᴴ*U=1) (σ : Equiv.Perm (Fin 10)) (d : ∀ i, σ i ≠ i) :
    72/35 ≤ ∑ i, cost (fun a => Uᴴ * mixFam T (e a) * U) i (σ i) := by
  let Y := Tᴴ*U
  have g : Y*Yᴴ=1 := by
    unfold Y
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc U,
      mul_eq_one_comm.mp hu,Matrix.one_mul,h]
  have w : Uᴴ * contrast T * U = sc Y := by
    simp only [contrast,sc,G,Y,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_smul,Matrix.smul_mul,mul_sub,sub_mul,Matrix.mul_one,hu,Matrix.mul_assoc]
  have v (j) : Uᴴ * embed T j * U = C Y j := by
    simp only [embed,C,Y,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  have p (i j) (ne : i≠j) :
      4/7 * (mass Y i+mass Y j)^2 ≤ cost (fun a => Uᴴ * mixFam T (e a) * U) i j := by
    let f := fun a => Uᴴ * mixFam T a * U
    have u : cost (fun a => Uᴴ * mixFam T (e a) * U) i j = cost f i j := by
      exact Equiv.sum_comp e (fun a => normSq (f a i i - f a j j)/2+2*normSq (f a i j))
    rw [u,cost,Fintype.sum_option]
    conv_rhs => rw [add_comm]
    simpa only [f,mixFam,Option.elim_none,Option.elim_some,w,v,cost] using paired Y i j ne
  have y : ∑ i, mass Y i=3 := by
    have q := congrArg Complex.re (Matrix.trace_mul_comm Yᴴ Y)
    rw [g] at q
    simpa [Matrix.trace,Complex.re_sum,mass,G,QSymm.J] using q
  have z : ∑ i, (mass Y i+mass Y (σ i)) = 6 := by
    rw [sum_add_distrib,Equiv.sum_comp σ (mass Y),y]; norm_num
  have a := mean_sq (fun i => mass Y i+mass Y (σ i)) 6 z (by decide)
  norm_num at a
  refine le_trans ?_ (sum_le_sum fun i _ => p i (σ i) (d i).symm)
  rw [← mul_sum]
  linarith only [a]

lemma bad :
    ∃ A : Fin 9 → Ten,
      (∀ i, (A i).IsHermitian) ∧ (∀ i, (A i).trace=0) ∧
      (∀ i j, (A i*A j).trace=if i=j then 1 else 0) ∧
      ∀ U : Ten, Uᴴ*U=1 → ∀ σ : Equiv.Perm (Fin 10), (∀ i, σ i ≠ i) →
        72/35 ≤ ∑ i, cost (fun j => Uᴴ * A j * U) i (σ i) := by
  have p : 2+1≤10 := by decide
  let T := QSymm.slot p
  have h := QSymm.iso p
  have c : Fintype.card (Fin 9)=Fintype.card (Option (Labs 2)) := by
    rw [Fintype.card_fin,Fintype.card_option,numLabs (by decide : 0 < 2)]
    norm_num
  let e := Fintype.equivOfCardEq c
  refine ⟨fun i => mixFam T (e i),fun i => herm_mix T (e i),
    fun i => trace_mix T h (e i),?_,packed T h e⟩
  intro i j
  simp only [gram_mix T h,e.injective.eq_iff]
end
end QPack

theorem not_qubit_plane_packing_all_columns :
    ¬ (∀ (n : ℕ), 4≤n → ∀ A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ,
    (∀ j, (A j).IsHermitian) → (∀ j, (A j).trace=0) →
    (∀ i j, (A i*A j).trace=if i=j then 1 else 0) →
    ∃ U : Matrix (Fin n) (Fin n) ℂ, U.conjTranspose * U=1 ∧
      ∃ σ : Equiv.Perm (Fin n), (∀ i, σ i ≠ i) ∧
      (let B := fun j => U.conjTranspose * A j * U
       (∑ i, ∑ j, (Complex.normSq (B j i i-B j (σ i) (σ i))/2 + 2*Complex.normSq (B j i (σ i)))) ≤ 2)) := by
  intro t
  obtain ⟨A,h,u,g,f⟩ := QPack.bad
  obtain ⟨U,v,σ,d,b⟩ := t 10 (by decide) A h u g
  exact (by norm_num : ¬ (72:ℝ)/35 ≤ 2) ((f U v σ d).trans b)
