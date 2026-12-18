import AFTD.Prelude
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.M

/-!
# qubit_diagonal_local_minimum_two_blocks

Topic: quantum   Node: 1f031d62d70d

Provenance: helper lemma. OP-3544. IN-2261, testing the proposed local escape implication for the row-dispersion approach to the critical scalar compression problem motivated by arXiv:2612.14414 equation (3). Experiments 67017, 67019, 67023, 67024 and 67026.

Use two square blocks of equal finite size. One block diagonal observable has constant diagonal a on the first block and −a on the second. The other observables either have only off-block terms, which are adjoints of one another, or have zero diagonal. If the quadratic form QWindow.score at the identity is strictly positive for every nonzero cross variation X with opposite variation −Xᴴ, the standard basis locally minimizes the sum of squared moduli of the diagonal entries.
-/

namespace QWindow
open Matrix Complex Finset
open scoped ComplexConjugate Matrix.Norms.Elementwise
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {J T L : Type} [Fintype J] [DecidableEq J] [Fintype T] [Fintype L]
local notation "Sq" => Matrix J J ℂ
local notation "Big" => Matrix (J ⊕ J) (J ⊕ J) ℂ

def charge {ι : Type} [Fintype ι] (H : Matrix ι ι ℂ) : ℝ := ∑ i, normSq (H i i)
def energy {ι κ : Type} [Fintype ι] [Fintype κ] (H : κ → Matrix ι ι ℂ) : ℝ :=
  ∑ b, charge (H b)
def energyAt {ι κ : Type} [Fintype ι] [Fintype κ] (H : κ → Matrix ι ι ℂ)
    (U : Matrix ι ι ℂ) : ℝ := ∑ b, charge (Uᴴ * H b * U)

def bridge (V : Sq) : Big := fromBlocks 0 V Vᴴ 0
def twin (B C : Sq) : Big := fromBlocks B 0 0 C
def team (B C : Sq) (V : T → Sq) (E : L → Big) : Unit ⊕ T ⊕ L → Big :=
  Sum.elim (fun _ => twin B C) (Sum.elim (fun t => bridge (V t)) E)

def diagSq (M : Sq) : ℝ := ∑ i, (M i i).re^2
def score (a : ℝ) (B C : Sq) (V : T → Sq) (P Q X Y : Sq) : ℝ :=
  (∑ t, (diagSq (Pᴴ * V t * Y) + diagSq (Xᴴ * V t * Q))) -
    a * ((Xᴴ * B * X).trace.re - (Yᴴ * C * Y).trace.re)

lemma score_cont (a : ℝ) (B C : Sq) (V : T → Sq) :
    Continuous (fun z : (Sq × Sq) × (Sq × Sq) =>
      score a B C V z.1.1 z.1.2 z.2.1 z.2.2) := by
  unfold score diagSq Matrix.trace
  simp only [Matrix.diag_apply]
  fun_prop

lemma score_scale (a : ℝ) (B C : Sq) (V : T → Sq) (P Q X Y : Sq) (r : ℝ) :
    score a B C V P Q (r • X) (r • Y) = r^2 * score a B C V P Q X Y := by
  simp only [score,diagSq,Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.smul_apply, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, mul_pow]
  simp only [← mul_sum,← mul_add]
  ring

lemma window (a : ℝ) (B C : Sq) (V : T → Sq)
    (hs : ∀ X : Sq, X ≠ 0 → 0 < score a B C V 1 1 X (-Xᴴ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P Q X Y : Sq, ‖P-1‖ < ε → ‖Q-1‖ < ε →
      Pᴴ * X + Yᴴ * Q = 0 → 0 ≤ score a B C V P Q X Y := by
  let Z : Set ((Sq × Sq) × (Sq × Sq)) := {z |
    z.1.1ᴴ * z.2.1 + z.2.2ᴴ * z.1.2 ≠ 0 ∨
    0 < score a B C V z.1.1 z.1.2 z.2.1 z.2.2}
  have ho : IsOpen Z := by
    apply IsOpen.union
    · exact isOpen_ne_fun (f := fun z : (Sq × Sq) × (Sq × Sq) =>
        z.1.1ᴴ * z.2.1 + z.2.2ᴴ * z.1.2) (by fun_prop) continuous_const
    · exact isOpen_lt continuous_const (score_cont a B C V)
  have hh : ({((1 : Sq), (1 : Sq))} : Set (Sq × Sq)) ×ˢ
      Metric.sphere (0 : Sq × Sq) 1 ⊆ Z := by
    rintro ⟨⟨P,Q⟩,X,Y⟩ ⟨hp,hr⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (P,Q)=(1,1) from hp)
    apply or_iff_not_imp_left.mpr
    simp only [not_not,conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    intro h
    have hy : Y = -Xᴴ := by
      have e := congrArg Matrix.conjTranspose (eq_neg_of_add_eq_zero_right h)
      simpa using e
    subst Y
    apply hs
    intro hx
    subst X
    simp [Metric.mem_sphere,dist_zero_right] at hr
  obtain ⟨u,v,uo,_,um,vm,sub⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere (0 : Sq × Sq) 1) ho hh
  obtain ⟨ε,he,hu⟩ := Metric.mem_nhds_iff.mp
    (uo.mem_nhds (um (Set.mem_singleton (1,1))))
  refine ⟨ε,he,fun P Q X Y hp hq ht => ?_⟩
  have pu : (P,Q) ∈ u := hu (by simp [Metric.mem_ball,Prod.dist_eq,dist_eq_norm,hp,hq])
  by_cases hz : (X,Y) = (0 : Sq × Sq)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (X,Y)=(0,0) from hz)
    simp [score,diagSq]
  let r := ‖(X,Y)‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hz)
  have xv : (r • X,r • Y) ∈ v := by
    apply vm
    change r • (X,Y) ∈ Metric.sphere (0 : Sq × Sq) 1
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
  have pos := sub (Set.mk_mem_prod pu xv)
  have eq : Pᴴ * (r • X) + (r • Y)ᴴ * Q = 0 := by
    rw [Matrix.conjTranspose_smul,star_trivial,Matrix.mul_smul,Matrix.smul_mul, ← smul_add,ht,smul_zero]
  have s : 0 < score a B C V P Q (r • X) (r • Y) := Or.resolve_left pos (not_not.mpr eq)
  rw [score_scale] at s
  exact (pos_of_mul_pos_right s (sq_nonneg r)).le

lemma charge_split (P X Y Q : Sq) :
    charge (fromBlocks P X Y Q) = charge P + charge Q := by
  simp [charge,Fintype.sum_sum_type]
lemma charge_add (M : Sq) :
    charge (M + Mᴴ) = 4 * diagSq M := by
  unfold charge diagSq
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [Complex.normSq_apply]
  ring
lemma cross_charge (V P Q X Y : Sq) :
    charge ((fromBlocks P X Y Q)ᴴ * bridge V * fromBlocks P X Y Q) =
      4 * (diagSq (Pᴴ * V * Y) + diagSq (Xᴴ * V * Q)) := by
  simp only [bridge,fromBlocks_conjTranspose,fromBlocks_multiply,Matrix.zero_mul,
    Matrix.mul_zero,add_zero,zero_add,charge_split,mul_add]
  have e (A D : Sq) : charge (Dᴴ * Vᴴ * A + Aᴴ * V * D) = 4 * diagSq (Aᴴ * V * D) := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,add_comm] using
      charge_add (Aᴴ * V * D)
  rw [e,e]

lemma affine (a : ℝ) (H : Sq) :
    2*a*H.trace.re - (Fintype.card J:ℝ)*a^2 ≤ charge H := by
  simp only [charge,Matrix.trace,diag_apply, re_sum,mul_sum]
  rw [← show ∑ _i : J, a^2 = (Fintype.card J:ℝ)*a^2 by simp,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Complex.normSq_apply]
  nlinarith [sq_nonneg ((H i i).re-a),sq_nonneg (H i i).im]

lemma leftTrace (A P X : Sq) (h : P*Pᴴ+X*Xᴴ=1) :
    (Pᴴ*A*P).trace = A.trace - (Xᴴ*A*X).trace := by
  rw [trace_mul_cycle,trace_mul_cycle Xᴴ,
    show P * Pᴴ = 1-X*Xᴴ from eq_sub_of_add_eq h,Matrix.sub_mul,Matrix.one_mul,trace_sub]

lemma special (a : ℝ) (B C P Q X Y : Sq)
    (hb : ∀ i, B i i = (a:ℂ)) (hc : ∀ i, C i i = -(a:ℂ))
    (hp : P*Pᴴ+X*Xᴴ=1) (hq : Y*Yᴴ+Q*Qᴴ=1) :
    charge (twin B C) - 4*a*((Xᴴ*B*X).trace.re-(Yᴴ*C*Y).trace.re) ≤
      charge ((fromBlocks P X Y Q)ᴴ * twin B C * fromBlocks P X Y Q) := by
  simp only [twin,fromBlocks_conjTranspose,fromBlocks_multiply,Matrix.zero_mul,
    Matrix.mul_zero,add_zero,zero_add,charge_split]
  have eb : charge B = (Fintype.card J:ℝ)*a^2 := by simp [charge,hb,sq,mul_assoc]
  have ec : charge C = (Fintype.card J:ℝ)*a^2 := by simp [charge,hc,sq,mul_assoc]
  have tb : B.trace.re = (Fintype.card J:ℝ)*a := by simp [Matrix.trace,hb]
  have tc : C.trace.re = -((Fintype.card J:ℝ)*a) := by simp [Matrix.trace,hc]
  apply le_trans _ (add_le_add (affine a _) (affine (-a) _))
  rw [trace_add,trace_add, leftTrace B P X hp,leftTrace C Q Y ((add_comm _ _).trans hq)]
  simp only [Complex.add_re, Complex.sub_re,tb,tc,eb,ec]
  exact le_of_eq (by ring)

lemma mass (B C : Sq) (V : T → Sq) (E : L → Big) (he : ∀ l i, E l i i = 0) :
    energy (team B C V E) = charge (twin B C) := by
  have hb (t : T) : charge (bridge (V t)) = 0 := by rw [bridge,charge_split]; simp [charge]
  have hz (l : L) : charge (E l) = 0 := by simp [charge,he]
  simp [energy,team,Fintype.sum_sum_type,hb,hz]

lemma suffice (a : ℝ) (B C : Sq) (V : T → Sq) (E : L → Big)
    (hb : ∀ i, B i i = (a:ℂ)) (hc : ∀ i, C i i = -(a:ℂ))
    (he : ∀ l i, E l i i = 0)
    (hs : ∀ X : Sq, X ≠ 0 → 0 < score a B C V 1 1 X (-Xᴴ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ U : Big, Uᴴ*U = 1 →
      (∑ i, ∑ j, normSq ((U-1) i j)) < ε →
      energy (team B C V E) ≤ energyAt (team B C V E) U := by
  obtain ⟨δ,hd,h⟩ := window a B C V hs
  refine ⟨δ^2,by positivity,fun U hu hm => ?_⟩
  have close (i j) : ‖(U-1) i j‖ < δ := by
    have ha := single_le_sum (f:=fun i => ∑ j, normSq ((U-1) i j))
      (fun _ _ => sum_nonneg fun _ _ => normSq_nonneg _) (mem_univ i)
    have hb' := single_le_sum (f:=fun j => normSq ((U-1) i j))
      (fun _ _ => normSq_nonneg _) (mem_univ j)
    have t := (hb'.trans ha).trans_lt hm
    rw [normSq_eq_norm_sq] at t
    nlinarith
  rw [mass _ _ _ _ he]
  have hp : ‖U.toBlocks₁₁-1‖ < δ := by
    apply (Matrix.norm_lt_iff hd).mpr
    intro i j
    simpa [Matrix.one_apply,Matrix.toBlocks₁₁] using close (.inl i) (.inl j)
  have hq : ‖U.toBlocks₂₂-1‖ < δ := by
    apply (Matrix.norm_lt_iff hd).mpr
    intro i j
    simpa [Matrix.one_apply,Matrix.toBlocks₂₂] using close (.inr i) (.inr j)
  have hu' := mul_eq_one_comm.mp hu
  rw [← fromBlocks_toBlocks U,fromBlocks_conjTranspose,fromBlocks_multiply,
    ← fromBlocks_one (l:=J) (m:=J), fromBlocks_inj] at hu hu'
  have k := h _ _ _ _ hp hq hu.2.1
  unfold score at k
  have q := special _ _ _ _ _ _ _ hb hc hu'.1 hu'.2.2.2
  have r (M : Big) : 0 ≤ charge M := sum_nonneg fun _ _ => normSq_nonneg _
  rw [← fromBlocks_toBlocks U]
  simp only [energyAt,team,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,
    cross_charge, ← mul_sum]
  rw [← add_assoc]
  refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ => r _)
  linarith

end
end QWindow

theorem qubit_diagonal_local_minimum_two_blocks {J T L : Type} [Fintype J] [DecidableEq J] [Fintype T] [Fintype L]
    (a : ℝ) (B C : Matrix J J ℂ) (V : T → Matrix J J ℂ)
    (E : L → Matrix (J ⊕ J) (J ⊕ J) ℂ)
    (hb : ∀ i, B i i = (a:ℂ)) (hc : ∀ i, C i i = -(a:ℂ))
    (he : ∀ l i, E l i i = 0)
    (hs : ∀ X : Matrix J J ℂ, X ≠ 0 → 0 < QWindow.score a B C V 1 1 X (-X.conjTranspose)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ U : Matrix (J ⊕ J) (J ⊕ J) ℂ, U.conjTranspose * U = 1 →
      (∑ i, ∑ j, Complex.normSq ((U-1) i j)) < ε →
      QWindow.energy (QWindow.team B C V E) ≤ QWindow.energyAt (QWindow.team B C V E) U := by exact QWindow.suffice a B C V E hb hc he hs
