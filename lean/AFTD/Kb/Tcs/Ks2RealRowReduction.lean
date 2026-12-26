import AFTD.Prelude
import AFTD.Kb.Tcs.Ks2GraphUntaggedPromise
import AFTD.Kb.Tcs.Ks2EncodedDistinctGapTransfer
import AFTD.Kb.Tcs.Ks2NoThreeColoringColumnGap
import AFTD.Kb.Tcs.Ks2DistinctLanguage
import AFTD.Kb.Tcs.Ks2DistinctOuterLanguage
import AFTD.Kb.Tcs.Ks2InstanceCode
import AFTD.Kb.Tcs.Ks2InstanceVector
import AFTD.Kb.Tcs.Ks2InstanceOuter
import AFTD.Kb.Tcs.Ks2TightDiagonalContraction
import AFTD.Kb.Tcs.Ks2RotationArbitrarySigns
import AFTD.Kb.Tcs.Ks2YesInstance
import AFTD.Kb.Tcs.Ks2RotationUniformLoss

/-!
# ks2_real_row_reduction

Topic: np_completeness   Node: 062de84a8030

Provenance: helper lemma. Helper for OP-2182, arXiv:2611.27740, Problem 1.1 and Section 4. Direct two-sparse construction for the decision threshold with variable rational norm bound.

A positive weighted rational frame satisfying the norm and identity constraints and having distinct rank-one terms gives an instance of both binary languages. Membership in either is equivalent to P if P yields a diagonal signed sum with entries within the threshold and the bound on the signed diagonal alone implies P.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator

def ks2_real_row {X : Type} {d : ℕ} (e : X ≃ Fin d) (w : ℚ) (x : X → ℚ) :
    ℚ × List (ℚ × ℚ) := (w,List.ofFn (fun i => (x (e.symm i),0)))

theorem ks2_real_row_coord {X : Type} {d : ℕ} (e : X ≃ Fin d) (w : ℚ) (x : X → ℚ) (j : X) :
    ks2_instance_vector d (ks2_real_row e w x) (e j) =
      ((Real.sqrt (w:ℝ) * (x j:ℝ) : ℝ):ℂ) := by
  simp [ks2_real_row,ks2_instance_vector,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem,(e j).isLt]

theorem ks2_real_row_outer {X : Type} {d : ℕ} (e : X ≃ Fin d) (w : ℚ) (x : X → ℚ)
    (hw : 0 < w) (j k : X) :
    ks2_instance_outer d (ks2_real_row e w x) (e j) (e k) = ((w*x j*x k:ℚ):ℂ) := by
  have hw' : 0 ≤ (w:ℝ) := by exact_mod_cast hw.le
  rw [ks2_instance_outer,Matrix.vecMulVec_apply,Pi.star_apply,ks2_real_row_coord,
    ks2_real_row_coord,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,
    ← Complex.ofReal_ratCast,Complex.ofReal_inj]
  push_cast
  calc
    _ = (Real.sqrt (w:ℝ))^2 * (x j:ℝ) * (x k:ℝ) := by ring
    _ = _ := by rw [Real.sq_sqrt hw']

theorem ks2_real_row_energy {X : Type} [Fintype X] {d : ℕ} (e : X ≃ Fin d) (w : ℚ)
    (x : X → ℚ) (hw : 0 < w) :
    (∑ j, ‖ks2_instance_vector d (ks2_real_row e w x) j‖^2) = ((∑ j, w*x j*x j : ℚ):ℝ) := by
  have hw' : 0 ≤ (w:ℝ) := by exact_mod_cast hw.le
  rw [← e.sum_comp (fun j => ‖ks2_instance_vector d (ks2_real_row e w x) j‖^2),Rat.cast_sum]
  apply sum_congr rfl
  intro j _
  rw [ks2_real_row_coord,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt hw']
  push_cast
  ring

theorem ks2_real_diagonal_bound {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (j : Fin d) :
    ‖M j j‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d) M‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (single_le_sum (f := fun i => ‖M i j‖^2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans
    (ks2_column_energy_bound M j)

theorem ks2_real_row_reduction {I X : Type} [Fintype I] [Fintype X] [DecidableEq X] {d : ℕ}
    (e : X ≃ Fin d) (l : List I) (w : I → ℚ) (x : I → X → ℚ) (α : ℚ) (c : ℝ) (P : Prop)
    (hl : l.Nodup) (hcover : ∀ i, i ∈ l) (ha : 0 < α) (hc : 0 ≤ c)
    (hw : ∀ i, 0 < w i) (hen : ∀ i, (∑ j, w i * x i j * x i j) ≤ α)
    (hinj : Function.Injective (fun i => fun j k => w i * x i j * x i k))
    (htight : ∀ j k, (∑ i, w i * x i j * x i k) = if j=k then 1 else 0)
    (hyes : P → ∃ s : I → Bool, ∀ j k,
      let z := ∑ i, ks2_sign (s i) * (w i:ℝ) * x i j * x i k
      (j ≠ k → z=0) ∧ |z| ≤ c * Real.sqrt (α:ℝ))
    (hno : ∀ s : I → Bool, (∀ j,
      |∑ i, ks2_sign (s i) * (w i:ℝ) * x i j * x i j| ≤ c * Real.sqrt (α:ℝ)) → P) :
    (ks2_instance_code α d (l.map (fun i => ks2_real_row e (w i) (x i))) ∈
      ks2_distinct_language c ↔ P) ∧
    (ks2_instance_code α d (l.map (fun i => ks2_real_row e (w i) (x i))) ∈
      ks2_distinct_outer_language c ↔ P) := by
  classical
  let o : Fin l.length ≃ I := Equiv.ofBijective l.get
    ⟨List.nodup_iff_injective_get.mp hl,fun i => List.mem_iff_get.mp (hcover i)⟩
  let p := fun i => ks2_real_row e (w (o i)) (x (o i))
  have hv : l.map (fun i => ks2_real_row e (w i) (x i)) = List.ofFn p := by
    change _ = List.ofFn ((fun i => ks2_real_row e (w i) (x i)) ∘ l.get)
    rw [← List.map_ofFn,List.ofFn_get]
  have hout (i : Fin l.length) (j k : X) :
      ks2_instance_outer d (p i) (e j) (e k) = ((w (o i)*x (o i) j*x (o i) k:ℚ):ℂ) :=
    ks2_real_row_outer e _ _ (hw (o i)) j k
  have hi : Function.Injective (fun i => ks2_instance_outer d (p i)) := by
    intro a b hab
    apply o.injective
    apply hinj
    funext j k
    have eq := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M (e j) (e k)) hab
    change ks2_instance_outer d (p a) (e j) (e k) = ks2_instance_outer d (p b) (e j) (e k) at eq
    rw [hout,hout] at eq
    exact_mod_cast eq
  have hnd : ((List.ofFn p).map (ks2_instance_outer d)).Nodup := by
    rw [List.map_ofFn,List.nodup_ofFn]
    exact hi
  have hnv : ((List.ofFn p).map (ks2_instance_vector d)).Nodup := by
    rw [List.map_ofFn,List.nodup_ofFn]
    intro i j hij
    apply hi
    exact congrArg ks2_vouter hij
  have henergy (i) : (∑ j, ‖ks2_instance_vector d (p i) j‖^2) ≤ (α:ℝ) := by
    unfold p
    rw [ks2_real_row_energy e _ _ (hw (o i))]
    exact_mod_cast hen (o i)
  have hmass : ∑ i, ks2_instance_outer d (p i) = 1 := by
    ext j k
    obtain ⟨j,rfl⟩ := e.surjective j
    obtain ⟨k,rfl⟩ := e.surjective k
    rw [Matrix.sum_apply,Matrix.one_apply]
    simp only [hout]
    rw [← Rat.cast_sum,o.sum_comp (fun i => w i*x i j*x i k),htight]
    by_cases h : j=k <;> simp [h]
  let M := fun r : Fin l.length → Bool =>
    ∑ i, ((ks2_sign (r i):ℝ):ℂ) • ks2_instance_outer d (p i)
  have hm (s : I → Bool) (j k : X) :
      M (s ∘ o) (e j) (e k) = ((∑ i, ks2_sign (s i) * (w i:ℝ) * x i j * x i k : ℝ):ℂ) := by
    unfold M
    rw [Matrix.sum_apply,← o.sum_comp (fun i => ks2_sign (s i) * (w i:ℝ) * x i j * x i k),
      Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    rw [Matrix.smul_apply,smul_eq_mul,hout,Function.comp_apply]
    push_cast
    ring
  have hy : ks2_yes_instance c α d (List.ofFn p) ↔ P := by
    rw [ks2_ofFn_yes_iff]
    constructor
    · rintro ⟨_,_,_,r,hr⟩
      let s := r ∘ o.symm
      apply hno s
      intro j
      have he : s ∘ o = r := by funext i; simp [s]
      have hd := hm s j j
      rw [he] at hd
      have hh := ks2_real_diagonal_bound (M r) (e j)
      rw [hd,Complex.norm_real,Real.norm_eq_abs] at hh
      exact hh.trans hr
    · intro hP
      obtain ⟨s,hs⟩ := hyes hP
      refine ⟨ha,henergy,hmass,s ∘ o,?_⟩
      change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d) (M (s ∘ o))‖ ≤ _
      let u := fun i => M (s ∘ o) i i
      have hdiag : M (s ∘ o) = Matrix.diagonal u := by
        ext i j
        by_cases hij : i=j
        · subst j; simp [u]
        · rw [Matrix.diagonal_apply_ne _ hij]
          obtain ⟨a,rfl⟩ := e.surjective i
          obtain ⟨b,rfl⟩ := e.surjective j
          have hab : a ≠ b := fun h => hij (congrArg e h)
          rw [hm,(hs a b).1 hab,Complex.ofReal_zero]
      rw [Matrix.l2_opNorm_toEuclideanCLM,hdiag,Matrix.l2_opNorm_diagonal]
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc (Real.sqrt_nonneg _))).2
      intro i
      obtain ⟨j,rfl⟩ := e.surjective i
      unfold u
      rw [hm,Complex.norm_real,Real.norm_eq_abs]
      exact (hs j j).2
  rw [hv,ks2_distinct_code_mem_iff,ks2_distinct_outer_code_mem_iff,hy]
  simp only [hnv,hnd,true_and,iff_self,and_self]
