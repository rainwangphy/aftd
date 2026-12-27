import AFTD.Prelude

/-!
# finite_scaled_subsidies_give_ex_ante_ef

Topic: fair_division   Node: 399e1130e8b0

Provenance: helper lemma. Finite outcome form of arXiv:2610.14994 Theorem 3.1 and Lemmas 3.1 and 3.2 for the bounded charity application in OP-4563, IN-2947.

Let n be positive, let A be any finite type of outcomes and let D give a real number for each outcome and ordered pair of agents. Suppose for every strictly positive scale vector t there is an outcome a and a real vector p such that p j minus p i is at most t i times D a i j for every ordered pair. Then there are nonnegative real weights q on the outcomes summing to one for which every ordered pair has nonnegative weighted average of D.
-/

set_option maxHeartbeats 1500000
namespace Charity
open Finset

lemma separate {A I : Type} [Fintype A] [Fintype I] [Nonempty A] (D : A → I → ℝ)
    (no : ¬ ∃ p : A → ℝ, (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1 ∧
      ∀ i, 0 ≤ ∑ a, p a * D a i) :
    ∃ w : I → ℝ, (∀ i, 0 < w i) ∧ ∀ a, ∑ i, w i * D a i < 0 := by
  classical
  -- Include the negative coordinate vectors to force strictly positive weights.
  let F : ((A ⊕ I) → ℝ) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun p i => (∑ a, p (Sum.inl a) * D a i) - p (Sum.inr i)
      map_add' := by
        intro p q
        funext i
        simp only [Pi.add_apply, add_mul, sum_add_distrib]
        ring
      map_smul' := by
        intro c p
        funext i
        simp [mul_assoc, mul_sub, mul_sum] }
  have ev (p : (A ⊕ I) → ℝ) (i : I) :
      F p i = (∑ a, p (Sum.inl a) * D a i) - p (Sum.inr i) := rfl
  have miss : (0 : I → ℝ) ∉ F '' stdSimplex ℝ (A ⊕ I) := by
    rintro ⟨p, ⟨hp, ht⟩, hz⟩
    have eq (i : I) : (∑ a, p (Sum.inl a) * D a i) = p (Sum.inr i) := by
      apply sub_eq_zero.mp
      simpa only [ev, Pi.zero_apply] using congrFun hz i
    let s := ∑ a, p (Sum.inl a)
    have hs : 0 < s := by
      by_contra! h
      have ha (a : A) : p (Sum.inl a) = 0 := by
        apply le_antisymm _ (hp _)
        exact (single_le_sum (f := fun b : A => p (Sum.inl b))
          (fun b _ => hp _) (mem_univ a)).trans h
      have hi (i : I) : p (Sum.inr i) = 0 := by
        rw [← eq]
        simp [ha]
      rw [Fintype.sum_sum_type] at ht
      simp [ha, hi] at ht
    refine no ⟨fun a => s⁻¹ * p (Sum.inl a), fun a => mul_nonneg (inv_pos.mpr hs).le (hp _),
      ?_, ?_⟩
    · rw [← mul_sum]
      exact inv_mul_cancel₀ hs.ne'
    · intro i
      simp only [mul_assoc, ← mul_sum, eq]
      exact mul_nonneg (inv_pos.mpr hs).le (hp _)
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point
    ((convex_stdSimplex ℝ (A ⊕ I)).linear_image F)
    ((isCompact_stdSimplex ℝ (A ⊕ I)).image F.continuous_on_pi).isClosed miss
  rw [map_zero] at hu
  let e (i : I) : I → ℝ := fun j => if i = j then 1 else 0
  refine ⟨fun i => f (e i), ?_, ?_⟩
  · intro i
    have hx : -e i ∈ F '' stdSimplex ℝ (A ⊕ I) := by
      refine ⟨_, ite_eq_mem_stdSimplex ℝ (Sum.inr i : A ⊕ I), ?_⟩
      funext j
      rw [ev]
      simp [e]
    have h := (hf _ hx).trans hu
    rwa [map_neg, neg_lt_zero] at h
  · intro a
    have hx : D a ∈ F '' stdSimplex ℝ (A ⊕ I) := by
      refine ⟨_, ite_eq_mem_stdSimplex ℝ (Sum.inl a : A ⊕ I), ?_⟩
      funext i
      rw [ev]
      simp [ite_mul]
    calc
      (∑ i, f (e i) * D a i) = f (∑ i, D a i • e i) := by
        rw [map_sum]
        refine sum_congr rfl ?_
        intro i _
        rw [map_smul, smul_eq_mul, mul_comm]
      _ = f (D a) := congrArg f (pi_eq_sum_univ (D a)).symm
      _ < 0 := (hf _ hx).trans hu

end Charity
namespace Charity
open Finset

lemma stationary {n : ℕ} (hn : 0 < n) (w : Fin n → Fin n → ℝ)
    (hw : ∀ i j, 0 < w i j) :
    ∃ d : Fin n → ℝ, (∀ i, 0 < d i) ∧
      ∀ i, (∑ j, d i * w i j) = ∑ j, d j * w j i := by
  let s : Fin n → ℝ := fun i => ∑ j, w i j
  let L : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal s - Matrix.of w
  have hdet : L.det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨fun _ => (1 : ℝ), ?_, ?_⟩
    · intro bad
      exact one_ne_zero (congrFun bad (⟨0, hn⟩ : Fin n))
    · funext i
      unfold L
      rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal,
        Matrix.mulVec_apply_eq_sum]
      simp [s]
  obtain ⟨x, hx, hker⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have heq (i : Fin n) : x i * s i = ∑ j, x j * w j i := by
    have h := congrFun hker i
    unfold L at h
    rw [Matrix.vecMul_sub, Pi.sub_apply, Matrix.vecMul_diagonal,
      Matrix.vecMul_apply_eq_sum, Pi.zero_apply] at h
    exact sub_eq_zero.mp h
  let d : Fin n → ℝ := fun i => |x i|
  have hle (i : Fin n) : (∑ j, d i * w i j) ≤ ∑ j, d j * w j i := by
    have hs : 0 ≤ s i := sum_nonneg fun j _ => (hw i j).le
    calc
      (∑ j, d i * w i j) = |x i * s i| := by
        rw [← mul_sum, abs_mul, abs_of_nonneg hs]
      _ = |∑ j, x j * w j i| := by rw [heq]
      _ ≤ ∑ j, |x j * w j i| := abs_sum_le_sum_abs _ _
      _ = ∑ j, d j * w j i := sum_congr rfl fun j _ => by
        rw [abs_mul, abs_of_pos (hw j i)]
  have hsum : (∑ i, ∑ j, d i * w i j) = ∑ i, ∑ j, d j * w j i := sum_comm
  have hbal (i : Fin n) : (∑ j, d i * w i j) = ∑ j, d j * w j i :=
    (sum_eq_sum_iff_of_le (fun k _ => hle k)).mp hsum i (mem_univ i)
  refine ⟨d, ?_, hbal⟩
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  intro i
  have hp : 0 < ∑ j, d j * w j i :=
    sum_pos' (fun j _ => mul_nonneg (abs_nonneg _) (hw j i).le)
      ⟨k, mem_univ _, mul_pos (abs_pos.mpr hk) (hw k i)⟩
  by_contra! hdi
  exact hp.not_ge ((hbal i).symm.le.trans
    (sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg hdi (hw i j).le))

end Charity

theorem finite_scaled_subsidies_give_ex_ante_ef {n : ℕ} (hn : 0 < n)
    {A : Type} [Fintype A] (D : A → Fin n → Fin n → ℝ)
    (h : ∀ t : Fin n → ℝ, (∀ i, 0 < t i) →
      ∃ (a : A) (p : Fin n → ℝ), ∀ i j, p j - p i ≤ t i * D a i j) :
    ∃ q : A → ℝ, (∀ a, 0 ≤ q a) ∧ (∑ a, q a) = 1 ∧
      ∀ i j, 0 ≤ ∑ a, q a * D a i j := by
  classical
  obtain ⟨a₀,_⟩ := h (fun _ => 1) (fun _ => one_pos)
  have : Nonempty A := ⟨a₀⟩
  by_contra bad
  have no : ¬ ∃ q : A → ℝ, (∀ a, 0 ≤ q a) ∧ (∑ a, q a) = 1 ∧
      ∀ ij : Fin n × Fin n, 0 ≤ ∑ a, q a * D a ij.1 ij.2 := by
    rintro ⟨q,l,s,g⟩
    exact bad ⟨q,l,s,fun i j => g (i,j)⟩
  obtain ⟨w,pos,neg⟩ := Charity.separate (fun a (ij : Fin n × Fin n) => D a ij.1 ij.2) no
  obtain ⟨d,dp,bal⟩ := Charity.stationary hn (fun i j => w (i,j)) (fun i j => pos (i,j))
  obtain ⟨a,p,bid⟩ := h (fun i => (d i)⁻¹) (fun i => inv_pos.mpr (dp i))
  have z : (∑ i, ∑ j, d i * w (i,j) * (p j - p i)) = 0 := by
    simp only [mul_sub,Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul,← Finset.sum_mul,bal i]
  apply (neg a).not_ge
  rw [Fintype.sum_prod_type,← z]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have ne := (dp i).ne'
  calc
    _ ≤ d i * w (i,j) * ((d i)⁻¹ * D a i j) :=
      mul_le_mul_of_nonneg_left (bid i j) (mul_pos (dp i) (pos _)).le
    _ = w (i,j) * D a i j := by field_simp
