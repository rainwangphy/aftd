import AFTD.Prelude
import AFTD.Kb.Tcs.WaterFillingG
import AFTD.Kb.Tcs.KthLargest

/-!
# water_filling_g_positive_homogeneity

Topic: approximation   Node: 7fed0399d124

Provenance: helper lemma. Intermediate lemma for OP-2336 and the water-filling relaxation of arXiv:2611.30731, Sections 2–3.

Multiplying every job size by the same positive real number scales the water-filling minimum sum of squared loads by the square of that number.
-/

open Finset
open scoped BigOperators Pointwise
private theorem water_filling_g_positive_homogeneity_scale_kth {n : ℕ} (p : Fin n → ℝ) {a : ℝ} (ha : 0 < a) (i : ℕ) :
    kth_largest (fun j => a*p j) i = a*kth_largest p i := by
  have hm : ((List.ofFn p).mergeSort (· ≥ ·)).map (fun x => a*x) =
      ((List.ofFn p).map (fun x => a*x)).mergeSort (· ≥ ·) := by
    apply List.map_mergeSort
    intro x _ y _
    simp [ha]
  unfold kth_largest
  rw [List.map_ofFn] at hm
  change ((List.ofFn ((fun x => a*x) ∘ p)).mergeSort _).getD i 0 = _
  rw [← hm]
  simpa using List.getD_map ((List.ofFn p).mergeSort (· ≥ ·)) (0:ℝ) (n := i) (fun x => a*x)

theorem water_filling_g_positive_homogeneity {m n : ℕ} (p : Fin n → ℝ) (a : ℝ) (ha : 0 < a) :
    water_filling_g m (fun j => a*p j) = a^2 * water_filling_g m p := by
  classical
  let F := fun (u : Fin n → ℝ) => {s : ℝ | ∃ L : Fin m → ℝ, (∑ i,L i = ∑ j,u j) ∧
      (∀ i : Fin m, kth_largest u i.val ≤ L i) ∧ s = ∑ i,L i^2}
  change sInf (F (fun j => a*p j)) = _
  have he : F (fun j => a*p j) = (a^2) • (F p) := by
    ext s
    constructor
    · rintro ⟨L,hL,hk,rfl⟩
      let l := fun i => L i/a
      have h1 : ∑ i,l i = ∑ j,p j := by
        simp only [l,← sum_div,hL,← mul_sum]
        field_simp
      have h2 (i : Fin m) : kth_largest p i.val ≤ l i := by
        rw [le_div_iff₀ ha,mul_comm]
        simpa [water_filling_g_positive_homogeneity_scale_kth p ha] using hk i
      refine ⟨_,⟨l,h1,h2,rfl⟩,?_⟩
      change a^2*(∑ i,l i^2) = _
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      dsimp [l]
      field_simp
    · rintro ⟨s,⟨L,hL,hk,rfl⟩,rfl⟩
      refine ⟨fun i => a*L i, ?_, ?_, ?_⟩
      · rw [← mul_sum,← mul_sum,hL]
      · intro i
        rw [water_filling_g_positive_homogeneity_scale_kth p ha]
        exact mul_le_mul_of_nonneg_left (hk i) ha.le
      · simp only [smul_eq_mul, mul_pow, mul_sum]
  rw [he, Real.sInf_smul_of_nonneg (sq_nonneg a)]
  rfl
