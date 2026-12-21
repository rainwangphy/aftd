import AFTD.Prelude
import AFTD.Kb.Tcs.SchurPhaseTensorWeights
import AFTD.Kb.Tcs.SchurPhaseBinaryGrid
import AFTD.Kb.Tcs.SchurToroidalTwoCoordinateTest

/-!
# schur_phase_tensor_transfer

Topic: quantum   Node: d16d810d710b

Provenance: helper lemma. Helper for OP-4043 on unique finite phase decompositions under tensor powers. Compare arXiv:2003.14405, Section 5.

Suppose normalized phase words have a binary control and at most two letters at each position per control. Suppose distinct words have more than two pointwise ratios, their outer products have a dual family of linear tests, and every one-use decomposition of their equal-weight matrix is supported on those words up to a global phase. Then in any finite decomposition at tensor power k all positive projectors are products and each product has total weight equal to the kth power of the one-use weight.
-/

set_option maxHeartbeats 1800000
open Finset Matrix Function
open scoped ComplexConjugate

lemma SC4043.eval_sum {M N : Type} [Fintype M] [Fintype N]
    (K : N → N → ℂ) (w : M → ℂ) (U : M → N → ℂ) :
    (∑ i, ∑ j, K i j * (∑ m, w m * (U m i * star (U m j)))) =
      ∑ m, w m * (∑ i, ∑ j, K i j * (U m i * star (U m j))) := by
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun m _ => sum_congr rfl fun j _ => by ring

open scoped Classical in
theorem schur_phase_tensor_transfer {N L : Type} [Fintype N] [Fintype L] [DecidableEq L]
    (o c : N) (U : L → N → ℂ) (hu : ∀ a j, ‖U a j‖ = 1) (ho : ∀ a, U a o = 1)
    (sep : ∀ a b z, (∀ j, U a j = U b j ∨ U a j = z * U b j) → a = b)
    (two : ∀ i a, ∃ d, ∀ b, (i = c ∨ U b c = U a c) → U b i = U a i ∨ U b i = d)
    (C : Matrix N N ℂ) (q : ℝ)
    (avg : ∀ i j, C i j = (q:ℂ) * ∑ a, U a i * star (U a j))
    (keys : ∀ a, ∃ K : N → N → ℂ, ∀ b,
      (∑ i, ∑ j, K i j * (U b i * star (U b j))) = if a=b then 1 else 0)
    (base : ∀ (M : Type) [Fintype M] (w : M → ℝ) (v : M → N → ℂ),
      (∀ m, 0 ≤ w m) → (∑ m, w m = 1) → (∀ m x, ‖v m x‖ = 1) →
      (∀ i j, (∑ m, (w m:ℂ) * (v m i * star (v m j))) = C i j) →
      ∀ m, 0 < w m → ∃ a, ∀ j, v m j = v m o * U a j)
    (k : ℕ) (M : Type) [Fintype M] (w : M → ℝ) (v : M → (Fin k → N) → ℂ)
    (hw : ∀ m, 0 ≤ w m) (hs : ∑ m, w m = 1) (hv : ∀ m x, ‖v m x‖ = 1)
    (hc : ∀ i, C i i = 1)
    (he : ∀ x y, (∑ m, (w m:ℂ) * (v m x * star (v m y))) = ∏ i, C (x i) (y i)) :
    let P := fun (a : Fin k → L) (x y : Fin k → N) =>
      ∏ i, U (a i) (x i) * star (U (a i) (y i))
    (∀ m, 0 < w m → ∃ a, Matrix.vecMulVec (v m) (star (v m)) = P a) ∧
    (∀ a, (∑ m, if Matrix.vecMulVec (v m) (star (v m)) = P a then w m else 0) = q ^ k) := by
  intro P
  have pos (m) (hp : 0 < w m) : ∃ a, Matrix.vecMulVec (v m) (star (v m)) = P a := by
    have slice (x : Fin k → N) (i : Fin k) : ∃ a, ∀ j,
        v m (update x i j) = v m (update x i o) * U a j := by
      refine base M w (fun l j => v l (update x i j)) hw hs (fun l _ => hv l _) ?_ m hp
      intro s t
      rw [he,prod_eq_single i]
      · simp
      · intro j _ hj
        rw [update_of_ne hj,update_of_ne hj,hc]
      · simp
    have vn (x) : v m x ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
    have un (a j) : U a j ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
    obtain ⟨a,ha⟩ := schur_phase_binary_grid o c U un ho sep two (v m) vn slice
    refine ⟨a, ?_⟩
    funext x y
    change v m x * star (v m y) = ∏ i, U (a i) (x i) * star (U (a i) (y i))
    have z := (SC2303.phase _).mp (hv m (fun _ => o))
    rw [ha x,ha y,Complex.star_def,map_mul,map_prod,prod_mul_distrib]
    linear_combination ((∏ i, U (a i) (x i)) * ∏ i, conj (U (a i) (y i))) * z
  refine ⟨pos, ?_⟩
  choose K hK using keys
  let Q := fun a => Matrix.vecMulVec (U a) (star (U a))
  have mean (a) : (∑ i, ∑ j, K a i j * C i j) = (q:ℂ) := by
    have avg' (i j) : C i j = ∑ b, (q:ℂ) * (U b i * star (U b j)) := by rw [avg,mul_sum]
    simp_rw [avg']
    rw [SC4043.eval_sum (K a) (fun _ : L => (q:ℂ)) U]
    simp_rw [hK]
    simp
  intro a
  let f := fun m => Matrix.vecMulVec (v m) (star (v m))
  have h := schur_phase_tensor_weights k Q C K q hK mean w f hw he
    (fun m hm => by
      obtain ⟨b,hb⟩ := pos m hm
      exact ⟨b, fun x y => congrFun (congrFun hb x) y⟩) a
  refine Eq.trans (sum_congr rfl fun m _ => ?_) h
  have eq : f m = P a ↔ ∀ x y, f m x y = P a x y :=
    ⟨fun e x y => congrFun (congrFun e x) y, fun e => funext fun x => funext (e x)⟩
  exact if_congr eq rfl rfl
