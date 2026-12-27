import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceSparseTransport
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceLeafIntegral
import AFTD.Kb.Optimization.EconCSLibLinearProgrammingLpStrongDuality
import AFTD.Kb.Optimization.EconCSLibLinearProgrammingDualFeasible
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Optimization.EconCSLibLinearProgrammingPrimalFeasible

/-!
# half_bundle_price_transport_dual

Topic: fair_division   Node: 5a8a9b42aad1

Provenance: helper lemma. Helper in the OP-4146 campaign on sharp conditional half-bundle lotteries, IN-2954.

Given real prices and a nonnegative transportation matrix with all row sums three and all column sums two, there is a matrix with the same margins and at least as much revenue whose entries are zero, one or two, with a leaf in every nonempty subset of its positive support. There are real row and column potentials whose sum majorizes every price with equality on every positive entry.
-/

noncomputable section
namespace HalfSupply
open Finset
set_option maxHeartbeats 1800000
variable {I G : Type} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]

def balance (x : I → G → ℝ) :=
  (∀ i j, 0 ≤ x i j) ∧ (∀ i, ∑ j, x i j = 3) ∧ (∀ j, ∑ i, x i j = 2)

def price (f x : I → G → ℝ) := ∑ i, ∑ j, x i j * f i j

lemma optimal (f x : I → G → ℝ) (hx : balance x) :
    ∃ y : I → G → ℝ, balance y ∧ ∀ z, balance z → price f z ≤ price f y := by
  have hc : IsCompact {z : I → G → ℝ | balance z} := by
    refine (isCompact_Icc (a := (0 : I → G → ℝ)) (b := fun _ _ => 3)).of_isClosed_subset ?_ ?_
    · unfold balance
      simp only [Set.setOf_and, Set.setOf_forall]
      repeat' first | apply IsClosed.inter | (apply isClosed_iInter; intro) |
        apply isClosed_eq | apply isClosed_le
      all_goals fun_prop
    intro z hz
    exact ⟨hz.1,fun i j =>
      (single_le_sum (f:=z i) (fun k _ => hz.1 i k) (mem_univ j)).trans (hz.2.1 i).le⟩
  have hp : Continuous (price f) := by unfold price; fun_prop
  exact hc.exists_isMaxOn ⟨x,hx⟩ hp.continuousOn

lemma dual (f y : I → G → ℝ) (hy : balance y)
    (hmax : ∀ z, balance z → price f z ≤ price f y) :
    ∃ a : I → ℝ, ∃ b : G → ℝ, (∀ i j, f i j ≤ a i + b j) ∧
      (∑ i, 3 * a i) + (∑ j, 2 * b j) ≤ price f y := by
  classical
  let N := Fintype.card (I × G)
  let σ : (I × G) ≃ Fin N := Fintype.equivFin _
  let A (s : (I ⊕ G) ⊕ (I ⊕ G)) (k : Fin N) : ℝ :=
    match s with
    | .inl (.inl i) => if (σ.symm k).1 = i then 1 else 0
    | .inl (.inr j) => if (σ.symm k).2 = j then 1 else 0
    | .inr (.inl i) => if (σ.symm k).1 = i then -1 else 0
    | .inr (.inr j) => if (σ.symm k).2 = j then -1 else 0
  let B : (I ⊕ G) ⊕ (I ⊕ G) → ℝ :=
    Sum.elim (Sum.elim (fun _ => 3) (fun _ => 2)) (Sum.elim (fun _ => -3) (fun _ => -2))
  let C (k : Fin N) := - f (σ.symm k).1 (σ.symm k).2
  let mat (z : Fin N → ℝ) (i : I) (j : G) := z (σ (i,j))
  have eq (z : Fin N → ℝ) : (∀ s, B s ≤ ∑ k, A s k * z k) ↔
      (∀ i, ∑ j, mat z i j = 3) ∧ (∀ j, ∑ i, mat z i j = 2) := by
    have row (i : I) :
        (∑ k, A (.inl (.inl i)) k * z k) = ∑ j, mat z i j := by
      rw [← Equiv.sum_comp σ, Fintype.sum_prod_type]
      simp [A,mat,ite_mul]
    have col (j : G) :
        (∑ k, A (.inl (.inr j)) k * z k) = ∑ i, mat z i j := by
      rw [← Equiv.sum_comp σ, Fintype.sum_prod_type]
      simp [A,mat,ite_mul]
    have neg (s : I ⊕ G) : (∑ k, A (.inr s) k * z k) = - ∑ k, A (.inl s) k * z k := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro k _
      cases s <;> simp [A,ite_mul] <;> split <;> simp
    constructor
    · intro h
      constructor
      · intro i
        have h1 := h (.inl (.inl i))
        have h2 := h (.inr (.inl i))
        rw [row] at h1
        rw [neg (.inl i),row] at h2
        simp [B] at h1 h2
        linarith
      intro j
      have h1 := h (.inl (.inr j))
      have h2 := h (.inr (.inr j))
      rw [col] at h1
      rw [neg (.inr j),col] at h2
      simp [B] at h1 h2
      linarith
    rintro ⟨hr,hc⟩ ((i|j)|(i|j)) <;> simp [neg,row,col,hr,hc,B]
  have feas : EconCSLib.LinearProgramming.PrimalFeasible A B := by
    refine ⟨fun k => y (σ.symm k).1 (σ.symm k).2,(eq _).mpr ?_,fun k => hy.1 _ _⟩
    simpa [mat] using hy.2
  have bound (z : Fin N → ℝ) (hz : ∀ s, B s ≤ ∑ k, A s k * z k)
      (hn : ∀ k, 0 ≤ z k) : - price f y ≤ ∑ k, C k * z k := by
    have h := hmax (mat z) ⟨fun _ _ => hn _,(eq z).mp hz⟩
    rw [← Equiv.sum_comp σ,Fintype.sum_prod_type]
    simpa [C,mat,price,mul_comm] using neg_le_neg h
  obtain ⟨u,hu,he⟩ := EconCSLib.LinearProgramming.lp_strong_duality A B C _ feas bound
  let a i := u (.inr (.inl i)) - u (.inl (.inl i))
  let b j := u (.inr (.inr j)) - u (.inl (.inr j))
  refine ⟨a,b,fun i j => ?_,?_⟩
  · have h := hu.2 (σ (i,j))
    simp [Fintype.sum_sum_type,A,C,mul_ite] at h
    unfold a b
    linarith
  simp only [Fintype.sum_sum_type,B,Sum.elim_inl,Sum.elim_inr,mul_neg, sum_neg_distrib,
    ← sum_mul] at he
  simp only [a,b, mul_sub,sum_sub_distrib,← mul_sum]
  linarith

lemma accounting (y : I → G → ℝ) (hy : balance y) (a : I → ℝ) (b : G → ℝ) :
    price (fun i j => a i + b j) y = (∑ i, 3 * a i) + (∑ j, 2 * b j) := by
  unfold price
  simp only [mul_add,sum_add_distrib]
  congr 1
  · simp_rw [← sum_mul,hy.2.1]
  rw [sum_comm]
  simp_rw [← sum_mul,hy.2.2]

end HalfSupply
end

open Finset HalfSupply
set_option maxHeartbeats 1800000

theorem half_bundle_price_transport_dual
    {I G : Type} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    (f x : I → G → ℝ) (hx : ∀ i j, 0 ≤ x i j)
    (hr : ∀ i, ∑ j, x i j = 3) (hc : ∀ j, ∑ i, x i j = 2) :
    ∃ (y : I → G → ℝ) (a : I → ℝ) (b : G → ℝ), (∀ i j, 0 ≤ y i j) ∧
      (∀ i, ∑ j, y i j = 3) ∧ (∀ j, ∑ i, y i j = 2) ∧
      (∑ i, ∑ j, x i j * f i j) ≤ (∑ i, ∑ j, y i j * f i j) ∧
      (∀ i j, f i j ≤ a i + b j) ∧ (∀ i j, 0 < y i j → f i j = a i + b j) ∧
      (∀ i j, y i j = 0 ∨ y i j = 1 ∨ y i j = 2) ∧
      ∀ E : Finset (I × G), E.Nonempty → (∀ e ∈ E, 0 < y e.1 e.2) →
        ∃ e ∈ E, (∀ z ∈ E, z.1 = e.1 → z = e) ∨ (∀ z ∈ E, z.2 = e.2 → z = e) := by
  obtain ⟨v,hv,hmax⟩ := HalfSupply.optimal f x ⟨hx,hr,hc⟩
  obtain ⟨y,hy,hy1,hy2,hxy,peel⟩ := half_bundle_price_sparse_transport f v hv.1
  have hrow (i) := (hy1 i).trans (hv.2.1 i)
  have hcol (j) := (hy2 j).trans (hv.2.2 j)
  have hbal : balance y := ⟨hy,hrow,hcol⟩
  have hmax' (z) (hz : balance z) : price f z ≤ price f y := (hmax z hz).trans hxy
  obtain ⟨a,b,hab,hcost⟩ := HalfSupply.dual f y hbal hmax'
  refine ⟨y,a,b,hy,hrow,hcol,hmax' x ⟨hx,hr,hc⟩,hab,?_,
    half_bundle_price_leaf_integral y hy hrow hcol peel,peel⟩
  intro i j h
  by_contra hne
  have hle (i' j') : y i' j' * f i' j' ≤ y i' j' * (a i' + b j') :=
    mul_le_mul_of_nonneg_left (hab _ _) (hy _ _)
  have hlt : price f y < price (fun i j => a i+b j) y := by
    refine sum_lt_sum (fun i' _ => sum_le_sum (fun j' _ => hle i' j')) ⟨i,mem_univ _,?_⟩
    exact sum_lt_sum (fun j' _ => hle i j') ⟨j,mem_univ _,
      mul_lt_mul_of_pos_left (lt_of_le_of_ne (hab i j) hne) h⟩
  rw [accounting y hbal] at hlt
  exact hlt.not_ge hcost
