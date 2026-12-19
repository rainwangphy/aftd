import AFTD.Prelude
import AFTD.Kb.Tcs.SignedTerminalSubsetCrossingFirstMoment
import AFTD.Kb.Tcs.FiniteFallingFactorialMomentSeparation

/-!
# nested_subset_incidence_intersection_rows

Topic: graphs   Node: 3a4197674684

Provenance: helper lemma. Auxiliary finite-set argument for the fixed-core reconstruction problem in arXiv:2612.02091v1, Conjecture 4.4, OP-2803.

Let C(U) count the members of an indexed finite family of sets that contain U. If the total of C(T) C(S) times the sum of weights on S vanishes over nested nonempty subsets S of T at each pair of sizes, then the sum of the weights on the intersection over ordered family pairs vanishes at every prescribed first size and positive intersection size.
-/

open Finset SplitPairMass
namespace NestedCutWeights

variable {I E : Type} [DecidableEq I]

def cover (B : Finset E) (A : E → Finset I) (U : Finset I) : ℚ :=
  ((B.filter (fun e => U ⊆ A e)).card : ℚ)

lemma separate (B : Finset E) (n : E → ℕ) (w : E → ℚ)
    (hm : ∀ k : ℕ, ∑ e ∈ B, ((n e).choose k : ℚ) * w e = 0) (r : ℕ) :
    ∑ e ∈ B, (if n e = r then w e else 0) = 0 := by
  classical
  let W (j : ℕ) := ∑ e ∈ B.filter (fun e => n e = j), w e
  by_cases hr : r ∈ B.image n
  · rw [← sum_filter]
    refine finite_falling_factorial_moment_separation (B.image n) W ?_ r hr
    intro k
    have hk := congrArg (fun x : ℚ => (k.factorial : ℚ) * x) (hm k)
    rw [mul_zero, mul_sum] at hk
    rw [← sum_fiberwise_of_maps_to (fun e he => mem_image_of_mem n he)
      (fun e => (k.factorial : ℚ) * (((n e).choose k : ℚ) * w e))] at hk
    rw [← hk]
    apply sum_congr rfl
    intro j _
    unfold W
    rw [sum_mul]
    apply sum_congr rfl
    intro e he
    rw [(mem_filter.mp he).2, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    ring
  · exact sum_eq_zero fun e he => if_neg (fun h => hr (mem_image.mpr ⟨e, he, h⟩))

lemma expand (B : Finset E) (A : E → Finset I) (V : Finset I) (n : ℕ)
    (g : Finset I → ℚ) :
    (∑ U ∈ V.powersetCard n, cover B A U * g U) =
      ∑ e ∈ B, ∑ U ∈ (V ∩ A e).powersetCard n, g U := by
  classical
  have swap (U : Finset I) :
      cover B A U * g U = ∑ e ∈ B, if U ⊆ A e then g U else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  simp_rw [swap]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [← sum_filter]
  congr 1
  ext U
  simp only [mem_filter, mem_powersetCard, subset_inter_iff]
  tauto

lemma extend (V : Finset I) (n l : ℕ) (g : Finset I → ℚ) :
    (∑ T ∈ V.powersetCard (n+l), ∑ S ∈ T.powersetCard n, g S) =
      ((V.card-n).choose l : ℚ) * ∑ S ∈ V.powersetCard n, g S := by
  classical
  have eq (T : Finset I) (hT : T ∈ V.powersetCard (n+l)) :
      (∑ S ∈ T.powersetCard n, g S) =
        ∑ S ∈ V.powersetCard n, if S ⊆ T then g S else 0 := by
    rw [← sum_filter]
    congr 1
    ext S
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨⟨h.1.trans (mem_powersetCard.mp hT).1,h.2⟩,h.1⟩,
      fun h => ⟨h.2,h.1.2⟩⟩
  rw [sum_congr rfl eq, sum_comm, mul_sum]
  apply sum_congr rfl
  intro S hS
  obtain ⟨hs, hn⟩ := mem_powersetCard.mp hS
  rw [← sum_filter, sum_const, nsmul_eq_mul, card_filter_powersetCard_subset S V (n+l) hs
    (by omega), hn, Nat.add_sub_cancel_left]

lemma firstSize (B : Finset E) (A : E → Finset I) (n : ℕ) (g : Finset I → ℚ)
    (hm : ∀ l : ℕ, ∑ e ∈ B, ∑ T ∈ (A e).powersetCard (n+l),
      ∑ S ∈ T.powersetCard n, g S = 0) (h : ℕ) :
    ∑ e ∈ B.filter (fun e => (A e).card = h), ∑ S ∈ (A e).powersetCard n, g S = 0 := by
  classical
  simp_rw [extend] at hm
  by_cases hh : h < n
  · apply sum_eq_zero
    intro e he
    rw [powersetCard_eq_empty.mpr ((mem_filter.mp he).2.trans_lt hh), sum_empty]
  have hz := separate B (fun e => (A e).card-n)
    (fun e => ∑ S ∈ (A e).powersetCard n, g S) hm (h-n)
  rw [sum_filter]
  refine Eq.trans ?_ hz
  apply sum_congr rfl
  intro e _
  by_cases lt : (A e).card < n
  · simp [powersetCard_eq_empty.mpr lt]
  simp only [show (A e).card-n = h-n ↔ (A e).card = h by omega]

end NestedCutWeights

open Finset SplitPairMass NestedCutWeights in
theorem nested_subset_incidence_intersection_rows {I E : Type} [Fintype I] [DecidableEq I]
    (B : Finset E) (A : E → Finset I) (b : I → ℚ)
    (hm : ∀ k l : ℕ, ∑ T ∈ (univ : Finset I).powersetCard (k+1+l),
      cover B A T * ∑ S ∈ T.powersetCard (k+1), cover B A S * mass b S = 0)
    (h r : ℕ) (pos : 0 < r) :
    (∑ e ∈ B, if (A e).card = h then
      ∑ f ∈ B, if (A e ∩ A f).card = r then mass b (A e ∩ A f) else 0 else 0) = 0 := by
  classical
  let C := B.filter (fun e => (A e).card = h)
  let D (z : E × E) := A z.1 ∩ A z.2
  have moments (k : ℕ) :
      ∑ z ∈ C ×ˢ B, (((D z).card-1).choose k : ℚ) * mass b (D z) = 0 := by
    have h₁ (l : ℕ) := hm k l
    simp_rw [expand B A univ, univ_inter] at h₁
    have h₂ := firstSize B A (k+1) (fun S => cover B A S * mass b S) h₁ h
    simp_rw [expand B A _ _ (mass b), subset_mass] at h₂
    rw [sum_product]
    exact h₂
  have hz := separate (C ×ˢ B) (fun z => (D z).card-1) (fun z => mass b (D z)) moments (r-1)
  rw [sum_product] at hz
  rw [← sum_filter]
  refine Eq.trans ?_ hz
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro f _
  change (if (A e ∩ A f).card = r then mass b (A e ∩ A f) else 0) =
    (if (A e ∩ A f).card-1 = r-1 then mass b (A e ∩ A f) else 0)
  by_cases z : (A e ∩ A f).card = 0
  · simp [card_eq_zero.mp z, mass]
  simp only [show (A e ∩ A f).card-1 = r-1 ↔ (A e ∩ A f).card = r by omega]
