import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_grid_block_balance

Topic: social_choice   Node: 1a88c672f2d2

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Q2. Limit of surplus induction for the prepaid test, experiment 94871. This does not refute unrestricted feasibility.

On disjoint, homogeneous seed-status blocks of constant internal purchase counts in a scheme without promotions, the sum of balances plus aggregate prices times remaining spaces is bounded by the saturated total.
-/

open Finset EJRPrepaid EJRThree

theorem ejr_grid_block_balance {n a t K u : ℕ} {S D : Finset (Fin n)}
    {X F : Finset (Finset (Fin n))} {M : Blocks n} {c r : Fin n → ℕ}
    {d : Finset (Fin n) → ℕ} (test : scheme S D F ∅ a t K M c r)
    (pair : ∀ B ∈ X, ∀ C ∈ X, B ≠ C → Disjoint B C)
    (count : ∀ B ∈ X, ∀ i ∈ B, deg M i = d B)
    (typeX : ∀ i ∈ X.biUnion id, i ∈ S ∧ jr D i = u) :
    (∑ i ∈ X.biUnion id, r i)*a +
      (∑ B ∈ X, (t-u-d B)*((∑ i ∈ B, c i)*a)) ≤
      (X.biUnion id).card * (K*(t+u)*a) := by
  classical
  have pw : Set.PairwiseDisjoint (↑X : Set (Finset (Fin n))) id :=
    fun B b C e ne => pair B b C e ne
  have loc := test.2.2.2.2.2.1
  have pt B (b : B ∈ X) i (h : i ∈ B) : r i + (t-u-d B)*c i ≤ K*(t+u) := by
    obtain ⟨si,x⟩ := typeX i (mem_biUnion.mpr ⟨B,b,h⟩)
    obtain ⟨_,_,z⟩ := loc i si
    by_cases e : i ∈ D
    · have zz : u = 1 := by simpa [jr,e] using x.symm
      simp [initial,bonus,jr,rest,si,e,count B b i h] at z
      have eq : t-u-d B = t+1-(2+d B) := by omega
      rw [eq,mul_comm _ (c i),zz]
      simpa only [add_comm t 1] using z
    · have zz : u = 0 := by simpa [jr,e] using x.symm
      simp [initial,bonus,jr,rest,si,e,count B b i h] at z
      have eq : t-u-d B = t+1-d B-1 := by omega
      rw [eq,mul_comm _ (c i),zz,add_zero]
      linarith only [z]
  have hb (B) (b : B ∈ X) :
      (∑ i ∈ B, r i)*a + (t-u-d B)*((∑ i ∈ B, c i)*a) ≤ ∑ _i ∈ B, K*(t+u)*a := by
    rw [← mul_assoc,← add_mul,← sum_mul]
    apply Nat.mul_le_mul_right
    rw [mul_sum,← sum_add_distrib]
    exact sum_le_sum (pt B b)
  have res := sum_le_sum hb
  rw [sum_add_distrib,← sum_mul] at res
  have e : ∀ f : Fin n → ℕ, (∑ B ∈ X, ∑ i ∈ B, f i) = ∑ i ∈ X.biUnion id, f i := by
    intro f
    exact (sum_biUnion pw).symm
  rw [e r, e (fun _ => K*(t+u)*a),sum_const,smul_eq_mul] at res
  exact res
