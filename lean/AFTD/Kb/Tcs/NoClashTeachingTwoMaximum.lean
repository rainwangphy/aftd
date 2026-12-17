import AFTD.Prelude
import AFTD.Kb.Tcs.NoClashTeachingTwoQuadraticBound
import AFTD.Kb.Tcs.NoClashTeachingTwoAttainsQuadraticBound
import AFTD.Kb.Tcs.ClassCardMulChooseLeOfNoClashTeaching
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# no_clash_teaching_two_maximum

Topic: learning   Node: f743be9e81bc

Provenance: original. Related work: OP-3800, motivated by arXiv:2612.23478 Lemma 39 and Theorem 2, and arXiv:2612.21318 Proposition 2. These give lower bounds via teaching. Related extremal question in arXiv:2205.02792, Open Problem 2. Combine the universal upper bound from the graph of marked pairs with the matching four-group construction. This computes the sharp ordinary size constraint for OP-3800 at budget two. The construction need not meet the stronger requirement on every projection.

A no-clash teaching map assigns each binary word in a class at most two coordinates, so that each two words differ on the union of their assignments. On n≥3 coordinates the maximum number of words admitting such a map but none of budget one is exactly ⌊(9n²−4n)/8⌋. Here a single teaching map on the full domain is required.
-/

theorem no_clash_teaching_two_maximum (n : ℕ) (h : 3≤n) :
    IsGreatest {m : ℕ | ∃ (H : Set (Fin n → Bool)) (T : (Fin n → Bool) → Finset (Fin n)),
      H.ncard = m ∧ (∀ f∈H,(T f).card ≤ 2) ∧
      (∀ f∈H,∀ g∈H,f≠g → ∃ x,(x∈T f ∨ x∈T g) ∧ f x≠g x) ∧
      ¬∃ S : (Fin n → Bool) → Finset (Fin n), (∀ f∈H,(S f).card ≤ 1) ∧
        ∀ f∈H,∀ g∈H,f≠g → ∃ x,(x∈S f ∨ x∈S g) ∧ f x≠g x} ((9*n^2-4*n)/8) := by
  constructor
  · obtain ⟨H,T,e,t,u⟩ := no_clash_teaching_two_attains_quadratic_bound n
    refine ⟨H,T,e,t,u,?_⟩
    rintro ⟨S,a,b⟩
    have r := class_card_mul_choose_le_of_no_clash_teaching H S 1 1 le_rfl
      (by rw [Fintype.card_fin];omega) a b
    simp only [Nat.choose_one_right,Fintype.card_fin,mul_one,pow_one,e] at r
    have : 20*n + 8 ≤ 9*n^2 := by nlinarith
    omega
  rintro _ ⟨H,T,rfl,a,b,_⟩
  have r := no_clash_teaching_two_quadratic_bound H T (by simpa using h) a b
  rw [Fintype.card_fin] at r
  omega
