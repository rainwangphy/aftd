import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists

/-!
# ejr_boost_afford

Topic: social_choice   Node: e88723921279

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. Constructing a zero-price solution to the prepaid high-demand test using seed surplus.

One demand with a full quota outside the seeds is an affordable singleton promotion.
-/

namespace EJRBoost
open Finset EJRPrepaid EJRThree
variable {n : ℕ}
def net (D : Finset (Fin n)) (P : Finset (Finset (Fin n))) (L : Blocks n) (t : ℕ) (i : Fin n) :=
  min (initial D L i) (t - jr (rest univ D P) i) - jr D i
def surplus (S D : Finset (Fin n)) (F : Finset (Finset (Fin n))) (a t z : ℕ) : Prop :=
  ∃ (P : Finset (Finset (Fin n))) (L : Blocks n),
    P ⊆ F ∧ afford S D a P ∧ inside F L ∧ (∀ G ∈ P, G ∈ L) ∧
    (∀ G ∈ F, ∃ i ∈ G, t+1 ≤ initial D L i) ∧
    n*L.length + a*z ≤ a * ∑ i ∈ S, net D P L t i
end EJRBoost
open Finset EJRPrepaid

theorem ejr_boost_afford {n a : ℕ} {S D K : Finset (Fin n)}
    (ks : K ⊆ S) (hw : n ≤ a*(K \ D).card) : afford S D a {K} := by
  have sub : K \ D ⊆ S \ D := fun i hi =>
    mem_sdiff.mpr ⟨ks (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩
  have e : rest S D {K} = (S \ D) \ (K \ D) := by
    ext i
    simp [rest]
    tauto
  have eq := congrArg (· * a) (card_sdiff_add_card_eq_card sub)
  rw [Nat.add_mul] at eq
  rw [Nat.mul_comm a] at hw
  unfold afford
  rw [e,card_singleton,one_mul]
  omega
