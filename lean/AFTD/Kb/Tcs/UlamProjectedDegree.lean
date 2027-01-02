import AFTD.Prelude
import AFTD.Kb.Tcs.UlamProjectedExpansion
import AFTD.Kb.Tcs.UlamRelabelingAnticode
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_projected_degree

Topic: combinatorics   Node: 1e45a2adccc5

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/orders-3959.md

Let 3 ≤ t ≤ Q.card for a pool Q in Fin n, and let A,B be natural. Let F,P,U be families of words on Fin n, with UBound.Anti F (n−t), U ⊆ P and P closed under the relative order on Q, meaning that b in P and UBound.Same c b Q imply c in P. Count the distinct orders of Q in a family by the cardinality of its image under the function sending a to UPoint.read a Q. Assume A times this count for F ∖ P is at most B times this count for U. For every b in U and a in F ∖ P suppose A times this count for the c in F ∖ P with UBound.dist c b Q + t ≤ Q.card is at most B times this count for the c in U with Q.card < UBound.dist a c Q + t. Then A times the cardinality of F ∖ P is at most B times the cardinality of P ∖ F.
-/

open UBound UPoint Finset
open scoped Classical
set_option maxHeartbeats 750000

theorem ulam_projected_degree {n t A B : ℕ} (ht : 3 ≤ t)
    (Q : Pool n) (tq : t ≤ Q.card) (F P U : Fam n) (ha : Anti F (n-t))
    (closed : ∀ b ∈ P, ∀ c : Word n, Same c b Q → c ∈ P) (up : U ⊆ P)
    (total : A * ((F \ P).image (fun a => UPoint.read a Q)).card ≤
      B * (U.image (fun a => UPoint.read a Q)).card)
    (degrees : ∀ b ∈ U, ∀ a ∈ F \ P,
      A * (((F \ P).filter fun c => UBound.dist c b Q + t ≤ Q.card).image
        (fun c => UPoint.read c Q)).card ≤
      B * ((U.filter fun c => Q.card < UBound.dist a c Q + t).image
        (fun c => UPoint.read c Q)).card) :
    A * (F \ P).card ≤ B * (P \ F).card := by
  classical
  apply ulam_projected_expansion ht Q tq F P ha closed
  intro X xs
  let Y := U.filter fun b => ∃ a ∈ X, Q.card < UBound.dist a b Q + t
  refine ⟨Y,(filter_subset _ _).trans up,fun b hb => (mem_filter.mp hb).2,?_⟩
  by_cases cover : U ⊆ Y
  · exact (Nat.mul_le_mul_left A (card_le_card (Finset.image_mono (fun a => UPoint.read a Q) xs))).trans
      (total.trans (Nat.mul_le_mul_left B (card_le_card (Finset.image_mono (fun a => UPoint.read a Q) cover))))
  obtain ⟨b,hb,nb⟩ := not_subset.mp cover
  rcases X.eq_empty_or_nonempty with empty|⟨a,ax⟩
  · simp [empty]
  have left : X ⊆ (F \ P).filter fun c => UBound.dist c b Q + t ≤ Q.card := by
    intro c hc
    exact mem_filter.mpr ⟨xs hc,le_of_not_gt fun bad => nb
      (mem_filter.mpr ⟨hb,c,hc,bad⟩)⟩
  have right : (U.filter fun c => Q.card < UBound.dist a c Q + t) ⊆ Y := by
    intro c hc
    obtain ⟨cu,bad⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨cu,a,ax,bad⟩
  exact (Nat.mul_le_mul_left A (card_le_card (Finset.image_mono (fun a => UPoint.read a Q) left))).trans
    ((degrees b hb a (xs ax)).trans (Nat.mul_le_mul_left B (card_le_card (Finset.image_mono (fun a => UPoint.read a Q) right))))
