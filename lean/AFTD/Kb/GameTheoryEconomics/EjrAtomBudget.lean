import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrBatchLedger
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrBatchUnion
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrBatchSample
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_atom_budget

Topic: social_choice   Node: ab5f6f9abbe6

Provenance: helper lemma. OP-22, IN-3649. Approval rankings, arXiv:2007.01795 Section 7.1 Question 2. Compare arXiv:2302.01989 Propositions 7–8 and arXiv:2612.35194 pages 2–3. Keep the exact shortfall in the batch ledger. Sum the mark budget using additivity on disjoint unions, with fresh masses charged separately.

For t≥4 take a units per voter and n per quota. At prices (t−1)/t on fresh voters and one on seeds, write d(G) for t times the positive part of the fee shortfall against a quota. Call G active if d(G)>0. Write x(G) for the fresh mass. Given disjoint marks B inside S, seeds D in S and natural q≤L, assume (t−1)Ld(G)+2qx(G)≤Lx(G) on each mark. Buying t−1 copies of each mark with every mark promoted, the balances of the batch ledger at scale tL cover the purchase and seed costs.
-/

namespace EJRAtom
open Finset EJRPrepaid EJRStrip EJRThree EJRBatch
set_option maxHeartbeats 1800000
variable {n a t L q : ℕ} {S D G : Finset (Fin n)} {F B : Finset (Finset (Fin n))}

def unpaidMass (D : Finset (Fin n)) (a t : ℕ) (G : Finset (Fin n)) :=
  t*n-((t-1)*G.card*a+(D ∩ G).card*a)

def separate (B : Finset (Finset (Fin n))) :=
  ∀ G ∈ B, ∀ H ∈ B, G ≠ H → Disjoint G H

lemma onePrice (ht : 4≤t) (ql : q≤L)
    (pay : (t-1)*L*unpaidMass D a t G + 2*q*(G \ D).card*a ≤ L*(G \ D).card*a) :
    t*L*(t-1)*n+((t-1)*L+q)*(G \ D).card*a ≤
    t*L*(t-1)*G.card*a+(L-q)*(G \ D).card*a := by
  have b : t*n ≤ unpaidMass D a t G+((t-1)*G.card*a+(D ∩ G).card*a) := by
    unfold unpaidMass; omega
  have e := card_sdiff_add_card_inter G D
  rw [inter_comm] at e
  linarith only [Nat.mul_le_mul_left ((t-1)*L) b,pay,
    congrArg (fun k => k*(G \ D).card*a) (Nat.sub_add_cancel ql),
    congrArg (fun k => (t-1)*L*k*a) e,
    congrArg (fun k => (t-1)*L*k*G.card*a) (Nat.sub_add_cancel (show 1≤t by omega))]

lemma both (single : EJRAtom.separate B) (D : Finset (Fin n)) :
    (∑ G ∈ B, G.card) = (zone B).card ∧
    (∑ G ∈ B, (G \ D).card) = (fv D B).card := by
  have id : fv D B = B.biUnion fun G => G \ D := by
    rw [zone_eq]
    ext
    simp only [mem_sdiff,here,mem_biUnion]
    aesop
  constructor
  · unfold zone
    rw [card_biUnion]
    · rfl
    exact single
  rw [id,card_biUnion]
  intro G g H h ne
  exact (single G g H h ne).mono sdiff_subset sdiff_subset

end EJRAtom

open EJRAtom Finset EJRPrepaid EJRStrip EJRThree EJRBatch
set_option maxHeartbeats 1800000

theorem ejr_atom_budget {n a t L q : ℕ} {S D : Finset (Fin n)}
    {B : Finset (Finset (Fin n))} (ht : 4≤t) (ql : q≤L) (ds : D ⊆ S)
    (sub : zone B ⊆ S) (single : EJRAtom.separate B)
    (pay : ∀ G ∈ B, (t-1)*L*unpaidMass D a t G + 2*q*(G \ D).card*a ≤ L*(G \ D).card*a) :
    t*L*((copies B.toList (t-1)).length*n+(D.card+S.card)*a) ≤
      (∑ i ∈ S, credit D B B t L q i)*a := by
  have localSum : (∑ i ∈ S, (t*L*(1+jr D i+(t-1)*jr (zone B) i)+(L-q)*jr (fv D B) i)) ≤
      (∑ i ∈ S, credit D B B t L q i) + ∑ i ∈ S, ((t-1)*L+q)*jr (fv D B) i := by
    rw [← sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold credit; omega)
  have bs : fv D B ⊆ S := by rw [zone_eq]; exact sdiff_subset.trans sub
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,mul_one,sumJ ds,sumJ sub,
    sumJ bs] at localSum
  have s := sum_le_sum (s:=B) (fun G g => onePrice ht ql (pay G g))
  simp only [sum_add_distrib,← sum_mul,← mul_sum,sum_const,smul_eq_mul,(both single D).1,
    (both single D).2] at s
  have len : (copies B.toList (t-1)).length=(t-1)*B.card := by simp [long]
  rw [len]
  linarith only [Nat.mul_le_mul_right a localSum,s]
