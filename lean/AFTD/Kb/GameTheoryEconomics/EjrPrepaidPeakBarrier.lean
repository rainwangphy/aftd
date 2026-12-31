import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrArmsFrame
import AFTD.Kb.GameTheoryEconomics.EjrArmsPeak
import AFTD.Kb.GameTheoryEconomics.EjrArmsLimit
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidLargeIntersect
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidReduction
import AFTD.Kb.GameTheoryEconomics.EjrBatchPeak
import AFTD.Kb.GameTheoryEconomics.EjrArmsCounts
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidStrip
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrBatchUnion
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_prepaid_peak_barrier

Topic: social_choice   Node: 087757d0a283

Provenance: original. Related work: OP-22, IN-3649. Approval rankings, arXiv:2007.01795 Section 7.1 Question 2. Compare arXiv:2302.01989 Propositions 7–8 and arXiv:2612.35194 pages 2–3. The two demands in the unique peak overlap on fresh voters. This gives a scheme by the one-mark exchange proof, whereas the two auxiliary fees rule out repeating the peak. See experiments 95652 and 95654 and the four-demand argument in the campaign notes.

Let t be any natural number at least 11 and set n=3(t·t). There exist voter sets S,D in Fin n and families F,A of subsets of Fin n satisfying all the following conditions. D is contained in S. Every demand G in F is contained in S, has (t+1)n=|G|·(t·3), and has at most t·t+5 voters outside D. The family A has two members and satisfies EJRBatch.peak D F A 3 t 18, meaning it maximizes fresh union surplus among active families with seed degree at most one and fresh degree at most two, and has surplus 18. For every family Q and every natural X, EJRBatch.peak D F Q 3 t X implies Q=A, with no extra requirements on Q or X. Furthermore EJRStrip.possible S D F 3 t holds. For all P,L,M,c,r satisfying EJRPrepaid.scheme S D F P 3 t L M c r, the number EJRArms.marked A M of occurrences in the list M belonging to A, counted with repetitions, is strictly below 2(t−1).
-/

namespace EJRArms
open Finset EJRBatch EJRThree EJRPrepaid
set_option maxHeartbeats 1800000
variable {n t : ℕ}

variable {S D C Z : Finset (Fin n)} {F P : Finset (Finset (Fin n))}
variable {M : Blocks n} {c r : Fin n → ℕ} {L : ℕ}

lemma Frame.common (p : Frame n t) (eq : n=3*(t*t)) :
    ∀ G ∈ p.dem, n < (G \ p.D).card*3 → ∀ J ∈ p.dem,
      n < (J \ p.D).card*3 → ¬Disjoint J G := by
  have large (G : Finset (Fin n)) (g : G ∈ p.dem) (x : n<(G \ p.D).card*3) :
      G=p.H ∨ G=p.K := by
    simp only [Frame.dem,mem_insert,mem_singleton] at g
    rcases g with rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rw [(p.auxClaim (p.xh.trans p.hs) p.xc p.xd).2.2] at x
      omega
    rw [(p.auxClaim (p.yk.trans p.ks) p.yc p.yd).2.2] at x
    omega
  have both : ¬Disjoint p.H p.K := by
    intro d
    have c := card_union_of_disjoint (d.mono (show p.H \ p.D ⊆ p.H from sdiff_subset)
      (show p.K \ p.D ⊆ p.K from sdiff_subset))
    have a : (p.H \ p.D) ∪ (p.K \ p.D) = (p.H ∪ p.K) \ p.D := by
      ext
      simp only [mem_union,mem_sdiff]
      tauto
    rw [a,p.hf,p.kf,p.fresh] at c
    linarith only [c]
  obtain ⟨i,x,y⟩ := not_disjoint_iff.mp both
  intro G g u J j v
  rcases large G g u with rfl|rfl <;> rcases large J j v with rfl|rfl <;>
    exact not_disjoint_iff.mpr ⟨i,by assumption,by assumption⟩

end EJRArms
open EJRArms Finset EJRBatch EJRThree EJRPrepaid
set_option maxHeartbeats 1800000

theorem ejr_prepaid_peak_barrier {t : ℕ} (ht : 11≤t) :
    let n := 3*(t*t)
    ∃ (S D : Finset (Fin n)) (F A : Finset (Finset (Fin n))),
      D ⊆ S ∧
      (∀ G ∈ F, G ⊆ S ∧ (t+1)*n = G.card*(t*3) ∧ (G \ D).card≤t*t+5) ∧
      A.card=2 ∧ peak D F A 3 t 18 ∧ (∀ Q X, peak D F Q 3 t X → Q=A) ∧
      EJRStrip.possible S D F 3 t ∧
      ∀ P L M c r, scheme S D F P 3 t L M c r → marked A M < 2*(t-1) := by
  intro n
  obtain ⟨p⟩ := ejr_arms_frame ht
  obtain ⟨size,peak,only⟩ := ejr_arms_peak ht rfl p
  refine ⟨p.S,p.D,p.dem,{p.H,p.K},p.ds,size,p.pairCard,peak,only,?_,?_⟩
  · exact ejr_prepaid_large_intersect (by omega) p.ds
      (fun G g => ⟨(size G g).1,(size G g).2.1.le⟩) (p.common rfl)
  exact fun _ _ _ _ _ s => ejr_arms_limit ht rfl p s
