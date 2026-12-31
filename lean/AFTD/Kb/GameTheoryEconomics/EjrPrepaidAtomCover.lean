import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrAtomBudget
import AFTD.Kb.GameTheoryEconomics.EjrBatchLedger
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidReduction
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrBatchUnion
import AFTD.Kb.GameTheoryEconomics.EjrBatchSample
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidStrip
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_prepaid_atom_cover

Topic: social_choice   Node: 97a5594cc547

Provenance: helper lemma. OP-22, IN-3649. Approval rankings, arXiv:2007.01795 Section 7.1 Question 2. Compare arXiv:2302.01989 Propositions 7–8 and arXiv:2612.35194 pages 2–3. Take a maximal disjoint family of active demands. Pay for the price rise q/(Lt) on their fresh voters. Each remaining active demand either meets a marked seed and has a witness or recovers its exact shortfall from the raised prices.

For t≥4 take a units per voter and n per quota. At prices (t−1)/t on fresh voters and one on seeds, write d(G) for t times the positive part of the fee shortfall against a quota. Call G active if d(G)>0. Write x(G) for the fresh mass. Let n,L be positive with q≤L and seeds D inside S. Suppose demands lie in S and have mass at least (t+1)n/t. On each active G assume (t−1)Ld(G)+2qx(G)≤Lx(G). If G meets another active H but avoids its seeds, assume q times the mass of the fresh intersection covers Ld(G). Allow H=G. Then a prepaid scheme exists.
-/

namespace EJRAtom
open Finset EJRPrepaid EJRStrip EJRThree EJRBatch
set_option maxHeartbeats 1800000
variable {n a t L q : ℕ} {S D G : Finset (Fin n)} {F B : Finset (Finset (Fin n))}

lemma pack (hn : 0<n) (ht : 4≤t)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a)) (D : Finset (Fin n)) :
    ∃ B ⊆ F, separate B ∧ (∀ G ∈ B, active D a t G) ∧
      ∀ G ∈ F, active D a t G → ∃ H ∈ B, ¬Disjoint G H := by
  classical
  let C := F.powerset.filter (fun B => separate B ∧ ∀ G ∈ B, active D a t G)
  have init : ∅ ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [separate]⟩
  obtain ⟨B,b,mx⟩ := exists_max_image C Finset.card ⟨_,init⟩
  obtain ⟨f,s,g⟩ := mem_filter.mp b
  have bf := mem_powerset.mp f
  refine ⟨B,bf,s,g,?_⟩
  intro G m ac
  by_contra! d
  have ne : G ∉ B := by
    intro w
    obtain ⟨i,e⟩ := card_pos.mp (Nat.pos_of_mul_pos_right (hn.trans
      (EJRBatch.large ht (h G m).2 ac)))
    have v := (mem_sdiff.mp e).1
    exact disjoint_left.mp (d G w) v v
  have add : insert G B ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset m bf),?_,?_⟩
    · intro H u J v a
      rcases mem_insert.mp u with u'|u' <;> rcases mem_insert.mp v with v'|v'
      · exact (a (u'.trans v'.symm)).elim
      · rw [u']; exact d _ v'
      · rw [v']; exact (d _ u').symm
      exact s _ u' _ v' a
    intro H u
    rcases mem_insert.mp u with rfl|u
    · exact ac
    exact g H u
  have z := mx _ add
  rw [card_insert_of_notMem ne] at z
  omega

end EJRAtom

open EJRAtom Finset EJRPrepaid EJRStrip EJRThree EJRBatch
set_option maxHeartbeats 1800000

theorem ejr_prepaid_atom_cover {n a t L q : ℕ} {S D : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} (hn : 0<n) (ht : 4≤t) (lp : 0<L) (ql : q≤L) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (pay : ∀ G ∈ F, active D a t G →
      (t-1)*L*unpaidMass D a t G + 2*q*(G \ D).card*a ≤ L*(G \ D).card*a)
    (atom : ∀ G ∈ F, active D a t G → ∀ H ∈ F, active D a t H →
      ¬Disjoint G H → Disjoint G (D ∩ H) → L*unpaidMass D a t G ≤ q*(G ∩ (H \ D)).card*a) :
    possible S D F a t := by
  obtain ⟨B,bf,s,g,mx⟩ := pack hn ht h D
  let M := copies B.toList (t-1)
  have high := fun G m => EJRBatch.large ht (h G (bf m)).2 (g G m)
  have sub := covered h bf
  have asp : afford S D a B := by
    apply (cost sub).mpr
    have y := sum_le_sum (s:=B) fun G m => (high G m).le
    simpa only [sum_const,smul_eq_mul,←sum_mul,(both s D).2] using y
  refine ⟨B,t*L,M,bill D B t L q,credit D B B t L q, Nat.mul_pos (by omega) lp,bf,asp,?_,?_,
    fun _ si => cash ht ql (Subset.refl B) si,
    ejr_atom_budget ht ql ds sub s (fun G m => pay G (bf m) (g G m)),?_⟩
  · intro G u
    exact bf (Finset.mem_toList.mp ((EJRThree.mem B.toList (t-1) G).mp u).2)
  · exact fun G u => (EJRThree.mem B.toList (t-1) G).mpr ⟨by omega,Finset.mem_toList.mpr u⟩
  intro G m cap
  by_contra! cheap
  have activeG := (miss ht (h G m).2 cheap).1
  obtain ⟨H,v,cross⟩ := mx G m activeG
  have fresh : Disjoint G (D ∩ H) := by
    refine disjoint_left.mpr ?_
    intro i gi hi
    have y := occ.mp (EJRBatch.trim v (mem_inter.mp hi).2)
    have b := cap i gi
    unfold M at b
    rw [initial,bonus,if_pos (mem_inter.mp hi).1,often] at b
    have := Nat.mul_le_mul_left (t-1) y
    omega
  have j := atom G m activeG H (bf v) (g H v) cross fresh
  have incl : G ∩ (H \ D) ⊆ G ∩ fv D B := by
    rw [zone_eq]
    exact inter_subset_inter Subset.rfl (sdiff_subset_sdiff (EJRBatch.trim v) Subset.rfl)
  have lo : t*n ≤ unpaidMass D a t G + ((t-1)*G.card*a+(D ∩ G).card*a) := by
    unfold unpaidMass; omega
  rw [fee] at cheap
  linarith only [Nat.mul_le_mul_left L lo,cheap,j,
    Nat.mul_le_mul_right a (Nat.mul_le_mul_left q (card_le_card incl))]
