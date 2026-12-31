import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrBatchLedger
import AFTD.Kb.GameTheoryEconomics.EjrBatchSample
import AFTD.Kb.GameTheoryEconomics.EjrBatchUnion
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidStrip

/-!
# ejr_batch_peak

Topic: social_choice   Node: 231a878b277a

Provenance: helper lemma. OP-22, IN-3649. Multiple prefixes in the prepaid approach to two sizes, arXiv:2007.01795 Section 7.1 Question 2. See experiments 95620 and 95628. Apply the budget test first to the empty family to get an active singleton. Maximize slack among eligible subfamilies. An additional active demand respecting the degrees must have fresh overlap at least its own excess.

Take n voters, seed set D inside S and integral t≥4. Measure mass as a times the number of voters and charge n per purchase. Demands in F lie in S and have mass at least (t+1)n/t. An active demand pays less than n at price one on seeds and (t−1)/t elsewhere. S(B) sums positive parts of fresh demand masses minus n. W(B) counts fresh mass with multiplicity beyond one. An eligible family consists of active demands with seed degree at most one and fresh degree at most two. Its slack is S(B)−W(B), the fresh union mass minus n times the demand count. If no prepaid scheme exists then some nonempty eligible family A maximizes slack and has strictly positive slack X.
-/

namespace EJRBatch
open Finset EJRPrepaid EJRStrip EJRThree
set_option maxHeartbeats 1800000
variable {n a t : ℕ} {S D G : Finset (Fin n)} {F A B P Q : Finset (Finset (Fin n))}


variable {X : ℕ}

def eligible (D : Finset (Fin n)) (F B : Finset (Finset (Fin n))) (a t : ℕ) :=
  (∀ G ∈ B, G ∈ F ∧ active D a t G) ∧ thin D B ∧ twice D B

lemma narrow (el : eligible D F B a t) (sub : Q ⊆ B) : eligible D F Q a t := by
  refine ⟨fun G g => el.1 G (sub g),tin el.2.1 sub,?_⟩
  exact fun i d => (card_le_card (filter_subset_filter _ sub)).trans (el.2.2 i d)

lemma joinTwice (tw : twice D B) (low : ∀ i ∈ G, (B.filter fun H => i ∈ H).card ≤ 1) :
    twice D (insert G B) := by
  intro i d
  by_cases g : i ∈ G
  · rw [filter_insert,if_pos g]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right (low i g) _)
  rw [filter_insert,if_neg g]
  exact tw i d

lemma elsx (ht : 4≤t) (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (el : eligible D F B a t) :
    B.card*n + surplus D B a = (fv D B).card*a + ovr D B a :=
  sx fun G g => large ht (h G (el.1 G g).1).2 (el.1 G g).2

def peak (D : Finset (Fin n)) (F A : Finset (Finset (Fin n))) (a t X : ℕ) :=
  eligible D F A a t ∧ A.card*n+X=(fv D A).card*a ∧
    ∀ Q, eligible D F Q a t → surplus D Q a ≤ ovr D Q a + X

lemma ins (ht : 4≤t) (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (p : peak D F A a t X) (g : G ∈ F) (ac : active D a t G) (d : Disjoint G (D ∩ zone A))
    (l : ∀ i ∈ G, (A.filter fun H => i ∈ H).card ≤ 1) :
    (G \ D).card*a ≤ n+(G ∩ fv D A).card*a := by
  by_cases m : G ∈ A
  · have sub : G \ D ⊆ G ∩ fv D A := by
      rw [zone_eq]
      intro i x
      obtain ⟨z,y⟩ := mem_sdiff.mp x
      exact mem_inter.mpr ⟨z,mem_sdiff.mpr ⟨EJRBatch.trim m z,y⟩⟩
    exact (Nat.mul_le_mul_right a (card_le_card sub)).trans (Nat.le_add_left _ _)
  have el : eligible D F (insert G A) a t := by
    refine ⟨?_,addthin p.1.2.1 d,joinTwice p.1.2.2 l⟩
    intro H j
    rcases mem_insert.mp j with rfl|j
    · exact ⟨g,ac⟩
    exact p.1.1 H j
  have z := p.2.2 _ el
  have y := elsx ht h p.1
  have e := p.2.1
  rw [ov_add m,show surplus D (insert G A) a = (G \ D).card*a-n+surplus D A a
      by rw [surplus,sum_insert m]; rfl] at z
  omega
end EJRBatch
open EJRBatch Finset EJRPrepaid EJRStrip EJRThree
set_option maxHeartbeats 1800000

theorem ejr_batch_peak {n a t : ℕ} {S D : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} (ht : 4≤t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (fail : ¬possible S D F a t) :
    ∃ A X, 0<A.card ∧ 0<X ∧ peak D F A a t X := by
  classical
  have empty : thin D ∅ := by simp [thin]
  obtain ⟨G,g,u,_⟩ := ejr_batch_ledger (L:=1) (q:=1) (A:=∅) (B:=∅) ht ds h
    (by decide) le_rfl Subset.rfl (empty_subset _) empty (by simp)
    (by simp) (by simp [ovr,surplus]) fail
  let C := F.powerset.filter (fun B => eligible D F B a t)
  have eq (B : Finset (Finset (Fin n))) : B ∈ C ↔ eligible D F B a t := by
    simp only [C,mem_filter,mem_powerset]
    exact ⟨And.right,fun e => ⟨fun H j => (e.1 H j).1,e⟩⟩
  have m : {G} ∈ C := by
    rw [eq]
    refine ⟨by simpa using And.intro g u,by simp [thin],?_⟩
    intro i _
    exact (card_le_card (filter_subset _ _)).trans (by simp)
  let score := fun B => (fv D B).card*a-B.card*n
  obtain ⟨A,j,top⟩ := exists_max_image C score ⟨_,m⟩
  have x : 0 < score {G} := by simpa [score,fv] using large ht (h G g).2 u
  have pos := x.trans_le (top _ m)
  have z : 0<A.card := by
    by_contra! r
    rw [card_eq_zero.mp (by omega : A.card=0)] at pos
    simp [score,fv] at pos
  refine ⟨A,score A,z,pos,(eq A).mp j,?_,?_⟩
  · unfold score at pos ⊢
    omega
  intro Q el
  have le := top Q ((eq Q).mpr el)
  have e := elsx ht h el
  dsimp only [score] at le ⊢
  omega
