import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrBatchSample
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidStrip
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_batch_union

Topic: social_choice   Node: f2475e02afe9

Provenance: helper lemma. OP-22, IN-3649. Multiple prefixes in the prepaid approach to two sizes, arXiv:2007.01795 Section 7.1 Question 2. See experiments 95620 and 95628. Sum the individual size bounds. Repeated contacts occur only on fresh voters. Relate union size to promotion cost and record the change in W upon insertion.

Take n voters, seed set D inside S and integral t≥4. Measure mass as a times the number of voters and charge n per purchase. Demands in F lie in S and have mass at least (t+1)n/t. An active demand pays less than n at price one on seeds and (t−1)/t elsewhere. S(B) sums positive parts of fresh demand masses minus n. W(B) counts fresh mass with multiplicity beyond one. For any subfamily B with seed degree at most one, t times the sum of its union mass and W(B) is at least (t+1)n times its cardinality.
-/

namespace EJRBatch
open Finset EJRPrepaid EJRStrip EJRThree
set_option maxHeartbeats 1800000
variable {n a t : ℕ} {S D G : Finset (Fin n)} {F A B P Q : Finset (Finset (Fin n))}

def thin (D : Finset (Fin n)) (B : Finset (Finset (Fin n))) :=
  ∀ i ∈ D, ∀ H ∈ B, i ∈ H → ∀ J ∈ B, i ∈ J → H=J

def active (D : Finset (Fin n)) (a t : ℕ) (G : Finset (Fin n)) :=
  (t-1)*G.card*a + (D ∩ G).card*a < t*n

def zone (B : Finset (Finset (Fin n))) := B.biUnion id

lemma here {i : Fin n} : i ∈ zone B ↔ ∃ G ∈ B, i ∈ G := by
  simp [zone]

lemma extend (B : Finset (Finset (Fin n))) (G : Finset (Fin n)) :
    zone (insert G B) = G ∪ zone B := by simp [zone]

lemma bigger (sub : A ⊆ B) : zone A ⊆ zone B := by
  intro i x
  obtain ⟨G,g,m⟩ := here.mp x
  exact here.mpr ⟨G,sub g,m⟩

lemma covered (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a)) (f : B ⊆ F) :
    zone B ⊆ S := by
  intro i x
  obtain ⟨G,g,m⟩ := here.mp x
  exact (h G (f g)).1 m

lemma zone_eq (D : Finset (Fin n)) (B : Finset (Finset (Fin n))) :
    fv D B = zone B \ D := by
  ext i
  simp only [fv,mem_biUnion,mem_sdiff,here]
  exact ⟨fun ⟨G,g,x,y⟩ => ⟨⟨G,g,x⟩,y⟩,fun ⟨⟨G,g,x⟩,y⟩ => ⟨G,g,x,y⟩⟩

lemma tin (s : thin D B) (ab : A ⊆ B) : thin D A :=
  fun i d H g x J j => s i d H (ab g) x J (ab j)

lemma addthin (s : thin D B) (u : Disjoint G (D ∩ zone B)) : thin D (insert G B) := by
  intro i d H g x J j y
  rcases mem_insert.mp g with rfl|g1 <;> rcases mem_insert.mp j with rfl|j1
  · rfl
  · exact (disjoint_left.mp u x (mem_inter.mpr ⟨d,here.mpr ⟨_,j1,y⟩⟩)).elim
  · exact (disjoint_left.mp u y (mem_inter.mpr ⟨d,here.mpr ⟨_,g1,x⟩⟩)).elim
  exact s i d H g1 x J j1 y

lemma trim (g : G ∈ B) : G ⊆ zone B :=
  fun _ m => here.mpr ⟨G,g,m⟩

lemma cost (hs : zone B ⊆ S) : afford S D a B ↔ B.card*n ≤ (fv D B).card*a := by
  have sub : fv D B ⊆ S \ D := by rw [zone_eq]; exact sdiff_subset_sdiff hs Subset.rfl
  have eq : rest S D B = (S \ D) \ fv D B := by
    rw [zone_eq]
    ext i
    simp only [rest,zone,mem_sdiff]
    tauto
  have e := congrArg (· * a) (card_sdiff_add_card_eq_card sub)
  rw [add_mul] at e
  unfold afford
  rw [eq]
  omega

lemma ov_id (D : Finset (Fin n)) (B : Finset (Finset (Fin n))) (a : ℕ) :
    (fv D B).card*a + ovr D B a = ∑ G ∈ B, (G \ D).card*a := by
  have le : (fv D B).card*a ≤ ∑ G ∈ B, (G \ D).card*a := by
    rw [← sum_mul]
    exact Nat.mul_le_mul_right a card_biUnion_le
  exact Nat.add_sub_of_le le

lemma ov_add (g : G ∉ B) :
    ovr D (insert G B) a = ovr D B a + (G ∩ fv D B).card*a := by
  have e := ov_id D (insert G B) a
  rw [sum_insert g,← ov_id] at e
  have add : fv D (insert G B) = (G \ D) ∪ fv D B := by simp [fv]
  rw [add] at e
  have both : (G \ D) ∩ fv D B = G ∩ fv D B := by
    rw [zone_eq]
    ext i
    simp only [mem_sdiff,mem_inter];tauto
  have v := congrArg (· * a) (card_union_add_card_inter (G \ D) (fv D B))
  rw [both,add_mul,add_mul] at v
  omega

lemma ov_mono (sub : A ⊆ B) : ovr D A a ≤ ovr D B a := by
  induction B using Finset.induction_on generalizing A with
  | empty =>
    rw [subset_empty.mp sub]
  | @insert G B g ih =>
    by_cases x : G ∈ A
    · have sub' : A.erase G ⊆ B := by
        intro H h
        exact (mem_insert.mp (sub (mem_erase.mp h).2)).resolve_left (mem_erase.mp h).1
      have v := ov_add (D:=D) (a:=a) (notMem_erase G A)
      rw [insert_erase x] at v
      rw [v,ov_add g]
      apply Nat.add_le_add (ih sub')
      apply Nat.mul_le_mul_right
      apply card_le_card
      rw [zone_eq,zone_eq]
      intro i h
      obtain ⟨m,u⟩ := mem_inter.mp h
      exact mem_inter.mpr ⟨m,sdiff_subset_sdiff (bigger sub') Subset.rfl u⟩
    have small : A ⊆ B := by
      intro H h
      exact (mem_insert.mp (sub h)).resolve_left (fun z => x (z ▸ h))
    rw [ov_add g]
    exact (ih small).trans (Nat.le_add_right _ _)

lemma large (ht : 4≤t) (size : (t+1)*n ≤ G.card*(t*a)) (g : active D a t G) :
    n < (G \ D).card*a := by
  have e := card_sdiff_add_card_inter G D
  rw [inter_comm] at e
  unfold active at g
  linarith only [size,g,congrArg (· * a) e,
    congrArg (fun k => k*G.card*a) (Nat.sub_add_cancel (show 1≤t by omega))]

lemma sx (big : ∀ G ∈ B, n < (G \ D).card*a) :
    B.card*n + surplus D B a = (fv D B).card*a + ovr D B a := by
  rw [ov_id]
  have e : B.card*n = ∑ _G ∈ B, n := by simp
  rw [e,surplus,← sum_add_distrib]
  exact sum_congr rfl (fun G g => Nat.add_sub_of_le (big G g).le)

lemma seedeq (s : thin D B) : ∑ G ∈ B, (G ∩ D).card = (zone B ∩ D).card := by
  have e : zone B ∩ D = B.biUnion (fun G => G ∩ D) := by
    ext i
    simp only [mem_inter,here,mem_biUnion]
    exact ⟨fun ⟨⟨G,g,x⟩,d⟩ => ⟨G,g,x,d⟩,fun ⟨G,g,x,d⟩ => ⟨⟨G,g,x⟩,d⟩⟩
  rw [e,card_biUnion]
  intro H h J j neq
  exact disjoint_left.mpr fun i x y =>
    neq (s i (mem_inter.mp x).2 H h (mem_inter.mp x).1 J j (mem_inter.mp y).1)

end EJRBatch
open EJRBatch Finset EJRPrepaid EJRStrip EJRThree
set_option maxHeartbeats 1800000

theorem ejr_batch_union {n a t : ℕ} {S D : Finset (Fin n)}
    {F B : Finset (Finset (Fin n))} (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (f : B ⊆ F) (s : thin D B) :
    (t+1)*n*B.card ≤ t*((zone B).card*a + ovr D B a) := by
  have v : (∑ G ∈ B, G.card*a) = (zone B).card*a + ovr D B a := by
    have e (G : Finset (Fin n)) : G.card*a = (G \ D).card*a + (G ∩ D).card*a := by
      rw [← add_mul,card_sdiff_add_card_inter]
    rw [sum_congr (s₁:=B) rfl (fun G _ => e G), sum_add_distrib,← ov_id]
    rw [← sum_mul, seedeq s]
    rw [zone_eq]
    linarith only [congrArg (· * a) (card_sdiff_add_card_inter (zone B) D)]
  have y := sum_le_sum (s:=B) (fun G g => (h G (f g)).2)
  rw [sum_const,smul_eq_mul,← sum_mul] at y
  rw [← sum_mul] at v
  linarith only [y,congrArg (t * ·) v]
