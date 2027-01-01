import AFTD.Prelude
import AFTD.Kb.Tcs.AmplePairLift
import AFTD.Kb.Tcs.NotAmpleClassRepresentationFourAndUp
import AFTD.Kb.Tcs.IsAmpleClass

/-!
# ample_pair_compression

Topic: learning   Node: c04a5ca9e46d

Provenance: helper lemma. OP-4774, IN-3779. Split extension for the second alternative of arXiv:2612.41877, Question 5.2, after the representation obstruction in OP-4584. Reuses the projection bound from not_ample_class_representation_four_and_up. See experiments 98258 and 98284 on fixing projections.

For a finite ground set X and an ample Boolean class C, a table on a coordinate subset B assigns to each message S in a finite family M of subsets of B a Boolean word g(S) on X. It covers every realized query in B using a message contained in the query, separates every two messages on their union, and every two-coordinate restriction in B of every word obtained by freely varying the output on its message is realized by C. Take B=A. Suppose every S with S intersect A in M and all added coordinates variable and forming a shattered pair with every other member of S has size at most d. Then there is a decoder preserving g on the original messages on A and covering all realized queries on X by subsets of size at most d.
-/

namespace AmplePair
open Finset AmpleBlock
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X] {C : Finset (X → Bool)}
variable {A : Finset X} {M : Finset (Finset X)} {g : Finset X → X → Bool}

def Eligible (C : Finset (X → Bool)) (A : Finset X)
    (M : Finset (Finset X)) (S : Finset X) : Prop :=
  S ∩ A ∈ M ∧
    (∀ i ∈ S, i ∉ A → ∀ b : Bool, ∃ v ∈ C, v i = b) ∧
    (∀ i ∈ S, i ∉ A → ∀ j ∈ S, i ≠ j → Cross C i j)

lemma enlarge [Fintype X] (ha : is_ample_class C) (ht : Table C A M g) (Z : Finset X)
    (hz : ∀ i ∈ Z, i ∉ A ∧ ∀ b : Bool, ∃ v ∈ C, v i = b) :
    ∃ N f, Table C (A ∪ Z) N f ∧
      (∀ S ∈ N, Eligible C A M S) ∧ (∀ S ∈ M, S ∈ N ∧ ∀ i ∈ A, f S i = g S i) := by
  induction Z using Finset.induction_on with
  | empty =>
    rw [union_empty]
    refine ⟨M,g,ht,?_,fun S h => ⟨h,fun _ _ => rfl⟩⟩
    intro S hs
    exact ⟨by rwa [inter_eq_left.mpr (ht.sub _ hs)],
      fun _ hi h => (h (ht.sub _ hs hi)).elim,fun _ hi h => (h (ht.sub _ hs hi)).elim⟩
  | @insert x Z xz ih =>
    obtain ⟨xa,hv⟩ := hz x (mem_insert_self _ _)
    have xb : x ∉ A ∪ Z := fun h => (mem_union.mp h).elim xa xz
    obtain ⟨N,f,tf,el,old⟩ := ih (fun i hi => hz i (mem_insert_of_mem hi))
    obtain ⟨c,k,_,tk,hk⟩ := ample_pair_lift C ha _ _ _ tf x xb hv
    rw [union_insert]
    refine ⟨_,_,tk,?_,?_⟩
    · intro D hd
      rcases cases_new hd with hn | ⟨S,hs,ne,rfl⟩
      · exact el D hn
      obtain ⟨sm,act,pair⟩ := el S hs
      have se : insert x S ∩ A = S ∩ A := by
        ext i
        by_cases e : i = x
        · subst i
          simp [xa]
        simp [e]
      refine ⟨by rwa [se],?_,?_⟩
      · intro i hi ai
        rcases mem_insert.mp hi with rfl | im
        · exact hv
        exact act i im ai
      · intro i hi ai j hj ij
        rcases mem_insert.mp hi with rfl | im
        · exact ne.1 _ ((mem_insert.mp hj).resolve_left (Ne.symm ij))
        rcases mem_insert.mp hj with rfl | jm
        · intro b p
          obtain ⟨v,vm,vx,vi⟩ := ne.1 _ im p b
          exact ⟨v,vm,vi,vx⟩
        exact pair _ im ai _ jm ij
    · intro S h
      obtain ⟨sn,eq⟩ := old S h
      exact ⟨mem_union_left _ sn,fun i hi =>
        (hk S sn i (mem_union_left _ hi)).trans (eq i hi)⟩
end
end AmplePair

theorem ample_pair_compression {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset (X → Bool)) (ha : is_ample_class C)
    (A : Finset X) (M : Finset (Finset X)) (g : Finset X → X → Bool)
    (ht : AmplePair.Table C A M g) (d : ℕ)
    (hd : ∀ S, AmplePair.Eligible C A M S → S.card ≤ d) :
    ∃ ρ : Finset X → X → Bool, (∀ S ∈ M, ∀ i ∈ A, ρ S i = g S i) ∧
      ∀ v ∈ C, ∀ Y : Finset X, ∃ S : Finset X,
        S ⊆ Y ∧ S.card ≤ d ∧ ∀ i ∈ Y, ρ S i = v i := by
  classical
  obtain ⟨v₀,h₀⟩ := ha.1
  let Z := Finset.univ.filter fun i : X => i ∉ A ∧ ∀ b : Bool, ∃ v ∈ C, v i = b
  obtain ⟨N,f,hf,el,old⟩ := AmplePair.enlarge ha ht Z
    (fun _ hi => (Finset.mem_filter.mp hi).2)
  refine ⟨fun S i => if i ∈ A ∪ Z then f S i else v₀ i,?_,?_⟩
  · intro S hs i hi
    exact (if_pos (Finset.mem_union_left Z hi)).trans ((old S hs).2 i hi)
  · intro v hv Y
    obtain ⟨S,hs,sy,eq⟩ := hf.cov v hv (Y ∩ (A ∪ Z)) Finset.inter_subset_right
    refine ⟨S,sy.trans Finset.inter_subset_left,hd S (el S hs),?_⟩
    intro i hi
    dsimp only
    split
    · rename_i iz
      exact eq i (Finset.mem_inter.mpr ⟨hi,iz⟩)
    · rename_i iz
      by_contra ne
      apply iz
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun e => iz (Finset.mem_union_left _ e),?_⟩)
      intro b
      by_cases z : v i = b
      · exact ⟨v,hv,z⟩
      exact ⟨v₀,h₀,by revert ne z; cases v₀ i <;> cases v i <;> cases b <;> decide⟩
