import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneBinary
import AFTD.Kb.GameTheoryEconomics.BalancedDeletionPacketObstruction

/-!
# balanced_ef_one_one_of_sorted_degrees

Topic: fair_division   Node: a15c74cbe0c1

Provenance: helper lemma. IN-3145, OP-3985, Balanced Fair Division, arXiv:2612.29275, Theorems 2 and 3, §7, Appendix B. The paper gives balanced EF[1,1] for identical valuations and for prime-power populations. This tests matching leftover items to cores, as detailed in the campaign note packets.md.

Suppose some complete balanced allocation has a core of size at most k in each slot, obtained by deleting at most one item. The packet is the deleted part. Each core can use packets of the same size as its own if every observer can remove at most one item from the resulting slot to leave a set of size at most k worth no more than their core. Suppose every nonempty set of cores with the same packet size contains a core with at least as many usable packets as the size of the set. Then balanced EF[1,1] holds.
-/

open Finset BDel Port3145
namespace Port3145
variable {n m : ℕ}

noncomputable def safe (k : ℕ) (v : Profile n m) (a : Frame n m) (i : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter fun d => (extra a d).card = (extra a i).card ∧ accept k v a (slot a i d)

lemma safe_mem {k : ℕ} {v : Profile n m} {a : Frame n m} {i d : Fin n} :
    d ∈ safe k v a i ↔ (extra a d).card = (extra a i).card ∧ accept k v a (slot a i d) := by
  classical
  simp [safe]

def sortedDegrees (k : ℕ) (v : Profile n m) (a : Frame n m) :=
  ∀ S : Finset (Fin n), S.Nonempty →
    (∀ i ∈ S, ∀ j ∈ S, (extra a i).card = (extra a j).card) →
      ∃ i ∈ S, S.card ≤ (safe k v a i).card

lemma assign {k : ℕ} {v : Profile n m} {a : Frame n m} (ha : ok k a)
    (hs : sortedDegrees k v a) :
    ∃ b, ok k b ∧ ∀ i, i ∈ kept k v b := by
  classical
  have hall (S : Finset (Fin n)) : S.card ≤ (S.biUnion (safe k v a)).card := by
    let T (r : ℕ) := S.filter fun i => (extra a i).card = r
    let U (r : ℕ) := (T r).biUnion (safe k v a)
    have bound (r : ℕ) : (T r).card ≤ (U r).card := by
      by_cases e : (T r).Nonempty
      · obtain ⟨i,hi,le⟩ := hs _ e (fun i h j g =>
          (mem_filter.mp h).2.trans (mem_filter.mp g).2.symm)
        exact le.trans (card_le_card (show safe k v a i ⊆ U r from
          fun d hd => mem_biUnion.mpr ⟨i,hi,hd⟩))
      simp [not_nonempty_iff_eq_empty.mp e]
    have sz (r : ℕ) (d) (h : d ∈ U r) : (extra a d).card = r := by
      obtain ⟨i,hi,hd⟩ := mem_biUnion.mp h
      exact (safe_mem.mp hd).1.trans (mem_filter.mp hi).2
    have dis : Disjoint (U 0) (U 1) := disjoint_left.mpr fun d h g =>
      Nat.zero_ne_one ((sz 0 d h).symm.trans (sz 1 d g))
    have sub : S ⊆ T 0 ∪ T 1 := by
      intro i hi
      have s : (extra a i).card ≤ 1 := (ha.2 i).1.2
      simp only [T,mem_union,mem_filter,hi,true_and]
      omega
    have cover : U 0 ∪ U 1 ⊆ S.biUnion (safe k v a) := by
      intro d hd
      rcases mem_union.mp hd with h|h <;>
        obtain ⟨i,hi,hd⟩ := mem_biUnion.mp h <;>
        exact mem_biUnion.mpr ⟨i,(mem_filter.mp hi).1,hd⟩
    calc
      _ ≤ _ := card_le_card sub
      _ ≤ _ := card_union_le _ _
      _ ≤ _ := Nat.add_le_add (bound 0) (bound 1)
      _ = _ := (card_union_of_disjoint dis).symm
      _ ≤ _ := card_le_card cover
  obtain ⟨g,inj,hg⟩ := (all_card_le_biUnion_card_iff_exists_injective (safe k v a)).mp hall
  let p : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj)
  obtain ⟨b,hb,e,cells⟩ := move ha p (fun i => (safe_mem.mp (hg i)).1)
  refine ⟨b,hb,fun i => ?_⟩
  rw [keeps,cells]
  exact raise a b k v (by simp [e]) (safe_mem.mp (hg i)).2

end Port3145

theorem balanced_ef_one_one_of_sorted_degrees {n m k : ℕ} (v : Profile n m)
    (h : ∃ a : Frame n m, ok k a ∧ sortedDegrees k v a) :
    ∃ σ : Fin m → Fin n,
      (∀ i j : Fin n, (bundle_of σ i).card ≤ (bundle_of σ j).card + 1) ∧
      ∀ i j : Fin n, ∃ X ⊆ bundle_of σ i, ∃ Y ⊆ bundle_of σ j,
        X.card ≤ 1 ∧ Y.card ≤ 1 ∧
        v i (bundle_of σ j \ Y) ≤ v i (bundle_of σ i \ X) := by
  obtain ⟨_,ha,hs⟩ := h
  obtain ⟨b,hb,all⟩ := assign ha hs
  refine ⟨b.1,hb.1,fun i j => ?_⟩
  obtain ⟨Y,hy,_,le⟩ := keeps.mp (all j) i
  have hi := (hb.2 i).1
  refine ⟨_,sdiff_subset,_,sdiff_subset,hi.2,hy.2,?_⟩
  rw [Finset.sdiff_sdiff_eq_self hi.1,Finset.sdiff_sdiff_eq_self hy.1]
  exact le
