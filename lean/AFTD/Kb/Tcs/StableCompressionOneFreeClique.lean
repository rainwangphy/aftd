import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.StableCompressionPunctureSaturation
import AFTD.Kb.Tcs.StableCompressionPunctureBlocks
import AFTD.Kb.Tcs.StableCompressionPuncturesPerfectCode
import AFTD.Kb.Tcs.StableCompressionOneFreeDichotomy

/-!
# stable_compression_one_free_clique

Topic: learning   Node: c820c65ef9a5

Provenance: helper lemma. OP-3800, arXiv:2612.23478 Lemma 39 and Theorem 2 and arXiv:2612.21318 Proposition 2. If a class member wins all active directions then every neighbor has indegree zero. At such a neighbor the all-winning members form a regular tournament after dropping the diagonal. Counting gives 2p−1 of them and forces the last direction to win as well, a contradiction.

On 2p+1 axes with p≥2, exclude one axis. Suppose each missing word enters the class after any active flip. Assume saturated stable single deletions on active axes and a full certificate complement of size at least p+1 at every class member. At each member some active single deletion predicts that member and any two such directions jointly deleted predict it as well.
-/

open Finset StablePuncture
namespace OneFree
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] {f : X} {p : ℕ} {A : Learner X} {H : Set (Word X)}

lemma high_zero (hn : Fintype.card X=2*p+1) (hp : 2≤p) (a : Sat A f p)
    (w : Word X) (hw : Full A p w) (e : win A f w=axes f) {i : X} (hi : i∈axes f) :
    win A f (StablePuncture.flip i w)=∅ := by
  have c := ((stable_compression_one_free_dichotomy hn hp a w hw).2.mp e i hi).1
  have s : win A f (StablePuncture.flip i w) ⊆ (row A f w i).erase i := by
    intro j hj
    have mj := win_sub _ hj
    have ne : i≠j := by
      rintro rfl
      exact ((opp a w hi).mp hj) (by rwa [e])
    refine mem_erase.mpr ⟨ne.symm,?_⟩
    by_contra q
    have t : i∉row A f w j := fun g => q (join a w (by rw [e];exact mj) g).2
    have v : j∈win A f (StablePuncture.flip j (StablePuncture.flip i w)) := by
      apply both a _ hi mj ne
      · rw [commute w j i,across A w mj ne];exact q
      rw [across A w hi ne.symm];exact t
    exact ((opp a _ mj).mp v) hj
  have b := card_le_card s
  rw [card_erase_of_mem (self hi w),c] at b
  by_contra v
  have := nonzero a _ (nonempty_iff_ne_empty.mpr v)
  omega

lemma opposite_row (A : Learner X) (x : Word X) {i j : X} (hj : j∈axes f) (ne : i≠j) :
    j∈row A f (StablePuncture.flip i x) i ↔ j∉row A f (StablePuncture.flip j x) i := by
  simpa only [twice] using across A (StablePuncture.flip j x) hj ne

lemma tournament_card (B : Finset X) (R : X → Finset X) (ne : B.Nonempty)
    (s : ∀ i ∈ B, R i ⊆ B) (c : ∀ i ∈ B, (R i).card=p)
    (t : ∀ i ∈ B, ∀ j ∈ B, (if j∈R i then 1 else 0)+(if i∈R j then 1 else 0)
      =1+if i=j then 1 else 0) : 2*p=B.card+1 := by
  have q : (∑ i ∈ B, ∑ j ∈ B, if j∈R i then 1 else 0)=B.card*p := by
    apply sum_const_nat
    intro i hi
    rw [←card_filter,filter_mem_eq_inter,inter_eq_right.mpr (s i hi),c i hi]
  have u : (∑ i ∈ B, ∑ j ∈ B, if i∈R j then 1 else 0)=B.card*p := by
    rw [sum_comm];exact q
  have v : (∑ i ∈ B, ∑ j ∈ B, ((if j∈R i then 1 else 0)+(if i∈R j then 1 else 0)))=
      B.card*(B.card+1) := by
    apply sum_const_nat
    intro i hi
    rw [sum_congr rfl (t i hi),sum_add_distrib]
    simp [hi]
  simp_rw [sum_add_distrib] at v
  rw [q,u] at v
  apply Nat.eq_of_mul_eq_mul_left (card_pos.mpr ne)
  rw [←v];ring

lemma no_high (hn : Fintype.card X=2*p+1) (hp : 2≤p) (a : Sat A f p)
    (h : Complete H f) (g : ∀ w ∈ H, Full A p w) (w : Word X) (hw : w ∈ H) :
    win A f w ≠ axes f := by
  intro e
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (axes f).card by rw [size_axes hn];omega)
  let x := StablePuncture.flip k w
  have empty : win A f x=∅ := high_zero hn hp a w (g w hw) e hk
  have missingX : x∉H := by
    intro m
    exact (stable_compression_one_free_dichotomy hn hp a x (g x m)).1.ne_empty empty
  have full (i : X) (hi : i∈axes f) : Full A p (StablePuncture.flip i x) :=
    g _ (h x i hi missingX)
  let B := (axes f).filter fun i => win A f (StablePuncture.flip i x)=axes f
  let R := fun i => row A f (StablePuncture.flip i x) i
  have non : B.Nonempty := ⟨k,mem_filter.mpr ⟨hk,by simpa [x] using e⟩⟩
  have act : B ⊆ axes f := filter_subset _ _
  have all (i : X) (hi : i ∈ B) : win A f (StablePuncture.flip i x)=axes f := (mem_filter.mp hi).2
  have sees (j : X) (hj : j∈axes f) : j ∈ win A f (StablePuncture.flip j x) :=
    (opp a x hj).mpr (by simp [empty])
  have more (i : X) (hi : i∈B) (j : X) (hj : j∈axes f) : i ∈ win A f (StablePuncture.flip j x) := by
    have t := high_zero hn hp a (StablePuncture.flip i x) (full i (act hi)) (all i hi) hj
    rw [commute x j i] at t
    by_contra m
    have v := (opp a _ (act hi)).mpr m
    rw [t] at v
    exact notMem_empty _ v
  have closed (i : X) (hi : i∈B) : R i ⊆ B := by
    intro j hj
    have z := ((mem_row _ _ _ _ _).mp hj).1
    by_cases ne : i=j
    · rwa [←ne]
    apply mem_filter.mpr
    refine ⟨z,?_⟩
    rcases dichotomy hn hp a _ (full j z) with ⟨_,s⟩|⟨v,_⟩
    · exact False.elim (((opposite_row A x z ne).mp hj) (s i (more i hi j z) j (sees j z)))
    exact v
  have c (i : X) (hi : i ∈ B) : (R i).card=p :=
    ((stable_compression_one_free_dichotomy hn hp a _ (full i (act hi))).2.mp (all i hi) i (act hi)).1
  have size : 2*p=B.card+1 := by
    refine tournament_card B R non closed c ?_
    intro i hi j hj
    by_cases ne : i=j
    · subst j
      have r : i∈R i := self (act hi) _
      simp [r]
    have z : j∈R i ↔ i∉R j := by
      rw [show j∈R i ↔ j∉row A f (StablePuncture.flip j x) i from opposite_row A x (act hj) ne]
      exact not_congr ⟨fun m => (join a _ (more i hi j (act hj)) m).2,
        fun m => (join a _ (sees j (act hj)) m).2⟩
    by_cases v : i∈R j <;> simp [z,v,ne]
  have miss : ¬axes f ⊆ B := by
    intro inc
    have := card_le_card inc
    rw [size_axes hn] at this
    omega
  obtain ⟨j,hj,nj⟩ := not_subset.mp miss
  have z : insert j B ⊆ win A f (StablePuncture.flip j x) :=
    insert_subset (sees j hj) (fun i hi => more i hi j hj)
  have q := card_le_card z
  rw [card_insert_of_notMem nj,←size] at q
  exact nj (mem_filter.mpr ⟨hj,eq_of_subset_of_card_le (win_sub _) (by rwa [size_axes hn])⟩)
end
end OneFree

open StablePuncture OneFree in

theorem stable_compression_one_free_clique {X : Type*} [Fintype X] {p : ℕ}
    (hn : Fintype.card X=2*p+1) (hp : 2≤p) {f : X} {A : Learner X} (a : Sat A f p)
    {H : Set (Word X)} (h : Complete H f) (g : ∀ w ∈ H, Full A p w) (w : Word X) (hw : w ∈ H) :
    (win A f w).Nonempty ∧ ∀ i ∈ win A f w, ∀ j ∈ win A f w, onPair A w i j=w := by
  rcases dichotomy hn hp a _ (g w hw) with ⟨ne,r⟩|⟨e,_⟩
  · exact ⟨ne,fun i hi j hj => owned a w hi (r i hi j hj)⟩
  exact False.elim (no_high hn hp a h g w hw e)
