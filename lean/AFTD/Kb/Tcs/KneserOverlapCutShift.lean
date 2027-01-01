import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapCutCompress
import AFTD.Kb.Tcs.KneserOverlapCutTrace
import AFTD.Kb.Tcs.KneserShiftPotential
import AFTD.Kb.Tcs.KneserShiftUniform
import AFTD.Kb.Tcs.KneserShiftDisjoint
import AFTD.Kb.Tcs.KneserShiftIntersecting
import AFTD.Kb.Tcs.KneserShiftCompressMove

/-!
# kneser_overlap_cut_shift

Topic: combinatorics   Node: 5ca0387f9bad

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

Take k positive, s natural, and three families H,X,Z of k-sets on the first 2k+s natural numbers. Suppose H is intersecting and disjoint as a family from each of X and Z, and X and Z cross-intersect. There are three families R,P,Q of the same respective sizes retaining the two disjointness conditions such that the traces of R on the first 2k−1 points intersect and the traces of P and Q on the last 2k−1 points cross-intersect.
-/

open Finset in
theorem kneser_overlap_cut_shift {k s : ℕ} (hk : 0 < k)
    (H X Z : Finset (Finset ℕ))
    (uh : H ⊆ (range (2*k+s)).powersetCard k)
    (ux : X ⊆ (range (2*k+s)).powersetCard k)
    (uz : Z ⊆ (range (2*k+s)).powersetCard k)
    (hx : Disjoint H X) (hz : Disjoint H Z)
    (int : ∀ A ∈ H, ∀ B ∈ H, ¬Disjoint A B)
    (cross : ∀ A ∈ X, ∀ B ∈ Z, ¬Disjoint A B) :
    let L := range (2*k-1)
    let W := range (2*k+s) \ range (s+1)
    let K := (range (2*k+s)).powersetCard k
    ∃ R P Q : Finset (Finset ℕ),
      R ⊆ K ∧ P ⊆ K ∧ Q ⊆ K ∧ R.card = H.card ∧ P.card = X.card ∧ Q.card = Z.card ∧
      Disjoint R P ∧ Disjoint R Q ∧
      (∀ A ∈ R, ∀ B ∈ R, ¬Disjoint (A ∩ L) (B ∩ L)) ∧
      (∀ A ∈ P, ∀ B ∈ Q, ¬Disjoint (A ∩ W) (B ∩ W)) := by
  classical
  intro L W K
  let N := 2*k+s
  let ok (R P Q : Finset (Finset ℕ)) : Prop :=
    R ⊆ K ∧ P ⊆ K ∧ Q ⊆ K ∧ R.card = H.card ∧ P.card = X.card ∧ Q.card = Z.card ∧
    Disjoint R P ∧ Disjoint R Q ∧
    Set.Intersecting (↑R : Set (Finset ℕ)) ∧ (∀ A ∈ P, ∀ B ∈ Q, ¬Disjoint A B)
  let wt (R P Q : Finset (Finset ℕ)) :=
    (∑ A ∈ R, ∑ i ∈ A, i) + (∑ A ∈ P, ∑ i ∈ A, (N-i)) + (∑ A ∈ Q, ∑ i ∈ A, (N-i))
  have ex : ∃ d, ∃ R P Q, ok R P Q ∧ wt R P Q = d :=
    ⟨_, H, X, Z, ⟨uh,ux,uz,rfl,rfl,rfl,hx,hz,fun {_} a {_} b => int _ a _ b,cross⟩,rfl⟩
  obtain ⟨R,P,Q,⟨r,p,q,cr,cp,cq,dp,dq,ir,pq⟩,hm⟩ := Nat.find_spec ex
  have stab (i j : ℕ) (hij : i < j) (hj : j < N) :
      UV.compression {i} {j} R = R ∧ UV.compression {j} {i} P = P := by
    have su {A : Finset (Finset ℕ)} (ha : A ⊆ K) {a b : ℕ} (al : a < N) :
        UV.compression {a} {b} A ⊆ K := fun _ h => mem_powersetCard.mpr
      (kneser_shift_uniform al (fun _ g => mem_powersetCard.mp (ha g)) _ h)
    have good : ok (UV.compression {i} {j} R) (UV.compression {j} {i} P)
        (UV.compression {j} {i} Q) :=
      ⟨su r (hij.trans hj),su p hj,su q hj,(UV.card_compression _ _ _).trans cr,
        (UV.card_compression _ _ _).trans cp,(UV.card_compression _ _ _).trans cq,
        kneser_shift_disjoint dp,kneser_shift_disjoint dq,kneser_shift_intersecting ir,
        kneser_overlap_cut_compress P Q pq⟩
    have le : wt R P Q ≤ wt (UV.compression {i} {j} R) (UV.compression {j} {i} P)
        (UV.compression {j} {i} Q) := by
      rw [hm]
      exact Nat.find_min' ex ⟨_,_,_,good,rfl⟩
    obtain ⟨ra,rb⟩ := kneser_shift_potential (i := i) (j := j) R (fun t => t) hij
    obtain ⟨pa,pb⟩ := kneser_shift_potential (i := j) (j := i) P (fun t => N-t) (by omega)
    have qa := (kneser_shift_potential (i := j) (j := i) Q (fun t => N-t) (by omega)).1
    dsimp only [wt] at le
    exact ⟨rb (by omega),pb (by omega)⟩
  have sz {A : Finset (Finset ℕ)} (u : A ⊆ K) : ∀ T ∈ A, T.card = k :=
    fun _ h => (mem_powersetCard.mp (u h)).2
  refine ⟨R,P,Q,r,p,q,cr,cp,cq,dp,dq,?_,?_⟩
  · apply kneser_overlap_cut_trace L R R (by unfold L; rw [card_range]; omega)
      (sz r) (sz r) (fun _ a _ b => ir a b)
    intro i hi j hj A a ja ia
    have jn := mem_range.mp ((mem_powersetCard.mp (r a)).1 ja)
    have lt : i < j := by
      have := mem_range.mp hi
      have := mt mem_range.mpr hj
      omega
    rw [← kneser_shift_compress_move ia ja,← (stab i j lt jn).1]
    exact UV.compress_mem_compression a
  · have cw : 2*k ≤ W.card+1 := by
      unfold W
      rw [card_sdiff_of_subset (range_mono (by omega : s+1 ≤ 2*k+s)),card_range,card_range]
      omega
    apply kneser_overlap_cut_trace W P Q cw (sz p) (sz q) pq
    intro i hi j hj A a ja ia
    obtain ⟨u,v⟩ := mem_sdiff.mp hi
    have jn := (mem_powersetCard.mp (p a)).1 ja
    have jl : j ∈ range (s+1) := by
      by_contra h
      exact hj (mem_sdiff.mpr ⟨jn,h⟩)
    have lt := lt_of_lt_of_le (mem_range.mp jl) (le_of_not_gt (mt mem_range.mpr v))
    rw [← kneser_shift_compress_move ia ja,← (stab j i lt (mem_range.mp u)).2]
    exact UV.compress_mem_compression a
