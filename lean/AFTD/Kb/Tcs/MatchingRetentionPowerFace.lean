import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingRetentionOfPowerStep
import AFTD.Kb.Tcs.MatchingRetentionStableRanks
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.HypergraphMatchingNumber

/-!
# matching_retention_power_face

Topic: combinatorics   Node: 8b7101cd39c7

Provenance: helper lemma. IN-3424, OP-4566, arXiv:1801.05471 Conjecture 3. Inclusion matrices on the power differences, experiments 92534 and 92539.

For 1 ≤ j ≤ p, take columns indexed by complements of high p-packing masks after singling out a site. On the rows of the j-th power difference the inclusion columns are independent over every additive abelian group, meaning vanishing row sums force all column coefficients to vanish.
-/

namespace Retain.Slice
open Finset Power
open scoped Classical
variable {V : Type} [DecidableEq V] {H : Finset (Finset V)}
  {U T L X : Finset V} {v : V} {p j : ℕ}

def keep (H : Finset (Finset V)) (W : Finset V) (p j : ℕ) (X : Finset V) :=
  Pack H X j ∧ ¬ followed H W p j X

/-- Two disjoint kinds of rows on the ground with the chosen site removed. -/
def row (H : Finset (Finset V)) (U : Finset V) (v : V) (p j : ℕ) (X : Finset V) :=
  keep H (insert v U) p j (insert v X) ∨
    (keep H (insert v U) p j X ∧ ¬ keep H U p j X)

def columns (H : Finset (Finset V)) (U : Finset V) (v : V) (p : ℕ) :=
  U.powerset.filter fun L => Pack H (insert v (U \ L)) p

lemma hold (hne : ∀ a ∈ H, a.Nonempty)
    (h : 0 < j) (b : j ≤ p) (ht : L ∈ columns H U v p) :
    ∃ M ⊆ U \ L, ∀ Y ⊆ L, keep H (insert v U) p j (insert v (M ∪ Y)) := by
  obtain ⟨l,t⟩ := mem_filter.mp ht
  have lu := mem_powerset.mp l
  obtain ⟨R,r,u,a,d⟩ := Reserve.cut_off (j := p-j) hne v t (by omega)
  rw [show p - (p-j) = j by omega] at a
  have vr := d (by omega)
  have rs := (subset_insert_iff_of_notMem vr).mp r
  refine ⟨(U \ L) \ R,sdiff_subset,?_⟩
  intro Y y
  have g : insert v ((U \ L) \ R ∪ Y) ⊆ insert v U :=
    insert_subset_insert _ (union_subset (sdiff_subset.trans sdiff_subset) (y.trans lu))
  refine ⟨grow a ?_,?_⟩
  · rw [insert_sdiff_of_notMem _ vr]
    exact insert_subset_insert _ subset_union_left
  rintro ⟨K,k,w,z⟩
  have ks := mem_powerset.mp k
  have e : Disjoint (insert v ((U \ L) \ R ∪ Y)) R := by
    simp only [disjoint_left,mem_insert,mem_union,mem_sdiff]
    intro x r1 r2
    rcases r1 with rfl | r1 | r1
    · exact vr r2
    · exact r1.2 r2
    · exact (mem_sdiff.mp (rs r2)).2 (y r1)
  apply z
  have c := join_pack hne w u (Disjoint.mono_left ks e)
  rw [Nat.add_sub_of_le b] at c
  apply grow c
  intro i hi
  rcases mem_union.mp hi with t | t
  · exact mem_sdiff.mpr ⟨g (ks t),fun r => (mem_sdiff.mp r).2 t⟩
  · exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp (rs t)).1,
      fun r => disjoint_left.mp e (mem_sdiff.mp r).1 t⟩

lemma extract {K : Type} [AddCommGroup K] (S : Finset (Finset V)) (M : Finset V)
    (f : Finset V → K) (L : Finset V)
    (h : ∀ Y ⊆ L, (∑ Z ∈ S, if Z ⊆ M ∪ Y then f Z else 0) = 0) :
    (∑ Z ∈ S, if Z \ M = L then f Z else 0) = 0 := by
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    have a : (∑ Y ∈ L.powerset, ∑ Z ∈ S, if Z \ M = Y then f Z else 0) = 0 := by
      rw [sum_comm]
      refine Eq.trans ?_ (h L (Subset.refl _))
      refine sum_congr rfl fun Z _ => ?_
      rw [sum_ite_eq]
      refine if_congr (mem_powerset.trans ?_) rfl rfl
      constructor
      · intro s i t
        by_cases m : i ∈ M
        · exact mem_union_left _ m
        · exact mem_union_right _ (s (mem_sdiff.mpr ⟨t,m⟩))
      · intro s i t
        exact (mem_union.mp (s (mem_sdiff.mp t).1)).resolve_left (mem_sdiff.mp t).2
    rw [sum_eq_single L] at a
    · exact a
    · intro Y y ne
      have sub := mem_powerset.mp y
      exact ih Y (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩) fun Z z => h Z (z.trans sub)
    · exact fun no => (no (mem_powerset.mpr (Subset.refl _))).elim
end Retain.Slice

open Finset Retain Retain.Slice in
/-- For 1 ≤ j ≤ p, take columns indexed by complements of high p-packing masks after singling out a site. On the rows of the j-th power difference the inclusion columns are independent over every additive abelian group, meaning vanishing row sums force all column coefficients to vanish. -/
theorem matching_retention_power_face {V K : Type} [DecidableEq V] [AddCommGroup K]
    (H : Finset (Finset V)) (U : Finset V) (v : V) (p j : ℕ)
    (hne : ∀ a ∈ H, a.Nonempty) (hj : 0 < j) (b : j ≤ p)
    (f : Finset V → K)
    (zero : ∀ X ⊆ U, row H U v p j X →
      (∑ L ∈ columns H U v p, if L ⊆ X then f L else 0) = 0) :
    ∀ L ∈ columns H U v p, f L = 0 := by
  classical
  intro L l
  by_contra bad
  let S := columns H U v p
  obtain ⟨T,t,m⟩ := exists_max_image (S.filter fun Z => f Z ≠ 0)
    Finset.card ⟨L,mem_filter.mpr ⟨l,bad⟩⟩
  obtain ⟨ts,nz⟩ := mem_filter.mp t
  have tu := mem_powerset.mp (mem_filter.mp ts).1
  obtain ⟨M,r,q⟩ := hold hne hj b ts
  have e := extract S M f T (fun Y y => zero _ (union_subset
    (r.trans sdiff_subset) (y.trans tu)) (Or.inl (q Y y)))
  rw [sum_eq_single T] at e
  · have d := (subset_sdiff.mp r).2.symm
    exact nz (by simpa [sdiff_eq_self_of_disjoint d] using e)
  · intro Z z ne
    split_ifs with h
    · by_contra fz
      have sub : T ⊆ Z := by rw [← h]; exact sdiff_subset
      exact ne (eq_of_subset_of_card_le sub (m Z (mem_filter.mpr ⟨z,fz⟩))).symm
    rfl
  · exact fun no => (no ts).elim
