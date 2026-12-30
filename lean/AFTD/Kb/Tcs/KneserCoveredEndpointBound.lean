import AFTD.Prelude
import AFTD.Kb.Tcs.KneserCoveredEndpointCount
import AFTD.Kb.Tcs.KneserOverlapShiftHit
import AFTD.Kb.Tcs.KneserCoveredEndpointMajority
import AFTD.Kb.Tcs.KneserBipartiteMissCount

/-!
# kneser_covered_endpoint_bound

Topic: combinatorics   Node: 0cb93fc01e84

Provenance: original. Related work: OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Walk reduction for the case of one completely covered point. Tested the class bound in experiment 94490.

Let red and blue be families of k-subsets of [0,N] with k,s positive and N+1=2k+s. Suppose blue is intersecting, every k-set through N belongs to the union, and the traces of red after deleting N form an intersecting family closed under left shifts at fixed rank. Then for some a<k the union has size at most C(N+1,k) minus the proposed miss count H_a(k,s).
-/

open Finset in
theorem kneser_covered_endpoint_bound {N k s : ℕ} (hk : 0 < k) (hs : 0 < s)
    (n : N+1 = 2*k+s) (red blue : Finset (Finset ℕ))
    (uniform : ∀ X ∈ red ∪ blue, X ⊆ range (N+1) ∧ X.card = k)
    (bi : ∀ X ∈ blue, ∀ Y ∈ blue, ¬Disjoint X Y)
    (covered : ∀ V ⊆ range N, V.card = k-1 → insert N V ∈ red ∪ blue) :
    let R := red.image fun X => X.erase N
    (∀ U ∈ R, ∀ V ∈ R, ¬Disjoint U V) →
    (∀ U ∈ R, ∀ T ⊆ range N, T.card = U.card →
      (∀ j ≤ N, (U ∩ range j).card ≤ (T ∩ range j).card) → T ∈ R) →
    ∃ a < k, (red ∪ blue).card + kneser_bipartite_miss_count k s a ≤ (N+1).choose k := by
  classical
  intro R ri shift
  let D := red ∪ blue
  let A := D.filter fun X => N ∉ X
  let W := D.filter fun X => N ∈ X
  have erase (X) (hx : X ∈ D) : X.erase N ⊆ range N := by
    intro i hi
    obtain ⟨ne,mem⟩ := mem_erase.mp hi
    have := mem_range.mp ((uniform X hx).1 mem)
    exact mem_range.mpr (by omega)
  have sub (U) (hu : U ∈ R) : U ⊆ range N := by
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hu
    exact erase X (mem_union_left _ hx)
  have cover (P) (hp : P ∈ A) : P ⊆ range N ∧ P.card = k ∧
      (P ∈ R ∨ ∀ V ⊆ range N \ P, V.card = k-1 → V ∈ R) := by
    obtain ⟨hp,out⟩ := mem_filter.mp hp
    have ep := erase_eq_of_notMem out
    refine ⟨by simpa only [ep] using erase P hp,(uniform P hp).2,?_⟩
    rcases mem_union.mp hp with r|b
    · exact Or.inl (mem_image.mpr ⟨P,r,ep⟩)
    right
    intro V hv sz
    have vs := Subset.trans hv sdiff_subset
    have nv : N ∉ V := fun h => (Nat.lt_irrefl N) (mem_range.mp (vs h))
    rcases mem_union.mp (covered V vs sz) with r|b'
    · exact mem_image.mpr ⟨insert N V,r,erase_insert nv⟩
    exfalso
    apply bi _ b' _ b
    rw [disjoint_left]
    intro i hi ip
    rcases mem_insert.mp hi with e|v
    · exact out (e ▸ ip)
    exact (mem_sdiff.mp (hv v)).2 ip
  obtain ⟨a,ha,g⟩ := kneser_covered_endpoint_majority hk hs n R A
    (kneser_overlap_shift_hit R sub ri shift) cover
  have cnt := kneser_covered_endpoint_count n hs a ha
  have sw : W.card ≤ N.choose (k-1) := by
    have same (X) (hx : X ∈ W) : insert N (X.erase N) = X :=
      insert_erase (mem_filter.mp hx).2
    have le : W.card ≤ ((range N).powersetCard (k-1)).card := by
      apply card_le_card_of_injOn (fun X => X.erase N)
      · intro X hx
        obtain ⟨hx,mem⟩ := mem_filter.mp hx
        exact mem_powersetCard.mpr ⟨erase X hx,by rw [card_erase_of_mem mem,(uniform X hx).2]⟩
      · intro X hx Y hy eq
        exact (same X hx).symm.trans ((congrArg (insert N) eq).trans (same Y hy))
    simpa using le
  have parts : W.card + A.card = D.card :=
    card_filter_add_card_filter_not (s := D) (fun X => N ∈ X)
  have add := Nat.choose_succ_succ' N (k-1)
  rw [show k-1+1=k by omega] at add
  refine ⟨a,ha,?_⟩
  change D.card + _ ≤ _
  omega
