import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapUnsafeTail
import AFTD.Kb.Tcs.KneserCoveredEndpointMajority
import AFTD.Kb.Tcs.KneserCoveredEndpointCount
import AFTD.Kb.Tcs.KneserOverlapShiftHit
import AFTD.Kb.Tcs.KneserBipartiteMissCount

/-!
# kneser_sparse_endpoint_bound

Topic: combinatorics   Node: 63d54405fa97

Provenance: original. Related work: OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Injective assignment to missing sets in the two-layer reduction.

Let k and s be positive natural numbers, N+1=2k+s, and red and blue finite families of k-subsets of {0,…,N}. Any two blue sets intersect. Every k-set through N outside the union meets {0,…,s}. Form the single combined family R={X∖{N} : X∈red}, including each red set that already avoids N. Every two members of R, even of different sizes or equal, intersect. If U∈R and T⊆{0,…,N−1} has the same size as U and at least as many elements as U in each initial segment of length j≤N, then T∈R. Under these assumptions there exists a natural a<k such that the union size plus kneser_bipartite_miss_count k s a is at most C(N+1,k).
-/

open Finset in
theorem kneser_sparse_endpoint_bound {N k s : ℕ} (hk : 0 < k) (hs : 0 < s)
    (n : N+1 = 2*k+s) (red blue : Finset (Finset ℕ))
    (uniform : ∀ X ∈ red ∪ blue, X ⊆ range (N+1) ∧ X.card = k)
    (bi : ∀ X ∈ blue, ∀ Y ∈ blue, ¬Disjoint X Y)
    (covered : ∀ V ⊆ range N, V.card = k-1 → insert N V ∉ red ∪ blue → ∃ i ∈ V, i ≤ s) :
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
  let safe (P : Finset ℕ) := P ∈ R ∨ ∀ V ⊆ range N \ P, V.card = k-1 → V ∈ R
  let G := A.filter safe
  let B := A.filter fun X => ¬safe X
  have parts : G.card + B.card = A.card := card_filter_add_card_filter_not safe
  have parts' : W.card + A.card = D.card :=
    card_filter_add_card_filter_not (s := D) (fun X => N ∈ X)
  have prop (P) (hp : P ∈ A) : P ⊆ range N ∧ P.card = k := by
    obtain ⟨hp,out⟩ := mem_filter.mp hp
    have ep := erase_eq_of_notMem out
    exact ⟨by simpa only [ep] using erase P hp,(uniform P hp).2⟩
  obtain ⟨a,ha,g⟩ := kneser_covered_endpoint_majority hk hs n R G
    (kneser_overlap_shift_hit R sub ri shift) (by
      intro P hp
      obtain ⟨h1,h2⟩ := mem_filter.mp hp
      exact ⟨(prop P h1).1,(prop P h1).2,h2⟩)
  have cnt := kneser_covered_endpoint_count n hs a ha
  let Q := (range N).powersetCard (k-1)
  let keep (V : Finset ℕ) := insert N V ∈ D
  have cw : W.card ≤ (Q.filter keep).card := by
    have same (X) (hx : X ∈ W) : insert N (X.erase N) = X :=
      insert_erase (mem_filter.mp hx).2
    apply card_le_card_of_injOn (fun X => X.erase N)
    · intro X hx
      have eq := same X hx
      obtain ⟨hx,mem⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨erase X hx,?_⟩,?_⟩
      · rw [card_erase_of_mem mem,(uniform X hx).2]
      · unfold keep
        rw [eq]
        exact hx
    · intro X hx Y hy eq
      exact (same X hx).symm.trans ((congrArg (insert N) eq).trans (same Y hy))
  have lift (P) (hp : P ∈ B) :
      ∃ V ∈ Q.filter (fun V => ¬ keep V), range N \ P = range s ∪ V := by
    obtain ⟨hp,fail⟩ := mem_filter.mp hp
    obtain ⟨ps,sz⟩ := prop _ hp
    obtain ⟨hp,out⟩ := mem_filter.mp hp
    unfold safe at fail
    obtain ⟨nr,no⟩ := not_or.mp fail
    have b : P ∈ blue := (mem_union.mp hp).resolve_left
      (fun r => nr (mem_image.mpr ⟨P,r,erase_eq_of_notMem out⟩))
    push Not at no
    have miss (V) (hv : V ⊆ range N \ P) (nv : V ∉ R) : ¬keep V := by
      intro hv'
      have notin : N ∉ V := fun hi =>
        (Nat.lt_irrefl N) (mem_range.mp (mem_sdiff.mp (hv hi)).1)
      rcases mem_union.mp hv' with r|b'
      · exact nv (mem_image.mpr ⟨insert N V,r,erase_insert notin⟩)
      apply bi _ b' _ b
      rw [disjoint_left]
      intro i hi ip
      rcases mem_insert.mp hi with e|v
      · exact out (e ▸ ip)
      exact (mem_sdiff.mp (hv v)).2 ip
    obtain ⟨V,vs,sv,nv,eq⟩ := kneser_overlap_unsafe_tail hk n R shift P ps sz no
      (fun T ts st nt => covered T (Subset.trans ts sdiff_subset) st (miss _ ts nt))
    exact ⟨V,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨Subset.trans vs sdiff_subset,sv⟩,miss _ vs nv⟩,eq⟩
  have cb : B.card ≤ (Q.filter fun V => ¬ keep V).card := by
    let f (V : Finset ℕ) := range N \ (range s ∪ V)
    apply le_trans _ (card_image_le (f := f))
    apply card_le_card
    intro P hp
    obtain ⟨V,hv,eq⟩ := lift _ hp
    refine mem_image.mpr ⟨V,hv,?_⟩
    unfold f
    rw [← eq,Finset.sdiff_sdiff_eq_self (prop _ (mem_filter.mp hp).1).1]
  have sp := card_filter_add_card_filter_not (s := Q) keep
  have cq : Q.card = N.choose (k-1) := by simp [Q]
  have add := Nat.choose_succ_succ' N (k-1)
  rw [show k-1+1=k by omega] at add
  refine ⟨a,ha,?_⟩
  change D.card + _ ≤ _
  omega
