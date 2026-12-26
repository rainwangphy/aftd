import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1TwoColorBoundaryPartition

/-!
# ef1_common_sign_partition

Topic: fair_division   Node: 7bfb1d1192f0

Provenance: helper lemma. OP-4560, arbitrary valuations and the identical-valuation question in Section 6 of https://hexagonmath.org/2612.03439v2. The two-color partition argument starts by pairing singletons on opposite sides of the empty value.

Let n,m be natural numbers with m at most 2n. There are n arbitrary real valuations on bundles of m items. For each bundle either every observer values it at most as highly as empty or every observer values it at least as highly as empty. At most n items have a singleton valued strictly above empty by some observer and at most n have a singleton valued strictly below empty by some observer. There exists a complete allocation to n slots such that for every observer r and every ordered pair of slots i,j, r values the bundle in i at least as highly as that in j, either immediately or after deleting one item in the union of the two bundles from both wherever it occurs.
-/

namespace Ef1Boundary
open Finset
variable {m n : ℕ}

theorem allocate {D : Family m} (hk : D.card ≤ n) (hu : D.biUnion id = univ)
    (hd : Sep D) :
    ∃ a : Fin m → Fin n, ∀ i : Fin n,
      (univ.filter (fun g => a g = i) : Items m) ∈ D ∨
      (univ.filter (fun g => a g = i) : Items m) = ∅ := by
  obtain ⟨e⟩ : Nonempty (↥D ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hk)
  have hp (g : Fin m) : ∃ X : ↥D, g ∈ X.val := by
    obtain ⟨X,hx,hg⟩ := mem_biUnion.mp (show g ∈ D.biUnion id by rw [hu]; simp)
    exact ⟨⟨X,hx⟩,hg⟩
  choose f hf using hp
  refine ⟨fun g => e (f g), fun i => ?_⟩
  by_cases h : ∃ X, e X = i
  · obtain ⟨X,rfl⟩ := h
    left
    have he : univ.filter (fun g => e (f g) = e X) = X.val := by
      ext g
      rw [mem_filter,e.injective.eq_iff, and_iff_right (mem_univ _)]
      constructor
      · intro hg; rw [← hg]; exact hf g
      intro hg
      apply Subtype.ext
      by_contra hne
      exact disjoint_left.mp (hd _ (f g).property _ X.property hne) (hf g) hg
    rw [he]
    exact X.property
  right
  ext g
  simpa using (show e (f g) ≠ i from fun he => h ⟨f g,he⟩)

theorem chooseColor (v : Fin n → Finset (Fin m) → ℝ)
    (hm : m ≤ 2*n)
    (hs : ∀ X, (∀ i, v i X ≤ v i ∅) ∨ (∀ i, v i ∅ ≤ v i X))
    (hp : (univ.filter (fun x : Fin m => ∃ i, v i ∅ < v i {x})).card ≤ n)
    (hl : (univ.filter (fun x : Fin m => ∃ i, v i {x} < v i ∅)).card ≤ n) :
    ∃ c : Items m → Bool, (∀ b, (univ.filter (fun x : Fin m => c {x} = b)).card ≤ n) ∧
      (∀ X, c X = true → ∀ i, v i ∅ ≤ v i X) ∧
      (∀ X, c X = false → ∀ i, v i X ≤ v i ∅) := by
  classical
  let P := univ.filter (fun x : Fin m => ∃ i, v i ∅ < v i {x})
  let L := univ.filter (fun x : Fin m => ∃ i, v i {x} < v i ∅)
  have hP : P ⊆ univ \ L := by
    intro x hx
    obtain ⟨i,hi⟩ := (mem_filter.mp hx).2
    refine mem_sdiff.mpr ⟨mem_univ _,fun h => ?_⟩
    obtain ⟨j,hj⟩ := (mem_filter.mp h).2
    exact (hs {x}).elim (fun h => hi.not_ge (h i)) (fun h => hj.not_ge (h j))
  obtain ⟨T,hpt,htl,ht⟩ := exists_subsuperset_card_eq hP
    (le_min hp (card_le_card hP)) (min_le_right _ _)
  let c (X : Items m) := decide ((∃ i, v i ∅ < v i X) ∨ ∃ x ∈ T, X = {x})
  have eq (x : Fin m) : c {x} = true ↔ x ∈ T := by
    simp only [c,decide_eq_true_eq]
    constructor
    · rintro (h|⟨y,hy,e⟩)
      · exact hpt (mem_filter.mpr ⟨mem_univ _,h⟩)
      exact (singleton_inj.mp e).symm ▸ hy
    exact fun h => Or.inr ⟨x,h,rfl⟩
  have et : univ.filter (fun x : Fin m => c {x} = true) = T := by
    ext x; simp [eq x]
  refine ⟨c,?_,?_,?_⟩
  · intro b
    cases b
    · have ef : univ.filter (fun x : Fin m => c {x} = false) = univ \ T := by
        ext x; simp [← eq x]
      rw [ef,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,ht,
          card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      change L.card ≤ n at hl
      omega
    rw [et,ht]; exact min_le_left _ _
  · intro X h i
    rw [show c X = _ from rfl,decide_eq_true_eq] at h
    rcases h with ⟨j,hj⟩|⟨x,hx,rfl⟩
    · exact (hs X).resolve_left (fun hl' => hj.not_ge (hl' j)) i
    exact le_of_not_gt fun h' => (mem_sdiff.mp (htl hx)).2
      (mem_filter.mpr ⟨mem_univ _,i,h'⟩)
  intro X h i
  apply le_of_not_gt
  intro h'
  have he : c X = true := decide_eq_true (Or.inl ⟨i,h'⟩)
  exact Bool.false_ne_true (h.symm.trans he)

end Ef1Boundary

open Finset

theorem ef1_common_sign_partition {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (hm : m ≤ 2*n)
    (hs : ∀ X, (∀ i, v i X ≤ v i ∅) ∨ (∀ i, v i ∅ ≤ v i X))
    (hp : (Finset.univ.filter (fun x : Fin m => ∃ i, v i ∅ < v i {x})).card ≤ n)
    (hl : (Finset.univ.filter (fun x : Fin m => ∃ i, v i {x} < v i ∅)).card ≤ n) :
    ∃ a : Fin m → Fin n, ∀ r i j : Fin n,
      let A : Fin n → Finset (Fin m) := fun k => Finset.univ.filter (fun g => a g = k)
      v r (A j) ≤ v r (A i) ∨
        ∃ g ∈ A i ∪ A j, v r ((A j).erase g) ≤ v r ((A i).erase g) := by
  obtain ⟨c,hc,hpos,hneg⟩ := Ef1Boundary.chooseColor v hm hs hp hl
  obtain ⟨D,hk,hu,hd,b,hb⟩ := ef1_two_color_boundary_partition c hc
  obtain ⟨a,ha⟩ := Ef1Boundary.allocate hk hu hd
  let A (k : Fin n) := univ.filter (fun g => a g = k)
  have hd' (i j : Fin n) (hne : i ≠ j) {g : Fin m} (hi : g ∈ A i) : g ∉ A j :=
    fun hj => hne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  refine ⟨a,fun r i j => ?_⟩
  change v r (A j) ≤ v r (A i) ∨ ∃ g ∈ A i ∪ A j, v r ((A j).erase g) ≤ v r ((A i).erase g)
  by_cases hij : i = j
  · subst j; exact Or.inl le_rfl
  cases b
  · have hj : v r (A j) ≤ v r ∅ := by
      rcases ha j with h|h
      · exact hneg _ (hb _ h).1 r
      change A j = ∅ at h
      rw [h]
    rcases ha i with hi|hi
    · obtain ⟨g,hg,he⟩ := (hb _ hi).2
      refine Or.inr ⟨g,mem_union_left _ hg,?_⟩
      rw [erase_eq_of_notMem (hd' i j hij hg)]
      apply hj.trans
      rcases he with he|he
      · change (A i).erase g = ∅ at he; rw [he]
      exact hpos _ (by simpa using he) r
    change A i = ∅ at hi
    exact Or.inl (by rwa [hi])
  have hi : v r ∅ ≤ v r (A i) := by
    rcases ha i with h|h
    · exact hpos _ (hb _ h).1 r
    change A i = ∅ at h
    rw [h]
  rcases ha j with hj|hj
  · obtain ⟨g,hg,he⟩ := (hb _ hj).2
    refine Or.inr ⟨g,mem_union_right _ hg,?_⟩
    rw [erase_eq_of_notMem (hd' j i (Ne.symm hij) hg)]
    apply le_trans _ hi
    rcases he with he|he
    · change (A j).erase g = ∅ at he; rw [he]
    exact hneg _ (by simpa using he) r
  change A j = ∅ at hj
  exact Or.inl (by rwa [hj])
