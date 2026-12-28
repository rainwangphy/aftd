import AFTD.Prelude

/-!
# balanced_pair_spare_limit

Topic: fair_division   Node: 5079c61daf29

Provenance: helper lemma. IN-3145, OP-3985, Balanced Fair Division, arXiv:2612.29275, Theorems 2 and 3, §7, Appendix B. The paper gives balanced EF[1,1] for identical valuations and for prime-power populations. This tests matching leftover items to cores, as detailed in the campaign note packets.md.

For any positive n, index 3n items by three copies of Fin n. Give every ordered pair of items an arbitrary common real score. After a permutation, pair the first and second copies position by position and call the third copy the spares. Some pair i has minimum score among the n pairs. For every pair j, at most one spare makes all three pair scores in the resulting triple strictly exceed that minimum, using first-second, first-spare and second-spare order. Moreover some permutation assigning one spare per pair makes the minimum of each triple no greater than any chosen pair score.
-/

open Finset
set_option maxHeartbeats 800000
namespace Limit3145
abbrev X (n : ℕ) := Fin n ⊕ Fin n ⊕ Fin n
variable {n : ℕ}
abbrev first (i : Fin n) : X n := .inl i
abbrev second (i : Fin n) : X n := .inr (.inl i)
abbrev spare (i : Fin n) : X n := .inr (.inr i)

def pair (v : X n → X n → ℝ) (p : Equiv.Perm (X n)) (i : Fin n) :=
  v (p (first i)) (p (second i))

noncomputable def weak (v : X n → X n → ℝ) (t : ℝ) (p : Equiv.Perm (X n)) :=
  univ.filter fun i => pair v p i ≤ t

lemma optimal (hn : 0 < n) (v : X n → X n → ℝ) :
    ∃ (p : Equiv.Perm (X n)) (i : Fin n), (∀ j, pair v p i ≤ pair v p j) ∧
    ∀ q, (∀ j, pair v p i ≤ pair v q j) →
      (weak v (pair v p i) p).card ≤ (weak v (pair v p i) q).card := by
  classical
  have h (p) : ∃ i, ∀ j, pair v p i ≤ pair v p j := by
    obtain ⟨i,_,hi⟩ := exists_min_image univ (pair v p) ⟨⟨0,hn⟩,mem_univ _⟩
    exact ⟨i,fun j => hi j (mem_univ _)⟩
  choose m hm using h
  obtain ⟨q,_,hq⟩ := exists_max_image univ (fun p => pair v p (m p))
    ⟨Equiv.refl _,mem_univ _⟩
  let t := pair v q (m q)
  obtain ⟨p,hp,minimal⟩ := exists_min_image
    (univ.filter fun p => ∀ j, t ≤ pair v p j) (fun p => (weak v t p).card)
    ⟨q,mem_filter.mpr ⟨mem_univ _, hm q⟩⟩
  have eq : pair v p (m p) = t := le_antisymm (hq p (mem_univ _)) ((mem_filter.mp hp).2 _)
  refine ⟨p,m p,hm p,?_⟩
  rw [eq]
  exact fun r h => minimal r (mem_filter.mpr ⟨mem_univ _,h⟩)

def triangle (v : X n → X n → ℝ) (p : Equiv.Perm (X n)) (j d : Fin n) :=
  min (pair v p j)
    (min (v (p (first j)) (p (spare d))) (v (p (second j)) (p (spare d))))

lemma unique_bad (hn : 0 < n) (v : X n → X n → ℝ) :
    ∃ (p : Equiv.Perm (X n)) (i : Fin n), (∀ j, pair v p i ≤ pair v p j) ∧
      ∀ j d e, pair v p i < triangle v p j d → pair v p i < triangle v p j e → d = e := by
  classical
  obtain ⟨p,i,lo,mn⟩ := optimal hn v
  refine ⟨p,i,lo,fun j d e hd he => ?_⟩
  by_contra de
  obtain ⟨lt,hd',_⟩ := (lt_min_iff.mp hd).imp_right lt_min_iff.mp
  have he' := (lt_min_iff.mp (lt_min_iff.mp he).2).2
  have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ lt
  let q := (Equiv.swap (second i) (spare e)).trans
    ((Equiv.swap (first i) (spare d)).trans ((Equiv.swap (second j) (spare d)).trans p))
  have qi : pair v p i < pair v q i := by
    simpa [pair,q,Equiv.swap_apply_def,first,second,spare,ne,Ne.symm de] using he'
  have qj : pair v p i < pair v q j := by
    simpa [pair,q,Equiv.swap_apply_def,first,second,spare,ne,ne.symm] using hd'
  have rest (l) (li : l ≠ i) (lj : l ≠ j) : pair v q l = pair v p l := by
    simp [pair,q,Equiv.swap_apply_def,first,second,spare,li,lj]
  have good (l) : pair v p i ≤ pair v q l := by
    by_cases li : l = i
    · rw [li]; exact qi.le
    by_cases lj : l = j
    · rw [lj]; exact qj.le
    rw [rest _ li lj]
    exact lo _
  have smaller : weak v (pair v p i) q ⊆ (weak v (pair v p i) p).erase i := by
    intro l hl
    have h := (mem_filter.mp hl).2
    have li : l ≠ i := by rintro rfl; exact qi.not_ge h
    have lj : l ≠ j := by rintro rfl; exact qj.not_ge h
    rw [rest _ li lj] at h
    exact mem_erase.mpr ⟨li,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have mem : i ∈ weak v (pair v p i) p := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
  exact (not_lt_of_ge (mn q good)) (lt_of_le_of_lt (card_le_card smaller) (card_erase_lt_of_mem mem))
end Limit3145
open Limit3145

theorem balanced_pair_spare_limit (n : ℕ) (hn : 0 < n)
    (v : (Fin n ⊕ Fin n ⊕ Fin n) → (Fin n ⊕ Fin n ⊕ Fin n) → ℝ) :
    ∃ (p : Equiv.Perm (Fin n ⊕ Fin n ⊕ Fin n)) (i : Fin n),
      (∀ j, pair v p i ≤ pair v p j) ∧
      (∀ j d e, pair v p i < triangle v p j d → pair v p i < triangle v p j e → d = e) ∧
      ∃ f : Equiv.Perm (Fin n), ∀ a j, triangle v p j (f j) ≤ pair v p a := by
  classical
  obtain ⟨p,i,lo,uniq⟩ := unique_bad hn v
  refine ⟨p,i,lo,uniq,?_⟩
  let D := fun j => univ.filter (fun d => triangle v p j d ≤ pair v p i)
  have hall (S : Finset (Fin n)) : S.card ≤ (S.biUnion D).card := by
    by_cases hi : i ∈ S
    · apply card_le_card
      intro j _
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,min_le_left _ _⟩⟩
    have su : S ⊆ univ.erase i := by
      intro j hj
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,mem_univ _⟩
    by_cases sub : S ⊆ S.biUnion D
    · exact card_le_card sub
    obtain ⟨j,hj,miss⟩ := not_subset.mp sub
    have bad : pair v p i < triangle v p j j := by
      exact lt_of_not_ge fun le => miss (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,le⟩⟩)
    have lower : univ.erase j ⊆ S.biUnion D := by
      intro d hd
      refine mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      exact le_of_not_gt fun b => (mem_erase.mp hd).1 (uniq j d j b bad)
    have h1 := card_le_card su
    have h2 := card_le_card lower
    simp at h1 h2
    omega
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_exists_injective D).mp hall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),
    fun a j => (mem_filter.mp (hf j)).2.trans (lo a)⟩
