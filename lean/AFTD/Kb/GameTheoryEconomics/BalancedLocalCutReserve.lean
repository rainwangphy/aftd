import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneBinary
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.BalancedCutPacking
import AFTD.Kb.GameTheoryEconomics.BalancedDeletionSlots

/-!
# balanced_local_cut_reserve

Topic: fair_division   Node: b551dfee2cfa

Provenance: helper lemma. IN-3145, OP-3985. Balanced Fair Division, arXiv:2612.29275, §7. For balanced_ef_one_one_arbitrary_valuations_exists. Extends the one-free-slot exchange of balanced_binary_strict_hall to multiple thresholds per observer.

Use arbitrary binary predicates with hit edges for possible one-deletion outcomes and suppose every balanced partition has some family of deficiency above the number of predicates minus n. For each balanced partition minimizing the largest deficiency, assign tests to observers so each known observer either accepts every slot or owns a test forced on some slot whose hit neighborhood is contained in the observer’s acceptable slots. Then there is a balanced menu admitting an EF[1,1] assignment to the other observers after any one slot is reserved for the designated observer.
-/

open Finset E3130 CutPack
open BDel (balanced near)

theorem balanced_local_cut_reserve {n m r : ℕ} (s : Fin n) (v : Fin n → Finset (Fin m) → ℝ)
    (p : Fin r → Finset (Fin m) → Prop)
    (scarce : ∀ σ : Fin m → Fin n, balanced σ →
      ∃ T, (r : ℤ) - n < gap (edges p σ) T)
    (cover : ∀ σ : Fin m → Fin n, balanced σ →
        (∀ τ : Fin m → Fin n, balanced τ → ∃ T, ∀ S, gap (edges p σ) S ≤ gap (edges p τ) T) →
        ∃ owner : Fin r → Fin n, ∀ i, i ≠ s →
          (∀ j, j ∈ balanced_deletion_slots v σ i) ∨
          ∃ a, owner a = i ∧ (∃ j, ∀ X, near (bundle_of σ j) X → p a X) ∧
            edges p σ a ⊆ balanced_deletion_slots v σ i) :
    ∃ σ : Fin m → Fin n, balanced σ ∧ ∀ z : Fin n,
      ∃ e : Equiv.Perm (Fin n), e s = z ∧
        ∀ i, i ≠ s → e i ∈ balanced_deletion_slots v σ i := by
  classical
  obtain ⟨σ,B,bal,hB,st,opt⟩ := balanced_cut_packing (Nat.zero_lt_of_lt s.isLt) p scarce
  obtain ⟨owner,rep⟩ := cover σ bal opt
  let d := balanced_deletion_slots v σ
  have strict (W : Finset (Fin n)) (ns : s ∉ W) (ne : W.Nonempty) :
      W.card < (nb d W).card := by
    by_cases wide : ∃ i ∈ W, ∀ j, j ∈ d i
    · obtain ⟨i,hi,all⟩ := wide
      apply card_lt_card
      exact ⟨fun j _ => incl hi (all j),fun h => ns (h (incl hi (all s)))⟩
    let T := univ.filter fun a => owner a ∈ W ∧ (∃ j, p a (B j)) ∧
      edges p σ a ⊆ d (owner a)
    have sub : W ⊆ T.image owner := by
      intro i hi
      rcases rep i (fun e => ns (e ▸ hi)) with all|⟨a,ha,⟨j,hot⟩,ss⟩
      · exact (wide ⟨i,hi,all⟩).elim
      refine mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,?_⟩,ha⟩
      rw [ha]
      exact ⟨hi,⟨j,hot _ (hB j)⟩,ss⟩
    have nt : T.Nonempty := by
      obtain ⟨i,hi⟩ := ne
      obtain ⟨a,ha,_⟩ := mem_image.mp (sub hi)
      exact ⟨a,ha⟩
    have lt := st T nt fun a ha => (mem_filter.mp ha).2.2.1
    refine lt_of_le_of_lt ((card_le_card sub).trans card_image_le)
      (lt_of_lt_of_le lt (card_le_card ?_))
    intro j hj
    obtain ⟨a,ha,h⟩ := mem_biUnion.mp hj
    obtain ⟨hw,_,inc⟩ := (mem_filter.mp ha).2
    exact mem_biUnion.mpr ⟨owner a,hw,inc h⟩
  refine ⟨σ,bal,fun z => ?_⟩
  let w (i) := if i = s then univ else (d i).erase z
  have hall (S : Finset (Fin n)) : S.card ≤ (S.biUnion w).card := by
    by_cases ss : s ∈ S
    · exact card_le_card (fun j _ => mem_biUnion.mpr ⟨s,ss,by simp [w]⟩)
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h]
    have sub : (nb d S).erase z ⊆ S.biUnion w := by
      intro j hj
      obtain ⟨jz,u⟩ := mem_erase.mp hj
      obtain ⟨i,hi,ij⟩ := mem_biUnion.mp u
      have ni : i ≠ s := by rintro rfl; exact ss hi
      exact mem_biUnion.mpr ⟨i,hi,by simp [w,ni,jz,ij]⟩
    have := card_le_card sub
    have ht := strict S ss h
    by_cases hz : z ∈ nb d S
    · rw [card_erase_of_mem hz] at this
      omega
    rw [erase_eq_of_notMem hz] at this
    omega
  obtain ⟨g,inj,hg⟩ := (all_card_le_biUnion_card_iff_exists_injective w).mp hall
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj)
  have mem (i) (ne : i ≠ s) : e i ≠ z ∧ e i ∈ d i := by
    have h : e i ∈ w i := hg i
    simpa only [w,if_neg ne,mem_erase] using h
  refine ⟨e,?_,fun i ne => (mem i ne).2⟩
  obtain ⟨i,hi⟩ := e.surjective z
  by_cases t : i = s
  · exact t ▸ hi
  exact ((mem _ t).1 hi).elim
