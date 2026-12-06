import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreArbitraryTerminalFlagTests
import AFTD.Kb.Tcs.FixedCoreRecognizedSeedExtensionLaw

/-!
# terminal_order_realizes_every_nested_flag

Topic: graphs   Node: 7b5cb05352d4

Provenance: helper lemma. arXiv:2612.02091v1, Conjecture 4.4, Corollary 4.6 and Appendix G. The known core has unit edges.

At prescribed feasible ranks, the flags of terminal subsets realizable by a single terminal permutation are precisely the families with the indicated sizes whose sets are pairwise comparable by inclusion. Equal ranks and unordered rank lists are allowed.
-/

open Finset RecognizedSeed TerminalFlagImage
namespace TerminalFlagSort
private theorem card_seen {q : ℕ} (p : Equiv.Perm (Fin q)) {k : ℕ} (kq : k≤q) :
    (seen p k).card=k := by
  classical
  rw [seen,card_map,Fin.card_filter_val_lt]
  omega

theorem realize {q d : ℕ} (w : Fin d → Finset (Fin q))
    (nested : ∀ i j,w i⊆w j ∨ w j⊆w i) :
    ∃ p : Equiv.Perm (Fin q),∀ i,seen p (w i).card=w i := by
  classical
  let missing (x : Fin q) := univ.filter (fun j : Fin d => x∉w j)
  let score (x : Fin q) := (missing x).card
  let p:=Tuple.sort score
  have sep (i : Fin d) {x y : Fin q} (inside : y∈w i) (out : x∉w i) : score y<score x := by
    apply card_lt_card
    apply ssubset_iff_subset_ne.mpr
    constructor
    · intro j hj
      have h: y∉w j := (mem_filter.mp hj).2
      apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
      intro hx; rcases nested i j with ij|ji
      · exact h (ij inside)
      · exact out (ji hx)
    · intro eq
      have ii:i∈missing x:=mem_filter.mpr ⟨mem_univ _,out⟩
      rw [←eq] at ii
      exact (mem_filter.mp ii).2 inside
  refine ⟨p,?_⟩
  intro i
  let U := univ.filter (fun k : Fin q => p k∈w i)
  have mapped : U.map p.toEmbedding=w i := by
    ext y
    simp [U]
  have cardU : U.card=(w i).card := by rw [←mapped,card_map]
  have down : ∀ j k : Fin q,k≤j → p j∈w i → p k∈w i := by
    intro j k le inside
    by_contra out
    exact (not_lt_of_ge (Tuple.monotone_sort score le)) (sep i inside out)
  have membership (k : Fin q) : k.val<(w i).card ↔ p k∈w i := by
    rw [←cardU]
    exact Fin.lt_card_filter_univ_iff_apply_of_imp _ down
  have pf : univ.filter (fun k : Fin q => k.val<(w i).card)=U := by
    ext k; simp only [U,mem_filter,mem_univ,true_and,membership]
  rw [seen,pf,mapped]
end TerminalFlagSort

open Finset RecognizedSeed TerminalFlagImage TerminalFlagSort in
theorem terminal_order_realizes_every_nested_flag {d q : ℕ} (r : Fin d → ℕ)
    (bounds : ∀ i,r i≤q) (w : Fin d → Finset (Fin q)) :
    w∈flags q r ↔ (∀ i,(w i).card=r i) ∧ (∀ i j,w i⊆w j ∨ w j⊆w i) := by
  classical
  constructor
  · intro h
    obtain ⟨p,_,rfl⟩:=mem_image.mp h
    refine ⟨fun i => card_seen p (bounds i),?_⟩
    have mono : Monotone (seen p) := by
      intro j k jk; apply map_subset_map.mpr
      intro z hz; exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hz).2 jk⟩
    intro i j
    rcases le_total (r i) (r j) with h|h
    · exact Or.inl (mono h)
    · exact Or.inr (mono h)
  · rintro ⟨sizes,nest⟩
    obtain ⟨p,hp⟩:=realize w nest
    refine mem_image.mpr ⟨p,mem_univ _,funext (fun i => ?_)⟩
    change seen p (r i)=w i
    rw [←sizes i,hp i]
