import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicFrozenDeletions
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.EpistemicResidualExtension
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# epistemic_packing_exchange

Topic: fair_division   Node: 4dfb0734a2c7

Provenance: helper lemma. OP-4721, IN-3686. Joint epistemic EFX and reverse epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. For epistemic_disjoint_reverse_slots. Convert the deletion floor in epistemic_frozen_deletions into a packing condition on a pair of fixed slots.

Let n be at least three, v a profile of monotone valuations on m goods, S and P disjoint bundles, and i and k distinct agents. Call a bundle eligible if some agent admits a global EEFX certificate for that bundle at factor one. Assume P is ineligible, every single deletion from S is ineligible, and there is no split of S union P into two disjoint eligible bundles. Then there is a complete partition assigning S to i and P to k in which every other agent receives an eligible bundle with her own forward certificate and values it at least as highly as each of S and P after any one deletion.
-/

namespace SeatPacking
set_option maxHeartbeats 1200000
open Finset JointCut EpistemicTriple
open scoped Classical
variable {m n : ℕ} {v : ProfileM n m}

def Eligible (v : ProfileM n m) (S : Bag m) : Prop :=
  ∃ i, is_alpha_eefx_bundle (v i) n 1 S

def Resistant (v : ProfileM n m) (S P : Bag m) : Prop :=
  ¬ Eligible v P ∧ (∀ g ∈ S, ¬ Eligible v (S.erase g)) ∧
    ∀ H K, Disjoint H K → H ∪ K = S ∪ P → Eligible v H → ¬ Eligible v K

lemma splitOf {S P : Bag m} (d : Disjoint S P) :
    Split S P ((S ∪ P)ᶜ) := by
  intro g
  have nd : g ∈ S → g ∉ P := fun q => disjoint_left.mp d q
  simp only [mem_compl,mem_union]
  tauto

lemma rebuild {X : PartsM n m} (p : Part X) {i k : Fin n} (ne : i ≠ k)
    {H K : Bag m} (d : Split H K ((X i ∪ X k)ᶜ)) :
    ∃ Y, Part Y ∧ Y i = H ∧ Y k = K ∧ ∀ t, t ≠ i → t ≠ k → Y t = X t := by
  let Y (j : Fin n) := if j = i then H else if j = k then K else X j
  have un (g) : g ∈ H ∨ g ∈ K ↔ g ∈ X i ∨ g ∈ X k := by
    have s := d g
    simp only [mem_compl,mem_union] at s
    tauto
  have away (j) (ij : j ≠ i) (kj : j ≠ k) (g) (h : g ∈ X j) : g ∉ H ∧ g ∉ K :=
    not_or.mp (mt (un g).mp (not_or.mpr ⟨disjoint_left.mp (p.1 _ _ ij) h,disjoint_left.mp (p.1 _ _ kj) h⟩))
  refine ⟨Y,⟨?_,?_⟩,by simp [Y],by simp [Y,ne.symm],fun t ti tk => by simp [Y,ti,tk]⟩
  · intro x y xy
    refine disjoint_left.mpr ?_
    intro g a b
    have s := d g
    have old : g ∈ X x → g ∉ X y := fun t => disjoint_left.mp (p.1 x y xy) t
    have u := fun (ix : x ≠ i) (kx : x ≠ k) => away x ix kx g
    have w := fun (iy : y ≠ i) (ky : y ≠ k) => away y iy ky g
    unfold Y at a b
    split_ifs at a b <;> grind
  · intro g
    by_cases h : g ∈ X i ∨ g ∈ X k
    · rcases (un g).mpr h with a|a
      · exact ⟨i,by simpa [Y] using a⟩
      · exact ⟨k,by simpa [Y,ne.symm] using a⟩
    obtain ⟨t,ht⟩ := p.2 g
    have ti : t ≠ i := by rintro rfl; exact h (Or.inl ht)
    have tk : t ≠ k := by rintro rfl; exact h (Or.inr ht)
    exact ⟨t,by simpa [Y,ti,tk] using ht⟩

lemma protected_parts {X : PartsM n m} (hv : ∀ j, is_monotone_valuation (v j))
    (_p : Part X) {i k : Fin n} (ne : i ≠ k) (res : Resistant v (X i) (X k)) :
    NoShortfall v X (univ \ {i,k}) := by
  intro r _ j nj g hg Y py fixed all t ht
  have eqi := fixed i (by simp)
  have eqk := fixed k (by simp)
  have jk : j = i ∨ j = k := by simp at nj; tauto
  exfalso
  rcases jk with e|e
  case inr =>
    subst j
    apply res.1
    refine ⟨r,?_⟩
    rw [← eqk]
    apply forward v py r _
    rw [eqk]
    exact fun z h hh => (all z h hh).trans ((hv r).2 _ _ (erase_subset _ _))
  subst j
  rw [← eqi] at hg all
  have small : ¬ Eligible v ((Y i).erase g) := by
    rw [eqi] at hg ⊢
    exact res.2.1 g hg
  let θ := v r ((Y i).erase g)
  have s := splitOf (py.1 i k ne)
  have shift := (s.swap.last.shift hg)
  have cut : Split ((Y i).erase g) (insert g (Y k)) ((Y i ∪ Y k)ᶜ) := shift.last.swap
  obtain ⟨Z,pz,zi,zk,kept⟩ := rebuild py ne cut
  have high : θ ≤ v r (insert g (Y k)) := by
    by_contra! lo
    apply small
    refine ⟨r,?_⟩
    rw [← zi]
    apply forward v pz r i
    intro l h hh
    by_cases e : l = i
    · subst l
      exact (hv r).2 _ _ (erase_subset _ _)
    rw [zi]
    by_cases f : l = k
    · subst l
      rw [zk] at hh ⊢
      exact ((hv r).2 _ _ (erase_subset _ _)).trans lo.le
    rw [kept l e f] at hh ⊢
    exact all _ _ hh
  obtain ⟨H,K,d,hk,kh,h,kb⟩ := balanced (hv r) cut θ le_rfl high
  obtain ⟨W,pw,wi,wk,rest⟩ := rebuild py ne d
  have both : Eligible v H ∧ Eligible v K := by
    constructor
    · refine ⟨r,?_⟩
      rw [← wi]
      apply forward v pw r i
      intro l a ha
      by_cases e : l = i
      · subst l
        exact (hv r).2 _ _ (erase_subset _ _)
      rw [wi]
      by_cases f : l = k
      · subst l
        rw [wk] at ha ⊢
        exact hk _ ha
      rw [rest l e f] at ha ⊢
      exact (all _ _ ha).trans h
    · refine ⟨r,?_⟩
      rw [← wk]
      apply forward v pw r k
      intro l a ha
      by_cases e : l = k
      · subst l
        exact (hv r).2 _ _ (erase_subset _ _)
      rw [wk]
      by_cases f : l = i
      · subst l
        rw [wi] at ha ⊢
        exact kh _ ha
      rw [rest l f e] at ha ⊢
      exact (all _ _ ha).trans kb
  have dis : Disjoint H K := disjoint_left.mpr fun x u => (d x).2.1 u
  have same : H ∪ K = X i ∪ X k := by
    rw [← eqi,← eqk]
    ext x
    have s := d x
    simp only [mem_compl,mem_union] at s ⊢
    tauto
  exact res.2.2 H K dis same both.1 both.2

lemma start {i k : Fin n} (ne : i ≠ k) (hn : 3 ≤ n) {S P : Bag m} (d : Disjoint S P) :
    ∃ X : PartsM n m, Part X ∧ X i = S ∧ X k = P := by
  have sc : ({i,k} : Finset (Fin n)).card = 2 := by simp [ne]
  obtain ⟨l,_,hl⟩ := exists_mem_notMem_of_card_lt_card (s := ({i,k} : Finset (Fin n)))
    (t := univ) (by rw [sc,card_univ,Fintype.card_fin]; omega)
  simp only [mem_insert, mem_singleton, not_or] at hl
  let σ (g : Fin m) := if g ∈ S then i else if g ∈ P then k else l
  refine ⟨bundle_of σ,⟨?_,?_⟩,?_,?_⟩
  · intro x y xy
    exact disjoint_left.mpr fun _ a b => xy ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  · intro g
    exact ⟨σ g,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  · ext g
    simp only [bundle_of,σ,mem_filter,mem_univ,true_and]
    split_ifs <;> grind
  · ext g
    have h : g ∈ S → g ∉ P := fun t => disjoint_left.mp d t
    simp only [bundle_of,σ,mem_filter,mem_univ,true_and]
    split_ifs <;> grind

end SeatPacking
open SeatPacking JointCut EpistemicTriple Finset

theorem epistemic_packing_exchange {m n : ℕ} {v : ProfileM n m} (hn : 3 ≤ n)
    (hv : ∀ j, is_monotone_valuation (v j)) {S P : Bag m}
    (dis : Disjoint S P) (stable : Resistant v S P) {i k : Fin n} (ne : i ≠ k) :
    ∃ Y : PartsM n m, Part Y ∧ Y i = S ∧ Y k = P ∧
      ∀ j, j ≠ i → j ≠ k → is_alpha_eefx_bundle (v j) n 1 (Y j) ∧
        Safe (v j) (Y j) S ∧ Safe (v j) (Y j) P := by
  obtain ⟨X,p,u,w⟩ := start ne hn dis
  have protect := protected_parts hv p ne (by rwa [u,w])
  obtain ⟨Y,py,locked,good⟩ := epistemic_frozen_deletions hv _ X p protect
  refine ⟨Y,py,(locked i (by simp)).trans u,(locked k (by simp)).trans w,?_⟩
  intro j ji jk
  have h := good j (by simp [ji,jk])
  rw [← u,← w]
  exact ⟨h.1,h.2 i (by simp),h.2 k (by simp)⟩
