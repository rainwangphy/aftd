import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle

/-!
# epistemic_hitting_forward

Topic: fair_division   Node: a6218c9da2e3

Provenance: helper lemma. OP-4721, IN-3658. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. A hitting condition for obtaining a forward certificate, suggested by the minimal infeasible sets of arXiv:2612.44756 Section 3.

Suppose a family of allocations hits every list of n pairwise disjoint bundles in the following sense. Some bundle in each list fits inside the bundle assigned to r in a member of the family. For any monotone valuation of r, some member then gives r both her full maximin share and an EEFX certificate.
-/

namespace EpistemicHit
open Finset
open scoped Classical
variable {m k n : ℕ}

def Apart (X : Fin k → Finset (Fin m)) : Prop := ∀ i j, i ≠ j → Disjoint (X i) (X j)

theorem prepend {U W : Finset (Fin m)} {X : Fin k → Finset (Fin m)}
    (apart : Apart X) (small : ∀ i, X i ⊆ U \ W) :
    Apart (Fin.cons W X : Fin (k+1) → Finset (Fin m)) := by
  have ds (j) : Disjoint W (X j) :=
    disjoint_left.mpr fun _ hw hx => (mem_sdiff.mp (small j hx)).2 hw
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [ds,fun i => (ds i).symm]
  exact apart _ _

theorem peel (K : Finset (Fin m) → Prop)
    (down : ∀ A B, A ⊆ B → K B → K A) (k : ℕ) (U : Finset (Fin m)) :
    (∃ X : Fin k → Finset (Fin m), Apart X ∧ ((univ.biUnion X) = U) ∧
      ∀ i, ∀ g ∈ X i, K ((X i).erase g)) ∨
    (∃ X : Fin k → Finset (Fin m), Apart X ∧ (∀ i, X i ⊆ U ∧ ¬ K (X i)) ∧
      ∃ g ∈ U, ∀ i, g ∉ X i) := by
  induction k generalizing U with
  | zero =>
    by_cases h : U.Nonempty
    · obtain ⟨g,hg⟩ := h
      exact Or.inr ⟨fun _ => ∅,by simp [Apart],by simp,g,hg,by simp⟩
    · exact Or.inl ⟨fun _ => ∅,by simp [Apart],by simp [not_nonempty_iff_eq_empty.mp h],by simp⟩
  | succ k ih =>
    obtain ⟨W,sub,safe,crit⟩ : ∃ W, W ⊆ U ∧ (∀ g ∈ W, K (W.erase g)) ∧ (W = U ∨ ¬K W) := by
      by_cases h : K U
      · exact ⟨U,Subset.refl _,fun g _ => down _ _ (erase_subset g U) h,Or.inl rfl⟩
      let C := U.powerset.filter (fun A => ¬ K A)
      obtain ⟨W,hw,minW⟩ := exists_min_image C card
        ⟨U,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩⟩
      obtain ⟨sub,nk⟩ := mem_filter.mp hw
      refine ⟨W,mem_powerset.mp sub,?_,Or.inr nk⟩
      intro g hg
      by_contra bad
      exact (card_erase_lt_of_mem hg).not_ge (minW _
        (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp sub)),bad⟩))
    rcases ih (U \ W) with ⟨X,ds,cover,hx⟩|⟨X,ds,hx,g,hg,free⟩
    · have small (i) : X i ⊆ U \ W := fun t ht => cover ▸ mem_biUnion.mpr ⟨i,mem_univ _,ht⟩
      refine Or.inl ⟨_,prepend ds small,?_,?_⟩
      · ext t
        constructor
        · intro h
          obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
          cases i using Fin.cases with
          | zero => exact sub (by simpa using hi)
          | succ i => exact (mem_sdiff.mp (small i (by simpa using hi))).1
        · intro ht
          by_cases tw : t ∈ W
          · exact mem_biUnion.mpr ⟨0,mem_univ _,by simpa using tw⟩
          have hh : t ∈ univ.biUnion X := by rw [cover]; exact mem_sdiff.mpr ⟨ht,tw⟩
          obtain ⟨i,_,hi⟩ := mem_biUnion.mp hh
          exact mem_biUnion.mpr ⟨i.succ,mem_univ _,by simpa using hi⟩
      · intro i
        cases i using Fin.cases
        · simpa using safe
        · simpa using hx _
    · obtain ⟨gu,gw⟩ := mem_sdiff.mp hg
      have nw : ¬ K W := crit.resolve_left (fun eq => gw (eq.symm ▸ gu))
      refine Or.inr ⟨_,prepend ds (fun i => (hx i).1),?_,g,gu,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simpa using And.intro sub nw
        | succ i =>
          simpa using And.intro ((hx i).1.trans sdiff_subset) (hx i).2
      · intro i
        cases i using Fin.cases with
        | zero => simpa using gw
        | succ i => simpa using free i

def Hits (T : (Fin m → Fin n) → Prop) (r : Fin n) : Prop :=
  ∀ X : Fin n → Finset (Fin m), Apart X → ∃ i σ, T σ ∧ X i ⊆ bundle_of σ r

end EpistemicHit

open EpistemicHit Finset
open scoped Classical

theorem epistemic_hitting_forward {k m : ℕ} {T : (Fin m → Fin (k+1)) → Prop} (r : Fin (k+1)) (hit : Hits T r)
    (u : Finset (Fin m) → ℝ) (hu : is_monotone_valuation u) :
    ∃ σ, T σ ∧ maximin_share u (k+1) ≤ u (bundle_of σ r) ∧ is_alpha_eefx_bundle u (k+1) 1 (bundle_of σ r) := by
  obtain ⟨_,ρ,good,_⟩ := hit (fun _ => ∅) (by simp [Apart])
  let C := univ.filter T
  let w (σ : Fin m → Fin (k+1)) := u (bundle_of σ r)
  obtain ⟨η,he,maxv⟩ := exists_max_image C w ⟨ρ,mem_filter.mpr ⟨mem_univ _,good⟩⟩
  obtain ⟨σ,hs,maxc⟩ := exists_max_image (C.filter (fun τ => w τ = w η))
    (fun τ => (bundle_of τ r).card) ⟨η,mem_filter.mpr ⟨he,rfl⟩⟩
  obtain ⟨hc,eq⟩ := mem_filter.mp hs
  let S := bundle_of σ r
  let K (A : Finset (Fin m)) := ∃ τ, T τ ∧ A ⊆ bundle_of τ r
  have low (A) (ha : K A) : u A ≤ u S := by
    obtain ⟨τ,ht,sub⟩ := ha
    exact (hu.2 _ _ sub).trans ((maxv τ (mem_filter.mpr ⟨mem_univ _,ht⟩)).trans_eq eq.symm)
  have down (A B) (h : A ⊆ B) (hb : K B) : K A := by
    obtain ⟨τ,ht,hb⟩ := hb
    exact ⟨τ,ht,h.trans hb⟩
  refine ⟨σ,(mem_filter.mp hc).2,?_,?_⟩
  · unfold maximin_share
    apply ciSup_le
    intro ρ
    have apart : Apart (bundle_of ρ) := by
      intro i j ne
      exact disjoint_left.mpr fun _ h g => ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp g).2)
    obtain ⟨i,τ,ht,inc⟩ := hit _ apart
    exact (ciInf_le (Set.finite_range (fun j => u (bundle_of ρ j))).bddBelow i).trans
      (low _ ⟨τ,ht,inc⟩)
  rcases peel K down k (univ \ S) with ⟨X,ds,cov,h⟩|⟨X,ds,hx,g,hg,free⟩
  · exact ⟨X,ds,cov,fun i t ht => by rw [one_mul]; exact low _ (h i t ht)⟩
  have ng := (mem_sdiff.mp hg).2
  have small (i) : X i ⊆ univ \ insert g S := by
    intro t ht
    obtain ⟨ht',ns⟩ := mem_sdiff.mp ((hx i).1 ht)
    exact mem_sdiff.mpr ⟨ht',fun hi => (mem_insert.mp hi).elim (fun h => free i (h ▸ ht)) ns⟩
  obtain ⟨j,τ,ht,sub⟩ := hit _ (prepend ds small)
  exfalso
  cases j using Fin.cases with
  | succ i => exact (hx i).2 ⟨τ,ht,by simpa using sub⟩
  | zero =>
    have sub' : insert g S ⊆ bundle_of τ r := by simpa using sub
    have tc : τ ∈ C := mem_filter.mpr ⟨mem_univ _,ht⟩
    have te : w τ = w η := le_antisymm (maxv τ tc)
      (eq.symm.trans_le (hu.2 _ _ ((subset_insert _ _).trans sub')))
    have bigger := (card_lt_card (ssubset_insert ng)).trans_le (card_le_card sub')
    exact bigger.not_ge (maxc τ (mem_filter.mpr ⟨tc,te⟩))
