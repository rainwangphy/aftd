import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxEnvyFreeParetoRound
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_efficient_ordered_extension

Topic: fair_division   Node: 50edcbb5fde7

Provenance: helper lemma. OP-7, IN-4019. General completion question following efx_envy_free_pareto_round, step 72. Compare arXiv:2612.45371, Theorem 11 on three agents with two reference bundles, and arXiv:2503.01368 on extension with fixed goods. The sufficient direction of the prescribed-order characterization.

For nonnegative additive rows let X be envy-free and Pareto efficient among partial allocations with the same multiset of bundle sizes. There is a ranking of agents such that every EFX assignment of the unallocated goods in which earlier agents do not envy later agents extends X to complete EFX by union, with no restriction on the number of unallocated goods.
-/

set_option maxHeartbeats 1400000
namespace EfxOrder
open EfxRound EfxTwin Finset

variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {X : Fin n → Bag m} {U : Bag m}

lemma safeOrder (dis : is_partial_allocation X) (ef : Calm u X)
    (free : ∀ i, Disjoint U (X i)) (opt : FullEff u X univ) (R : Finset (Fin n)) :
    ∃ r : Fin n → ℕ, (∀ i ∈ R, ∀ j ∈ R, r i = r j → i = j) ∧
    ∀ i ∈ R, ∀ j ∈ R, r j < r i → ∀ g ∈ U, Pass (u i) (X i) (insert g (X j)) := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases empty : R = ∅
    · exact ⟨fun _ => 0,by simp [empty]⟩
    obtain ⟨s,sr,safe⟩ := opt.choose dis (fun _ => subset_univ _) ef
      (nonempty_iff_ne_empty.mpr empty)
    obtain ⟨r,inj,prev⟩ := ih (R.erase s) (erase_ssubset sr)
    refine ⟨fun i => if i = s then 0 else r i + 1,?_,?_⟩
    · intro i ir j jr eq
      dsimp only at eq
      by_cases hi : i = s
      · by_cases hj : j = s
        · exact hi.trans hj.symm
        simp [hi,hj] at eq
      by_cases hj : j = s
      · simp [hi,hj] at eq
      rw [if_neg hi,if_neg hj] at eq
      exact inj i (mem_erase.mpr ⟨hi,ir⟩) j (mem_erase.mpr ⟨hj,jr⟩) (Nat.succ.inj eq)
    intro i ir j jr lt g gu
    by_cases sj : j = s
    · subst j
      exact safe i ir g (mem_univ g) (fun a => disjoint_left.mp (free a) gu)
    have si : i ≠ s := by
      rintro rfl
      simp at lt
    simp only [if_neg sj,if_neg si] at lt
    exact prev i (mem_erase.mpr ⟨si,ir⟩) j (mem_erase.mpr ⟨sj,jr⟩)
      (Nat.lt_of_succ_lt_succ lt) g gu

lemma passUnion (hu : ∀ i g, 0 ≤ u i g) (ef : Calm u X)
    (free : ∀ i, Disjoint U (X i)) (r : Fin n → ℕ) (inj : Function.Injective r)
    (safe : ∀ i j, r j < r i → ∀ g ∈ U, Pass (u i) (X i) (insert g (X j)))
    (B : Fin n → Bag m) (sub : ∀ i, B i ⊆ U)
    (pass : ∀ i j, i ≠ j → Pass (u i) (B i) (B j))
    (ord : ∀ i j, r i < r j → EfxTwin.V (u i) (B j) ≤ EfxTwin.V (u i) (B i))
    (i j : Fin n) (ne : i ≠ j) :
    Pass (u i) (X i ∪ B i) (X j ∪ B j) := by
  intro x hx
  have total (k) : EfxTwin.V (u i) (X k ∪ B k) =
      EfxTwin.V (u i) (X k) + EfxTwin.V (u i) (B k) :=
    sum_union ((free k).mono_left (sub k)).symm
  have cut (A : Bag m) (z) (hz : z ∈ A) :
      EfxTwin.V (u i) (A.erase z) + u i z = EfxTwin.V (u i) A :=
    sum_erase_add _ _ hz
  have val := cut _ _ hx
  rw [total] at val ⊢
  by_cases xb : x ∈ B j
  · linarith only [val,ef i j,cut _ _ xb,pass i j ne x xb]
  have xj := (mem_union.mp hx).resolve_right xb
  by_cases low : EfxTwin.V (u i) (B j) ≤ EfxTwin.V (u i) (B i)
  · linarith only [val,ef i j,low,hu i x]
  have lt : r j < r i := (lt_or_gt_of_ne (inj.ne ne)).resolve_left
    (fun h => low (ord i j h))
  have non : (B j).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro e
    apply low
    rw [e]
    unfold EfxTwin.V additive_valuation
    rw [sum_empty]
    exact sum_nonneg fun z _ => hu i z
  obtain ⟨g,gb⟩ := non
  have gu := sub j gb
  have ins : EfxTwin.V (u i) (insert g (X j)) = u i g + EfxTwin.V (u i) (X j) :=
    sum_insert (disjoint_left.mp (free j) gu)
  have xi : x ∈ insert g (X j) := mem_insert_of_mem xj
  linarith only [val,ins,cut _ _ xi,cut _ _ gb,safe i j lt g gu x xi,pass i j ne g gb]

end EfxOrder
open EfxRound EfxTwin Finset

theorem efx_efficient_ordered_extension {m n : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (X : Fin n → Bag m) (U : Bag m)
    (dis : is_partial_allocation X) (ef : Calm u X)
    (free : ∀ i, Disjoint U (X i)) (full : ∀ g, g ∈ U ∨ ∃ i, g ∈ X i)
    (opt : FullEff u X univ) :
    ∃ rank : Fin n → ℕ, Function.Injective rank ∧
      ∀ B : Fin n → Bag m, is_partial_allocation B → (∀ i, B i ⊆ U) →
        (∀ g ∈ U, ∃ i, g ∈ B i) → (∀ i j, i ≠ j → Pass (u i) (B i) (B j)) →
        (∀ i j, rank i < rank j → EfxTwin.V (u i) (B j) ≤ EfxTwin.V (u i) (B i)) →
        ∃ σ, is_efx_goods u σ ∧ ∀ i, bundle_of σ i = X i ∪ B i := by
  classical
  obtain ⟨r,inj,safe⟩ := EfxOrder.safeOrder dis ef free opt univ
  have ri : Function.Injective r := fun i j => inj i (mem_univ i) j (mem_univ j)
  refine ⟨r,ri,?_⟩
  intro B db sub cov pass ord
  have sep (i j) : Disjoint (B i) (X j) := (free j).mono_left (sub i)
  have dx : is_partial_allocation (fun i => X i ∪ B i) :=
    fun i j ne => disjoint_union_left.mpr ⟨disjoint_union_right.mpr
      ⟨dis _ _ ne,(sep j i).symm⟩,disjoint_union_right.mpr ⟨sep i j,db _ _ ne⟩⟩
  have all (g) : ∃ i, g ∈ X i ∪ B i := by
    rcases full g with gu|⟨i,gi⟩
    · obtain ⟨i,gi⟩ := cov g gu
      exact ⟨i,mem_union_right _ gi⟩
    exact ⟨i,mem_union_left _ gi⟩
  choose σ hs using all
  have eq (i) : bundle_of σ i = X i ∪ B i := by
    ext g
    constructor
    · intro hg
      have hh := (mem_filter.mp hg).2
      exact hh ▸ hs g
    intro hg
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra hn
    exact disjoint_left.mp (dx _ _ hn) (hs g) hg
  refine ⟨σ,?_,eq⟩
  intro i j ne g hg
  rw [eq] at hg
  rw [eq,eq]
  exact EfxOrder.passUnion hu ef free r ri
    (fun a b => safe a (mem_univ a) b (mem_univ b)) B sub pass ord i j ne g hg
