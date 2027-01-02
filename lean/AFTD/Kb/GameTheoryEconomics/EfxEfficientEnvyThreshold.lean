import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxEnvyFreeParetoRound
import AFTD.Kb.GameTheoryEconomics.EfxEfficientIntersectingRound
import AFTD.Kb.GameTheoryEconomics.EfxSpareOffers
import AFTD.Kb.GameTheoryEconomics.EfxEfficientOneSpareLoss
import AFTD.Kb.GameTheoryEconomics.EfxEfficientTwoSpareLoss
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.EfxEfficientIntersectingObjections
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation

/-!
# efx_efficient_envy_threshold

Topic: fair_division   Node: 39b34c392ef4

Provenance: original. Related work: OP-7, IN-4019. Steps 70, 72 and 75. Compare arXiv:2612.45371 Section 4 on completion, arXiv:2612.11073 on universally small goods and arXiv:2102.10654 Section 4 on charity. Sharp boundary combining the two different obstructions and the general marked trade.

For every natural n,s,t with n≥4 and s≤n, the following universal guarantee is equivalent to s*t≤1. For every number m of goods and strictly positive real utilities u, take disjoint initial pairs X(i) of size two with a disjoint pool U covering all remaining goods and having at most s goods. For all i,j including i=j, every deletion from X(j) is worth strictly less to i than X(i), and every i strictly prefers X(i) to the full pool U. Assume Pareto efficiency for the multiset of sizes. For every partial Y of disjoint subsets of all goods and permutation p matching its sizes |Y(i)|=|X(p(i))|, if everyone receives at least their old payment then everyone receives at most their old payment. Also assume EfxEdgeBudget.AtMost u X t, meaning every collection of directed ordinary envy edges with pairwise disjoint endpoints has size at most t. The guarantee is the existence of a complete EFX allocation paying everyone at least her initial utility, with free redistribution of all items.
-/

set_option maxHeartbeats 1400000
namespace EfxEdgeBudget
open Finset EfxTwin EfxCollision EfxRound
variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {X : Fin n → Bag m}

def AtMost (u : Fin n → Fin m → ℝ) (X : Fin n → Bag m) (t : ℕ) :=
  ∀ E : Finset (Fin n × Fin n),
    (∀ e ∈ E, additive_valuation (u e.1) (X e.1) < additive_valuation (u e.1) (X e.2)) →
    (∀ e ∈ E, ∀ f ∈ E, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2 ∧ e.1 ≠ f.2 ∧ f.1 ≠ e.2) →
    E.card ≤ t

lemma calm0 (h : AtMost u X 0) : Calm u X := by
  intro i j
  by_contra! lt
  have a := h {(i,j)} (by simpa using lt) (by simp)
  simp at a

lemma intersect1 (h : AtMost u X 1) : Intersect u X univ := by
  intro i _ j _ k _ l _ e f ik jl il kj
  have ne : (i,j) ≠ (k,l) := by simp [ik]
  have a := h {(i,j),(k,l)} (by simpa using And.intro e f) (by
    simp only [mem_insert,mem_singleton]
    rintro x (rfl|rfl) y (rfl|rfl) nxy
    · exact (nxy rfl).elim
    · exact ⟨ik,jl,il,kj⟩
    · exact ⟨ik.symm,jl.symm,kj,il⟩
    exact (nxy rfl).elim)
  simp [ne] at a

lemma small {t : ℕ} (S : Finset (Fin n × Fin n)) (sz : S.card ≤ t)
    (edges : ∀ i j, additive_valuation (u i) (X i) < additive_valuation (u i) (X j) → (i,j) ∈ S) :
    AtMost u X t := by
  intro E he _
  exact (card_le_card (show E ⊆ S from fun e h => edges _ _ (he e h))).trans sz

end EfxEdgeBudget
open Finset EfxTwin EfxRound EfxCollision EfxEdgeBudget

theorem efx_efficient_envy_threshold (n s t : ℕ) (hn : 4 ≤ n) (hs : s ≤ n) :
    (∀ (m : ℕ) (u : Fin n → Fin m → ℝ), (∀ i g, 0 < u i g) →
      ∀ (X : Fin n → Finset (Fin m)) (U : Finset (Fin m)), U.card ≤ s →
        is_partial_allocation X → (∀ i, (X i).card = 2) →
        (∀ i j, ∀ x ∈ X j, additive_valuation (u i) ((X j).erase x) < additive_valuation (u i) (X i)) →
        (∀ i, additive_valuation (u i) U < additive_valuation (u i) (X i)) →
        (∀ i, Disjoint U (X i)) → (∀ g, g ∈ U ∨ ∃ i, g ∈ X i) →
        (∀ (Y : Fin n → Finset (Fin m)) (p : Equiv.Perm (Fin n)), is_partial_allocation Y →
          (∀ i, Y i ⊆ Finset.univ) → (∀ i, (Y i).card = (X (p i)).card) →
          (∀ i, additive_valuation (u i) (X i) ≤ additive_valuation (u i) (Y i)) →
          ∀ i, additive_valuation (u i) (Y i) ≤ additive_valuation (u i) (X i)) → EfxEdgeBudget.AtMost u X t →
        ∃ σ, is_efx_goods u σ ∧ ∀ i, additive_valuation (u i) (X i) ≤ additive_valuation (u i) (bundle_of σ i)) ↔
      s * t ≤ 1 := by
  constructor
  · intro all
    by_contra! high
    have sp : 0 < s := Nat.pos_of_ne_zero (by intro e; simp [e] at high)
    have tp : 0 < t := Nat.pos_of_ne_zero (by intro e; simp [e] at high)
    let a : Fin n := ⟨0,by omega⟩
    let b : Fin n := ⟨1,by omega⟩
    by_cases two : 2 ≤ t
    · obtain ⟨u,X,g,h,dis,pairs,free,full,low,fair,envy,_,opt,no⟩ :=
        efx_efficient_one_spare_loss n hn
      let c : Fin n := ⟨2,by omega⟩
      let d : Fin n := ⟨3,by omega⟩
      have bd : AtMost u X t := by
        apply EfxEdgeBudget.small {(a,b),(c,d)} ((card_insert_le _ _).trans (by simpa using two))
        intro i j lt
        rcases (envy i j).mp lt with ⟨hi,hj⟩|⟨hi,hj⟩
        · exact mem_insert.mpr (.inl (Prod.ext (Fin.ext hi) (Fin.ext hj)))
        exact mem_insert.mpr (.inr (mem_singleton.mpr (Prod.ext (Fin.ext hi) (Fin.ext hj))))
      obtain ⟨σ,ef,paid⟩ := all _ u (fun i g => (h i g).1) X {g} (by rw [card_singleton]; omega)
        dis pairs fair low (fun i => disjoint_singleton_left.mpr (free i))
        (fun x => by simpa using full x) opt bd
      obtain ⟨i,lt⟩ := no σ ef
      exact lt.not_ge (paid i)
    have te : t = 1 := by omega
    rw [te,mul_one] at high
    obtain ⟨u,X,g,w,h,dis,pairs,ne,free,full,low,fair,envy,opt,no⟩ :=
      efx_efficient_two_spare_loss n (by omega)
    have bd : AtMost u X t := by
      apply EfxEdgeBudget.small {(a,b)} (by simp [te])
      intro i j lt
      obtain ⟨hi,hj⟩ := (envy i j).mp lt
      exact mem_singleton.mpr (Prod.ext (Fin.ext hi) (Fin.ext hj))
    obtain ⟨σ,ef,paid⟩ := all _ u (fun i x => (h i x).1) X {g,w} (by simp [ne]; omega)
      dis pairs fair (fun i => (low i).1.trans (low i).2)
      (fun i => disjoint_insert_left.mpr ⟨(free i).1,disjoint_singleton_left.mpr (free i).2⟩)
      (fun x => by simpa [or_assoc] using full x) opt bd
    obtain ⟨i,lt⟩ := no σ ef
    exact lt.not_ge ((low i).2.le.trans (paid i))
  intro low m u hu X U size dis _ fair _ free full opt bd
  have pos (i g) := (hu i g).le
  have pass : ∀ i j, i ≠ j → Pass (u i) (X i) (X j) :=
    fun i j _ x hx => (fair i j x hx).le
  suffices out : ∃ σ, is_efx_goods u σ ∧ ∀ i, X i ⊆ bundle_of σ i by
    obtain ⟨σ,h,keep⟩ := out
    exact ⟨σ,h,fun i => sum_le_sum_of_subset_of_nonneg (keep i) (fun x _ _ => pos i x)⟩
  by_cases z : s = 0
  · have e : U = ∅ := card_eq_zero.mp (by omega)
    obtain ⟨σ,h,keep⟩ := efx_spare_offers u pos X U dis pass free full
      (fun g gu => (notMem_empty _ (e ▸ gu)).elim)
    exact ⟨σ,h,fun i => (keep i).1⟩
  by_cases y : t = 0
  · subst t
    obtain ⟨σ,h,keep⟩ := efx_envy_free_pareto_round u pos X U dis (EfxEdgeBudget.calm0 bd)
      free full (size.trans hs) opt
    exact ⟨σ,h,fun i => (keep i).1⟩
  have l : s ≤ 1 := (Nat.le_mul_of_pos_right s (by omega : 0 < t)).trans low
  have e : s = 1 := by omega
  rw [e,one_mul] at low
  have h : t = 1 := by omega
  subst t
  exact efx_efficient_intersecting_round (by omega) u pos X U dis pass free full opt
    (size.trans l) (EfxEdgeBudget.intersect1 bd)
