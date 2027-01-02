import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxEnvyFreeParetoRound
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation

/-!
# efx_spare_offers

Topic: fair_division   Node: fb8093644a2a

Provenance: original. Related work: OP-7, IN-4019. Steps 70, 72 and 75. Compare arXiv:2612.45371 Section 4 on completion, arXiv:2612.11073 on universally small goods and arXiv:2102.10654 Section 4 on charity. Experiments 102757 and 102785. The tool efx_spare_offers tests only forced recipients when enumerating injections. The step 72 rule has a common order while the offers can have different eligible recipients.

For arbitrary n,m and nonnegative real additive utilities u, let X be a partial assignment of disjoint bundles, with all distinct agents passing every single deletion from the other's bundle. Let U be a pool disjoint from each X(i), with every good either in U or assigned. Assume EfxOffer.Openings u X U. This means that for every g in U and every subset T of agents matched injectively to other goods b(i) in U that they weakly prefer to g, some recipient j outside T meets the following condition for each i different from j. Either i covers every deletion from X(j) plus g at her current utility, or i lies in T and her utility plus the value of b(i) covers all of X(j). Then there exists a complete EFX assignment σ retaining X(i) for every i and giving each i at most one additional item.
-/

set_option maxHeartbeats 1400000
namespace EfxOffer
open Finset EfxTwin
variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {X B : Fin n → Finset (Fin m)} {U : Finset (Fin m)}

/-- For each spare, price any set of agents by distinct weakly preferred alternatives.
Some unpriced recipient has all objections covered by these prices. -/
def Openings (u : Fin n → Fin m → ℝ) (X : Fin n → Finset (Fin m)) (U : Finset (Fin m)) :=
  ∀ g ∈ U, ∀ (T : Finset (Fin n)) (b : Fin n → Fin m),
    Set.InjOn b ↑T → (∀ i ∈ T, b i ∈ U.erase g ∧ u i g ≤ u i (b i)) →
    ∃ j ∉ T, ∀ i, i ≠ j → (∀ x ∈ insert g (X j), additive_valuation (u i) ((insert g (X j)).erase x) ≤ additive_valuation (u i) (X i)) ∨
      (i ∈ T ∧ additive_valuation (u i) (X j) ≤ additive_valuation (u i) (X i) + u i (b i))

def Fits (u : Fin n → Fin m → ℝ) (X : Fin n → Finset (Fin m)) (U : Finset (Fin m)) (B : Fin n → Finset (Fin m)) :=
  is_partial_allocation B ∧ (∀ i, B i ⊆ U) ∧ (∀ i, (B i).card ≤ 1) ∧
    ∀ i j, i ≠ j → Pass (u i) (X i ∪ B i) (X j ∪ B j)

noncomputable def merit (u : Fin n → Fin m → ℝ) (B : Fin n → Finset (Fin m)) (i : Fin n) :=
  additive_valuation (u i) (B i) + ((B i).card : ℝ)

lemma Fits.cover (hu : ∀ i g, 0 ≤ u i g)
    (fair : ∀ i j, i ≠ j → Pass (u i) (X i) (X j))
    (free : ∀ i, Disjoint U (X i)) (h : Openings u X U)
    (r : Fits u X U B) (top : ∀ C, Fits u X U C → ∑ i, merit u C i ≤ ∑ i, merit u B i) :
    ∀ g ∈ U, ∃ i, g ∈ B i := by
  classical
  intro g gu
  by_contra! none
  obtain ⟨db,sb,cb,old⟩ := r
  let T := univ.filter fun i => ∃ x ∈ B i, u i g ≤ u i x
  have choose (i) : ∃ x, i ∈ T → x ∈ B i ∧ u i g ≤ u i x := by
    by_cases e : i ∈ T
    · obtain ⟨x,xi,xg⟩ := (mem_filter.mp e).2
      exact ⟨x,fun _ => ⟨xi,xg⟩⟩
    exact ⟨g,fun f => (e f).elim⟩
  choose b hb using choose
  have inj : Set.InjOn b ↑T := by
    intro i it j jt eq
    by_contra ne
    exact disjoint_left.mp (db _ _ ne) (hb i it).1 (eq.symm ▸ (hb j jt).1 : b i ∈ B j)
  have prices (i) (it : i ∈ T) : b i ∈ U.erase g ∧ u i g ≤ u i (b i) :=
    ⟨mem_erase.mpr ⟨fun eq => none i (eq ▸ (hb i it).1),sb _ (hb i it).1⟩,(hb i it).2⟩
  obtain ⟨s,out,ok⟩ := h g gu T b inj prices
  let C := fun i => if i = s then ({g} : Finset (Fin m)) else B i
  have cs : C s = {g} := if_pos rfl
  have rest (i) (ne : i ≠ s) : C i = B i := if_neg ne
  have gain : additive_valuation (u s) (B s) ≤ u s g ∧ merit u B s < merit u C s := by
    unfold merit additive_valuation
    rw [cs,sum_singleton,card_singleton]
    by_cases e : B s = ∅
    · rw [e,sum_empty,card_empty]
      push_cast
      exact ⟨hu _ _,by linarith [hu s g]⟩
    have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
    have sz := cb s
    obtain ⟨x,hx⟩ := card_eq_one.mp (show (B s).card = 1 by omega)
    have lt : u s x < u s g := lt_of_not_ge fun le =>
      out (mem_filter.mpr ⟨mem_univ _,x,by simp [hx],le⟩)
    rw [hx,sum_singleton,card_singleton]
    exact ⟨lt.le,by linarith⟩
  have sub (i) : C i ⊆ U := by
    by_cases e : i = s
    · rw [e,cs]; exact singleton_subset_iff.mpr gu
    rw [rest i e]; exact sb _
  have total (i) (Z : Fin n → Finset (Fin m)) (sz : ∀ j, Z j ⊆ U) :
      additive_valuation (u i) (X i ∪ Z i) = additive_valuation (u i) (X i) + additive_valuation (u i) (Z i) :=
    sum_union ((free i).mono_left (sz i)).symm
  have up (i) : additive_valuation (u i) (X i ∪ B i) ≤ additive_valuation (u i) (X i ∪ C i) := by
    by_cases e : i = s
    · subst i
      rw [total _ _ sb,total _ _ sub,cs]
      exact add_le_add le_rfl (by simpa only [additive_valuation,sum_singleton] using gain.1)
    rw [rest i e]
  have better : ∑ i, merit u B i < ∑ i, merit u C i := by
    refine sum_lt_sum (fun i _ => ?_) ⟨s,mem_univ _,gain.2⟩
    by_cases e : i = s
    · rw [e]; exact gain.2.le
    unfold merit
    rw [rest i e]
  refine better.not_ge (top C ⟨?_,sub,?_,?_⟩)
  · intro i j ij
    by_cases e : i = s
    · subst i
      rw [cs,rest j ij.symm]
      exact disjoint_singleton_left.mpr (none _)
    rw [rest i e]
    by_cases f : j = s
    · subst j
      rw [cs]
      exact disjoint_singleton_right.mpr (none _)
    rw [rest j f]
    exact db _ _ ij
  · intro i
    by_cases e : i = s
    · rw [e,cs,card_singleton]
    rw [rest i e]
    exact cb i
  intro i j ne
  by_cases js : j = s
  · subst j
    rw [cs,union_comm (X s),singleton_union]
    have le (D : Finset (Fin m)) (subD : D ⊆ C i) :
        additive_valuation (u i) D ≤ additive_valuation (u i) (C i) :=
      sum_le_sum_of_subset_of_nonneg subD (fun x _ _ => hu i x)
    rw [show Pass (u i) (X i ∪ C i) (insert g (X s)) ↔
        ∀ x ∈ insert g (X s), additive_valuation (u i) ((insert g (X s)).erase x) ≤
          additive_valuation (u i) (X i) + additive_valuation (u i) (C i) by unfold Pass EfxTwin.V; rw [total _ _ sub]]
    intro x hx
    rcases ok i ne with easy|⟨it,price⟩
    · apply (easy _ hx).trans
      exact le_add_of_nonneg_right (sum_nonneg fun y _ => hu _ y)
    have paid : u i (b i) ≤ additive_valuation (u i) (C i) := by
      simpa only [additive_valuation,sum_singleton] using
        le {b i} (singleton_subset_iff.mpr (by rw [rest i ne]; exact (hb i it).1))
    by_cases e : x = g
    · rw [e,erase_insert (disjoint_left.mp (free s) gu)]
      exact price.trans (add_le_add le_rfl paid)
    have xs := (mem_insert.mp hx).resolve_left e
    rw [erase_insert_of_ne (Ne.symm e)]
    have eq : additive_valuation (u i) (insert g ((X s).erase x)) =
        u i g + additive_valuation (u i) ((X s).erase x) :=
      sum_insert (fun a => disjoint_left.mp (free s) gu (mem_erase.mp a).2)
    rw [eq,add_comm]
    exact add_le_add (fair _ _ ne x xs) ((hb i it).2.trans paid)
  rw [rest j js]
  exact fun x hx => (old i j ne _ hx).trans (up i)
end EfxOffer
open Finset EfxTwin EfxOffer

theorem efx_spare_offers {m n : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (X : Fin n → Finset (Fin m)) (U : Finset (Fin m))
    (dis : is_partial_allocation X) (fair : ∀ i j, i ≠ j → ∀ x ∈ X j, additive_valuation (u i) ((X j).erase x) ≤ additive_valuation (u i) (X i))
    (free : ∀ i, Disjoint U (X i)) (full : ∀ g, g ∈ U ∨ ∃ i, g ∈ X i)
    (h : EfxOffer.Openings u X U) :
    ∃ σ, is_efx_goods u σ ∧ ∀ i, X i ⊆ bundle_of σ i ∧ (bundle_of σ i \ X i).card ≤ 1 := by
  classical
  let D := univ.filter (Fits u X U)
  have init : (fun _ => ∅) ∈ D := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simpa [EfxOffer.Fits,is_partial_allocation,Pass,EfxTwin.V] using fair
  obtain ⟨B,bm,top⟩ := D.exists_max_image (fun Z => ∑ i, merit u Z i) ⟨_,init⟩
  have r := (mem_filter.mp bm).2
  have cov := Fits.cover hu fair free h r (fun C t => top C (mem_filter.mpr ⟨mem_univ _,t⟩))
  obtain ⟨db,sb,cb,pass⟩ := r
  have sep (i j) : Disjoint (B i) (X j) := (free j).mono_left (sb i)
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
  refine ⟨σ,?_,?_⟩
  · intro i j ne g hg
    rw [eq] at hg
    rw [eq,eq]
    exact pass i j ne g hg
  intro i
  rw [eq]
  exact ⟨subset_union_left,(card_le_card (show (X i ∪ B i) \ X i ⊆ B i from
    fun _ t => (mem_union.mp (mem_sdiff.mp t).1).resolve_left (mem_sdiff.mp t).2)).trans (cb i)⟩
