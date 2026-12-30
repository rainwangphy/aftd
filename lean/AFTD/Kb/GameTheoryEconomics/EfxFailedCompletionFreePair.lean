import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.EfxSeated
import AFTD.Kb.GameTheoryEconomics.EfxJointVacancy
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationEraseOfMem

/-!
# efx_failed_completion_free_pair

Topic: fair_division   Node: bd71de8b0470

Provenance: original. Related work: OP-7, first conditions stage. Generalizes the use of jointly vacant bundles in arXiv:2612.45371 Definition 5 and Proposition 6 to detecting failed utility-preserving completions. Compare the partial EFX obstruction of arXiv:2002.05119, Table 3.

For n agents with strictly positive additive goods let X be a disjoint partial EFX allocation. Suppose there is no complete EFX assignment giving each agent at least her utility in X. For every agent e whatsoever, even when her original bundle X(e) is nonempty, there exist an assignment σ of all goods to the n labeled slots and an agent a different from e with all the following properties. For every i different from e, i is EFX-satisfied at her slot in σ and gets at least her utility in X. The bundles of slots a and e are jointly vacant for a, meaning that one can place these bundles at a and another slot b distinct from a in a full partition with every agent except a and b EFX-satisfied. Agent a values the minimum of her slot and slot e in σ strictly above her utility in X. For every slot j different from e including a and every g in j, agent a strictly prefers slot e to slot j with g removed.
-/

set_option maxHeartbeats 1000000
namespace EfxFlow
open Finset
variable {n m : ℕ} (u : Fin n → Fin m → ℝ) (e : Fin n)
variable (X : Fin n → Finset (Fin m))
abbrev val (i : Fin n) := additive_valuation (u i)
def good (σ : Fin m → Fin n) : Prop :=
  ∀ i, i ≠ e → val u i (X i) ≤ val u i (bundle_of σ i) ∧
    ∀ j, j ≠ e → ∀ g ∈ bundle_of σ j,
      val u i ((bundle_of σ j).erase g) ≤ val u i (bundle_of σ i)
def pair (σ : Fin m → Fin n) : Prop :=
  ∃ a, a ≠ e ∧ val u a (X a) < val u a (bundle_of σ a) ∧
    val u a (X a) < val u a (bundle_of σ e) ∧
    ∀ j, j ≠ e → ∀ g ∈ bundle_of σ j,
      val u a ((bundle_of σ j).erase g) < val u a (bundle_of σ e)
lemma begin_seating (hd : is_partial_allocation X) :
    ∃ σ : Fin m → Fin n, X e ⊆ bundle_of σ e ∧ ∀ i, i ≠ e → bundle_of σ i = X i := by
  classical
  have c (g : Fin m) : ∃ i, g ∈ X i ∨ (i = e ∧ ∀ j, g ∉ X j) := by
    by_cases h : ∃ i, g ∈ X i
    · obtain ⟨i,hi⟩ := h; exact ⟨i,Or.inl hi⟩
    exact ⟨e,Or.inr ⟨rfl,not_exists.mp h⟩⟩
  choose σ hσ using c
  have incl (i) : X i ⊆ bundle_of σ i := by
    intro g hg
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra hn
    rcases hσ g with h|h
    · exact disjoint_left.mp (hd _ _ hn) h hg
    exact h.2 i hg
  refine ⟨σ,incl e,fun i hi => Subset.antisymm ?_ (incl i)⟩
  intro g hg
  have p : σ g = i := (mem_filter.mp hg).2
  rcases hσ g with h|h
  · exact p ▸ h
  exact (hi (p.symm.trans h.1)).elim

lemma give (σ : Fin m → Fin n) {a : Fin n} (ha : a ≠ e)
    {T : Finset (Fin m)} (hT : T ⊂ bundle_of σ e) :
    ∃ ρ : Fin m → Fin n, bundle_of ρ a = T ∧ bundle_of σ a ⊂ bundle_of ρ e ∧
      ∀ i, i ≠ e → i ≠ a → bundle_of ρ i = bundle_of σ i := by
  let ρ (g : Fin m) := if g ∈ T then a else if σ g = a then e else σ g
  have src (g) (hg : g ∈ T) : σ g = e := (mem_filter.mp (hT.1 hg)).2
  refine ⟨ρ,?_,?_,?_⟩
  · ext g
    simp only [bundle_of,mem_filter,mem_univ,true_and,ρ]
    split_ifs <;> simp_all only [ne_eq, Ne.symm ha]
  · obtain ⟨g,hg,hn⟩ := exists_of_ssubset hT
    refine ⟨?_,fun rev => ha ?_⟩
    · intro k hk
      have h : σ k = a := (mem_filter.mp hk).2
      have ht : k ∉ T := fun ht => ha (h.symm.trans (src k ht))
      exact mem_filter.mpr ⟨mem_univ _,by simp [ρ,ht,h]⟩
    have he : σ g = e := (mem_filter.mp hg).2
    have mem : g ∈ bundle_of ρ e := mem_filter.mpr ⟨mem_univ _,by simp [ρ,hn,he]⟩
    exact ((mem_filter.mp (rev mem)).2 : σ g = a).symm.trans he
  intro i hi hia
  ext g
  by_cases h : g ∈ T
  · simp [bundle_of,ρ,h,src g h,Ne.symm hi,Ne.symm hia]
  by_cases he : σ g = a
  · simp [bundle_of,ρ,h,he,Ne.symm hi,Ne.symm hia]
  simp [bundle_of,ρ,h,he]

lemma step (hu : ∀ i g, 0 < u i g) (σ : Fin m → Fin n) (hs : good u e X σ)
    (no : ¬ ∀ i, i ≠ e → efx_seated u σ i) :
    ∃ ρ, good u e X ρ ∧ pair u e X ρ ∧
      (∀ i, i ≠ e → val u i (bundle_of σ i) ≤ val u i (bundle_of ρ i)) ∧
      ∃ a, a ≠ e ∧ val u a (bundle_of σ a) < val u a (bundle_of ρ a) := by
  classical
  unfold efx_seated at no
  push Not at no
  obtain ⟨i,hi,j,_,g,hg,h⟩ := no
  have je : j = e := by
    by_contra hn
    exact not_lt_of_ge ((hs i hi).2 _ hn g hg) h
  subst j
  let wants (T : Finset (Fin m)) := ∃ a, a ≠ e ∧ val u a (bundle_of σ a) < val u a T
  let D := (bundle_of σ e).erase g
  let F := D.powerset.filter wants
  obtain ⟨T,ht,opt⟩ := F.exists_min_image card
    ⟨D,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),i,hi,h⟩⟩
  obtain ⟨sub,a,ha,win⟩ := mem_filter.mp ht
  have proper : T ⊂ bundle_of σ e := ⟨(mem_powerset.mp sub).trans (erase_subset _ _),
    fun rev => notMem_erase g _ (mem_powerset.mp sub (rev hg))⟩
  have safe (b) (hb : b ≠ e) (x) (hx : x ∈ T) :
      val u b (T.erase x) ≤ val u b (bundle_of σ b) := by
    by_contra! larger
    exact not_lt_of_ge (opt (T.erase x) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp sub)),b,hb,larger⟩))
      (card_erase_lt_of_mem hx)
  obtain ⟨ρ,new,strict,same⟩ := give e σ ha proper
  have gain (b) (hb : b ≠ e) : val u b (bundle_of σ b) ≤ val u b (bundle_of ρ b) := by
    by_cases h : b = a
    · subst b;rw [new];exact win.le
    rw [same b hb h]
  have cover (b) (hb : b ≠ e) (j) (hj : j ≠ e) (x) (hx : x ∈ bundle_of ρ j) :
      val u b ((bundle_of ρ j).erase x) ≤ val u b (bundle_of σ b) := by
    by_cases h : j = a
    · subst j;rw [new] at hx ⊢;exact safe b hb x hx
    rw [same _ hj h] at hx ⊢
    exact (hs b hb).2 _ hj x hx
  have grow : val u a (bundle_of σ a) < val u a (bundle_of ρ e) := by
    obtain ⟨k,hk,hn⟩ := exists_of_ssubset strict
    exact sum_lt_sum_of_subset strict.1 hk hn (hu a k) (fun j _ _ => (hu a j).le)
  rw [← new] at win
  exact ⟨ρ,fun b hb => ⟨(hs b hb).1.trans (gain b hb),
      fun j hj x hx => (cover b hb j hj x hx).trans (gain b hb)⟩,
    ⟨a,ha,lt_of_le_of_lt (hs a ha).1 win,lt_of_le_of_lt (hs a ha).1 grow,
      fun j hj x hx => lt_of_le_of_lt (cover a ha j hj x hx) grow⟩,gain,a,ha,win⟩
end EfxFlow
open EfxFlow Finset

theorem efx_failed_completion_free_pair {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 < u i g) (X : Fin n → Finset (Fin m))
    (hd : is_partial_allocation X)
    (hs : ∀ i j, i ≠ j → ∀ g ∈ X j, additive_valuation (u i) ((X j).erase g) ≤
      additive_valuation (u i) (X i))
    (hno : ¬ ∃ σ, is_efx_goods u σ ∧ ∀ i,
        additive_valuation (u i) (X i) ≤ additive_valuation (u i) (bundle_of σ i))
    (e : Fin n) :
    ∃ (σ : Fin m → Fin n) (a : Fin n), a ≠ e ∧
      (∀ i, i ≠ e → efx_seated u σ i ∧
        additive_valuation (u i) (X i) ≤ additive_valuation (u i) (bundle_of σ i)) ∧
      efx_joint_vacancy u a (bundle_of σ a) (bundle_of σ e) ∧
      additive_valuation (u a) (X a) <
        min (additive_valuation (u a) (bundle_of σ a)) (additive_valuation (u a) (bundle_of σ e)) ∧
      ∀ j, j ≠ e → ∀ g ∈ bundle_of σ j, additive_valuation (u a) ((bundle_of σ j).erase g) <
        additive_valuation (u a) (bundle_of σ e) := by
  classical
  obtain ⟨σ₀,sub,old⟩ := begin_seating e X hd
  have good0 : EfxFlow.good u e X σ₀ := by
    intro i hi
    rw [old _ hi]
    refine ⟨le_rfl,fun j hj => ?_⟩
    rw [old _ hj]
    by_cases h : i = j
    · subst j
      intro g hg
      unfold EfxFlow.val
      rw [additive_valuation_erase_of_mem _ _ _ hg]
      exact sub_le_self _ (hu i g).le
    exact hs i j h
  let F := univ.filter (fun σ : Fin m → Fin n =>
    EfxFlow.good u e X σ ∧ (σ = σ₀ ∨ EfxFlow.pair u e X σ))
  obtain ⟨σ,hσ,opt⟩ := F.exists_max_image
    (fun σ => ∑ i ∈ univ.erase e, EfxFlow.val u i (bundle_of σ i))
    ⟨σ₀,mem_filter.mpr ⟨mem_univ _,good0,Or.inl rfl⟩⟩
  obtain ⟨good,hor⟩ := (mem_filter.mp hσ).2
  have done : ∀ i, i ≠ e → efx_seated u σ i := by
    by_contra h
    obtain ⟨ρ,hρ,hh,ge,a,ha,lt⟩ := EfxFlow.step u e X hu σ good h
    apply (not_lt_of_ge (opt ρ (mem_filter.mpr ⟨mem_univ _,hρ,Or.inr hh⟩)))
    exact sum_lt_sum (fun i hi => ge i (mem_erase.mp hi).1)
      ⟨a,mem_erase.mpr ⟨ha,mem_univ _⟩,lt⟩
  rcases hor with rfl|⟨a,ha,la,le,strict⟩
  · have grow : additive_valuation (u e) (X e) ≤ additive_valuation (u e) (bundle_of σ e) :=
      sum_le_sum_of_subset_of_nonneg sub (fun g _ _ => (hu e g).le)
    exfalso
    apply hno
    refine ⟨σ,fun i => ?_,fun i => ?_⟩
    · by_cases hi : i = e
      · subst i
        intro j hj g hg
        rw [old _ (Ne.symm hj)] at hg ⊢
        exact (hs e j hj g hg).trans grow
      exact done i hi
    by_cases hi : i = e
    · subst i;exact grow
    exact (good i hi).1
  exact ⟨σ,a,ha,fun i hi => ⟨done _ hi,(good _ hi).1⟩,
    ⟨σ,e,Ne.symm ha,rfl,rfl,fun i _ hi => done i hi⟩,lt_min la le,strict⟩
