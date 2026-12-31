import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxSparesBoundedByUnenviedOutsiders
import AFTD.Kb.GameTheoryEconomics.EfxPartialReplacementBarrier
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.EfxSlotAugment
import AFTD.Kb.GameTheoryEconomics.EfxSlotAccepts
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxFailedCompletionFreePair
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation

/-!
# efx_terminal_seed

Topic: fair_division   Node: 19c9d03172bd

Provenance: helper lemma. IN-3662, OP-7 stage 2. Helper for efx_additive_exists_of_five_le, arXiv:2208.08782 §4.1 question 2. N29 of the conditions graph, from the fixed reachable group and the free-pair improvement argument in derivations.md.

For positive values a legal best regular table with unused goods admits a full partition keeping the regular insider slots fixed. All regulars weakly improve and cover each other’s deletions. All outsider slots are rejected by the original group. One regular strictly improves, can also improve by taking the vacancy, and values the vacancy above every regular deletion. The vacancy itself has not yet been tested.
-/

set_option maxHeartbeats 1550000
set_option maxRecDepth 3200
namespace EfxTerminal
open Finset EfxReach EfxSparePath
variable {n m : ℕ} (u : Fin n → Fin m → ℝ) (f : Fin n → ℝ) (e : Fin n)
  (X : Table n m)

-- The regular seats already pass the tests against one another. Only the vacancy is unchecked.
structure Fixed (σ : Fin m → Fin n) : Prop where
  good : EfxFlow.good u e X σ
  same : ∀ i ∈ group u f X e, i ≠ e → bundle_of σ i = X i
  reject : ∀ i, i ∉ group u f X e → ¬ accepts u f X e (bundle_of σ i)

structure Seed (σ : Fin m → Fin n) : Prop extends Fixed u f e X σ where
  pair : EfxFlow.pair u e X σ

structure Terminal (σ : Fin m → Fin n) : Prop extends Seed u f e X σ where
  stop : ¬ accepts u f X e (bundle_of σ e)
  test : ∀ i, i ≠ e → ∀ g ∈ bundle_of σ e, additive_valuation (u i)
    ((bundle_of σ e).erase g) ≤ additive_valuation (u i) (bundle_of σ i)

lemma below {i : Fin n} {A B : Finset (Fin m)}
    (ha : atOld u f X e i A) (h : additive_valuation (u i) A ≤ additive_valuation (u i) B) :
    atOld u f X e i B := ⟨ha.1.trans h,fun j hj x hx => (ha.2 j hj x hx).trans h⟩

lemma down (hu : ∀ i g, 0 < u i g) {A B : Finset (Fin m)}
    (bad : ¬ accepts u f X e B) (sub : A ⊆ B) : ¬ accepts u f X e A := by
  rintro ⟨i,hi,a⟩
  exact bad ⟨i,hi,below u f e X a
    (sum_le_sum_of_subset_of_nonneg sub fun g _ _ => (hu i g).le)⟩

lemma old_rej (i : Fin n) (hout : i ∉ group u f X e) : ¬ accepts u f X e (X i) := by
  rintro ⟨j,hj,h⟩
  exact hout (EfxReach.stable u f X e j hj i
    (fun eq => hout (eq.symm ▸ inside u f X e)) h)

lemma upgrade (hu : ∀ i g, 0 < u i g) (hx : legal u f e X)
    {σ : Fin m → Fin n} (hs : Fixed u f e X σ) {D}
    (ss : D ⊂ bundle_of σ e) (rej : ¬ accepts u f X e D)
    (wantD : want u e (bundle_of σ) D) :
    ∃ ρ, Seed u f e X ρ ∧
      (∀ i, i ≠ e → additive_valuation (u i) (bundle_of σ i) ≤ additive_valuation (u i) (bundle_of ρ i)) ∧
      ∃ a, a ≠ e ∧ additive_valuation (u a) (bundle_of σ a) < additive_valuation (u a) (bundle_of ρ a) := by
  obtain ⟨T,sub,ok,a,ne,win⟩ := EfxReach.minimal u e (bundle_of σ) wantD
  have bad := down u f e X hu rej sub
  have out := EfxReach.outside u f e X hx ne (lt_of_le_of_lt (hs.good a ne).1 win)
    (fun i hi test => bad ⟨i,hi,test⟩)
  have proper : T ⊂ bundle_of σ e := ⟨sub.trans ss.1,fun h => ss.2 (h.trans sub)⟩
  obtain ⟨ρ,new,strict,same⟩ := EfxFlow.give e σ ne proper
  have ge (i : Fin n) (hi : i ≠ e) :
      additive_valuation (u i) (bundle_of σ i) ≤ additive_valuation (u i) (bundle_of ρ i) := by
    by_cases h : i = a
    · subst i;rw [new];exact win.le
    rw [same i hi h]
  have cover (i : Fin n) (hi : i ≠ e) (j : Fin n) (hj : j ≠ e) (g) (hg : g ∈ bundle_of ρ j) :
      additive_valuation (u i) ((bundle_of ρ j).erase g) ≤ additive_valuation (u i) (bundle_of σ i) := by
    by_cases h : j = a
    · subst j;rw [new] at hg ⊢;exact ok i hi g hg
    rw [same j hj h] at hg ⊢
    exact (hs.good i hi).2 j hj g hg
  have grow : additive_valuation (u a) (bundle_of σ a) < additive_valuation (u a) (bundle_of ρ e) := by
    obtain ⟨g,hg,hn⟩ := exists_of_ssubset strict
    exact sum_lt_sum_of_subset strict.1 hg hn (hu a g) (fun j _ _ => (hu a j).le)
  rw [← new] at win
  refine ⟨ρ,⟨⟨?_,?_,?_⟩,?_⟩,ge,a,ne,win⟩
  · exact fun i hi => ⟨(hs.good i hi).1.trans (ge i hi),
      fun j hj g hg => (cover i hi j hj g hg).trans (ge i hi)⟩
  · intro i hi ie
    exact (same i ie (by rintro rfl; exact out hi)).trans (hs.same i hi ie)
  · intro i hi
    by_cases ia : i = a
    · subst i;rw [new];exact bad
    rw [same i (by rintro rfl; exact hi (inside u f X i)) ia]
    exact hs.reject i hi
  · exact ⟨a,ne,lt_of_le_of_lt (hs.good a ne).1 win,lt_of_le_of_lt (hs.good a ne).1 grow,
      fun j hj g hg => lt_of_le_of_lt (cover a ne j hj g hg) grow⟩

end EfxTerminal

open Finset EfxReach EfxSparePath EfxTerminal

theorem efx_terminal_seed {n m : ℕ} (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 < u i g)
    (f : Fin n → ℝ) (e : Fin n) (X : EfxReach.Table n m)
    (hx : EfxReach.legal u f e X) (opt : EfxReach.best u f e X)
    (pos : (EfxReach.spare X).Nonempty) : ∃ σ, EfxTerminal.Seed u f e X σ := by
  obtain ⟨σ,sub,old⟩ := EfxFlow.begin_seating e X hx.1
  have hs : Fixed u f e X σ := by
    refine ⟨?_,fun i _ ie => old i ie,?_⟩
    · intro i hi
      rw [old i hi]
      refine ⟨le_rfl,fun j hj => ?_⟩
      rw [old j hj]
      exact (hx.2.1 i hi).2 j (mem_univ _)
    intro i hi
    rw [old i (by rintro rfl;exact hi (inside u f X i))]
    exact old_rej u f e X i hi
  obtain ⟨g,hg⟩ := pos
  have mem : g ∈ bundle_of σ e := by
    by_cases h : σ g = e
    · exact mem_filter.mpr ⟨mem_univ _,h⟩
    have m' : g ∈ bundle_of σ (σ g) := mem_filter.mpr ⟨mem_univ _,rfl⟩
    rw [old _ h] at m'
    exact ((mem_filter.mp hg).2 _ m').elim
  obtain ⟨D,hD,ok,win⟩ := EfxReach.minimal u e X
    (wants_spare u f X e hu hx opt _ (Subset.refl _) e g hg)
  have rej : ¬ accepts u f X e D := by
    rintro ⟨a,ha,h⟩
    have ss := hD.trans (insert_subset (mem_union_right (X e) hg) subset_union_left)
    exact (change_vacancy u f e X (fun i j => (hu i j).le) hx opt ss ok ha h).2 win
  have proper : D ⊂ bundle_of σ e := by
    refine ⟨hD.trans (insert_subset mem sub),fun h => ?_⟩
    exact down u f e X hu rej (sub.trans h) (EfxReach.base u f e X hx)
  obtain ⟨i,ie,hi⟩ := win
  have wants : want u e (bundle_of σ) D := ⟨i,ie,by rw [old i ie];exact hi⟩
  obtain ⟨ρ,ready,_⟩ := upgrade u f e X hu hx hs proper rej wants
  exact ⟨ρ,ready⟩
