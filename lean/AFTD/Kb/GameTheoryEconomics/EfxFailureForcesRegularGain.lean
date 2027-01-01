import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxFailureForcesOutsideObjection
import AFTD.Kb.GameTheoryEconomics.EfxFailedCompletionFreePair
import AFTD.Kb.GameTheoryEconomics.EfxTwoHelperReserveCut
import AFTD.Kb.GameTheoryEconomics.EfxSeated
import AFTD.Kb.GameTheoryEconomics.BundleOfPermuteAgents
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists

/-!
# efx_failure_forces_regular_gain

Topic: fair_division   Node: 98e06671c463

Provenance: helper lemma. OP-7, IN-3744. Link the collision proof of efx_failure_forces_outside_objection to the increasing-utility procedure of efx_failed_completion_free_pair. This is the iteration step for the two-helper obstruction under failure.

Assume strictly positive additive values with distinct values on different subsets in each row, and no complete EFX allocation. Begin with any set T contained in an unassigned slot of a partition seating all but one agent under the deletion tests. There exist a partition σ and distinct agents p,q with all agents except p seated and an inclusion-maximal vacancy X(p) containing T. The slot of q attains the maximum over all one-good deletions for both p and q. There is another partition seating all except the same p in which q receives at least her original largest deletion value and each other seated agent receives at least her original payment, with a strict improvement for some agent outside p,q.
-/

set_option maxHeartbeats 900000
namespace EfxReserveGain
open Finset EfxTwin EfxReserveCut EfxVacancyMark
variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {p q : Fin n} {σ : Fin m → Fin n}

lemma settle (hu : ∀ i x, 0 < u i x) (p : Fin n) (X₀ : Fin n → Bag m)
    (σ : Fin m → Fin n) (ini : EfxFlow.good u p X₀ σ) (reject : ¬ Miss u σ p) :
    ∃ ρ, Miss u ρ p ∧ EfxFlow.good u p X₀ ρ ∧ EfxFlow.pair u p X₀ ρ := by
  classical
  let F := univ.filter (fun ρ : Fin m → Fin n =>
    EfxFlow.good u p X₀ ρ ∧ (ρ = σ ∨ EfxFlow.pair u p X₀ ρ))
  obtain ⟨ρ,hρ,opt⟩ := F.exists_max_image
    (fun ν => ∑ i ∈ univ.erase p, Row u i (X ν i))
    ⟨σ,mem_filter.mpr ⟨mem_univ _,ini,Or.inl rfl⟩⟩
  obtain ⟨good,hor⟩ := (mem_filter.mp hρ).2
  have done : Miss u ρ p := by
    by_contra h
    have fail : ¬ ∀ i, i ≠ p → efx_seated u ρ i := by
      intro v
      apply h
      intro i ip j
      by_cases ij : i = j
      · subst j; exact pass_le (hu i) le_rfl
      exact v i ip _ ij
    obtain ⟨ν,s,y,g,a,ha,lt⟩ := EfxFlow.step u p X₀ hu ρ good fail
    exact (opt ν (mem_filter.mpr ⟨mem_univ _,s,Or.inr y⟩)).not_gt
      (sum_lt_sum (fun i hi => g i (mem_erase.mp hi).1)
        ⟨a,mem_erase.mpr ⟨ha,mem_univ _⟩,lt⟩)
  rcases hor with rfl|w
  · exact (reject done).elim
  exact ⟨ρ,done,good,w⟩

lemma splitSame {ρ : Fin m → Fin n} (pq : p ≠ q)
    (stay : ∀ i, i ≠ p → i ≠ q → X ρ i = X σ i) :
    Split (X σ p ∪ X σ q) (X ρ p) (X ρ q) := by
  refine ⟨sep ρ pq,?_⟩
  have aux {α β : Fin m → Fin n} (t : ∀ i, i ≠ p → i ≠ q → X α i = X β i) :
      X α p ∪ X α q ⊆ X β p ∪ X β q := by
    intro x hx
    by_cases a : β x = p
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,a⟩)
    by_cases b : β x = q
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,b⟩)
    have e : x ∈ X α (β x) := by rw [t _ a b]; exact mem_filter.mpr ⟨mem_univ _,rfl⟩
    have w : α x = β x := (mem_filter.mp e).2
    rcases mem_union.mp hx with ha|hb
    · exact (a (w.symm.trans (mem_filter.mp ha).2)).elim
    · exact (b (w.symm.trans (mem_filter.mp hb).2)).elim
  exact Subset.antisymm (aux stay) (aux (fun i a b => (stay i a b).symm))

lemma finish (_pq : p ≠ q)
    (miss : Miss u σ p) (can : Good u σ q (X σ p))
    (other : Good u σ p (X σ p) ∨ Good u σ p (X σ q)) :
    ∃ ρ, is_efx_goods u ρ := by
  rcases other with hp|hp
  · refine ⟨σ,?_⟩
    intro i j _
    by_cases ip : i = p
    · subst i; exact hp _
    exact miss i ip j
  · apply get (σ := σ) (π := Equiv.swap p q)
    intro i
    by_cases ip : i = p
    · rw [ip,Equiv.swap_apply_left]; exact hp
    by_cases iq : i = q
    · rw [iq,Equiv.swap_apply_right]; exact can
    rw [Equiv.swap_apply_of_ne_of_ne ip iq]
    exact miss i ip

def Gain (u : Fin n → Fin m → ℝ) (σ : Fin m → Fin n) (p q : Fin n) (x : Fin m) :=
  ∃ ρ, Miss u ρ p ∧ Row u q ((X σ q).erase x) ≤ Row u q (X ρ q) ∧
    (∀ i, i ≠ p → i ≠ q → Row u i (X σ i) ≤ Row u i (X ρ i)) ∧
    ∃ i, i ≠ p ∧ i ≠ q ∧ Row u i (X σ i) < Row u i (X ρ i)

lemma improve (hu : ∀ i x, 0 < u i x) (hi : ∀ i, Function.Injective (Row u i))
    (no : ¬ ∃ ρ, is_efx_goods u ρ) (pq : p ≠ q)
    (e : Miss u σ p) (top : TopVac u σ p)
    {x y} (hx : x ∈ X σ q) (gx : Good u σ q ((X σ q).erase x))
    (gy : Good u σ p ((X σ q).erase y))
    (side : Row u q (X σ p ∪ X σ q) ≤ 2 * Row u q ((X σ q).erase x) ∨
      2 * Row u p ((X σ q).erase y) ≤ Row u p (X σ p ∪ X σ q)) :
    Gain u σ p q x := by
  obtain ⟨ν,a,b,c⟩ := recut pq (Split.move ⟨sep σ pq,rfl⟩ hx)
  have g : EfxFlow.good u p (X ν) ν := by
    intro i ip
    refine ⟨le_rfl,?_⟩
    intro j jp
    change Pass (u i) (X ν i) (X ν j)
    by_cases iq : i = q
    · subst i; rw [b]
      by_cases jq : j = q
      · rw [jq,b]; exact pass_le (hu q) le_rfl
      rw [c j jp jq]; exact gx _
    rw [c i ip iq]
    by_cases jq : j = q
    · rw [jq,b]; exact pass_shrink (hu i) (e i ip q) (Subset.refl _) (erase_subset _ _)
    rw [c j jp jq]; exact e i ip j
  have bad : ¬ Miss u ν p := by
    intro v
    have sub : X σ p ⊂ X ν p := by
      rw [a]; exact ssubset_insert (disjoint_left.mp (sep σ pq).symm hx)
    exact (card_lt_card sub).not_ge (top _ _ v sub.1)
  obtain ⟨ρ,seats,pay,k,kp,hk,he,hdel⟩ := settle hu p _ _ g bad
  have weak (i) (ip : i ≠ p) (iq : i ≠ q) : Row u i (X σ i) ≤ Row u i (X ρ i) := by
    rw [← c i ip iq]; exact (pay i ip).1
  refine ⟨ρ,seats,by rw [← b]; exact (pay q pq.symm).1,weak,?_⟩
  by_contra! flat
  have stay (i) (ip : i ≠ p) (iq : i ≠ q) : X ρ i = X σ i :=
    hi i (le_antisymm (flat i ip iq) (weak i ip iq))
  have kq : k = q := by
    by_contra ne
    have h : Row u k (X ν k) < Row u k (X ρ k) := hk
    rw [c k kp ne,stay k kp ne] at h
    exact lt_irrefl _ h
  subst k
  have l : Row u q ((X σ q).erase x) < Row u q (X ρ p) := by rw [← b]; exact he
  have r : Row u q ((X σ q).erase x) < Row u q (X ρ q) := by rw [← b]; exact hk
  have t := splitSame pq stay
  have os : Row u q (X ρ p) + Row u q (X ρ q) = Row u q (X σ p ∪ X σ q) := t.sum _
  rcases side with sl|sr
  · linarith
  apply no
  have can : Good u ρ q (X ρ p) := by
    intro j
    by_cases jp : j = p
    · rw [jp]; exact pass_le (hu q) le_rfl
    exact fun z hz => (hdel j jp z hz).le
  apply finish pq seats can
  have cost : Row u p (X ρ p) + Row u p (X ρ q) = Row u p (X σ p ∪ X σ q) := t.sum _
  have ok (j) (hp : Row u p (X ρ p) ≤ Row u p (X ρ j))
      (hq : Row u p (X ρ q) ≤ Row u p (X ρ j))
      (paid : Row u p ((X σ q).erase y) ≤ Row u p (X ρ j)) :
      Good u ρ p (X ρ j) := by
    intro i
    by_cases ip : i = p
    · rw [ip]; exact pass_le (hu p) hp
    by_cases iq : i = q
    · rw [iq]; exact pass_le (hu p) hq
    rw [stay i ip iq]
    exact fun z hz => (gy i z hz).trans paid
  rcases le_total (Row u p (X ρ p)) (Row u p (X ρ q)) with o|o
  · exact Or.inr (ok q o le_rfl (by linarith))
  · exact Or.inl (ok p le_rfl o (by linarith))

def Outcome (u : Fin n → Fin m → ℝ) (σ : Fin m → Fin n) (p q : Fin n) :=
  p ≠ q ∧ Miss u σ p ∧ TopVac u σ p ∧
    ∃ x ∈ X σ q, ∃ y ∈ X σ q, Good u σ q ((X σ q).erase x) ∧
      Good u σ p ((X σ q).erase y) ∧ Gain u σ p q x

lemma run (hu : ∀ i x, 0 < u i x) (hi : ∀ i, Function.Injective (Row u i))
    (no : ¬ ∃ ρ, is_efx_goods u ρ) {T : Bag m} (ex : ∃ ρ h, Miss u ρ h ∧ T ⊆ X ρ h) :
    ∃ σ p q, T ⊆ X σ p ∧ Outcome u σ p q := by
  obtain ⟨σ,p,q,pq,e,s,top,⟨y,hy,gy⟩,⟨x,hx,gx⟩,_⟩ :=
    EfxVacancyMark.collision hu no ex
  by_cases o : Row u q (X σ p ∪ X σ q) ≤ 2 * Row u q ((X σ q).erase x)
  · exact ⟨σ,p,q,s,pq,e,top,x,hx,y,hy,gx,gy,improve hu hi no pq e top hx gx gy (Or.inl o)⟩
  let π := Equiv.swap p q
  let τ := fun x => π.symm (σ x)
  have a : X τ q = X σ p :=
    (bundle_of_permute_agents σ π q).trans (by rw [show π q = p from Equiv.swap_apply_right _ _])
  have b : X τ p = X σ q :=
    (bundle_of_permute_agents σ π p).trans (by rw [show π p = q from Equiv.swap_apply_left _ _])
  have v : Miss u τ q := turn e (peakGood hu ⟨y,hy,gy⟩)
  have k : TopVac u τ q := by
    intro ρ h e
    rw [a]
    exact top ρ h e
  have swap (i z) (g : Good u σ i ((X σ q).erase z)) :
      Good u τ i ((X τ p).erase z) := by
    rw [b]
    intro j
    unfold X τ
    rw [bundle_of_permute_agents]
    exact g _
  have c : y ∈ X τ p := by rwa [b]
  refine ⟨τ,q,p,by rwa [a],pq.symm,v,k,y,c,x,by rwa [b],swap _ _ gy,swap _ _ gx,?_⟩
  apply improve hu hi no pq.symm v k c (swap _ _ gy) (swap _ _ gx)
  right
  rw [a,b]
  exact (lt_of_not_ge o).le
end EfxReserveGain

theorem efx_failure_forces_regular_gain {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i x, 0 < u i x) (hi : ∀ i, Function.Injective (additive_valuation (u i)))
    (T : Finset (Fin m))
    (start : ∃ ρ h, T ⊆ bundle_of ρ h ∧ ∀ i, i ≠ h → efx_seated u ρ i)
    (no : ¬ ∃ ρ, is_efx_goods u ρ) :
    let v := fun i => additive_valuation (u i)
    ∃ (σ : Fin m → Fin n) (p q : Fin n),
      let X := bundle_of σ
      T ⊆ X p ∧ p ≠ q ∧ (∀ i, i ≠ p → efx_seated u σ i) ∧
      (∀ ν h, (∀ i, i ≠ h → efx_seated u ν i) → X p ⊆ bundle_of ν h →
        (bundle_of ν h).card ≤ (X p).card) ∧
      ∃ x ∈ X q, ∃ y ∈ X q,
        (∀ j, ∀ z ∈ X j, v q ((X j).erase z) ≤ v q ((X q).erase x)) ∧
        (∀ j, ∀ z ∈ X j, v p ((X j).erase z) ≤ v p ((X q).erase y)) ∧
        ∃ ρ, (∀ i, i ≠ p → efx_seated u ρ i) ∧
          v q ((X q).erase x) ≤ v q (bundle_of ρ q) ∧
          (∀ i, i ≠ p → i ≠ q → v i (X i) ≤ v i (bundle_of ρ i)) ∧
          ∃ i, i ≠ p ∧ i ≠ q ∧ v i (X i) < v i (bundle_of ρ i) := by
  have miss (ρ h) (a : ∀ i, i ≠ h → efx_seated u ρ i) : EfxVacancyMark.Miss u ρ h := by
    intro i ih j
    by_cases ij : i = j
    · subst j; exact EfxTwin.pass_le (hu i) le_rfl
    exact a i ih j ij
  obtain ⟨ν,h,z,c⟩ := start
  obtain ⟨σ,p,q,s,pq,e,top,x,hx,y,hy,gx,gy,ρ,f,v,o,t⟩ :=
    EfxReserveGain.run hu hi no (T := T) ⟨ν,h,miss _ _ c,z⟩
  exact ⟨σ,p,q,s,pq,fun i ip j _ => e i ip j,fun η a g => top η a (miss η a g),
    x,hx,y,hy,gx,gy,ρ,fun i ip j _ => f i ip j,v,o,t⟩
