import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxPartialReserveInsertion
import AFTD.Kb.GameTheoryEconomics.EfxFailedCompletionFreePair
import AFTD.Kb.GameTheoryEconomics.BundleOfPermuteAgents
import AFTD.Kb.GameTheoryEconomics.EfxSlotAccepts
import AFTD.Kb.GameTheoryEconomics.EfxSeated
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationEraseOfMem
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxJointVacancy

/-!
# efx_failure_forces_free_pair_cycle

Topic: fair_division   Node: dc2b411da08e

Provenance: original. Related work: OP-7, IN-3744. Combine efx_failed_completion_free_pair and efx_partial_reserve_insertion. Compare arXiv:2612.45371 Section 3 on vacant pairs and arXiv:2611.37774 on two cuts of a common pool. Our pairs may have different unions. Experiments 98170, 98181, 98190 and 98199 in the campaign record.

Let n,m be natural numbers and assume strictly positive real item values for n agents on m goods, extended additively to bundles. If no complete EFX assignment exists, then for each fixed agent e there is a finite nonempty set C of ordered pairs consisting of a complete assignment and an agent label. For every member c with assignment giving bundles B and label a, the following hold. The label a differs from e. Every agent other than e passes the EFX tests at her assigned bundle. Agent a strictly prefers the bundle B(e) to every one-good deletion from any B(j) with j different from e, including j equal to a. There is no permutation π of the n indices for which every agent i values B(π(i)) at least as much as every bundle B(j) after any one deletion, for all j. Finally C contains a member d with assignment giving bundles Z and label b different from a such that in the values of agent a the larger of the values of Z(b) and Z(e) is strictly below the smaller of the values of B(a) and B(e), and this smaller value is at most the value of Z(a).
-/

set_option maxHeartbeats 700000

namespace EfxReturnGraph
open Finset
variable {n m : ℕ}
abbrev Tab (n m : ℕ) := Fin n → Finset (Fin m)
abbrev Tag (n m : ℕ) := (Fin m → Fin n) × Fin n
abbrev valn (u : Fin n → Fin m → ℝ) (i) := additive_valuation (u i)
abbrev pay (u : Fin n → Fin m → ℝ) (W : Tab n m) (i) := valn u i (W i)
abbrev low (u : Fin n → Fin m → ℝ) (e : Fin n) (c : Tag n m) :=
  min (valn u c.2 (bundle_of c.1 c.2)) (valn u c.2 (bundle_of c.1 e))
abbrev high (u : Fin n → Fin m → ℝ) (e : Fin n) (c : Tag n m) (i : Fin n) :=
  max (valn u i (bundle_of c.1 c.2)) (valn u i (bundle_of c.1 e))
def valid (u : Fin n → Fin m → ℝ) (W : Tab n m) :=
  is_partial_allocation W ∧ ∀ i j, i ≠ j → ∀ x ∈ W j,
    valn u i ((W j).erase x) ≤ pay u W i

def ready (u : Fin n → Fin m → ℝ) (e : Fin n) (c : Tag n m) :=
  let a := c.2
  let σ := c.1
  let B := bundle_of σ
  a ≠ e ∧
    (∀ i, i ≠ e → efx_seated u σ i) ∧
    (∀ j, j ≠ e → ∀ g ∈ B j, valn u a ((B j).erase g) < valn u a (B e)) ∧
    ¬ ∃ π : Equiv.Perm (Fin n), ∀ i j, ∀ x ∈ B j, valn u i ((B j).erase x) ≤ valn u i (B (π i))

def step (u : Fin n → Fin m → ℝ) (e : Fin n) (W : Tab n m) (c : Tag n m) (Y : Tab n m) :=
  ready u e c ∧ valid u Y ∧
  pay u W c.2 < low u e c ∧ low u e c ≤ pay u Y c.2 ∧
  (∀ i, i ≠ e → pay u W i ≤ valn u i (bundle_of c.1 i)) ∧
  ∀ i, i ≠ e → i ≠ c.2 → pay u Y i < pay u W i → high u e c i ≤ pay u Y i

variable {u : Fin n → Fin m → ℝ} {e : Fin n}

lemma self (hu : ∀ i x, 0 < u i x) (i) (T : Finset (Fin m)) (x) (hx : x ∈ T) :
    valn u i (T.erase x) ≤ valn u i T := by
  rw [valn,additive_valuation_erase_of_mem _ _ _ hx]
  exact sub_le_self _ (hu i x).le

lemma start (hu : ∀ i x, 0 < u i x) (no : ¬ ∃ σ, is_efx_goods u σ)
    (e : Fin n) (W : Tab n m) (v : valid u W) :
    ∃ c Y, step u e W c Y := by
  classical
  obtain ⟨σ,a,ae,seat,_,inc,alt⟩ := efx_failed_completion_free_pair u hu W v.1 v.2
    (fun ⟨σ,sol,_⟩ => no ⟨σ,sol⟩) e
  let B := bundle_of σ
  let F : Finset (Fin n) := {e,a}
  let c : Tag n m := (σ,a)
  have he : e ∈ F := by simp [F]
  have ha : a ∈ F := by simp [F]
  have ok (i) (ie : i ≠ e) (j) (x) (hx : x ∈ B j) :
      valn u i ((B j).erase x) ≤ valn u i (B i) := by
    by_cases ij : i = j
    · subst j; exact self hu _ _ _ hx
    exact (seat i ie).1 _ ij _ hx
  have ok' (j) (x) (hx : x ∈ B j) : valn u a ((B j).erase x) ≤ valn u a (B e) := by
    by_cases je : j = e
    · subst j; exact self hu _ _ _ hx
    exact (alt j je x hx).le
  have dis : is_partial_allocation B := by
    intro i j ij
    exact disjoint_left.mpr fun _ h k => ij ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2)
  let f := fun _ : Fin n => low u e c
  have seats (z) (hz : z ∈ F) : ∃ q : Equiv.Perm (Fin n), q e = z ∧
      (∀ j, j ∉ F → q j = j) ∧
      ∀ i ∈ F, i ≠ e → efx_slot_accepts u f B univ i (B (q i)) := by
    simp only [F,mem_insert,mem_singleton] at hz
    rcases hz with hz|hz
    · subst z
      refine ⟨Equiv.refl _,rfl,fun _ _ => rfl,?_⟩
      intro i hi ie
      have ia : i = a := (show i = e ∨ i = a by simpa [F] using hi).resolve_left ie
      subst i
      exact ⟨min_le_left _ _,fun j _ => ok a ae j⟩
    subst z
    refine ⟨Equiv.swap e a,Equiv.swap_apply_left _ _,?_,?_⟩
    · intro j hj
      exact Equiv.swap_apply_of_ne_of_ne (fun je => hj (je.symm ▸ he)) (fun ja => hj (ja.symm ▸ ha))
    intro i hi ie
    have ia : i = a := (show i = e ∨ i = a by simpa [F] using hi).resolve_left ie
    subst i
    rw [Equiv.swap_apply_right]
    exact ⟨min_le_right _ _,fun j _ => ok' j⟩
  obtain ⟨Z,π,ds,_,_,fit,hold,rest⟩ :=
    efx_partial_reserve_insertion u (fun i x => (hu i x).le) B dis F e he f
      (fun i hi => ok i (fun eq => hi (eq.symm ▸ he))) seats
  let Y := fun i => Z (π i)
  refine ⟨c,Y,⟨ae,fun i ie => (seat i ie).1,alt,?_⟩,⟨?_,?_⟩,inc,
    (hold a ha ae).2,fun i ie => (seat i ie).2,?_⟩
  · rintro ⟨p,hp⟩
    apply no
    refine ⟨fun x => p.symm (σ x),?_⟩
    intro i j ij
    rw [bundle_of_permute_agents,bundle_of_permute_agents]
    exact hp i (p j)
  · intro i j ij
    exact ds _ _ (fun h => ij (π.injective h))
  · intro i j _; exact fit i (π j)
  · intro i ie ia loss
    have out : i ∉ F := by simp [F,ie,show i ≠ a from ia]
    rcases rest i (Or.inl out) with ⟨_,hi⟩|hi
    · change valn u i (Z (π i)) < pay u W i at loss
      rw [hi] at loss
      exact ((seat i ie).2.not_gt loss).elim
    exact max_le (hi _ ha) (hi _ he)

def stable (u : Fin n → Fin m → ℝ) (e : Fin n) (U : Finset (Tab n m)) :=
  U.Nonempty ∧ (∀ W ∈ U, valid u W) ∧ ∀ W ∈ U, ∀ c Y, step u e W c Y → Y ∈ U

lemma sink (u : Fin n → Fin m → ℝ) (e : Fin n) :
    ∃ U, stable u e U ∧ ∀ V, stable u e V → U.card ≤ V.card := by
  classical
  let F := univ.filter (stable u e)
  let init := univ.filter (valid u)
  have E : valid u (fun _ => ∅) := by
    constructor
    · intro i j _; exact disjoint_empty_left _
    intro i j _ x hx
    exact (notMem_empty x hx).elim
  have h : stable u e init := by
    exact ⟨⟨_,mem_filter.mpr ⟨mem_univ _,E⟩⟩,fun _ h => (mem_filter.mp h).2,
      fun _ _ _ _ t => mem_filter.mpr ⟨mem_univ _,t.2.1⟩⟩
  obtain ⟨U,mn,opt⟩ := F.exists_min_image card ⟨init,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  exact ⟨U,(mem_filter.mp mn).2,fun V v => opt _ (mem_filter.mpr ⟨mem_univ _,v⟩)⟩

lemma crossing {U : Finset (Tab n m)} (cl : stable u e U)
    (mn : ∀ V, stable u e V → U.card ≤ V.card)
    {i : Fin n} {l : ℝ} {W Y : Tab n m}
    (hw : W ∈ U) (lo : pay u W i < l) (hy : Y ∈ U) (hi : l ≤ pay u Y i) :
    ∃ V ∈ U, ∃ d Z, step u e V d Z ∧ l ≤ pay u V i ∧ pay u Z i < l := by
  classical
  let H := U.filter fun T => l ≤ pay u T i
  by_contra nn
  have c : stable u e H := by
    refine ⟨⟨_,mem_filter.mpr ⟨hy,hi⟩⟩,fun _ h => cl.2.1 _ (mem_filter.mp h).1,?_⟩
    intro V hv d Z s
    obtain ⟨mv,lw⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨cl.2.2 _ mv _ _ s,
      le_of_not_gt (fun lt => nn ⟨V,mv,d,Z,s,lw,lt⟩)⟩
  have sub : H ⊂ U := ⟨filter_subset _ _,fun h => lo.not_ge (mem_filter.mp (h hw)).2⟩
  exact (mn H c).not_gt (card_lt_card sub)

def link (u : Fin n → Fin m → ℝ) (e : Fin n) (d c : Tag n m) :=
  d.2 ≠ c.2 ∧ high u e d c.2 < low u e c ∧
    low u e c ≤ valn u c.2 (bundle_of d.1 c.2)

lemma run (hu : ∀ i x, 0 < u i x) (no : ¬ ∃ σ, is_efx_goods u σ) (e : Fin n) :
    ∃ C : Finset (Tag n m), C.Nonempty ∧ ∀ c ∈ C, ready u e c ∧ ∃ d ∈ C, link u e d c := by
  classical
  obtain ⟨U,cl,mn⟩ := sink u e
  let C := univ.filter fun c => ∃ W ∈ U, ∃ Y, step u e W c Y
  refine ⟨C,?_,?_⟩
  · obtain ⟨W,hW⟩ := cl.1
    obtain ⟨c,Y,t⟩ := start hu no e W (cl.2.1 _ hW)
    exact ⟨c,mem_filter.mpr ⟨mem_univ _,W,hW,Y,t⟩⟩
  intro c hc
  obtain ⟨W,hW,Y,s⟩ := (mem_filter.mp hc).2
  have hY := cl.2.2 _ hW _ _ s
  obtain ⟨V,hV,d,Z,t,hi,lo⟩ := crossing cl mn hW s.2.2.1 hY s.2.2.2.1
  have loss : pay u Z c.2 < pay u V c.2 := lo.trans_le hi
  have ne : d.2 ≠ c.2 := by
    intro eq
    rw [← eq] at loss
    exact loss.not_ge (t.2.2.1.le.trans t.2.2.2.1)
  have ie := s.1.1
  exact ⟨s.1,d,mem_filter.mpr ⟨mem_univ _,V,hV,Z,t⟩,ne,
    (t.2.2.2.2.2 _ ie ne.symm loss).trans_lt lo,hi.trans (t.2.2.2.2.1 _ ie)⟩
end EfxReturnGraph

theorem efx_failure_forces_free_pair_cycle {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i x, 0 < u i x) (no : ¬ ∃ σ, is_efx_goods u σ) (e : Fin n) :
    let v := fun i => additive_valuation (u i)
    ∃ C : Finset ((Fin m → Fin n) × Fin n), C.Nonempty ∧
      ∀ c ∈ C,
        let a := c.2
        let B := bundle_of c.1
        (a ≠ e ∧ (∀ i, i ≠ e → efx_seated u c.1 i) ∧
          (∀ j, j ≠ e → ∀ x ∈ B j, v a ((B j).erase x) < v a (B e)) ∧
          ¬ ∃ π : Equiv.Perm (Fin n), ∀ i j, ∀ x ∈ B j, v i ((B j).erase x) ≤ v i (B (π i))) ∧
        ∃ d ∈ C,
          let b := d.2
          let Z := bundle_of d.1
          b ≠ a ∧ max (v a (Z b)) (v a (Z e)) < min (v a (B a)) (v a (B e)) ∧
          min (v a (B a)) (v a (B e)) ≤ v a (Z a) := by
  exact EfxReturnGraph.run hu no e
