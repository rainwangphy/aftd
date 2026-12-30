import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxSlotAugment
import AFTD.Kb.GameTheoryEconomics.EfxSlotAccepts
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_regular_vacancy_maximal

Topic: fair_division   Node: dc58c42a11d0

Provenance: helper lemma. OP-7, first conditions stage. Assignment interpretation of partial EFX with floors. Compare arXiv:2612.45371, Theorem 9 and the jointly vacant pair threshold of Definition 5.

Starting from any partial EFX allocation meeting agent floors, omit an agent and optimize the others on disjoint bundles with one free slot. Each of the others must accept her own seat including against the free slot, and some full permutation of those bundles must satisfy all agent floors and deletion tests. A maximum exists with no weak improvement strict for any regular agent and no increase in vacant-slot size at weakly higher regular utilities.
-/

set_option maxHeartbeats 900000
namespace EfxReach
open Finset
variable {n m : ℕ}
variable (u : Fin n → Fin m → ℝ) (f : Fin n → ℝ) (e : Fin n)
abbrev Table (n m : ℕ) := Fin n → Finset (Fin m)
def legal (X : Table n m) : Prop :=
  is_partial_allocation X ∧
  (∀ i, i ≠ e → efx_slot_accepts u f X univ i (X i)) ∧
  ∃ p : Equiv.Perm (Fin n), ∀ i, efx_slot_accepts u f X univ i (X (p i))
def spare (X : Table n m) : Finset (Fin m) :=
  univ.filter (fun g => ∀ i, g ∉ X i)
lemma covers {X : Table n m} (hx : legal u f e X) (h : spare X = ∅) :
    ∃ σ, is_efx_goods u σ ∧ ∀ i, f i ≤ additive_valuation (u i) (bundle_of σ i) := by
  classical
  obtain ⟨dis,_,p,hp⟩ := hx
  have own (g : Fin m) : ∃ i, g ∈ X (p i) := by
    by_contra! hn
    have bad : g ∈ spare X := mem_filter.mpr ⟨mem_univ _, fun i => by
      simpa using hn (p.symm i)⟩
    rw [h] at bad
    exact notMem_empty _ bad
  choose σ hσ using own
  have eq (i) : bundle_of σ i = X (p i) := by
    ext g
    constructor
    · intro h
      have he := (mem_filter.mp h).2
      exact he ▸ hσ g
    intro h
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra hn
    exact disjoint_left.mp (dis _ _ (p.injective.ne hn)) (hσ g) h
  refine ⟨σ,?_,fun i => by rw [eq]; exact (hp i).1⟩
  intro i j _ g hg
  rw [eq] at hg
  rw [eq,eq]
  exact (hp i).2 (p j) (mem_univ _) _ hg

lemma switch {X : Table n m} (hx : legal u f e X) (k : Fin n)
    (want : additive_valuation (u k) (X k) < additive_valuation (u k) (X e)) :
    legal u f e (fun j => X (Equiv.swap k e j)) := by
  obtain ⟨dis,diag,p,hp⟩ := hx
  let q := Equiv.swap k e
  have move {i T} (h : efx_slot_accepts u f X univ i T) :
      efx_slot_accepts u f (fun j => X (q j)) univ i T :=
    ⟨h.1,fun j _ => h.2 (q j) (mem_univ _)⟩
  refine ⟨fun i j ne => dis _ _ (q.injective.ne ne),?_,p.trans q.symm,fun i => ?_⟩
  · intro i hi
    apply move
    change efx_slot_accepts u f X univ i (X (q i))
    by_cases h : i = k
    · subst i
      rw [show q k = e by simp [q]]
      exact transfer u f X (diag _ hi) want.le
    rw [show q i = i from Equiv.swap_apply_of_ne_of_ne h hi]
    exact diag i hi
  apply move
  change efx_slot_accepts u f X univ i (X (q ((p.trans q.symm) i)))
  rw [Equiv.trans_apply, q.apply_symm_apply]
  exact hp i
end EfxReach
open Finset EfxReach

theorem efx_regular_vacancy_maximal {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (f : Fin n → ℝ) (e : Fin n) (X₀ : Fin n → Finset (Fin m))
    (hx : is_partial_allocation X₀)
    (h0 : ∀ i, efx_slot_accepts u f X₀ Finset.univ i (X₀ i)) :
    ∃ X : Fin n → Finset (Fin m), EfxReach.legal u f e X ∧
      (∀ Y, EfxReach.legal u f e Y →
        (∀ i, i ≠ e → additive_valuation (u i) (X i) ≤ additive_valuation (u i) (Y i)) →
        (∀ i, i ≠ e → additive_valuation (u i) (Y i) ≤ additive_valuation (u i) (X i)) ∧
          (Y e).card ≤ (X e).card) := by
  classical
  let W (Y : Table n m) := ∑ i ∈ univ.erase e, additive_valuation (u i) (Y i)
  let F := univ.filter (legal u f e)
  have nn : F.Nonempty := ⟨X₀,mem_filter.mpr
    ⟨mem_univ _,hx,fun i _ => h0 i,Equiv.refl _,h0⟩⟩
  obtain ⟨Z,hz,opt⟩ := F.exists_max_image W nn
  let G := F.filter (fun Y => W Z ≤ W Y)
  obtain ⟨X,hx,card⟩ := G.exists_max_image (fun Y => (Y e).card)
    ⟨Z,mem_filter.mpr ⟨hz,le_rfl⟩⟩
  obtain ⟨mem,le⟩ := mem_filter.mp hx
  refine ⟨X,(mem_filter.mp mem).2,fun Y hy gain => ?_⟩
  have hY : Y ∈ F := mem_filter.mpr ⟨mem_univ _,hy⟩
  have ge (i) (hi : i ∈ univ.erase e) := gain i (mem_erase.mp hi).1
  have ge' : W X ≤ W Y := sum_le_sum ge
  refine ⟨fun i hi => ?_,card Y (mem_filter.mpr ⟨hY,le.trans ge'⟩)⟩
  by_contra! hh
  have lt : W X < W Y := sum_lt_sum ge ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩,hh⟩
  exact (not_lt_of_ge ((opt Y hY).trans le)) lt
