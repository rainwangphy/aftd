import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.FiniteHolderMenuIff
import AFTD.Kb.GameTheoryEconomics.IsEfxAllocation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# efx_holder_menu_iff

Topic: fair_division   Node: 2c15abe38d0a

Provenance: original. Related work: OP-7, IN-3724. One-row test for both cases of efx_additive_column_failure_iff. Related to the sufficient menu condition joint_epistemic_of_closed_menu. The chosen holder bundle may contain other goods.

Fix real bundle valuations for agents other than e, a good g and the full list L of complete allocations satisfying EFX for those agents with every comparison strict for the holder of g if that holder is known. Let X in L give g to e. Write S(a) for e's bundle, H for S(X), and D(a) for all one-good deletions from other agents' bundles. For every strictly increasing real valuation of e making X EFX, some complete EFX allocation has every comparison strict for the holder of g, if and only if there exists a nonempty C contained in L such that for every a in C and d in D(a) there is b in C with d contained in S(b), or H contained in S(b) and d contained in some r in D(X) with at least one of S(a), S(b), d different from H, H, r respectively.
-/

theorem efx_holder_menu_iff {n m : ℕ}
    (v : Fin n → Finset (Fin m) → ℝ) (g : Fin m) (e : Fin n)
    (L : Finset (Fin m → Fin n))
    (hL : ∀ σ, σ ∈ L ↔ ∀ i, i ≠ e → ∀ j, i ≠ j → ∀ x ∈ bundle_of σ j,
      v i ((bundle_of σ j).erase x) ≤ v i (bundle_of σ i) ∧
        (σ g = i → v i ((bundle_of σ j).erase x) < v i (bundle_of σ i)))
    (X : Fin m → Fin n) (hX : X ∈ L) (hsg : X g = e) :
    let D := fun σ : Fin m → Fin n =>
      (Finset.univ.filter fun x => σ x ≠ e).image fun x => (bundle_of σ (σ x)).erase x
    (∀ w : Finset (Fin m) → ℝ, StrictMono w →
      is_efx_allocation (Function.update v e w) X →
      ∃ σ, is_efx_allocation (Function.update v e w) σ ∧
        ∀ j, σ g ≠ j → ∀ x ∈ bundle_of σ j,
          Function.update v e w (σ g) ((bundle_of σ j).erase x) <
            Function.update v e w (σ g) (bundle_of σ (σ g))) ↔
    (∃ C ⊆ L, C.Nonempty ∧ ∀ σ ∈ C, ∀ d ∈ D σ, ∃ τ ∈ C,
      d ⊆ bundle_of τ e ∨ (bundle_of X e ⊆ bundle_of τ e ∧ ∃ r ∈ D X, d ⊆ r ∧
        (bundle_of σ e ≠ (bundle_of X e) ∨ bundle_of τ e ≠ (bundle_of X e) ∨ d ≠ r))) := by
  classical
  intro D
  let S := fun σ : Fin m → Fin n => bundle_of σ e
  have mem (σ : Fin m → Fin n) (i x) : x ∈ bundle_of σ i ↔ σ x = i := by
    simp [bundle_of]
  have get (σ) (d) (hd : d ∈ D σ) :
      ∃ j, e ≠ j ∧ ∃ x ∈ bundle_of σ j, d = (bundle_of σ j).erase x := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    exact ⟨σ x, Ne.symm (Finset.mem_filter.mp hx).2, x, (mem _ _ _).mpr rfl, rfl⟩
  have put (σ) (j) (hj : e ≠ j) (x) (hx : x ∈ bundle_of σ j) :
      (bundle_of σ j).erase x ∈ D σ := by
    have he := (mem _ _ _).mp hx
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rwa [he, ne_comm]⟩, by rw [he]⟩
  have sep (σ) (d) (hd : d ∈ D σ) (hg : g ∈ S σ) : g ∉ d := by
    obtain ⟨j, hj, x, hx, rfl⟩ := get _ _ hd
    intro hh
    exact hj (((mem σ e g).mp hg).symm.trans ((mem _ _ _).mp (Finset.mem_erase.mp hh).2))
  have hsg' : g ∈ S X := (mem X e g).mpr hsg
  have hh := finite_holder_menu_iff g (S X) hsg' L S D (D X)
    (fun r hr => sep _ _ hr hsg') (fun σ _ => sep σ)
  rw [← hh]
  have hxw (w) : is_efx_allocation (Function.update v e w) X ↔
      ∀ r ∈ D X, w r ≤ w (bundle_of X e) := by
    constructor
    · intro h r hr
      obtain ⟨j, hj, x, hx, rfl⟩ := get X _ hr
      simpa only [Function.update_self] using h e j hj x hx
    · intro h i j hij x hx
      by_cases hi : i = e
      · subst i
        rw [Function.update_self]
        exact h _ (put _ _ hij _ hx)
      · rw [Function.update_of_ne hi]
        exact ((hL X).mp hX i hi j hij x hx).1
  constructor
  · intro h w hw hR
    obtain ⟨σ, hσ, hstrict⟩ := h w hw ((hxw w).mpr hR)
    refine ⟨σ, (hL σ).mpr ?_, ?_⟩
    · intro i hi j hij x hx
      constructor
      · simpa only [Function.update_of_ne hi] using hσ i j hij x hx
      · intro hg
        subst i
        simpa only [Function.update_of_ne hi] using hstrict j hij x hx
    · intro d hd
      obtain ⟨j, hj, x, hx, rfl⟩ := get _ _ hd
      constructor
      · simpa only [S, Function.update_self] using hσ e j hj x hx
      · intro hg
        have he := (mem σ e g).mp hg
        simpa only [S, he, Function.update_self] using hstrict j (he ▸ hj) x hx
  · intro h w hw hx
    obtain ⟨σ, hσ, ht⟩ := h w hw ((hxw w).mp hx)
    refine ⟨σ, ?_, ?_⟩
    · intro i j hij x hy
      by_cases hi : i = e
      · subst i
        rw [Function.update_self]
        exact (ht _ (put σ j hij x hy)).1
      · rw [Function.update_of_ne hi]
        exact ((hL σ).mp hσ i hi j hij x hy).1
    · intro j hj x hy
      by_cases he : σ g = e
      · rw [he, Function.update_self]
        rw [he] at hj
        exact (ht _ (put _ _ hj _ hy)).2 ((mem _ _ _).mpr he)
      · rw [Function.update_of_ne he]
        exact ((hL σ).mp hσ _ he j hj x hy).2 rfl
