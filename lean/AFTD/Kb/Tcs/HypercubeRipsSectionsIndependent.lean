import AFTD.Prelude
import AFTD.Kb.Tcs.IsHypercubeRipsSection
import AFTD.Kb.Tcs.CubeRipsFaces
import AFTD.Kb.Tcs.SimplicialBoundary
import AFTD.Kb.Tcs.HypercubeRipsSectionCard
import AFTD.Kb.Tcs.HypercubeRipsFullSectionCycle
import AFTD.Kb.Tcs.HypercubeRipsPrivatePairFacet
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# hypercube_rips_sections_independent

Topic: combinatorics   Node: c40b6485cfec

Provenance: original. Related work: OP-4251, proposed here. Compare arXiv:2309.06222 Section 4 and Non-Example 7.4, arXiv:2611.20820 Theorem 6.3.

For n>r≥3, every field K and every linear order on the binary n-cube, one can assign chains z(S) to all subsets S, with each section assigned a nonzero cycle whose nonzero faces are precisely the 2^r-vertex diameter-≤r subsets of that section. For any coefficients supported on sections, if their linear combination agrees on all 2^r-vertex sets with the simplicial boundary of some chain supported on Rips faces, all coefficients vanish.
-/

namespace CubeCoefficient
open Finset
variable {n r : ℕ} {K : Type*} [Field K] [LinearOrder (Fin n → Bool)]
abbrev Face (n : ℕ) := Finset (Fin n → Bool)
def rep (n r : ℕ) (K : Type*) [Field K] [LinearOrder (Fin n → Bool)]
    (z : Face n → Face n → K) : Prop :=
  ∀ S, is_hypercube_rips_section n r S →
    (∀ F, z S F ≠ 0 ↔ F ⊆ S ∧ F.card = 2 ^ r ∧ F ∈ cube_rips_faces n r) ∧
    ∀ τ : Face n, τ.card = 2 ^ r - 1 → simplicial_boundary (z S) τ = 0

lemma reps (n r : ℕ) (hr : 3 ≤ r) (hn : r < n) (K : Type*) [Field K]
    [LinearOrder (Fin n → Bool)] : ∃ z, rep n r K z := by
  classical
  choose! z hz using fun S hS => hypercube_rips_full_section_cycle n r hr hn S hS K
  exact ⟨z,hz⟩

lemma read {z : Face n → Face n → K} (hz : rep n r K z)
    {a : Face n → K} (ha : ∀ T, a T ≠ 0 → is_hypercube_rips_section n r T)
    (S : Face n) {F : Face n} (hpriv : ∀ T, is_hypercube_rips_section n r T → F ⊆ T → T = S) :
    (∑ T, a T * z T F) = a S * z S F := by
  rw [Finset.sum_eq_single S]
  · intro T _ hT
    by_cases ht : a T = 0
    · simp [ht]
    have hh : z T F = 0 := by
      by_contra h
      exact hT (hpriv T (ha _ ht) (((hz _ (ha _ ht)).1 F).mp h).1)
    rw [hh,mul_zero]
  · simp

lemma vanish {b : Face n → K} (hb : ∀ s, b s ≠ 0 → s ∈ cube_rips_faces n r)
    {F : Face n} (hmax : ∀ x, insert x F ∈ cube_rips_faces n r → x ∈ F) :
    simplicial_boundary b F = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  by_cases h : x ∈ F
  · simp [h]
  have h0 : b (insert x F) = 0 := by
    by_contra hc
    exact h (hmax _ (hb _ hc))
  simp [h0]


lemma in_subset {z : Face n → Face n → K} (hz : rep n r K z)
    (hr : 3 ≤ r) (hn : r < n) {a : Face n → K}
    (ha : ∀ T, a T ≠ 0 → is_hypercube_rips_section n r T)
    {Y : Face n} {c b : Face n → K} (hc : ∀ s, c s ≠ 0 → s ⊆ Y)
    (hb : ∀ s, b s ≠ 0 → s ∈ cube_rips_faces n r)
    (he : ∀ F : Face n, F.card = 2 ^ r →
      c F - (∑ T, a T * z T F) = simplicial_boundary b F)
    (S : Face n) (hs : a S ≠ 0) : S ⊆ Y := by
  intro v hv
  obtain ⟨F,hvF,_,hf,hcard,hface,hmax,hpriv⟩ :=
    hypercube_rips_private_pair_facet n r hr hn S (ha _ hs) v hv v hv (by simp)
  have e := he F hcard
  rw [read hz ha S hpriv, vanish hb hmax, sub_eq_zero] at e
  have hne : z S F ≠ 0 := ((hz _ (ha _ hs)).1 F).mpr ⟨hf,hcard,hface⟩
  exact hc F (by rw [e];exact mul_ne_zero hs hne) hvF

end CubeCoefficient

open scoped Classical in
open CubeCoefficient in
theorem hypercube_rips_sections_independent (n r : ℕ) (hr : 3 ≤ r) (hn : r < n)
    (K : Type*) [Field K] [LinearOrder (Fin n → Bool)] :
    ∃ z : Finset (Fin n → Bool) → Finset (Fin n → Bool) → K,
      (∀ S, is_hypercube_rips_section n r S →
        (∀ F, z S F ≠ 0 ↔ F ⊆ S ∧ F.card = 2 ^ r ∧ F ∈ cube_rips_faces n r) ∧
        (∀ τ : Finset (Fin n → Bool), τ.card = 2 ^ r - 1 → simplicial_boundary (z S) τ = 0) ∧
        z S ≠ 0) ∧
      (∀ a : Finset (Fin n → Bool) → K, (∀ S, a S ≠ 0 → is_hypercube_rips_section n r S) →
        ∀ b : Finset (Fin n → Bool) → K, (∀ s, b s ≠ 0 → s ∈ cube_rips_faces n r) →
        (∀ F : Finset (Fin n → Bool), F.card = 2 ^ r →
          (∑ S, a S * z S F) = simplicial_boundary b F) → ∀ S, a S = 0) := by
  obtain ⟨z,hz⟩ := reps n r hr hn K
  have pick (S) (hS : is_hypercube_rips_section n r S) : S.Nonempty := by
    have ht := hypercube_rips_section_card n r S hS
    exact Finset.card_pos.mp (by rw [ht]; positivity)
  refine ⟨z,?_,?_⟩
  · intro S hS
    obtain ⟨v,hv⟩ := pick S hS
    obtain ⟨F,_,_,hf,hcard,hface,_⟩ :=
      hypercube_rips_private_pair_facet n r hr hn S hS v hv v hv (by simp)
    exact ⟨(hz S hS).1,(hz S hS).2,fun h =>
      ((hz S hS).1 F).mpr ⟨hf,hcard,hface⟩ (congrFun h F)⟩
  · intro a ha b hb he S
    by_contra hs
    obtain ⟨v,hv⟩ := pick S (ha _ hs)
    obtain ⟨F,_,_,hf,hcard,hface,hmax,hpriv⟩ :=
      hypercube_rips_private_pair_facet n r hr hn S (ha _ hs) v hv v hv (by simp)
    have e := he F hcard
    rw [read hz ha S hpriv, vanish hb hmax] at e
    exact (mul_ne_zero hs (((hz _ (ha _ hs)).1 F).mpr ⟨hf,hcard,hface⟩)) e
