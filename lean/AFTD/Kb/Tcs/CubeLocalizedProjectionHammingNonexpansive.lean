import AFTD.Prelude
import AFTD.Kb.Tcs.CubeOddCechCollapseLowerBound

/-!
# cube_localized_projection_hamming_nonexpansive

Topic: combinatorics   Node: 8306a1ca295c

Provenance: helper lemma. Localized syndrome-fold detectors toward OP-2862; computation 48726.

For an arbitrary coordinate embedding, projecting binary words to its free coordinates and resetting one chosen free coordinate to zero on words outside the chosen subcube never increases Hamming distance.
-/

set_option maxHeartbeats 2500000
open Finset

namespace CubeLocalizedIn1582

noncomputable def outside {m n : ℕ} (e : Fin m ↪ Fin n)
    (base x : Fin n → Fin 2) : Prop :=
  ∃ j, j ∉ Set.range e ∧ x j ≠ base j

noncomputable def proj {m n : ℕ} (e : Fin m ↪ Fin n) (d : Fin m)
    (base x : Fin n → Fin 2) : Fin m → Fin 2 := by
  classical
  exact fun i => if i = d ∧ outside e base x then 0 else x (e i)

theorem proj_off {m n : ℕ} (e : Fin m ↪ Fin n) (d : Fin m)
    (base x : Fin n → Fin 2) (i : Fin m) (hi : i ≠ d) :
    proj e d base x i = x (e i) := by
  classical
  simp [proj, hi]


end CubeLocalizedIn1582
open CubeLocalizedIn1582

theorem cube_localized_projection_hamming_nonexpansive {m n : ℕ} (e : Fin m ↪ Fin n) (d : Fin m)
    (base x y : Fin n → Fin 2) :
    hammingDist (CubeLocalizedIn1582.proj e d base x) (CubeLocalizedIn1582.proj e d base y) ≤ hammingDist x y := by
  classical
  let S : Finset (Fin m) := univ.filter (fun i => proj e d base x i ≠ proj e d base y i)
  let T : Finset (Fin n) := univ.filter (fun j => x j ≠ y j)
  change S.card ≤ T.card
  have off : ∀ i ∈ S, i ≠ d → x (e i) ≠ y (e i) := by
    intro i hi hid
    have h := (mem_filter.mp hi).2
    simpa only [proj_off e d base x i hid, proj_off e d base y i hid] using h
  by_cases hx : outside e base x <;> by_cases hy : outside e base y
  · apply Finset.card_le_card_of_injOn e
    · intro i hi
      simp only [Finset.mem_coe, S, T, mem_filter, mem_univ, true_and] at hi ⊢
      by_cases hid : i = d
      · subst i
        simp [proj, hx, hy] at hi
      · exact off i (mem_filter.mpr ⟨mem_univ _, hi⟩) hid
    · exact e.injective.injOn
  · obtain ⟨j, hjout, hjx⟩ := hx
    have hjy : y j = base j := by
      by_contra h
      exact hy ⟨j, hjout, h⟩
    have hxy : x j ≠ y j := by simpa [hjy] using hjx
    let f : Fin m → Fin n := fun i => if i = d then j else e i
    have hinj : Function.Injective f := by
      intro a b hab
      by_cases ha : a = d <;> by_cases hb : b = d
      · simpa [ha, hb]
      · have h : j = e b := by simpa [f, ha, hb] using hab
        exact False.elim (hjout ⟨b, h.symm⟩)
      · have h : e a = j := by simpa [f, ha, hb] using hab
        exact False.elim (hjout ⟨a, h⟩)
      · apply e.injective
        simpa [f, ha, hb] using hab
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      simp only [Finset.mem_coe, S, T, mem_filter, mem_univ, true_and] at hi ⊢
      by_cases hid : i = d
      · simpa [f, hid] using hxy
      · simpa [f, hid] using off i (mem_filter.mpr ⟨mem_univ _, hi⟩) hid
    · exact hinj.injOn
  · obtain ⟨j, hjout, hjy⟩ := hy
    have hjx : x j = base j := by
      by_contra h
      exact hx ⟨j, hjout, h⟩
    have hxy : x j ≠ y j := by
      intro h
      exact hjy (h.symm.trans hjx)
    let f : Fin m → Fin n := fun i => if i = d then j else e i
    have hinj : Function.Injective f := by
      intro a b hab
      by_cases ha : a = d <;> by_cases hb : b = d
      · simpa [ha, hb]
      · have h : j = e b := by simpa [f, ha, hb] using hab
        exact False.elim (hjout ⟨b, h.symm⟩)
      · have h : e a = j := by simpa [f, ha, hb] using hab
        exact False.elim (hjout ⟨a, h⟩)
      · apply e.injective
        simpa [f, ha, hb] using hab
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      simp only [Finset.mem_coe, S, T, mem_filter, mem_univ, true_and] at hi ⊢
      by_cases hid : i = d
      · simpa [f, hid] using hxy
      · simpa [f, hid] using off i (mem_filter.mpr ⟨mem_univ _, hi⟩) hid
    · exact hinj.injOn
  · apply Finset.card_le_card_of_injOn e
    · intro i hi
      simp only [Finset.mem_coe, S, T, mem_filter, mem_univ, true_and] at hi ⊢
      by_cases hid : i = d
      · subst i
        simpa [proj, hx, hy] using hi
      · exact off i (mem_filter.mpr ⟨mem_univ _, hi⟩) hid
    · exact e.injective.injOn
