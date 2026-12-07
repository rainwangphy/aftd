import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntegerBoxParallelChordLargeAreaAxis
import AFTD.Kb.NumberTheory.IntBoxTwo

/-!
# integer_box_primitive_parallel_chord_gap

Topic: elementary_number_theory   Node: 4bf1d180f2a8

Provenance: helper lemma. arXiv:2610.16562, Conjecture 1 (supporting kernel and geometry)

A primitive triangle and a distinct parallel chord in the square have twice area at most 4m squared minus 2m.
-/

theorem integer_box_primitive_parallel_chord_gap
    (m : ℕ) (hm : 2 ≤ m) (a b c d : ℤ × ℤ)
    (ha : a ∈ int_box_two m) (hb : b ∈ int_box_two m)
    (hc : c ∈ int_box_two m) (hd : d ∈ int_box_two m)
    (hcd : c ≠ d)
    (hparallel : (b.1-a.1)*(d.2-c.2) = (b.2-a.2)*(d.1-c.1))
    (hprim : ∀ n : ℕ, (n : ℤ) ∣ (a.1*b.2-a.2*b.1) →
      (n : ℤ) ∣ (b.1*c.2-b.2*c.1) →
      (n : ℤ) ∣ (c.1*a.2-c.2*a.1) → n ∣ 1) :
    ((b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)).natAbs ≤ 4*m^2 - 2*m := by
  by_contra! hlarge
  have h := integer_box_parallel_chord_large_area_axis m (by omega) a b c d ha hb hc hd hcd hparallel hlarge
  have hdiv (z : ℤ) (hz : |z| = (m:ℤ)) : (m:ℤ) ∣ z := by
    apply (dvd_abs _ _).mp
    rw [hz]
  rcases h with ⟨heq,ha0,_,hc0,_⟩ | ⟨heq,ha0,_,hc0,_⟩
  · have hda : (m:ℤ) ∣ a.1 := hdiv a.1 ha0
    have hdb : (m:ℤ) ∣ b.1 := by rw [←heq]; exact hda
    have hdc : (m:ℤ) ∣ c.1 := by rw [hc0]; exact dvd_neg.mpr hda
    have h1 : (m:ℤ) ∣ (a.1*b.2-a.2*b.1) :=
      dvd_sub (dvd_mul_of_dvd_left hda _) (dvd_mul_of_dvd_right hdb _)
    have h2 : (m:ℤ) ∣ (b.1*c.2-b.2*c.1) :=
      dvd_sub (dvd_mul_of_dvd_left hdb _) (dvd_mul_of_dvd_right hdc _)
    have h3 : (m:ℤ) ∣ (c.1*a.2-c.2*a.1) :=
      dvd_sub (dvd_mul_of_dvd_left hdc _) (dvd_mul_of_dvd_right hda _)
    have := Nat.le_of_dvd (by omega : 0<1) (hprim m h1 h2 h3)
    omega
  · have hda : (m:ℤ) ∣ a.2 := hdiv a.2 ha0
    have hdb : (m:ℤ) ∣ b.2 := by rw [←heq]; exact hda
    have hdc : (m:ℤ) ∣ c.2 := by rw [hc0]; exact dvd_neg.mpr hda
    have h1 : (m:ℤ) ∣ (a.1*b.2-a.2*b.1) :=
      dvd_sub (dvd_mul_of_dvd_right hdb _) (dvd_mul_of_dvd_left hda _)
    have h2 : (m:ℤ) ∣ (b.1*c.2-b.2*c.1) :=
      dvd_sub (dvd_mul_of_dvd_right hdc _) (dvd_mul_of_dvd_left hdb _)
    have h3 : (m:ℤ) ∣ (c.1*a.2-c.2*a.1) :=
      dvd_sub (dvd_mul_of_dvd_right hda _) (dvd_mul_of_dvd_left hdc _)
    have := Nat.le_of_dvd (by omega : 0<1) (hprim m h1 h2 h3)
    omega
