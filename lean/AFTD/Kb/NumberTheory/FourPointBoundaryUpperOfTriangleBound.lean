import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvdSpecAndBounds
import AFTD.Kb.NumberTheory.IntegerSquareTriangleDeterminantBound
import AFTD.Kb.NumberTheory.PrimitiveLargeTriangleUnscaled
import AFTD.Kb.NumberTheory.FourPointEqualLongBoundaryCircuitsImpossible
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.NumberTheory.FourColumnLongPrimitiveSupportAtLeastThree
import AFTD.Kb.NumberTheory.FourColumnPositiveBoundaryPairIndependent

/-!
# four_point_boundary_upper_of_triangle_bound

Topic: elementary_number_theory   Node: 4389f4b14fe3

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 (four-support boundary interface)

The sharp three-point determinant bound implies the upper bound for every primitive boundary circuit of a positive rank-two four-column square kernel.
-/

open Finset

theorem positive_triangle_kernel_determinants_same_sign
    (a b c : ℤ × ℤ) (r s t : ℤ) (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (hx : r*a.1+s*b.1+t*c.1=0) (hy : r*a.2+s*b.2+t*c.2=0)
    (hind : davenport_det a b ≠ 0) :
    (0 < davenport_det b c ∧ 0 < davenport_det c a ∧ 0 < davenport_det a b) ∨
    (davenport_det b c < 0 ∧ davenport_det c a < 0 ∧ davenport_det a b < 0) := by
  have e1 : t*davenport_det b c=r*davenport_det a b := by
    dsimp [davenport_det]
    linear_combination b.1*hy - b.2*hx
  have e2 : t*davenport_det c a=s*davenport_det a b := by
    dsimp [davenport_det]
    linear_combination a.2*hx - a.1*hy
  rcases lt_or_gt_of_ne hind with hn | hp
  · right
    have h1 : davenport_det b c < 0 := by nlinarith [mul_neg_of_pos_of_neg hr hn]
    have h2 : davenport_det c a < 0 := by nlinarith [mul_neg_of_pos_of_neg hs hn]
    exact ⟨h1,h2,hn⟩
  · left
    have h1 : 0 < davenport_det b c := by nlinarith [mul_pos hr hp]
    have h2 : 0 < davenport_det c a := by nlinarith [mul_pos hs hp]
    exact ⟨h1,h2,hp⟩

theorem four_point_boundary_upper_of_triangle_bound
    (m : ℕ) (hm : 2 ≤ m) (a b x u : Fin 4 → ℤ)
    (hx : ∀ i, 0 < x i) (hxa : (∑ i,x i*a i)=0) (hxb : (∑ i,x i*b i)=0)
    (hind : a 0*b 1-a 1*b 0 ≠ 0)
    (hbox : ∀ i, (a i,b i) ∈ int_box_two m)
    (hinj : Function.Injective (fun i : Fin 4 => (a i,b i)))
    (hu : ∀ i, 0 ≤ u i) (hua : (∑ i,u i*a i)=0) (hub : (∑ i,u i*b i)=0)
    (huz : ∃ i,u i=0) (hup : ∀ n : ℕ, (∀ i,(n:ℤ) ∣ u i) → n ∣ 1)
    (htriangle : ∀ p q r : ℤ × ℤ, p∈int_box_two m → q∈int_box_two m → r∈int_box_two m →
      ((0 < davenport_det q r ∧ 0 < davenport_det r p ∧ 0 < davenport_det p q) ∨
       (davenport_det q r < 0 ∧ davenport_det r p < 0 ∧ davenport_det p q < 0)) →
      ((davenport_det q r).natAbs + (davenport_det r p).natAbs + (davenport_det p q).natAbs) /
        (((davenport_det q r).natAbs.gcd (davenport_det r p).natAbs).gcd (davenport_det p q).natAbs)
          ≤ 4*m^2 - nat_least_prime_not_dvd m) :
    (∑ i,u i) ≤ ((4*m^2-nat_least_prime_not_dvd m : ℕ):ℤ) := by
  obtain ⟨_,_,_,hqm⟩ := nat_least_prime_not_dvd_spec_and_bounds m hm
  have hmz : (2:ℤ) ≤ m := by exact_mod_cast hm
  have hsub : nat_least_prime_not_dvd m ≤ 4*m^2 := by nlinarith
  have hcast : ((4*m^2-nat_least_prime_not_dvd m : ℕ):ℤ) =
      4*(m:ℤ)^2-(nat_least_prime_not_dvd m:ℤ) := by
    rw [Nat.cast_sub hsub]
    push_cast
    ring
  have hqmz : (nat_least_prime_not_dvd m:ℤ) ≤ (m:ℤ)^2 := by exact_mod_cast hqm
  by_contra! hlarge
  rw [hcast] at hlarge
  have hhalf : 4*(m:ℤ)^2 < 2*(∑ i,u i) := by nlinarith
  have htwo : 2*(m:ℤ) < ∑ i,u i := by nlinarith
  have hcard := four_column_long_primitive_support_at_least_three m (by omega) a b u
    hbox hinj hu hua hub hup htwo
  obtain ⟨k,huk⟩ := huz
  have hkpos : ∀ z, z≠k → 0<u z := four_column_three_support_positive_except_zero u hu hcard k huk
  have hex : ∃ l : Fin 4, l≠k := by fin_cases k <;> decide
  obtain ⟨l,hlk⟩ := hex
  obtain ⟨i,j,hij,hil,hik,hjl,hjk⟩ := four_indices_select l k hlk
  have hdet := four_column_positive_boundary_pair_independent a b x u hx hxa hxb hind hua hub
    i j l k hij hil hik hjl hjk hlk (hkpos l hlk) huk
  have hsum : (∑ z,u z)=u i+u j+u l := by
    rw [four_indices_sum _ i j l k hij hil hik hjl hjk hlk,huk]
    ring
  have hux : u i*a i+u j*a j+u l*a l=0 := by
    have h := hua
    rw [four_indices_sum _ i j l k hij hil hik hjl hjk hlk,huk] at h
    simpa using h
  have huy : u i*b i+u j*b j+u l*b l=0 := by
    have h := hub
    rw [four_indices_sum _ i j l k hij hil hik hjl hjk hlk,huk] at h
    simpa using h
  have hall (z : Fin 4) : z=i ∨ z=j ∨ z=l ∨ z=k := by
    have hz : z∈({i,j,l,k}:Finset (Fin 4)) := by
      rw [four_indices_univ i j l k hij hil hik hjl hjk hlk]
      simp
    simpa using hz
  have hp : ∀ n : ℕ, (n:ℤ) ∣ u i → (n:ℤ) ∣ u j → (n:ℤ) ∣ u l → n ∣ 1 := by
    intro n hi hj hl
    apply hup n
    intro z
    rcases hall z with rfl | rfl | rfl | rfl
    · exact hi
    · exact hj
    · exact hl
    · rw [huk]; exact dvd_zero _
  let p : ℤ × ℤ := (a i,b i)
  let q : ℤ × ℤ := (a j,b j)
  let r : ℤ × ℤ := (a l,b l)
  have hpbox : p∈int_box_two m := hbox i
  have hqbox : q∈int_box_two m := hbox j
  have hrbox : r∈int_box_two m := hbox l
  have hpd : davenport_det p q ≠0 := by simpa [p,q,davenport_det,mul_comm] using hdet
  have hsign := positive_triangle_kernel_determinants_same_sign p q r (u i) (u j) (u l)
    (hkpos i hik) (hkpos j hjk) (hkpos l hlk) hux huy hpd
  have hpbox' := hpbox; have hqbox' := hqbox; have hrbox' := hrbox
  simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at hpbox' hqbox' hrbox'
  have hpB : -(m:ℤ) ≤ p.1 ∧ p.1 ≤ m ∧ -(m:ℤ) ≤ p.2 ∧ p.2 ≤ m := by simpa [and_assoc] using hpbox'
  have hqB : -(m:ℤ) ≤ q.1 ∧ q.1 ≤ m ∧ -(m:ℤ) ≤ q.2 ∧ q.2 ≤ m := by simpa [and_assoc] using hqbox'
  have hrB : -(m:ℤ) ≤ r.1 ∧ r.1 ≤ m ∧ -(m:ℤ) ≤ r.2 ∧ r.2 ≤ m := by simpa [and_assoc] using hrbox'
  have harea := integer_square_triangle_determinant_bound (m:ℤ) (by omega) p q r hpB hqB hrB
  have hhalf' : 4*(m:ℤ)^2 < 2*(u i+u j+u l) := by omega
  obtain ⟨ha,hb,hc,_⟩ := primitive_large_triangle_unscaled p q r (u i) (u j) (u l)
    (4*(m:ℤ)^2) (hkpos i hik) (hkpos j hjk) (hkpos l hlk)
    hux huy (by simpa [davenport_det,mul_comm] using hpd) hp harea hhalf'
  let d0 : ℕ := (davenport_det q r).natAbs
  let d1 : ℕ := (davenport_det r p).natAbs
  let d2 : ℕ := (davenport_det p q).natAbs
  let g : ℕ := (d0.gcd d1).gcd d2
  have hd0 : (d0:ℤ)=u i := by simpa [d0,davenport_det,Int.natCast_natAbs] using ha
  have hd1 : (d1:ℤ)=u j := by simpa [d1,davenport_det,Int.natCast_natAbs] using hb
  have hd2 : (d2:ℤ)=u l := by simpa [d2,davenport_det,Int.natCast_natAbs] using hc
  have hgd0 : g ∣ d0 := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hgd1 : g ∣ d1 := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hgd2 : g ∣ d2 := Nat.gcd_dvd_right _ _
  have hg1 : g=1 := by
    apply Nat.dvd_one.mp
    apply hp g
    · rw [←hd0]; exact_mod_cast hgd0
    · rw [←hd1]; exact_mod_cast hgd1
    · rw [←hd2]; exact_mod_cast hgd2
  have ht := htriangle p q r hpbox hqbox hrbox hsign
  change (d0+d1+d2)/g ≤ 4*m^2-nat_least_prime_not_dvd m at ht
  rw [hg1,Nat.div_one] at ht
  have htz : ((d0+d1+d2:ℕ):ℤ) ≤ ((4*m^2-nat_least_prime_not_dvd m:ℕ):ℤ) := by exact_mod_cast ht
  simp only [Nat.cast_add] at htz
  rw [hd0,hd1,hd2,hcast] at htz
  omega
