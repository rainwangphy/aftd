import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.PrimitiveTwoBoxVectorsLength
import AFTD.Kb.NumberTheory.IntegerBoxEqualLargePrimitiveTriangleCircuitsImpossible
import AFTD.Kb.NumberTheory.FourPointPrimitiveBoundaryKernelIsAtom
import AFTD.Kb.NumberTheory.FourColumnLongPrimitiveSupportAtLeastThree
import AFTD.Kb.NumberTheory.FourPointSameZeroEqualSumKernelsEq
import AFTD.Kb.NumberTheory.FourColumnPositiveBoundaryPairIndependent
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# four_point_equal_long_boundary_circuits_impossible

Topic: elementary_number_theory   Node: 10dad29a8475

Provenance: helper lemma. arXiv:2610.16562, Conjecture 1 (four-support boundary interface)

Two distinct primitive boundary circuits of a positive rank-two four-column square kernel cannot have equal length above 4m squared minus 2m.
-/

theorem four_point_equal_long_boundary_circuits_impossible
    (m : ℕ) (hm : 2 ≤ m) (a b x u v : Fin 4 → ℤ)
    (hx : ∀ i, 0 < x i) (hxa : (∑ i,x i*a i)=0) (hxb : (∑ i,x i*b i)=0)
    (hind : a 0*b 1-a 1*b 0 ≠ 0)
    (hbox : ∀ i, (a i,b i) ∈ int_box_two m)
    (hinj : Function.Injective (fun i : Fin 4 => (a i,b i)))
    (hu : ∀ i, 0 ≤ u i) (hua : (∑ i,u i*a i)=0) (hub : (∑ i,u i*b i)=0)
    (huz : ∃ i,u i=0) (hup : ∀ n : ℕ, (∀ i,(n:ℤ) ∣ u i) → n ∣ 1)
    (hv : ∀ i, 0 ≤ v i) (hva : (∑ i,v i*a i)=0) (hvb : (∑ i,v i*b i)=0)
    (hvz : ∃ i,v i=0) (hvp : ∀ n : ℕ, (∀ i,(n:ℤ) ∣ v i) → n ∣ 1)
    (hne : u≠v) (heq : (∑ i,u i)=(∑ i,v i))
    (hlarge : ((4*m^2-2*m : ℕ):ℤ) < ∑ i,u i) : False := by
  have hmz : (2:ℤ) ≤ m := by exact_mod_cast hm
  have hsub : 2*m ≤ 4*m^2 := by nlinarith
  have hcast : ((4*m^2-2*m : ℕ):ℤ) = 4*(m:ℤ)^2-2*(m:ℤ) := by
    rw [Nat.cast_sub hsub]
    push_cast
    ring
  rw [hcast] at hlarge
  have htwo : 2*(m:ℤ) < ∑ i,u i := by nlinarith
  have htwo' : 2*(m:ℤ) < ∑ i,v i := by omega
  have hcardu := four_column_long_primitive_support_at_least_three m (by omega) a b u
    hbox hinj hu hua hub hup htwo
  have hcardv := four_column_long_primitive_support_at_least_three m (by omega) a b v
    hbox hinj hv hva hvb hvp htwo'
  obtain ⟨k,huk⟩ := huz
  obtain ⟨l,hvl⟩ := hvz
  have hku : ∀ z, z≠k → 0<u z := four_column_three_support_positive_except_zero u hu hcardu k huk
  have hlv : ∀ z, z≠l → 0<v z := four_column_three_support_positive_except_zero v hv hcardv l hvl
  have hsum : (∑ i,u i) ≠ 0 := by omega
  have hlk : l≠k := by
    intro he
    subst l
    apply hne
    exact four_point_same_zero_equal_sum_kernels_eq a b x u v hx hxa hxb hind hua hub hva hvb k huk hvl heq hsum
  obtain ⟨i,j,hij,hil,hik,hjl,hjk⟩ := four_indices_select l k hlk
  have hdet := four_column_positive_boundary_pair_independent a b x u hx hxa hxb hind hua hub
    i j l k hij hil hik hjl hjk hlk (hku l hlk) huk
  have hsu : (∑ z,u z)=u i+u j+u l := by
    rw [four_indices_sum _ i j l k hij hil hik hjl hjk hlk,huk]
    ring
  have hsv : (∑ z,v z)=v i+v j+v k := by
    rw [four_indices_sum _ i j l k hij hil hik hjl hjk hlk,hvl]
    ring
  have huax : u i*a i+u j*a j+u l*a l=0 := by
    have h := hua
    rw [four_indices_sum _ i j l k hij hil hik hjl hjk hlk,huk] at h
    simpa using h
  have huby : u i*b i+u j*b j+u l*b l=0 := by
    have h := hub
    rw [four_indices_sum _ i j l k hij hil hik hjl hjk hlk,huk] at h
    simpa using h
  have hvax : v i*a i+v j*a j+v k*a k=0 := by
    have h := hva
    rw [four_indices_sum _ i j l k hij hil hik hjl hjk hlk,hvl] at h
    simpa using h
  have hvby : v i*b i+v j*b j+v k*b k=0 := by
    have h := hvb
    rw [four_indices_sum _ i j l k hij hil hik hjl hjk hlk,hvl] at h
    simpa using h
  have hall (z : Fin 4) : z=i ∨ z=j ∨ z=l ∨ z=k := by
    have hz : z∈({i,j,l,k}:Finset (Fin 4)) := by
      rw [four_indices_univ i j l k hij hil hik hjl hjk hlk]
      simp
    simpa using hz
  have hpu : ∀ n : ℕ, (n:ℤ) ∣ u i → (n:ℤ) ∣ u j → (n:ℤ) ∣ u l → n ∣ 1 := by
    intro n hi hj hl
    apply hup n
    intro z
    rcases hall z with rfl | rfl | rfl | rfl
    · exact hi
    · exact hj
    · exact hl
    · rw [huk]; exact dvd_zero _
  have hpv : ∀ n : ℕ, (n:ℤ) ∣ v i → (n:ℤ) ∣ v j → (n:ℤ) ∣ v k → n ∣ 1 := by
    intro n hi hj hk
    apply hvp n
    intro z
    rcases hall z with rfl | rfl | rfl | rfl
    · exact hi
    · exact hj
    · rw [hvl]; exact dvd_zero _
    · exact hk
  apply integer_box_equal_large_primitive_triangle_circuits_impossible m hm
    (a i,b i) (a j,b j) (a l,b l) (a k,b k)
    (hbox i) (hbox j) (hbox l) (hbox k) (hinj.ne hlk) (by simpa [mul_comm] using hdet)
    (u i) (u j) (u l) (v i) (v j) (v k)
    (hku i hik) (hku j hjk) (hku l hlk)
    (hlv i hil) (hlv j hjl) (hlv k hlk.symm)
    huax huby hvax hvby hpu hpv
  · omega
  · rw [hcast]
    omega
