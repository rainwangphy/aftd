import AFTD.Prelude
import AFTD.Kb.NumberTheory.FourPointPositiveKernelPrimitiveBoundaryDecomposition
import AFTD.Kb.NumberTheory.IntegerAtomStrictSumBoundOfTwoPrimitiveRays
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# four_point_kernel_atom_strict_if_boundary_gap

Topic: elementary_number_theory   Node: 14db228a895e

Provenance: helper lemma.

For a rank-two four-column integer kernel, if every primitive nonnegative boundary vector has total weight at most B and two distinct such vectors cannot both attain B, then every strictly positive kernel atom has total weight strictly less than B.
-/

theorem four_point_kernel_atom_strict_if_boundary_gap
    (a b x : Fin 4 → ℤ) (hx : ∀ i, 0 < x i)
    (hxa : (∑ i, x i*a i) = 0) (hxb : (∑ i, x i*b i) = 0)
    (hind : a 0*b 1-a 1*b 0 ≠ 0)
    (hmin : ∀ y : Fin 4 → ℤ, (∀ i, 0 ≤ y i) → (∀ i, y i ≤ x i) →
      (∑ i, y i*a i) = 0 → (∑ i, y i*b i) = 0 → y=0 ∨ y=x)
    (B : ℤ) (hB : 0 ≤ B) :
    let Boundary := fun z : Fin 4 → ℤ =>
      (∀ i, 0 ≤ z i) ∧ z ≠ 0 ∧ (∃ i, z i = 0) ∧
      (∑ i, z i*a i) = 0 ∧ (∑ i, z i*b i) = 0 ∧
      (∀ d : ℕ, (∀ i, (d : ℤ) ∣ z i) → d ∣ 1)
    (∀ z, Boundary z → (∑ i, z i) ≤ B) →
    (∀ u v, Boundary u → Boundary v → u ≠ v →
      (∑ i, u i) < B ∨ (∑ i, v i) < B) →
    (∑ i, x i) < B := by
  dsimp only
  intro hbound hgap
  obtain ⟨u,v,i,j,D,c,d,hu,hv,hun,hvn,hui,hvj,hD,hc,hd,hrel,hua,hub,hva,hvb,hpu,hpv⟩ :=
    four_point_positive_kernel_primitive_boundary_decomposition a b x hx hxa hxb hind
  let rowHom (r : Fin 4 → ℤ) : (Fin 4 → ℤ) →+ ℤ :=
    { toFun := fun y => ∑ k, y k * r k
      map_zero' := by simp
      map_add' := by intro y z; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib] }
  let M : AddSubgroup (Fin 4 → ℤ) := (rowHom a).ker ⊓ (rowHom b).ker
  have hm (y : Fin 4 → ℤ) : y ∈ M ↔ (∑ k, y k*a k) = 0 ∧ (∑ k, y k*b k) = 0 := by
    rfl
  have huM : u ∈ M := (hm u).2 ⟨hua,hub⟩
  have hvM : v ∈ M := (hm v).2 ⟨hva,hvb⟩
  have hxM : x ∈ M := (hm x).2 ⟨hxa,hxb⟩
  have hminM : ∀ y ∈ M, (∀ k, 0 ≤ y k) → (∀ k, y k ≤ x k) → y=0 ∨ y=x := by
    intro y hy hy0 hyx
    exact hmin y hy0 hyx ((hm y).1 hy).1 ((hm y).1 hy).2
  have hxu : x ≠ u := by intro h; have := congrFun h i; rw [hui] at this; have := hx i; omega
  have hxv : x ≠ v := by intro h; have := congrFun h j; rw [hvj] at this; have := hx j; omega
  have huv : u ≠ v := by
    intro h
    have hvi : v i = 0 := by rw [← h, hui]
    have he := hrel i
    rw [hui,hvi] at he
    have hp := mul_pos hD (hx i)
    simp only [mul_zero, add_zero] at he
    omega
  have huB : (∀ k, 0 ≤ u k) ∧ u ≠ 0 ∧ (∃ k, u k=0) ∧
      (∑ k, u k*a k)=0 ∧ (∑ k,u k*b k)=0 ∧
      (∀ e : ℕ, (∀ k, (e : ℤ) ∣ u k) → e ∣ 1) := ⟨hu,hun,⟨i,hui⟩,hua,hub,hpu⟩
  have hvB : (∀ k, 0 ≤ v k) ∧ v ≠ 0 ∧ (∃ k, v k=0) ∧
      (∑ k, v k*a k)=0 ∧ (∑ k,v k*b k)=0 ∧
      (∀ e : ℕ, (∀ k, (e : ℤ) ∣ v k) → e ∣ 1) := ⟨hv,hvn,⟨j,hvj⟩,hva,hvb,hpv⟩
  have hDnat : (D.toNat : ℤ) = D := Int.toNat_of_nonneg hD.le
  have hcnat : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hc.le
  have hdnat : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd.le
  have hDn : 0 < D.toNat := by omega
  have hcn : 0 < c.toNat := by omega
  have hdn : 0 < d.toNat := by omega
  have hr : ∀ k, (D.toNat : ℤ)*x k = (c.toNat : ℤ)*u k+(d.toNat : ℤ)*v k := by
    intro k; simpa [hDnat,hcnat,hdnat] using hrel k
  rcases hgap u v huB hvB huv with huStrict | hvStrict
  · exact integer_atom_strict_sum_bound_of_two_primitive_rays M u v x huM hvM hxM hu hv hun hvn hxu hxv hminM hpu hpv
      D.toNat c.toNat d.toNat hDn hcn hr B hB huStrict (hbound v hvB)
  · have hrs : ∀ k, (D.toNat : ℤ)*x k = (d.toNat : ℤ)*v k+(c.toNat : ℤ)*u k := by
      intro k; rw [add_comm]; exact hr k
    exact integer_atom_strict_sum_bound_of_two_primitive_rays M v u x hvM huM hxM hv hu hvn hun hxv hxu hminM hpv hpu
      D.toNat d.toNat c.toNat hDn hdn hrs B hB hvStrict (hbound u huB)
