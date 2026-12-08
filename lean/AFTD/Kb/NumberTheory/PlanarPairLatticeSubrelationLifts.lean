import AFTD.Prelude
import AFTD.Kb.NumberTheory.LatticeLiftCoordinateNonnegOfSmallNegativePart
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# planar_pair_lattice_subrelation_lifts

Topic: elementary_number_theory   Node: 8e181018af1e

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1

If each anchor has total negative Cramer numerator below the determinant, an outside subrelation in the anchor lattice lifts to a nonnegative subrelation of the original sequence.
-/

theorem planar_pair_lattice_subrelation_lifts
    {n : ℕ} (p q : ℤ × ℤ) (a b x : Fin n → ℤ) (u v : ℤ)
    (hD : 0 < p.1*q.2-p.2*q.1) (hx : ∀ i, 0 ≤ x i)
    (h1 : u*p.1+v*q.1+(∑ i, x i*a i)=0)
    (h2 : u*p.2+v*q.2+(∑ i, x i*b i)=0)
    (hnegp : (∑ i, x i*max (a i*q.2-b i*q.1) 0) < p.1*q.2-p.2*q.1)
    (hnegq : (∑ i, x i*max (p.1*b i-p.2*a i) 0) < p.1*q.2-p.2*q.1)
    (hmin : ∀ (y : Fin n → ℤ) (U V : ℤ), (∀ i, 0≤y i ∧ y i≤x i) →
      0≤U → U≤u → 0≤V → V≤v →
      U*p.1+V*q.1+(∑ i, y i*a i)=0 → U*p.2+V*q.2+(∑ i,y i*b i)=0 →
      y=0 ∨ y=x) :
    ∀ (y : Fin n → ℤ) (U V : ℤ), (∀ i, 0≤y i ∧ y i≤x i) →
      U*p.1+V*q.1+(∑ i,y i*a i)=0 → U*p.2+V*q.2+(∑ i,y i*b i)=0 →
      y=0 ∨ y=x := by
  intro y U V hy he1 he2
  let D := p.1*q.2-p.2*q.1
  let A := fun i => b i*q.1-a i*q.2
  let B := fun i => a i*p.2-b i*p.1
  have rel (z : Fin n → ℤ) (I J : ℤ)
      (hX : I*p.1+J*q.1+(∑ i,z i*a i)=0)
      (hY : I*p.2+J*q.2+(∑ i,z i*b i)=0) :
      D*I = ∑ i,z i*A i ∧ D*J = ∑ i,z i*B i := by
    dsimp [D,A,B]
    constructor
    · simp_rw [mul_sub,←mul_assoc,Finset.sum_sub_distrib,←Finset.sum_mul]
      linear_combination q.2*hX-q.1*hY
    · simp_rw [mul_sub,←mul_assoc,Finset.sum_sub_distrib,←Finset.sum_mul]
      linear_combination p.1*hY-p.2*hX
  have pos (z : Fin n → ℤ) (I J : ℤ) (hz : ∀ i, 0≤z i ∧ z i≤x i)
      (hX : I*p.1+J*q.1+(∑ i,z i*a i)=0)
      (hY : I*p.2+J*q.2+(∑ i,z i*b i)=0) : 0≤I ∧ 0≤J := by
    obtain ⟨hA,hB⟩ := rel z I J hX hY
    constructor
    · apply lattice_lift_coordinate_nonneg_of_small_negative_part Finset.univ D I hD x z A
        (fun i _ => hz i) _ hA
      simpa [A,neg_sub] using hnegp
    · apply lattice_lift_coordinate_nonneg_of_small_negative_part Finset.univ D J hD x z B
        (fun i _ => hz i) _ hB
      simpa [B,D,neg_sub,mul_comm] using hnegq
  have H := pos y U V hy he1 he2
  have H' := pos (fun i => x i-y i) (u-U) (v-V) (fun i => by have := hy i; constructor <;> omega)
    (by simp_rw [sub_mul,Finset.sum_sub_distrib]; linarith)
    (by simp_rw [sub_mul,Finset.sum_sub_distrib]; linarith)
  exact hmin y U V hy H.1 (by omega) H.2 (by omega) he1 he2
