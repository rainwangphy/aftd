import AFTD.Prelude
import AFTD.Kb.NumberTheory.HalfReserveForcesSingleIntegerLayer
import AFTD.Kb.NumberTheory.DavenportTriangleWeightDvdThirdCoefficient
import AFTD.Kb.Tcs.C
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.DavenportTriangleWeight

/-!
# planar_half_reserve_triangle_coarsening

Topic: elementary_number_theory   Node: 3710e861ee51

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1. Symmetric lattice-strip selection uses the classical integer Helly parity argument.

For a minimal positive integer planar relation retaining a primitive triangle, suppose each outsider is a subsum of the triangle and the retained reserves satisfy the determinant-based oscillation margin. Then all terms arise by partitioning exactly one primitive triangle relation into blocks.
-/

set_option maxHeartbeats 1200000

private theorem primitive_triangle_kernel_integer_multiple
    (a b c : ℤ×ℤ) (hd : 0 < davenport_det a b) (hw : davenport_triangle_weight a b c=1)
    (u v t : ℤ) (e1 : u*a.1+v*b.1+t*c.1=0) (e2 : u*a.2+v*b.2+t*c.2=0) :
    ∃ n : ℤ, u=n*davenport_det b c ∧ v=n*davenport_det c a ∧ t=n*davenport_det a b := by
  let D := davenport_det a b
  have hh := davenport_triangle_weight_dvd_third_coefficient a b c (0,0) u v t e1.symm e2.symm
  have w0 : davenport_triangle_weight a b (0,0)=D.natAbs := by simp [davenport_triangle_weight,davenport_det,D]
  rw [w0,hw,mul_one] at hh
  have cast : (D.natAbs:ℤ) ∣ (t.natAbs:ℤ) := by exact_mod_cast hh
  rw [Int.natCast_natAbs,Int.natCast_natAbs,abs_of_pos hd] at cast
  obtain ⟨n,te⟩ := (dvd_abs D t).mp cast
  change t=D*n at te
  rw [te] at e1 e2
  have ea : D*u=D*(n*davenport_det b c) := by
    dsimp only [D,davenport_det] at *
    linear_combination b.2*e1-b.1*e2
  have eb : D*v=D*(n*davenport_det c a) := by
    dsimp only [D,davenport_det] at *
    linear_combination a.1*e2-a.2*e1
  exact ⟨n,mul_left_cancel₀ hd.ne' ea,mul_left_cancel₀ hd.ne' eb,te.trans (mul_comm ..)⟩

private theorem normalized_triangle_block_variation
    (a b c p : ℤ × ℤ) (C U : Fin 3 → ℤ) (ω : ℚ)
    (pos : ∀ i, 0 < C i) (r : C 0 = davenport_det b c)
    (s : C 1 = davenport_det c a) (t : C 2 = davenport_det a b)
    (x : p.1 = U 0*a.1 + U 1*b.1 + U 2*c.1)
    (y : p.2 = U 0*a.2 + U 1*b.2 + U 2*c.2)
    (h : ∀ i : Fin 3, |(davenport_det p (![a,b,c] i) : ℚ)| ≤
      ω * C (i+1) * C (i+2)) :
    ∀ i k, |(U i : ℚ) / C i - (U k : ℚ) / C k| ≤ ω := by
  have pc (i) : (0 : ℚ) < C i := by exact_mod_cast pos i
  have edge (i j : Fin 3) (z : ℤ × ℤ)
      (eq : U i * C j - U j * C i = -davenport_det p z)
      (bound : |(davenport_det p z : ℚ)| ≤ ω * C i * C j) :
      |(U i : ℚ) / C i - (U j : ℚ) / C j| ≤ ω := by
    have denom := mul_pos (pc i) (pc j)
    rw [div_sub_div _ _ (pc i).ne' (pc j).ne',abs_div,abs_of_pos denom,div_le_iff₀ denom]
    have cast : (U i : ℚ)*C j - U j*C i = -(davenport_det p z : ℚ) := by exact_mod_cast eq
    rw [mul_comm (C i : ℚ) (U j : ℚ),cast,abs_neg]
    simpa only [mul_assoc] using bound
  have e01 := edge 0 1 c (by rw [r,s];unfold davenport_det;rw [x,y];ring) (by simpa using h 2)
  have e12 := edge 1 2 a (by rw [s,t];unfold davenport_det;rw [x,y];ring) (by simpa using h 0)
  have e20 := edge 2 0 b (by rw [t,r];unfold davenport_det;rw [x,y];ring) (by simpa using h 1)
  have nn : 0 ≤ ω := (abs_nonneg _).trans e01
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | simpa only [sub_self,abs_zero] using nn | exact e01 | exact e12 | exact e20 |
      rw [abs_sub_comm];first | exact e01 | exact e12 | exact e20

theorem planar_half_reserve_triangle_coarsening
    {J : Type*} [Fintype J] (a b c : ℤ × ℤ) (P : J → ℤ × ℤ)
    (C X : Fin 3 → ℤ) (E : J → ℤ) (d : ℚ) (osc : J → ℚ)
    (hc : ∀ i, 0 < C i) (hx : ∀ i, 0 < X i) (he : ∀ j, 0 < E j)
    (r : C 0 = davenport_det b c) (s : C 1 = davenport_det c a) (t : C 2 = davenport_det a b)
    (prim : davenport_triangle_weight a b c = 1)
    (covered : ∀ j, ∃ u : Fin 3 → ℤ, (∀ i, 0 ≤ u i ∧ u i ≤ C i) ∧
      (P j).1 = u 0*a.1 + u 1*b.1 + u 2*c.1 ∧ (P j).2 = u 0*a.2 + u 1*b.2 + u 2*c.2)
    (zx : X 0*a.1 + X 1*b.1 + X 2*c.1 + ∑ j, E j*(P j).1 = 0)
    (zy : X 0*a.2 + X 1*b.2 + X 2*c.2 + ∑ j, E j*(P j).2 = 0)
    (minimal : ∀ (y : Fin 3 → ℤ) (p : J → ℤ), (∀ i, 0 ≤ y i ∧ y i ≤ X i) →
      (∀ j, 0 ≤ p j ∧ p j ≤ E j) →
      y 0*a.1 + y 1*b.1 + y 2*c.1 + ∑ j, p j*(P j).1 = 0 →
      y 0*a.2 + y 1*b.2 + y 2*c.2 + ∑ j, p j*(P j).2 = 0 →
      (y = 0 ∧ p = 0) ∨ (y = X ∧ p = E))
    (hd : 0 ≤ d) (reserve : ∀ i, d * (C i : ℚ) ≤ X i)
    (geometry : ∀ j (i : Fin 3), |(davenport_det (P j) (![a,b,c] i) : ℚ)| ≤ osc j * C (i+1) * C (i+2))
    (margin : ∀ j, 1 + osc j + ∑ k, osc k ≤ 2*d) :
    ∃ U : J → Fin 3 → ℤ, (∀ j i, 0 ≤ U j i ∧ U j i ≤ C i) ∧
      (∀ j, (P j).1 = U j 0*a.1 + U j 1*b.1 + U j 2*c.1 ∧
            (P j).2 = U j 0*a.2 + U j 1*b.2 + U j 2*c.2) ∧
      ∀ i, X i + ∑ j, E j * U j i = C i := by
  classical
  choose U bounds pu pv using covered
  let total (y : Fin 3 → ℤ) (p : J → ℤ) (i : Fin 3) := y i + ∑ j, p j * U j i
  have collapse (y : Fin 3 → ℤ) (p : J → ℤ) (A B D : ℤ) (f : J → ℤ)
      (eq : ∀ j, f j = U j 0 * A + U j 1 * B + U j 2 * D) :
      y 0*A + y 1*B + y 2*D + ∑ j, p j*f j =
        total y p 0*A + total y p 1*B + total y p 2*D := by
    simp_rw [eq, mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul]
    dsimp [total]; ring
  have tx := collapse X E _ _ _ _ pu
  have ty := collapse X E _ _ _ _ pv
  obtain ⟨n, n0, n1, n2⟩ := primitive_triangle_kernel_integer_multiple a b c (t ▸ hc 2) prim
      (total X E 0) (total X E 1) (total X E 2) (tx ▸ zx) (ty ▸ zy)
  have lay (i) : X i + ∑ j, E j * U j i = n * C i := by
    fin_cases i
    · change total X E 0 = n*C 0
      rw [r];exact n0
    · change total X E 1 = n*C 1
      rw [s];exact n1
    · change total X E 2 = n*C 2
      rw [t];exact n2
  have pos : 0 < n := by
    have nonneg := Finset.sum_nonneg (s:=Finset.univ) (fun j _ => mul_nonneg (he j).le (bounds j 0).1)
    have positive : 0 < n * C 0 := (lay 0) ▸ (add_pos_of_pos_of_nonneg (hx 0) nonneg)
    exact (mul_pos_iff_of_pos_right (hc 0)).mp positive
  have one := half_reserve_forces_single_integer_layer n E C X U d osc pos he hc bounds hd lay reserve
    (fun j => normalized_triangle_block_variation a b c (P j) C (U j) (osc j) hc r s t (pu j) (pv j) (geometry j)) margin (by
      intro p y ep yx fills
      have complete (i) : total y p i = C i := fills i
      have px := collapse y p _ _ _ _ pu
      have py := collapse y p _ _ _ _ pv
      simp only [complete, r,s,t,davenport_det] at px py
      rcases minimal y p yx ep (by linear_combination px) (by linear_combination py) with zero|full
      · obtain ⟨rfl,rfl⟩ := zero
        have ne := hc 0
        have empty := fills 0
        simp at empty
        omega
      · exact full.symm)
  exact ⟨U,bounds,fun j => ⟨pu j,pv j⟩,by simpa only [one,one_mul] using lay⟩
