import AFTD.Prelude
import AFTD.Kb.NumberTheory.NormalizedMaxLargeTriangleSubsumOrParallelogram
import AFTD.Kb.NumberTheory.PrimitiveNoncollinearSquareParallelogramAreaBound
import AFTD.Kb.NumberTheory.DavenportTrianglePrimitiveOfWeightOne
import AFTD.Kb.NumberTheory.IntegerSquareTriangleDeterminantBound
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.DavenportTriangleWeight
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# large_normalized_maximum_square_triangle_covers_point

Topic: elementary_number_theory   Node: 0432453dce28

Provenance: helper lemma. AFTD, OP-197 campaign, supporting arXiv:2610.16562, Conjecture 1

In the radius-m integer square with m≥2, take a positive triangle with primitive cofactors and doubled area A>(2m−1)². If replacing one vertex by p never increases doubled area divided by cofactor gcd, p is a subsum of its primitive positive relation.
-/

theorem large_normalized_maximum_square_triangle_covers_point
    (m : ℤ) (hm : 2 ≤ m) (a b c p : ℤ × ℤ) (A : ℤ)
    (area : A = davenport_det b c + davenport_det c a + davenport_det a b)
    (hr : 0 < davenport_det b c) (hs : 0 < davenport_det c a) (ht : 0 < davenport_det a b)
    (hw : davenport_triangle_weight a b c = 1)
    (box : ∀ v ∈ ({a,b,c,p} : Finset (ℤ × ℤ)), |v.1| ≤ m ∧ |v.2| ≤ m)
    (large : (2*m-1)^2 < A)
    (maximal : |davenport_det b c + davenport_det c p + davenport_det p b| ≤ A * davenport_triangle_weight b c p ∧
      |davenport_det p c + davenport_det c a + davenport_det a p| ≤ A * davenport_triangle_weight c a p ∧
      |davenport_det b p + davenport_det p a + davenport_det a b| ≤ A * davenport_triangle_weight a b p) :
    ∃ u v w : ℤ, (0 ≤ u ∧ u ≤ davenport_det b c) ∧ (0 ≤ v ∧ v ≤ davenport_det c a) ∧
      (0 ≤ w ∧ w ≤ davenport_det a b) ∧ p.1 = u*a.1+v*b.1+w*c.1 ∧ p.2 = u*a.2+v*b.2+w*c.2 := by
  classical
  let S : Finset (ℤ × ℤ) := {a,b,c,p}
  have ma : a ∈ S := by simp [S]
  have mb : b ∈ S := by simp [S]
  have mc : c ∈ S := by simp [S]
  have mp : p ∈ S := by simp [S]
  have limits (u : ℤ × ℤ) (mem : u ∈ S) :
      -m ≤ u.1 ∧ u.1 ≤ m ∧ -m ≤ u.2 ∧ u.2 ≤ m := by
    obtain ⟨x,y⟩ := box u mem
    exact ⟨(abs_le.mp x).1,(abs_le.mp x).2,(abs_le.mp y).1,(abs_le.mp y).2⟩
  have small (u v w : ℤ × ℤ) (hu : u ∈ S) (hv : v ∈ S) (hw' : w ∈ S) :
      |davenport_det v w + davenport_det w u + davenport_det u v| < 2*A := by
    have bound := integer_square_triangle_determinant_bound m (by omega) u v w (limits u hu) (limits v hv) (limits w hw')
    have id : davenport_det v w + davenport_det w u + davenport_det u v =
        (v.1-u.1)*(w.2-u.2)-(v.2-u.2)*(w.1-u.1) := by unfold davenport_det; ring
    rw [id]
    apply lt_of_le_of_lt bound
    nlinarith only [large,hm,sq_nonneg (m-2)]
  rcases normalized_max_large_triangle_subsum_or_parallelogram a b c p hr hs ht hw A area maximal
    ⟨small p b c mp mb mc,small a p c ma mp mc,small a b p ma mb mp⟩ with done|para
  · exact done
  exfalso
  have prime (g : ℤ) (pos : 0 < g) (ab : g ∣ davenport_det a b)
      (bc : g ∣ davenport_det b c) (ca : g ∣ davenport_det c a) : g = 1 := by
    have id : (g.toNat : ℤ) = g := Int.toNat_of_nonneg pos.le
    have divides := davenport_triangle_primitive_of_weight_one a b c hw g.toNat
      (id ▸ ab) (id ▸ bc) (id ▸ ca)
    exact id.symm.trans (by exact_mod_cast Nat.dvd_one.mp divides)
  have simpArea (u v w : ℤ × ℤ) :
      (u.1-w.1)*(v.2-w.2)-(v.1-w.1)*(u.2-w.2) =
        davenport_det u v + davenport_det v w + davenport_det w u := by unfold davenport_det; ring
  have keep (u v w : ℤ × ℤ) (hu : u ∈ S) (hv : v ∈ S) (hw' : w ∈ S)
      (eq : p = u + v - w) :
      ∀ z ∈ ({u,v,w,u+v-w} : Finset (ℤ × ℤ)), |z.1| ≤ m ∧ |z.2| ≤ m := by
    intro z mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact box _ hu
    · exact box _ hv
    · exact box _ hw'
    · exact box _ (eq ▸ mp)
  have posA : 0 ≤ A := by omega
  have contradiction (s : ℤ) (hs' : s = A) (bound : |s| ≤ (2*m-1)^2) : False := by
    rw [hs',abs_of_nonneg posA] at bound
    omega
  rcases para with h|h|h
  · apply contradiction _ ((simpArea a b c).trans (by omega))
    exact primitive_noncollinear_square_parallelogram_area_bound m hm a b c ht.ne' (keep a b c ma mb mc h) prime
  · apply contradiction _ ((simpArea b c a).trans (by omega))
    exact primitive_noncollinear_square_parallelogram_area_bound m hm b c a hr.ne' (keep b c a mb mc ma h)
      (fun g pos bc ca ab => prime g pos ab bc ca)
  · apply contradiction _ ((simpArea c a b).trans (by omega))
    exact primitive_noncollinear_square_parallelogram_area_bound m hm c a b hs.ne' (keep c a b mc ma mb h)
      (fun g pos ca ab bc => prime g pos ab bc ca)
