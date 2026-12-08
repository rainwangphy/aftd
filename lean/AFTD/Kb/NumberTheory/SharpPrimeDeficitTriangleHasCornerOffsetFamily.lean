import AFTD.Prelude
import AFTD.Kb.NumberTheory.CornerOppositeOffsetFamily
import AFTD.Kb.NumberTheory.IntegerBoxNearMaxTriangleBoundaryCorner
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.GameTheoryEconomics.Strict

/-!
# sharp_prime_deficit_triangle_has_corner_offset_family

Topic: elementary_number_theory   Node: 7bd325a20ffd

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1.

If a square triangle has twice-area 4m²−q for a prime q<2m, all three vertices lie in the corner family with offsets one and q for one pair of signs.
-/

set_option maxHeartbeats 1800000

set_option maxRecDepth 12000

private theorem prime_nonnegative_integer_factors (q : ℕ) (prime : q.Prime) (s t : ℤ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (eq : s*t = q) : (s = 1 ∧ t = q) ∨ (s = q ∧ t = 1) := by
  have sz := Int.toNat_of_nonneg hs
  have tz := Int.toNat_of_nonneg ht
  have h : s.toNat*t.toNat = q := by exact_mod_cast (show (s.toNat:ℤ)*(t.toNat:ℤ) = q by rwa [sz,tz])
  have dv : s.toNat ∣ q := ⟨t.toNat,h.symm⟩
  rcases (Nat.dvd_prime prime).mp dv with d|d
  · rw [d,one_mul] at h;left;omega
  · rw [d] at h
    have t1 := Nat.eq_of_mul_eq_mul_left prime.pos (show q*t.toNat = q*1 by simpa using h)
    right;omega

private theorem sharp_triangle_with_positive_corner (m q : ℕ) (hm : 2 ≤ m) (prime : q.Prime) (small : q < 2*m)
    (p r : ℤ×ℤ)
    (bp : -(m:ℤ) ≤ p.1 ∧ p.1 ≤ m ∧ -(m:ℤ) ≤ p.2 ∧ p.2 ≤ m)
    (br : -(m:ℤ) ≤ r.1 ∧ r.1 ≤ m ∧ -(m:ℤ) ≤ r.2 ∧ r.2 ≤ m)
    (area : |(p.1-m)*(r.2-m)-(p.2-m)*(r.1-m)| = 4*(m:ℤ)^2-q) :
    corner_opposite_offset_family m q 1 1 p ∧ corner_opposite_offset_family m q 1 1 r := by
  have strict : 4*(m:ℤ)^2-2*m < 4*(m:ℤ)^2-q := by omega
  have go (p r : ℤ×ℤ) (hp : -(m:ℤ) ≤ p.1 ∧ p.1 ≤ m ∧ -(m:ℤ) ≤ p.2 ∧ p.2 ≤ m)
      (hr : -(m:ℤ) ≤ r.1 ∧ r.1 ≤ m ∧ -(m:ℤ) ≤ r.2 ∧ r.2 ≤ m)
      (e : (p.1-m)*(r.2-m)-(p.2-m)*(r.1-m) = 4*(m:ℤ)^2-q) :
      corner_opposite_offset_family m q 1 1 p ∧ corner_opposite_offset_family m q 1 1 r := by
    have h : 4*(m:ℤ)^2-2*m < ((m:ℤ)-p.1)*(m-r.2) := by
      nlinarith only [e,strict,mul_nonneg (show 0 ≤ (m:ℤ)-p.2 by omega) (show 0 ≤ (m:ℤ)-r.1 by omega)]
    have both (x y : ℤ) (hx : -(m:ℤ) ≤ x) (hy : -(m:ℤ) ≤ y ∧ y ≤ m)
        (hi : 4*(m:ℤ)^2-2*m < ((m:ℤ)-x)*(m-y)) : x = -(m:ℤ) := by
      by_contra n
      have le := mul_le_mul (show (m:ℤ)-x ≤ 2*m-1 by omega) (show (m:ℤ)-y ≤ 2*m by omega)
        (show 0 ≤ (m:ℤ)-y by omega) (show 0 ≤ 2*(m:ℤ)-1 by omega)
      nlinarith only [le,hi]
    have px := both p.1 r.2 hp.1 ⟨hr.2.2.1,hr.2.2.2⟩ h
    have ry := both r.2 p.1 hr.2.2.1 ⟨hp.1,hp.2.1⟩ (by simpa [mul_comm] using h)
    have prod : ((m:ℤ)-p.2)*(m-r.1) = q := by rw [px,ry] at e;linear_combination -e
    have fac := prime_nonnegative_integer_factors q prime ((m:ℤ)-p.2) (m-r.1) (by omega) (by omega) prod
    constructor
    · right;left;simp only [one_mul,neg_one_mul];exact ⟨px,by rcases fac with f|f <;> omega⟩
    · right;right;simp only [one_mul,neg_one_mul];exact ⟨ry,by rcases fac with f|f <;> omega⟩
  rcases le_or_gt 0 ((p.1-m)*(r.2-m)-(p.2-m)*(r.1-m)) with pos|neg
  · rw [abs_of_nonneg pos] at area;exact go p r bp br area
  · rw [abs_of_neg neg] at area
    exact (go r p br bp (by linear_combination area)).symm

private theorem sharp_triangle_at_corner (m q : ℕ) (hm : 2 ≤ m) (prime : q.Prime) (small : q < 2*m)
    (a b c : ℤ×ℤ) (ha : |a.1| = (m:ℤ) ∧ |a.2| = (m:ℤ))
    (bmem : b ∈ int_box_two m) (cmem : c ∈ int_box_two m)
    (area : |(b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)| = 4*(m:ℤ)^2-q) :
    ∃ e f : ℤ,(e = 1 ∨ e = -1) ∧ (f = 1 ∨ f = -1) ∧
      corner_opposite_offset_family m q e f a ∧ corner_opposite_offset_family m q e f b ∧ corner_opposite_offset_family m q e f c := by
  have signs (x : ℤ) (hx : |x| = (m:ℤ)) : ∃ e : ℤ,(e = 1 ∨ e = -1) ∧ x = e*m := by
    rcases le_or_gt 0 x with h|h
    · exact ⟨1,Or.inl rfl,by simpa [abs_of_nonneg h] using hx⟩
    · exact ⟨-1,Or.inr rfl,by rw [abs_of_neg h] at hx;simp;omega⟩
  obtain ⟨e,he,ex⟩ := signs a.1 ha.1
  obtain ⟨f,hf,fy⟩ := signs a.2 ha.2
  let turn (p : ℤ×ℤ) := (e*p.1,f*p.2)
  have bx (p : ℤ×ℤ) (hp : p ∈ int_box_two m) :
      -(m:ℤ) ≤ (turn p).1 ∧ (turn p).1 ≤ m ∧ -(m:ℤ) ≤ (turn p).2 ∧ (turn p).2 ≤ m := by
    simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at hp
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> simp [turn] <;> omega
  have er : |((turn b).1-m)*((turn c).2-m)-((turn b).2-m)*((turn c).1-m)| = 4*(m:ℤ)^2-q := by
    have rel : ((turn b).1-m)*((turn c).2-m)-((turn b).2-m)*((turn c).1-m) = 
        (e*f)*((b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)) := by
      rw [ex,fy];rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> dsimp [turn] <;> ring
    rw [rel,abs_mul,area]
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> simp
  obtain ⟨b',c'⟩ := sharp_triangle_with_positive_corner m q hm prime small _ _ (bx b bmem) (bx c cmem) er
  have back (p : ℤ×ℤ) (h : corner_opposite_offset_family m q 1 1 (turn p)) :
      corner_opposite_offset_family m q e f p := by
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;>
      simp only [corner_opposite_offset_family,turn,Prod.mk.injEq,Prod.ext_iff,one_mul,neg_one_mul,neg_neg] at h ⊢ <;>
      omega
  exact ⟨e,f,he,hf,Or.inl (Prod.ext ex fy),back b b',back c c'⟩

theorem sharp_prime_deficit_triangle_has_corner_offset_family (m q : ℕ) (hm : 2 ≤ m) (prime : q.Prime) (small : q < 2*m)
    (a b c : ℤ×ℤ) (ma : a ∈ int_box_two m) (mb : b ∈ int_box_two m) (mc : c ∈ int_box_two m)
    (area : |(b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)| = 4*(m:ℤ)^2-q) :
    ∃ e f : ℤ,(e = 1 ∨ e = -1) ∧ (f = 1 ∨ f = -1) ∧
      corner_opposite_offset_family m q e f a ∧ corner_opposite_offset_family m q e f b ∧ corner_opposite_offset_family m q e f c := by
  have bd : 2*m ≤ 4*m^2 := by nlinarith
  have gt : 4*m^2-2*m < ((b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)).natAbs := by
    have cast : ((4*m^2-2*m:ℕ):ℤ) < (((b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)).natAbs:ℤ) := by
      rw [Int.natCast_natAbs,area,Nat.cast_sub bd];push_cast;omega
    exact_mod_cast cast
  obtain ⟨_,ac|bc|cc⟩ := integer_box_near_max_triangle_boundary_corner m (by omega) a b c ma mb mc gt
  · exact sharp_triangle_at_corner m q hm prime small a b c ac mb mc area
  · have e : (c.1-b.1)*(a.2-b.2)-(c.2-b.2)*(a.1-b.1) = (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1) := by ring
    obtain ⟨e₁,e₂,h₁,h₂,B,C,A⟩ := sharp_triangle_at_corner m q hm prime small b c a bc mc ma (by rwa [e])
    exact ⟨e₁,e₂,h₁,h₂,A,B,C⟩
  · have e : (a.1-c.1)*(b.2-c.2)-(a.2-c.2)*(b.1-c.1) = (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1) := by ring
    obtain ⟨e₁,e₂,h₁,h₂,C,A,B⟩ := sharp_triangle_at_corner m q hm prime small c a b cc ma mb (by rwa [e])
    exact ⟨e₁,e₂,h₁,h₂,A,B,C⟩
