import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# canonical_triangle_corner_normal_form

Topic: elementary_number_theory   Node: 5293a0f5fff6

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 (three-point bound)

A positive orientation triangle with its first vertex at the negative corner and its other two on the positive sides has the explicit corner determinant and gcd formula.
-/

theorem canonical_triangle_corner_normal_form
    (m : ℕ) (hm : 2 ≤ m) (b c : ℤ × ℤ)
    (hb1 : b.1=(m:ℤ)) (hc2 : c.2=(m:ℤ))
    (hby : -(m:ℤ) ≤ b.2 ∧ b.2 < m)
    (hcx : -(m:ℤ) ≤ c.1 ∧ c.1 < m)
    (hbc : 0 < davenport_det b c) :
    ∃ s t : ℕ, 1 ≤ s ∧ s ≤ 2*m ∧ 1 ≤ t ∧ t ≤ 2*m ∧
      (davenport_det b c).natAbs +
        (davenport_det c (-(m:ℤ),-(m:ℤ))).natAbs +
        (davenport_det (-(m:ℤ),-(m:ℤ)) b).natAbs = 2*m*(s+t)-s*t ∧
      ((m*(s+t)-s*t).gcd (m*t)).gcd (m*s) =
        (((davenport_det b c).natAbs.gcd
          (davenport_det c (-(m:ℤ),-(m:ℤ))).natAbs).gcd
          (davenport_det (-(m:ℤ),-(m:ℤ)) b).natAbs) := by
  let s : ℕ := ((m:ℤ)-b.2).toNat
  let t : ℕ := ((m:ℤ)-c.1).toNat
  have hmz : (2:ℤ) ≤ m := by exact_mod_cast hm
  have hs' : (s:ℤ)=(m:ℤ)-b.2 := by dsimp [s]; exact Int.toNat_of_nonneg (by omega)
  have ht' : (t:ℤ)=(m:ℤ)-c.1 := by dsimp [t]; exact Int.toNat_of_nonneg (by omega)
  have hs1 : 1 ≤ s := by omega
  have hs2 : s ≤ 2*m := by exact_mod_cast (show (s:ℤ) ≤ 2*(m:ℤ) by omega)
  have ht1 : 1 ≤ t := by omega
  have ht2 : t ≤ 2*m := by exact_mod_cast (show (t:ℤ) ≤ 2*(m:ℤ) by omega)
  have hbc' : davenport_det b c = (m:ℤ)*((s:ℤ)+(t:ℤ))-(s:ℤ)*(t:ℤ) := by
    dsimp [davenport_det]
    rw [hb1,hc2,hs',ht']
    ring
  have hca' : davenport_det c (-(m:ℤ),-(m:ℤ)) = (m:ℤ)*(t:ℤ) := by
    dsimp [davenport_det]
    rw [hc2,ht']
    ring
  have hab' : davenport_det (-(m:ℤ),-(m:ℤ)) b = (m:ℤ)*(s:ℤ) := by
    dsimp [davenport_det]
    rw [hb1,hs']
    ring
  have hsub : s*t ≤ m*(s+t) := by
    have hh : (s:ℤ)*(t:ℤ) ≤ (m:ℤ)*((s:ℤ)+(t:ℤ)) := by nlinarith [hbc,hbc']
    exact_mod_cast hh
  have hbcN : (davenport_det b c).natAbs = m*(s+t)-s*t := by
    apply Nat.cast_injective (R:=ℤ)
    rw [Int.natCast_natAbs,abs_of_pos hbc,Nat.cast_sub hsub]
    push_cast
    exact hbc'
  have hcaN : (davenport_det c (-(m:ℤ),-(m:ℤ))).natAbs = m*t := by
    apply Nat.cast_injective (R:=ℤ)
    rw [Int.natCast_natAbs,abs_of_nonneg (by rw [hca']; positivity)]
    push_cast
    exact hca'
  have habN : (davenport_det (-(m:ℤ),-(m:ℤ)) b).natAbs = m*s := by
    apply Nat.cast_injective (R:=ℤ)
    rw [Int.natCast_natAbs,abs_of_nonneg (by rw [hab']; positivity)]
    push_cast
    exact hab'
  refine ⟨s,t,hs1,hs2,ht1,ht2,?_,?_⟩
  · rw [hbcN,hcaN,habN]
    have hA := Nat.sub_add_cancel hsub
    have hB : s*t ≤ 2*m*(s+t) := by nlinarith
    have hC := Nat.sub_add_cancel hB
    nlinarith
  · rw [hbcN,hcaN,habN]
