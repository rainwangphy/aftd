import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# triangle_bound_from_corner_arithmetic

Topic: elementary_number_theory   Node: 90854e85a36e

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 (three-point bound)

The exact three-point upper bound follows arithmetically from the square area bound, the near-maximal corner form, and the prime deficit estimate.
-/

theorem triangle_bound_from_corner_arithmetic
    (m q S g : ℕ) (hm : 2 ≤ m) (hS : S ≤ 4*m^2) (hq2 : q ≤ 2*m) (hqm : q ≤ m^2)
    (hnormal : 4*m^2-2*m < S → ∃ s t : ℕ,
       1 ≤ s ∧ s ≤ 2*m ∧ 1 ≤ t ∧ t ≤ 2*m ∧
       S=2*m*(s+t)-s*t ∧ g=((m*(s+t)-s*t).gcd (m*t)).gcd (m*s))
    (hdef : ∀ s t : ℕ, 1 ≤ s → s ≤ 2*m → 1 ≤ t → t ≤ 2*m →
       ((m*(s+t)-s*t).gcd (m*t)).gcd (m*s)=1 →
       q ≤ 4*m^2-(2*m*(s+t)-s*t)) :
    S/g ≤ 4*m^2-q := by
  have hqB : q ≤ 4*m^2 := by nlinarith
  have h2B : 2*m ≤ 4*m^2 := by nlinarith
  have hB : (4*m^2-q)+q=4*m^2 := Nat.sub_add_cancel hqB
  have hB2 : (4*m^2-2*m)+2*m=4*m^2 := Nat.sub_add_cancel h2B
  by_cases hg0 : g=0
  · simp [hg0]
  · by_cases hg1 : g=1
    · rw [hg1,Nat.div_one]
      by_cases hsmall : S ≤ 4*m^2-2*m
      · omega
      · obtain ⟨s,t,hs1,hs2,ht1,ht2,hform,hgcd⟩ := hnormal (by omega)
        have hG : ((m*(s+t)-s*t).gcd (m*t)).gcd (m*s)=1 := by omega
        have hh := hdef s t hs1 hs2 ht1 ht2 hG
        rw [←hform] at hh
        have hsub : (4*m^2-S)+S=4*m^2 := Nat.sub_add_cancel hS
        omega
    · have hg2 : 2 ≤ g := by omega
      have hdiv : (S/g)*g ≤ S := Nat.div_mul_le_self S g
      have htwo : 2*(S/g) ≤ S := by nlinarith
      nlinarith
