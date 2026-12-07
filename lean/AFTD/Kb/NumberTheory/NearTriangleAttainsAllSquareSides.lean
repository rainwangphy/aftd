import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.DavenportThreePointDetSumLeSpread
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# near_triangle_attains_all_square_sides

Topic: elementary_number_theory   Node: c06343d38155

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 (three-point bound)

A positive kernel triangle in the integer square whose twice area exceeds 4m squared minus 2m touches each of the four sides.
-/

theorem near_triangle_attains_all_square_sides
    (m : ℕ) (hm : 2 ≤ m) (a b c : ℤ × ℤ)
    (ha : a ∈ int_box_two m) (hb : b ∈ int_box_two m) (hc : c ∈ int_box_two m)
    (hsign : (0 < davenport_det b c ∧ 0 < davenport_det c a ∧ 0 < davenport_det a b) ∨
      (davenport_det b c < 0 ∧ davenport_det c a < 0 ∧ davenport_det a b < 0))
    (hbig : 4*m^2 - 2*m < (davenport_det b c).natAbs + (davenport_det c a).natAbs +
      (davenport_det a b).natAbs) :
    (a.1=(m:ℤ) ∨ b.1=m ∨ c.1=m) ∧
    (a.1=-(m:ℤ) ∨ b.1=-(m:ℤ) ∨ c.1=-(m:ℤ)) ∧
    (a.2=(m:ℤ) ∨ b.2=m ∨ c.2=m) ∧
    (a.2=-(m:ℤ) ∨ b.2=-(m:ℤ) ∨ c.2=-(m:ℤ)) := by
  have ha' := ha; have hb' := hb; have hc' := hc
  simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at ha' hb' hc'
  let M : ℤ := m
  have hM : 2 ≤ M := by dsimp [M]; exact_mod_cast hm
  have hbound : (2*m-1)*(2*m)=4*m^2-2*m := by
    have h1 : 1 ≤ 2*m := by omega
    have h2 : 2*m ≤ 4*m^2 := by nlinarith
    have h3 := Nat.sub_add_cancel h1
    have h4 := Nat.sub_add_cancel h2
    nlinarith
  have hcast : ((2*m-1:ℕ):ℤ)=2*M-1 := by
    dsimp [M]
    rw [Nat.cast_sub (by omega : 1 ≤ 2*m)]
    push_cast
    ring
  have hcast2 : ((2*m:ℕ):ℤ)=2*M := by simp [M]
  have contra_x (L R : ℤ) (haL : L≤a.1 ∧ a.1≤R) (hbL : L≤b.1 ∧ b.1≤R)
      (hcL : L≤c.1 ∧ c.1≤R) (hwidth : R-L≤2*M-1) : False := by
    have habx : |a.1-b.1| ≤ ((2*m-1:ℕ):ℤ) := by rw [hcast,abs_le]; omega
    have hacx : |a.1-c.1| ≤ ((2*m-1:ℕ):ℤ) := by rw [hcast,abs_le]; omega
    have hbcx : |b.1-c.1| ≤ ((2*m-1:ℕ):ℤ) := by rw [hcast,abs_le]; omega
    have haby : |a.2-b.2| ≤ ((2*m:ℕ):ℤ) := by rw [hcast2,abs_le]; omega
    have hacy : |a.2-c.2| ≤ ((2*m:ℕ):ℤ) := by rw [hcast2,abs_le]; omega
    have hbcy : |b.2-c.2| ≤ ((2*m:ℕ):ℤ) := by rw [hcast2,abs_le]; omega
    have hh := davenport_three_point_det_sum_le_spread a b c (2*m-1) (2*m)
      habx hacx hbcx haby hacy hbcy hsign
    rw [hbound] at hh
    omega
  have contra_y (L R : ℤ) (haL : L≤a.2 ∧ a.2≤R) (hbL : L≤b.2 ∧ b.2≤R)
      (hcL : L≤c.2 ∧ c.2≤R) (hwidth : R-L≤2*M-1) : False := by
    have habx : |a.1-b.1| ≤ ((2*m:ℕ):ℤ) := by rw [hcast2,abs_le]; omega
    have hacx : |a.1-c.1| ≤ ((2*m:ℕ):ℤ) := by rw [hcast2,abs_le]; omega
    have hbcx : |b.1-c.1| ≤ ((2*m:ℕ):ℤ) := by rw [hcast2,abs_le]; omega
    have haby : |a.2-b.2| ≤ ((2*m-1:ℕ):ℤ) := by rw [hcast,abs_le]; omega
    have hacy : |a.2-c.2| ≤ ((2*m-1:ℕ):ℤ) := by rw [hcast,abs_le]; omega
    have hbcy : |b.2-c.2| ≤ ((2*m-1:ℕ):ℤ) := by rw [hcast,abs_le]; omega
    have hh := davenport_three_point_det_sum_le_spread a b c (2*m) (2*m-1)
      habx hacx hbcx haby hacy hbcy hsign
    have he : 2*m*(2*m-1)=4*m^2-2*m := by rw [mul_comm]; exact hbound
    rw [he] at hh
    omega
  have hxp : a.1=M ∨ b.1=M ∨ c.1=M := by
    by_contra! hn
    exact contra_x (-M) (M-1) (by omega) (by omega) (by omega) (by omega)
  have hxn : a.1= -M ∨ b.1= -M ∨ c.1= -M := by
    by_contra! hn
    exact contra_x (-M+1) M (by omega) (by omega) (by omega) (by omega)
  have hyp : a.2=M ∨ b.2=M ∨ c.2=M := by
    by_contra! hn
    exact contra_y (-M) (M-1) (by omega) (by omega) (by omega) (by omega)
  have hyn : a.2= -M ∨ b.2= -M ∨ c.2= -M := by
    by_contra! hn
    exact contra_y (-M+1) M (by omega) (by omega) (by omega) (by omega)
  exact ⟨hxp,hxn,hyp,hyn⟩
