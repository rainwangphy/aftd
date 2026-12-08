import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# primitive_noncollinear_square_parallelogram_area_bound

Topic: elementary_number_theory   Node: 851e7005efcb

Provenance: helper lemma. AFTD, OP-197 campaign, supporting arXiv:2610.16562, Conjecture 1

If a,b,c,a+b−c lie in the centered radius-m integer square, m≥2, det(a,b) is nonzero and the three minors have no positive common divisor other than one, the area of this parallelogram is at most (2m−1)².
-/

private theorem corner_projection_width (m x y z : ℤ)
    (hx : |x| ≤ m) (hy : |y| ≤ m) (hz : |z| ≤ m) (he : |x+y-z| ≤ m) :
    |x+y|+(|x-z|+|y-z|) ≤ 2*m := by
  rw [abs_le] at hx hy hz he
  rcases le_total 0 (x+y) with h|h <;>
    rcases le_total 0 (x-z) with v|v <;>
    rcases le_total 0 (y-z) with w|w <;>
    (first | rw [abs_of_nonneg h] | rw [abs_of_nonpos h]) <;>
    (first | rw [abs_of_nonneg v] | rw [abs_of_nonpos v]) <;>
    (first | rw [abs_of_nonneg w] | rw [abs_of_nonpos w]) <;> omega

private theorem full_width_zero_edge_implies_common_divisor (m x y z : ℤ) (hm : 0 < m)
    (hx : |x| ≤ m) (hy : |y| ≤ m) (hz : |z| ≤ m)
    (full : |x-z|+|y-z|=2*m) (edge : x=z ∨ y=z) :
    m ∣ x ∧ m ∣ y ∧ m ∣ z := by
  rw [abs_le] at hx hy hz
  have either (v : ℤ) (h : v=m ∨ v= -m) : m ∣ v := by rcases h with rfl|rfl <;> simp
  rcases edge with eq|eq
  · subst z
    simp only [sub_self,abs_zero,zero_add] at full
    rcases le_total 0 (y-x) with h|h
    · rw [abs_of_nonneg h] at full;exact ⟨either _ (by omega),either _ (by omega),either _ (by omega)⟩
    · rw [abs_of_nonpos h] at full;exact ⟨either _ (by omega),either _ (by omega),either _ (by omega)⟩
  · subst z
    simp only [sub_self,abs_zero,add_zero] at full
    rcases le_total 0 (x-y) with h|h
    · rw [abs_of_nonneg h] at full;exact ⟨either _ (by omega),either _ (by omega),either _ (by omega)⟩
    · rw [abs_of_nonpos h] at full;exact ⟨either _ (by omega),either _ (by omega),either _ (by omega)⟩

theorem primitive_noncollinear_square_parallelogram_area_bound
    (m : ℤ) (hm : 2 ≤ m) (a b c : ℤ×ℤ) (hd : davenport_det a b ≠ 0)
    (box : ∀ p ∈ ({a,b,c,a+b-c}:Finset (ℤ×ℤ)),|p.1| ≤ m ∧ |p.2| ≤ m)
    (primitive : ∀ g : ℤ,0 < g → g ∣ davenport_det a b → g ∣ davenport_det b c → g ∣ davenport_det c a → g=1) :
    |(a.1-c.1)*(b.2-c.2)-(b.1-c.1)*(a.2-c.2)|  ≤  (2*m-1)^2 := by
  let X := |a.1-c.1|
  let Y := |b.1-c.1|
  let U := |a.2-c.2|
  let V := |b.2-c.2|
  let W := X+Y
  let H := U+V
  have aa := box a (by simp)
  have bb := box b (by simp)
  have cc := box c (by simp)
  have ee := box (a+b-c) (by simp)
  have xbound : |a.1+b.1|+W  ≤  2*m := corner_projection_width m _ _ _ aa.1 bb.1 cc.1 ee.1
  have ybound : |a.2+b.2|+H  ≤  2*m := corner_projection_width m _ _ _ aa.2 bb.2 cc.2 ee.2
  have xn : 0 ≤ X := abs_nonneg _
  have yn : 0 ≤ Y := abs_nonneg _
  have un : 0 ≤ U := abs_nonneg _
  have vn : 0 ≤ V := abs_nonneg _
  have wl : W ≤ 2*m := by linarith only [xbound,abs_nonneg (a.1+b.1)]
  have hl : H ≤ 2*m := by linarith only [ybound,abs_nonneg (a.2+b.2)]
  have wn : 0 ≤ W := add_nonneg xn yn
  have hnn : 0 ≤ H := add_nonneg un vn
  have upper := abs_sub ((a.1-c.1)*(b.2-c.2)) ((b.1-c.1)*(a.2-c.2))
  rw [abs_mul,abs_mul] at upper
  change _  ≤  X*V+Y*U at upper
  have total : X*V+Y*U=W*H-(X*U+Y*V) := by dsimp [W,H];ring
  rw [total] at upper
  have penalty := add_nonneg (mul_nonneg xn un) (mul_nonneg yn vn)
  have full : ¬(W=2*m ∧ H=2*m) := by
    rintro ⟨w,h⟩
    have e1 : a.1+b.1=0 := abs_eq_zero.mp (le_antisymm (by linarith only [w,xbound]) (abs_nonneg _))
    have e2 : a.2+b.2=0 := abs_eq_zero.mp (le_antisymm (by linarith only [h,ybound]) (abs_nonneg _))
    apply hd;dsimp [davenport_det];linear_combination a.1*e2-a.2*e1
  have detx (p q : ℤ×ℤ) (u : m ∣ p.1) (v : m ∣ q.1) : m ∣ davenport_det p q :=
    dvd_sub (dvd_mul_of_dvd_left u q.2) (dvd_mul_of_dvd_right v p.2)
  have dety (p q : ℤ×ℤ) (u : m ∣ p.2) (v : m ∣ q.2) : m ∣ davenport_det p q :=
    dvd_sub (dvd_mul_of_dvd_right v p.1) (dvd_mul_of_dvd_left u q.1)
  by_cases width : W=2*m
  · have pos : 1 ≤ X ∧ 1 ≤ Y := by
      by_contra! bad
      have edge : a.1=c.1 ∨ b.1=c.1 := by
        by_contra! no
        have hx : 0 < X := abs_pos.mpr (sub_ne_zero.mpr no.1)
        have hy : 0 < Y := abs_pos.mpr (sub_ne_zero.mpr no.2)
        omega
      obtain ⟨xa,xb,xc⟩ := full_width_zero_edge_implies_common_divisor m _ _ _ (by omega) aa.1 bb.1 cc.1 width edge
      have ne := primitive m (by omega) (detx a b xa xb) (detx b c xb xc) (detx c a xc xa)
      omega
    have hle : H ≤ 2*m-1 := by omega
    have lim := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2*m-1 by omega)
    change U+V ≤ 2*m-1 at hle
    dsimp only [H] at lim upper
    nlinarith only [upper,width,lim,mul_nonneg (show 0 ≤ X-1 by omega) un,mul_nonneg (show 0 ≤ Y-1 by omega) vn,
      congrArg (fun z : ℤ => z*(U+V)) width]
  by_cases height : H=2*m
  · have pos : 1 ≤ U ∧ 1 ≤ V := by
      by_contra! bad
      have edge : a.2=c.2 ∨ b.2=c.2 := by
        by_contra! no
        have hu : 0 < U := abs_pos.mpr (sub_ne_zero.mpr no.1)
        have hv : 0 < V := abs_pos.mpr (sub_ne_zero.mpr no.2)
        omega
      obtain ⟨ya,yb,yc⟩ := full_width_zero_edge_implies_common_divisor m _ _ _ (by omega) aa.2 bb.2 cc.2 height edge
      have ne := primitive m (by omega) (dety a b ya yb) (dety b c yb yc) (dety c a yc ya)
      omega
    have wle : W ≤ 2*m-1 := by omega
    have lim := mul_le_mul_of_nonneg_left wle (show 0 ≤ 2*m-1 by omega)
    dsimp only [W] at lim upper
    nlinarith only [upper,height,lim,mul_nonneg xn (show 0 ≤ U-1 by omega),mul_nonneg yn (show 0 ≤ V-1 by omega),
      congrArg (fun z : ℤ => (X+Y)*z) height]
  have lim := mul_le_mul (show W ≤ 2*m-1 by omega) (show H ≤ 2*m-1 by omega) hnn (show 0 ≤ 2*m-1 by omega)
  nlinarith only [upper,penalty,lim]
