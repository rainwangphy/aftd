import AFTD.Prelude
import AFTD.Kb.NumberTheory.PlanarHalfReserveTriangleCoarsening
import AFTD.Kb.NumberTheory.NearCornerTriangleSquareSubsum
import AFTD.Kb.NumberTheory.DavenportTriangleWeightDvdThirdCoefficient
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.NumberTheory.DavenportTriangleWeight
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.Tcs.M

/-!
# near_corner_half_reserve_atom_has_weighted_pair

Topic: elementary_number_theory   Node: 329c590abdd6

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1. Symmetric lattice-strip selection uses the classical integer Helly parity argument.

Let a minimal square-box relation retain a primitive opposite-side corner triangle with positive offsets s,t satisfying s<m, s+t≤2m and st<2m. Under the half-reserve oscillation inequalities, the corner and first side vector have weighted outsider mass at most their determinant, for arbitrarily many distinct outsiders.
-/

set_option maxHeartbeats 1200000

private theorem upper_corner_pair_lattice_points_of_square
    (m s u v : ℤ) (hm : 2 ≤ m) (hs : 0 < s) (hsm : s < m)
    (hx : -m ≤ m*u-m*v ∧ m*u-m*v ≤ m) (hy : -m ≤ m*u+(m-s)*v ∧ m*u+(m-s)*v ≤ m) :
    (u=0 ∧ v=0) ∨ (u=1 ∧ v=0) ∨ (u= -1 ∧ v=0) ∨ (u=0 ∧ v=1) ∨ (u=0 ∧ v= -1) := by
  have mp : 0 < m := by omega
  have M : -1 ≤ u-v ∧ u-v ≤ 1 := by
    constructor
    · apply (mul_le_mul_iff_right₀ mp).mp
      nlinarith only [hx.1]
    · apply (mul_le_mul_iff_right₀ mp).mp
      nlinarith only [hx.2]
  have zp : 0 < 2*m-s := by omega
  have e : m*u+(m-s)*v=m*(u-v)+(2*m-s)*v := by ring
  rw [e] at hy
  by_cases vpos : 0 < v
  · have uv : u-v= -1 := by
      by_contra bad
      have lo := mul_nonneg mp.le (show 0 ≤ u-v by omega)
      have more := mul_le_mul_of_nonneg_left (show 1 ≤ v by omega) zp.le
      nlinarith only [hy.2,lo,more,hsm]
    rw [uv] at hy
    have vv : v=1 := by
      by_contra bad
      have more := mul_le_mul_of_nonneg_left (show 2 ≤ v by omega) zp.le
      nlinarith only [hy.2,more,hsm]
    omega
  by_cases vneg : v < 0
  · have uv : u-v=1 := by
      by_contra bad
      have lo := mul_nonpos_of_nonneg_of_nonpos mp.le (show u-v ≤ 0 by omega)
      have more := mul_le_mul_of_nonneg_left (show v ≤ -1 by omega) zp.le
      nlinarith only [hy.1,lo,more,hsm]
    rw [uv] at hy
    have vv : v= -1 := by
      by_contra bad
      have more := mul_le_mul_of_nonneg_left (show v ≤ -2 by omega) zp.le
      nlinarith only [hy.1,more,hsm]
    omega
  omega

private theorem primitive_corner_triangle_covers_square_by_subsums
    (m s t : ℤ) (hm : 2 ≤ m) (hs : 1 ≤ s) (hsm : s < m) (ht : 1 ≤ t) (hst : s+t ≤ 2*m)
    (hcost : s*t < 2*m) (z : ℤ×ℤ) (hbox : -m ≤ z.1 ∧ z.1 ≤ m ∧ -m ≤ z.2 ∧ z.2 ≤ m)
    (a b c : ℤ×ℤ) (ha : a=(m,m)) (hb : b=(-m,m-s)) (hc : c=(m-t,-m))
    (hw : davenport_triangle_weight a b c=1) :
    ∃ u v w : ℤ, (0 ≤ u ∧ u ≤ davenport_det b c) ∧ (0 ≤ v ∧ v ≤ davenport_det c a) ∧
      (0 ≤ w ∧ w ≤ davenport_det a b) ∧ z.1=u*a.1+v*b.1+w*c.1 ∧ z.2=u*a.2+v*b.2+w*c.2 := by
  by_cases hz : ∃ p q : ℤ,z.1=p*a.1+q*b.1 ∧ z.2=p*a.2+q*b.2
  · obtain ⟨p,q,hx,hy⟩ := hz
    let R := davenport_det b c
    let S := davenport_det c a
    let D := davenport_det a b
    have pp := hbox
    rw [hx,hy,ha,hb] at pp
    dsimp at pp
    have sec := upper_corner_pair_lattice_points_of_square m s p q hm (by omega) hsm (by constructor <;> nlinarith [pp.1,pp.2.1]) (by constructor <;> nlinarith [pp.2.2.1,pp.2.2.2])
    have dp : 0 < D := by
      change 0 < davenport_det a b;rw [ha,hb];dsimp [davenport_det]
      nlinarith only [mul_pos (show 0 < m by omega) (show 0 < 2*m-s by omega)]
    have rp : 0 < R := by
      change 0 < davenport_det b c;rw [hb,hc];dsimp [davenport_det]
      nlinarith only [mul_pos (show 0 < m by omega) (show 0 < s by omega),mul_pos (show 0 < t by omega) (show 0 < m-s by omega)]
    have sp : 0 < S := by
      change 0 < davenport_det c a;rw [hc,ha];dsimp [davenport_det]
      nlinarith only [mul_pos (show 0 < m by omega) (show 0 < 2*m-t by omega)]
    change ∃ u v w : ℤ,(0 ≤ u ∧ u ≤ R) ∧ (0 ≤ v ∧ v ≤ S) ∧ (0 ≤ w ∧ w ≤ D) ∧ _ ∧ _
    by_cases pos : 0 ≤ p ∧ 0 ≤ q
    · refine ⟨p,q,0,⟨pos.1,by omega⟩,⟨pos.2,by omega⟩,⟨le_rfl,dp.le⟩,by simpa using hx,by simpa using hy⟩
    · refine ⟨p+R,q+S,D,⟨by omega,by omega⟩,⟨by omega,by omega⟩,⟨dp.le,le_rfl⟩,?_,?_⟩
      · rw [hx];dsimp [R,S,D,davenport_det];ring
      · rw [hy];dsimp [R,S,D,davenport_det];ring
  · obtain ⟨u,v,w,pu,pv,pw,xx,yy⟩ := near_corner_triangle_square_subsum m s t hm hs hsm ht hst hcost
      z hbox a b c ha hb hc hw hz
    exact ⟨u,v,w,pu,pv,⟨pw.1.le,pw.2.le⟩,xx,yy⟩

theorem near_corner_half_reserve_atom_has_weighted_pair
    (m s₀ t₀ : ℤ) (hm : 2 ≤ m) (hs : 1 ≤ s₀) (hsm : s₀ < m) (ht : 1 ≤ t₀)
    (hst : s₀+t₀ ≤ 2*m) (cost : s₀*t₀ < 2*m)
    {J : Type*} [Fintype J] (a b c : ℤ × ℤ) (P : J → ℤ × ℤ)
    (ha : a=(m,m)) (hb : b=(-m,m-s₀)) (hcc : c=(m-t₀,-m))
    (outside : ∀ j, P j ≠ 0 ∧ P j ≠ a ∧ P j ≠ b)
    (box : ∀ j, -m ≤ (P j).1 ∧ (P j).1 ≤ m ∧ -m ≤ (P j).2 ∧ (P j).2 ≤ m)
    (C X : Fin 3 → ℤ) (E : J → ℤ) (d : ℚ) (osc : J → ℚ)
    (hc : ∀ i, 0 < C i) (hx : ∀ i, 0 < X i) (he : ∀ j, 0 < E j)
    (r : C 0 = davenport_det b c) (s : C 1 = davenport_det c a) (t : C 2 = davenport_det a b)
    (prim : davenport_triangle_weight a b c = 1)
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
    X 2 + ∑ j,E j*(davenport_triangle_weight a b (P j):ℤ) ≤ davenport_det a b := by
  classical
  have covered (j) : ∃ u : Fin 3 → ℤ, (∀ i,0 ≤ u i ∧ u i ≤ C i) ∧
      (P j).1=u 0*a.1+u 1*b.1+u 2*c.1 ∧ (P j).2=u 0*a.2+u 1*b.2+u 2*c.2 := by
    obtain ⟨u,v,w,pu,pv,pw,ex,ey⟩ := primitive_corner_triangle_covers_square_by_subsums
      m s₀ t₀ hm hs hsm ht hst cost (P j) (box j) a b c ha hb hcc prim
    refine ⟨![u,v,w],?_,ex,ey⟩
    intro i
    fin_cases i <;> first | simpa [r] using pu | simpa [s] using pv | simpa [t] using pw
  obtain ⟨U,nonneg,points,layers⟩ := planar_half_reserve_triangle_coarsening a b c P C X E d osc
    hc hx he r s t prim covered zx zy minimal hd reserve geometry margin
  have coeff (j) : 0 < U j 2 := by
    by_contra! le
    have eq : U j 2 = 0 := le_antisymm le (nonneg j 2).1
    obtain ⟨ex,ey⟩ := points j
    simp only [eq,zero_mul,add_zero] at ex ey
    have lim := box j
    rw [ex,ey,ha,hb] at lim
    dsimp at lim
    obtain cases := upper_corner_pair_lattice_points_of_square m s₀ (U j 0) (U j 1) hm (by omega) hsm
      (by constructor <;> nlinarith only [lim.1,lim.2.1]) (by constructor <;> nlinarith only [lim.2.2.1,lim.2.2.2])
    have z := outside j
    rcases cases with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
    · exact z.1 (Prod.ext (by simpa [e,f] using ex) (by simpa [e,f] using ey))
    · exact z.2.1 (Prod.ext (by simpa [e,f] using ex) (by simpa [e,f] using ey))
    · have := (nonneg j 0).1;omega
    · exact z.2.2 (Prod.ext (by simpa [e,f] using ex) (by simpa [e,f] using ey))
    · have := (nonneg j 1).1;omega
  have lt (j) : (davenport_triangle_weight a b (P j):ℤ) ≤ U j 2 := by
    have div := davenport_triangle_weight_dvd_third_coefficient a b c (P j) (U j 0) (U j 1) (U j 2)
      (points j).1 (points j).2
    rw [prim,mul_one] at div
    have le := Nat.le_of_dvd (Int.natAbs_pos.mpr (coeff j).ne') div
    have cast : (davenport_triangle_weight a b (P j):ℤ) ≤ ((U j 2).natAbs:ℤ) := by exact_mod_cast le
    rwa [Int.natCast_natAbs,abs_of_pos (coeff j)] at cast
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => mul_le_mul_of_nonneg_left (lt j) (he j).le)
  linarith only [bound,layers 2,t]
