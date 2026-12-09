import AFTD.Prelude
import AFTD.Kb.NumberTheory.SquareSwapRep
import AFTD.Kb.NumberTheory.PrimitiveNearSquareTriangleHasSwapGeometry
import AFTD.Kb.NumberTheory.PrimitiveSquareTriangleAtThresholdHasLargeAnchorMinor
import AFTD.Kb.NumberTheory.NearSignedGapOnEqualAreaForcesOnePhaseOrZero
import AFTD.Kb.NumberTheory.SignedGapSuppliesFrequentGeneratorAndMaximalPoint
import AFTD.Kb.NumberTheory.SignedCostQuotientAtomSaturatesCoveredTriangleLayer
import AFTD.Kb.NumberTheory.DavenportTriangleWeightDvdThirdCoefficient
import AFTD.Kb.NumberTheory.PrimitiveNoncollinearSquareParallelogramAreaBound
import AFTD.Kb.NumberTheory.DavenportTrianglePrimitiveOfWeightOne
import AFTD.Kb.NumberTheory.IntegerSquareTriangleDeterminantBound
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvdSpecAndBounds
import AFTD.Kb.NumberTheory.IntegerBoxNearMaxTriangleBoundaryCorner
import AFTD.Kb.NumberTheory.PrimitiveSignedBoxTriangleBound
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.NumberTheory.DavenportTriangleWeight
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.NumberTheory.DavenportDet

/-!
# planar_near_signed_gap_implies_retained_triangle_coarsening

Topic: elementary_number_theory   Node: 1b2b718bf557

Provenance: original. Related work: AFTD research on arXiv:2610.16562, Conjecture 1.

Let m≥2 be a natural number. Choose anchor vectors a,b in the centered integer square of radius m, with positive determinant D=det(a,b). Let O be a multiset of vectors in that square. Every element of O differs from zero and from both anchors, and for each member of O another distinct member occurs. Assume integer coefficients X,Y satisfy Xa+Yb+sum(O)=0 in the two coordinates. Write L=X+Y+card(O) and assume L≥4m²−2m. For every submultiset U of O and all integers x,y with xa+yb+sum(U)=0, if x+y+card(U)>0 then x+y+card(U)≥L. There exists p in O with triangle weight one and positive determinants det(b,p) and det(p,a). There are three natural-valued functions u,v,k on integer vectors such that every z in O equals u(z)a+v(z)b+k(z)p, in the sense of square_swap_rep. Counting multiplicities, X+sum_O u=det(b,p), Y+sum_O v=det(p,a), and sum_O k=D. The triple at p is (0,0,1). Each other value z in O has u(z)+v(z)+k(z)≥2 and at least two of these three coefficients positive.
-/

set_option maxHeartbeats 1800000

set_option maxRecDepth 12000

open Multiset

private def planar_anchor_lattice (a b : ℤ×ℤ) : Submodule ℤ (Fin 2 → ℤ) :=
  LinearMap.range (Matrix.toLin' (!![a.1,b.1;a.2,b.2] : Matrix (Fin 2) (Fin 2) ℤ))

private theorem planar_anchor_lattice_mem (a b p : ℤ×ℤ) :
    ![p.1,p.2] ∈ planar_anchor_lattice a b ↔
      ∃ u v : ℤ,p.1=u*a.1+v*b.1 ∧ p.2=u*a.2+v*b.2 := by
  change (∃ w : Fin 2 → ℤ,Matrix.toLin' (!![a.1,b.1;a.2,b.2] : Matrix (Fin 2) (Fin 2) ℤ) w=_) ↔ _
  constructor
  · rintro ⟨w,he⟩
    have h0 := congrFun he 0
    have h1 := congrFun he 1
    simp [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at h0 h1
    exact ⟨w 0,w 1,by linarith only [h0],by linarith only [h1]⟩
  · rintro ⟨u,v,h0,h1⟩
    refine ⟨![u,v],?_⟩
    funext i;fin_cases i <;> simp [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> linarith only [h0,h1]

private theorem planar_anchor_quotient_card (a b : ℤ×ℤ) (hd : davenport_det a b ≠ 0) :
    Nat.card ((Fin 2 → ℤ) ⧸ planar_anchor_lattice a b)=(davenport_det a b).natAbs := by
  classical
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![a.1,b.1;a.2,b.2]
  let f := Matrix.toLin' A
  have det : A.det=davenport_det a b := by simp [A,Matrix.det_fin_two,davenport_det,mul_comm]
  have inj : Function.Injective f := Matrix.mulVec_injective_of_det_ne_zero (det ▸ hd)
  let e := LinearEquiv.ofInjective f inj
  have H := Submodule.natAbs_det_equiv (LinearMap.range f) e
  change (LinearMap.det f).natAbs=Nat.card ((Fin 2 → ℤ) ⧸ planar_anchor_lattice a b) at H
  rw [LinearMap.det_toLin',det] at H
  exact H.symm

private theorem planar_anchor_quotient_weight_le_index
    (a b p : ℤ×ℤ) (hd : 0 < davenport_det a b) :
    davenport_triangle_weight a b p ≤ (davenport_det a b).natAbs /
      addOrderOf ((planar_anchor_lattice a b).mkQ ![p.1,p.2]) := by
  classical
  let D := (davenport_det a b).natAbs
  let w := davenport_triangle_weight a b p
  let z := (planar_anchor_lattice a b).mkQ ![p.1,p.2]
  have Dp : 0 < D := Int.natAbs_pos.mpr hd.ne'
  have wD : w ∣ D := Nat.gcd_dvd_right .. 
  have wp : 0 < w := Nat.gcd_pos_of_pos_right _ Dp
  have castDet : (D:ℤ)=davenport_det a b := by dsimp [D];rw [Int.natCast_natAbs,abs_of_pos hd]
  have divides (n : ℤ) (hh : w ∣ n.natAbs) : (w:ℤ) ∣ n := by
    have v : (w:ℤ) ∣ (n.natAbs:ℤ) := by exact_mod_cast hh
    rw [Int.natCast_natAbs] at v
    exact (dvd_abs ..).mp v
  have db := divides _ ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..) : w ∣ (davenport_det b p).natAbs)
  have da := divides _ ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_right ..) : w ∣ (davenport_det p a).natAbs)
  obtain ⟨u,hu⟩ := db
  obtain ⟨v,hv⟩ := da
  let h := D/w
  have hnat : h*w=D := Nat.div_mul_cancel wD
  have he : (h:ℤ)*w=davenport_det a b := by rw [←castDet];exact_mod_cast hnat
  have wne : (w:ℤ) ≠ 0 := by exact_mod_cast wp.ne'
  have hz : h • z=0 := by
    dsimp only [z]
    rw [←_root_.map_nsmul]
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    have vec : h • (![p.1,p.2] : Fin 2 → ℤ)=![(h:ℤ)*p.1,(h:ℤ)*p.2] := by
      funext i;fin_cases i <;> simp [nsmul_eq_mul]
    rw [vec]
    apply (planar_anchor_lattice_mem a b ((h:ℤ)*p.1,(h:ℤ)*p.2)).mpr
    refine ⟨-u,-v,?_,?_⟩
    · apply mul_left_cancel₀ wne
      dsimp [davenport_det] at he hu hv ⊢
      linear_combination p.1*he-a.1*hu-b.1*hv
    · apply mul_left_cancel₀ wne
      dsimp [davenport_det] at he hu hv ⊢
      linear_combination p.2*he-a.2*hu-b.2*hv
  have cardQ := planar_anchor_quotient_card a b hd.ne'
  letI : Finite ((Fin 2 → ℤ) ⧸ planar_anchor_lattice a b) := Nat.finite_of_card_ne_zero (by rw [cardQ];exact Dp.ne')
  have ord : 0 < addOrderOf z := addOrderOf_pos z
  have hp : 0 < h := Nat.div_pos (Nat.le_of_dvd Dp wD) wp
  have le := Nat.le_of_dvd hp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz)
  change w ≤ D/addOrderOf z
  apply (Nat.le_div_iff_mul_le ord).mpr
  rw [←hnat,Nat.mul_comm h w]
  exact Nat.mul_le_mul_left w le

private theorem primitive_square_parallelogram_area_with_parallel_diagonal
    (m : ℤ) (hm : 2 ≤ m) (a b c : ℤ×ℤ)
    (box : ∀ p ∈ ({a,b,c,a+b-c}:Finset (ℤ×ℤ)),|p.1| ≤ m ∧ |p.2| ≤ m)
    (primitive : ∀ g : ℤ,0 < g → g ∣ davenport_det a b → g ∣ davenport_det b c → g ∣ davenport_det c a → g = 1) :
    |(a.1-c.1)*(b.2-c.2)-(b.1-c.1)*(a.2-c.2)| ≤ (2*m-1)^2 := by
  by_cases nd : davenport_det a b ≠ 0
  · exact primitive_noncollinear_square_parallelogram_area_bound m hm a b c nd box primitive
  push_neg at nd
  let d := a+b-c
  have ca : c+d-a = b := by dsimp [d];abel
  have v : davenport_det c d = davenport_det c a-davenport_det b c := by dsimp [d,davenport_det];ring
  have w : davenport_det d a = davenport_det c a * (-1)-davenport_det a b := by dsimp [d,davenport_det];ring
  have ac : davenport_det a c = -davenport_det c a := by unfold davenport_det;ring
  have area : (a.1-c.1)*(b.2-c.2)-(b.1-c.1)*(a.2-c.2) = 
      davenport_det a b+davenport_det b c+davenport_det c a := by unfold davenport_det;ring
  by_cases alt : davenport_det c d ≠ 0
  · have lim := primitive_noncollinear_square_parallelogram_area_bound m hm c d a alt (by
      intro p hp; apply box p
      rw [ca] at hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp ⊢
      dsimp only [d] at hp; tauto) (by
        intro g gp cd _ ag
        rw [ac,dvd_neg] at ag
        rw [v] at cd
        apply primitive g gp (nd ▸ dvd_zero _)
        · have h := dvd_sub ag cd
          rwa [sub_sub_cancel] at h
        · exact ag)
    have e : (c.1-a.1)*(d.2-a.2)-(d.1-a.1)*(c.2-a.2) = 
        -((a.1-c.1)*(b.2-c.2)-(b.1-c.1)*(a.2-c.2)) := by dsimp [d];ring
    rwa [e,abs_neg] at lim
  · push_neg at alt
    have eq : davenport_det c a = davenport_det b c := by omega
    rw [area,nd,zero_add,eq]
    let k := |davenport_det b c|
    by_cases k0 : k = 0
    · have bc := abs_eq_zero.mp k0
      rw [bc];norm_num <;> positivity
    have kp : 0 < k := lt_of_le_of_ne (abs_nonneg _) (Ne.symm k0)
    have kd : k ∣ davenport_det b c := (abs_dvd ..).mpr dvd_rfl
    have one := primitive k kp (nd ▸ dvd_zero _) kd (eq ▸ kd)
    have abs2 : |davenport_det b c+davenport_det b c| = 2*k := by rw [←two_mul,abs_mul];norm_num [k]
    rw [abs2,one];nlinarith only [hm,sq_nonneg (m-2)]

private theorem box_intermediate_lattice_step (m x y z t : ℤ) (tp : 1 ≤ t)
    (hx : |x| ≤ m) (hy : |y| ≤ m) (eq : y = x+t*z) : |x+z| ≤ m := by
  obtain ⟨x0,x1⟩ := abs_le.mp hx
  obtain ⟨y0,y1⟩ := abs_le.mp hy
  apply abs_le.mpr
  constructor
  · apply (mul_le_mul_iff_right₀ (show 0 < t by omega)).mp
    nlinarith only [y0,eq,mul_nonneg (show 0 ≤ t-1 by omega) (show 0 ≤ x+m by omega)]
  · apply (mul_le_mul_iff_right₀ (show 0 < t by omega)).mp
    nlinarith only [y1,eq,mul_nonneg (show 0 ≤ t-1 by omega) (show 0 ≤ m-x by omega)]

private theorem large_primitive_square_triangle_cost_separates_its_lattice_phase
    (m : ℤ) (hm : 2 ≤ m) (a b p z : ℤ×ℤ) (D : ℤ) (dp : 0 < D) (de : D = davenport_det a b)
    (box : ∀ v ∈ ({a,b,p,z}:Finset (ℤ×ℤ)),|v.1| ≤ m ∧ |v.2| ≤ m)
    (prim : davenport_triangle_weight a b p = 1)
    (A : (ℤ×ℤ) → ℤ) (area : ∀ v,A v = (b.1-a.1)*(v.2-a.2)-(b.2-a.2)*(v.1-a.1))
    (big : (2*m-1)^2 < A p) (le : A z ≤ A p) (neq : z ≠ p)
    (phase : (planar_anchor_lattice a b).mkQ ![z.1,z.2] = (planar_anchor_lattice a b).mkQ ![p.1,p.2]) :
    A z ≤ A p-D := by
  have hz : (![z.1-p.1,z.2-p.2]:Fin 2 → ℤ) ∈ planar_anchor_lattice a b := by
    have e : (![z.1-p.1,z.2-p.2]:Fin 2 → ℤ) = ![z.1,z.2]-![p.1,p.2] := by funext i;fin_cases i <;> rfl
    rw [e,← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply,_root_.map_sub,sub_eq_zero]
    exact phase
  obtain ⟨u,v,x,y⟩ := (planar_anchor_lattice_mem a b (z.1-p.1,z.2-p.2)).mp hz
  dsimp only at x y
  have difference : A p-A z = D*(u+v) := by
    rw [area,area,de];dsimp [davenport_det]
    linear_combination (b.2-a.2)*x-(b.1-a.1)*y
  by_cases nonzero : u+v ≠ 0
  · have nn : 0 ≤ u+v := nonneg_of_mul_nonneg_right (difference ▸ sub_nonneg.mpr le) dp
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ u+v by omega) dp.le;omega
  have uv : v = -u := by omega
  have un : u ≠ 0 := by
    intro e;have vx : v = 0 := by omega
    simp only [e,vx,zero_mul,add_zero,sub_eq_zero] at x y
    exact neq (Prod.ext x y)
  have prime (g : ℤ) (gp : 0 < g) (ab : g ∣ davenport_det a b) (bp : g ∣ davenport_det b p)
      (pa : g ∣ davenport_det p a) : g = 1 := by
    have h := Int.toNat_of_nonneg gp.le
    have d := davenport_triangle_primitive_of_weight_one a b p prim g.toNat (h ▸ ab) (h ▸ bp) (h ▸ pa)
    exact h.symm.trans (by exact_mod_cast Nat.dvd_one.mp d)
  have go (l r : ℤ×ℤ) (t : ℤ) (tp : 1 ≤ t)
      (lx : z.1 = p.1+t*(l.1-r.1)) (ly : z.2 = p.2+t*(l.2-r.2))
      (lb : |l.1| ≤ m ∧ |l.2| ≤ m) (rb : |r.1| ≤ m ∧ |r.2| ≤ m)
      (pr : ∀ g : ℤ,0 < g → g ∣ davenport_det p l → g ∣ davenport_det l r → g ∣ davenport_det r p → g = 1)
      (ar : |(p.1-r.1)*(l.2-r.2)-(l.1-r.1)*(p.2-r.2)| = |A p|) : False := by
    have pb := box p (by simp)
    have zb := box z (by simp)
    have bounds : |(p+l-r).1| ≤ m ∧ |(p+l-r).2| ≤ m := by
      change |p.1+l.1-r.1| ≤ m ∧ |p.2+l.2-r.2| ≤ m
      simpa only [←add_sub_assoc] using And.intro (box_intermediate_lattice_step m _ _ _ t tp pb.1 zb.1 lx)
        (box_intermediate_lattice_step m _ _ _ t tp pb.2 zb.2 ly)
    have lim := primitive_square_parallelogram_area_with_parallel_diagonal m hm p l r (by
      intro k hk;simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl|rfl|rfl|rfl
      · exact pb
      · exact lb
      · exact rb
      · exact bounds) pr
    rw [ar] at lim
    exact (lt_of_lt_of_le big (le_abs_self _)).not_ge lim
  have negdet (l r : ℤ×ℤ) : davenport_det l r = -davenport_det r l := by unfold davenport_det;ring
  rcases lt_or_gt_of_ne un with h|h
  · exfalso
    apply go b a (-u) (by omega) (by rw [uv] at x;linear_combination x) (by rw [uv] at y;linear_combination y)
      (box b (by simp)) (box a (by simp))
    · intro g gp gpb gba gap
      rw [negdet p b,dvd_neg] at gpb
      rw [negdet b a,dvd_neg] at gba
      rw [negdet a p,dvd_neg] at gap
      exact prime g gp gba gpb gap
    · rw [area,←abs_neg ((b.1-a.1)*(p.2-a.2)-(b.2-a.2)*(p.1-a.1))];congr 1;ring
  · exfalso
    apply go a b u (by omega) (by rw [uv] at x;linear_combination x) (by rw [uv] at y;linear_combination y)
      (box a (by simp)) (box b (by simp))
    · intro g gp gpa gab gbp; exact prime g gp gab gbp gpa
    · rw [area];congr 1;ring

private theorem normalized_swap_loss_size_bounds (m D W L A k b : ℤ)
    (hm : 3 ≤ m) (md : m ≤ D) (near : 4*m^2-2*m ≤ L) (peak : L ≤ W)
    (cap : W ≤ 4*m^2) (large : 4*m^2-2*m < W) (low : 2*D-4*m^2 ≤ A)
    (slots : k < D) (price : D*b=k*W-A) :
    b < W ∧ (2*k ≤ D → b < L) := by
  have dp : 0 < D := by omega
  have wp : 0 ≤ W := by nlinarith only [near,peak,mul_nonneg (by omega : 0 ≤ m) (by omega : 0 ≤ m-1)]
  constructor
  · apply (mul_lt_mul_iff_right₀ dp).mp
    nlinarith only [price,low,large,mul_le_mul_of_nonneg_right (show k ≤ D-1 by omega) wp,md]
  · intro half
    apply (mul_lt_mul_iff_right₀ dp).mp
    have e := mul_le_mul_of_nonneg_right half wp
    have a := mul_le_mul_of_nonneg_left cap dp.le
    have n := mul_le_mul_of_nonneg_left near dp.le
    have basic : 4*m^2  <  m*(2*m^2-2*m+2) := by
      nlinarith only [mul_nonneg (show 0 ≤ m-3 by omega) (sq_nonneg m),
        mul_nonneg (show 0 ≤ m-3 by omega) (show 0 ≤ m by omega),hm]
    have pos : 0 ≤ 2*m^2-2*m+2 := by nlinarith only [sq_nonneg (m-1),hm]
    have le := mul_le_mul_of_nonneg_right md pos
    nlinarith only [e,a,n,price,low,basic,le]

private theorem finite_group_full_order_has_least_representatives {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (g : G) (ord : addOrderOf g=Fintype.card G) : ∀ z : G,∃ k : ℕ,k < Fintype.card G ∧ z=k • g := by
  have top : AddSubgroup.zmultiples g=⊤ := (AddSubgroup.card_eq_iff_eq_top (AddSubgroup.zmultiples g)).mp
    (by rw [Nat.card_zmultiples,ord,Nat.card_eq_fintype_card])
  intro z
  have mem : z ∈ AddSubgroup.zmultiples g := top ▸ AddSubgroup.mem_top _
  have img := (isOfFinAddOrder_of_finite g).mem_zmultiples_iff_mem_range_addOrderOf.mp mem
  obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp img
  exact ⟨k,ord ▸ Finset.mem_range.mp hk,eq.symm⟩

private theorem planar_square_zero_phase_on_anchor_line_forces_anchor
    (m : ℕ) (a b p z : ℤ×ℤ) (box : ∀ w∈({a,b,p,z}:Finset (ℤ×ℤ)),w∈int_box_two m)
    (u v W : ℤ) (x : z.1=u*a.1+v*b.1) (y : z.2=u*a.2+v*b.2) (dp : 0 < davenport_det a b)
    (line : (b.1-a.1)*(z.2-a.2)-(b.2-a.2)*(z.1-a.1)=0)
    (area : (b.1-a.1)*(p.2-a.2)-(b.2-a.2)*(p.1-a.1)=W)
    (large : 4*(m:ℤ)^2 < 2*W) (hm : 1 ≤ m) : z=a ∨ z=b := by
  have h : davenport_det a b*(1-u-v)=0 := by dsimp [davenport_det];rw [x,y] at line;linear_combination line
  have sum := (mul_eq_zero.mp h).resolve_left dp.ne'
  by_cases nul : v=0
  · left;apply Prod.ext <;> first | simpa [nul,show u=1 by omega] using x | simpa [nul,show u=1 by omega] using y
  by_cases one : v=1
  · right;apply Prod.ext <;> first | simpa [one,show u=0 by omega] using x | simpa [one,show u=0 by omega] using y
  have pt (w : ℤ×ℤ) (mem : w∈({a,b,p,z}:Finset (ℤ×ℤ))) :
      -(m:ℤ) ≤ w.1 ∧ w.1 ≤ m ∧ -(m:ℤ) ≤ w.2 ∧ w.2 ≤ m := by
    have h := box w mem;simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at h;exact ⟨h.1.1,h.1.2,h.2⟩
  have cap (u v w : ℤ×ℤ) (ma : u∈({a,b,p,z}:Finset (ℤ×ℤ))) (mb : v∈({a,b,p,z}:Finset (ℤ×ℤ)))
      (mc : w∈({a,b,p,z}:Finset (ℤ×ℤ))) := integer_square_triangle_determinant_bound m (by positivity) u v w (pt u ma) (pt v mb) (pt w mc)
  have wp : 0 ≤ W := by nlinarith only [large,sq_nonneg (m:ℤ)]
  by_cases high : 2 ≤ v
  · have zz := (abs_le.mp (cap a z p (by simp) (by simp) (by simp))).2
    have eq : (z.1-a.1)*(p.2-a.2)-(z.2-a.2)*(p.1-a.1)=v*W := by
      rw [x,y,show u=1-v by omega];linear_combination v*area
    have h := mul_le_mul_of_nonneg_right high wp
    linarith only [zz,eq,h,large]
  · have zz := (abs_le.mp (cap z b p (by simp) (by simp) (by simp))).2
    have eq : (b.1-z.1)*(p.2-z.2)-(b.2-z.2)*(p.1-z.1)=(1-v)*W := by
      rw [x,y,show u=1-v by omega];linear_combination (1-v)*area
    have h := mul_le_mul_of_nonneg_right (show 2 ≤ 1-v by omega) wp
    linarith only [zz,eq,h,large]

private theorem swap_all_costs_hit_cap {α : Type*} (U : Multiset α) (A : α → ℤ) (M : ℤ)
    (cap : ∀ z∈U,A z ≤ M) (hit : (U.card:ℤ)*M ≤ (U.map A).sum) : ∀ z∈U,A z=M := by
  intro z hz
  obtain ⟨V,eq⟩ := exists_cons_of_mem hz
  have bd := Multiset.sum_le_card_nsmul (V.map A) M (by
    intro w hw;obtain ⟨v,hv,rfl⟩ := mem_map.mp hw;exact cap v (eq ▸ mem_cons_of_mem hv))
  simp only [card_map,nsmul_eq_mul] at bd
  rw [eq,card_cons,map_cons,sum_cons,Nat.cast_add,Nat.cast_one] at hit
  have c := cap z hz
  nlinarith only [bd,hit,c]

private theorem radius_two_four_minor_maximal_cost_point_unique (a b p z : ℤ×ℤ)
    (box : ∀ w∈({a,b,p,z}:Finset (ℤ×ℤ)),w∈int_box_two 2)
    (D : davenport_det a b=4)
    (pc : (b.1-a.1)*(p.2-a.2)-(b.2-a.2)*(p.1-a.1)=16)
    (zc : (b.1-a.1)*(z.2-a.2)-(b.2-a.2)*(z.1-a.1)=16) : p=z := by
  have pt (w : ℤ×ℤ) (mem : w∈({a,b,p,z}:Finset (ℤ×ℤ))) :
      -2 ≤ w.1 ∧ w.1 ≤ 2 ∧ -2 ≤ w.2 ∧ w.2 ≤ 2 := by
    have h := box w mem;simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at h
    exact ⟨h.1.1,h.1.2,h.2⟩
  have aB := pt a (by simp);have bB := pt b (by simp);have pB := pt p (by simp);have zB := pt z (by simp)
  have A := (abs_le.mpr (show -4 ≤ b.1-a.1 ∧ b.1-a.1 ≤ 4 by omega))
  have B := (abs_le.mpr (show -4 ≤ b.2-a.2 ∧ b.2-a.2 ≤ 4 by omega))
  have u : b.1-a.1 ≠ 0 := by
    intro zero
    have h := (abs_mul (b.2-a.2) p.1).trans_le (mul_le_mul B (abs_le.mpr ⟨pB.1,pB.2.1⟩) (abs_nonneg _) (by decide))
    dsimp [davenport_det] at D
    have e : (b.2-a.2)*p.1= -12 := by rw [zero,zero_mul,zero_sub] at pc;nlinarith only [pc,D,congrArg (fun t : ℤ => t*a.2) zero]
    rw [e] at h;norm_num at h
  have v : b.2-a.2 ≠ 0 := by
    intro zero
    have h := (abs_mul (b.1-a.1) p.2).trans_le (mul_le_mul A (abs_le.mpr pB.2.2) (abs_nonneg _) (by decide))
    dsimp [davenport_det] at D
    have e : (b.1-a.1)*p.2=12 := by rw [zero,zero_mul,sub_zero] at pc;nlinarith only [pc,D,congrArg (fun t : ℤ => t*a.1) zero]
    rw [e] at h;norm_num at h
  have bound (w : ℤ×ℤ) (l : -2 ≤ w.1 ∧ w.1 ≤ 2 ∧ -2 ≤ w.2 ∧ w.2 ≤ 2) :
      (b.1-a.1)*(w.2-a.2)-(b.2-a.2)*(w.1-a.1) ≤ 16 := by
    have h := integer_square_triangle_determinant_bound (2:ℤ) (by decide) a b w aB bB l
    norm_num at h
    exact (le_abs_self _).trans h
  have x := bound (p.1,z.2) ⟨pB.1,pB.2.1,zB.2.2⟩
  have y := bound (z.1,p.2) ⟨zB.1,zB.2.1,pB.2.2⟩
  dsimp only at x y
  have xx : (b.2-a.2)*(p.1-z.1)=0 := by nlinarith only [x,y,pc,zc]
  have yy : (b.1-a.1)*(p.2-z.2)=0 := by nlinarith only [x,y,pc,zc]
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp xx).resolve_left v)) (sub_eq_zero.mp ((mul_eq_zero.mp yy).resolve_left u))

private theorem square_pair_minor_bound (m : ℕ) (p q : ℤ×ℤ) (hp : p ∈ int_box_two m) (hq : q ∈ int_box_two m) :
    |davenport_det p q| ≤ 2*(m:ℤ)^2 := by
  simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at hp hq
  have x := (abs_mul p.1 q.2).trans_le (mul_le_mul (abs_le.mpr hp.1) (abs_le.mpr hq.2) (abs_nonneg _) (by positivity))
  have y := (abs_mul p.2 q.1).trans_le (mul_le_mul (abs_le.mpr hp.2) (abs_le.mpr hq.1) (abs_nonneg _) (by positivity))
  have t := abs_sub (p.1*q.2) (p.2*q.1)
  dsimp [davenport_det]
  nlinarith only [x,y,t]

private theorem planar_multiset_signed_area (a b : ℤ×ℤ) (U : Multiset (ℤ×ℤ)) (x y : ℤ)
    (hx : x*a.1+y*b.1+U.sum.1 = 0) (hy : x*a.2+y*b.2+U.sum.2 = 0) :
    (U.map (fun p => (b.1-a.1)*(p.2-a.2)-(b.2-a.2)*(p.1-a.1))).sum = 
      davenport_det a b*(x+y+U.card) := by
  have atom (V : Multiset (ℤ×ℤ)) :
      (V.map (fun p => (b.1-a.1)*(p.2-a.2)-(b.2-a.2)*(p.1-a.1))).sum = 
      (b.1-a.1)*V.sum.2 - (b.2-a.2)*V.sum.1 + davenport_det a b*V.card := by
    induction V using Multiset.induction_on with
    | empty => simp
    | cons p V ih =>
      simp only [map_cons,sum_cons,card_cons,Nat.cast_add,Nat.cast_one,Prod.fst_add,Prod.snd_add,ih,davenport_det]
      ring
  rw [atom]
  unfold davenport_det
  linear_combination (b.1-a.1)*hy-(b.2-a.2)*hx

theorem planar_near_signed_gap_implies_retained_triangle_coarsening
    (m : ℕ) (hm : 2 ≤ m) (a b : ℤ×ℤ) (ha : a ∈ int_box_two m) (hb : b ∈ int_box_two m)
    (O : Multiset (ℤ×ℤ)) (box : ∀ p ∈ O,p ∈ int_box_two m)
    (others : ∀ z ∈ O,z ≠ a ∧ z ≠ b ∧ z ≠ 0) (distinct : ∀ p ∈ O,∃ z ∈ O,z ≠ p)
    (D : ℤ) (hd : D=davenport_det a b) (dp : 0 < D)
    (X Y L : ℤ) (eqx : X*a.1+Y*b.1+O.sum.1=0) (eqy : X*a.2+Y*b.2+O.sum.2=0)
    (eqL : X+Y+O.card=L)
    (gap : ∀ U ≤ O,∀ x y : ℤ, x*a.1+y*b.1+U.sum.1=0 → x*a.2+y*b.2+U.sum.2=0 →
      0  <  x+y+U.card → L ≤ x+y+U.card)
    (near : 4*(m:ℤ)^2-2*m ≤ L) :
    ∃ p ∈ O, davenport_triangle_weight a b p=1 ∧
      0 < davenport_det b p ∧ 0 < davenport_det p a ∧
      ∃ u v k : (ℤ×ℤ) → ℕ,
        (∀ z ∈ O, square_swap_rep a b p z (u z) (v z) (k z)) ∧
        X+(O.map u).sum=davenport_det b p ∧ Y+(O.map v).sum=davenport_det p a ∧
        ((O.map k).sum:ℤ)=D ∧
        (u p=0 ∧ v p=0 ∧ k p=1) ∧
        (∀ z ∈ O,z ≠ p → 2 ≤ (u z+v z+k z) ∧
          ((0 < u z ∧ 0 < v z) ∨ (0 < v z ∧ 0 < k z) ∨ (0 < k z ∧ 0 < u z))) := by
  classical
  let M := 4*(m:ℤ)^2
  have mz : (2:ℤ) ≤ m := by exact_mod_cast hm
  have long : 3*M ≤ 4*L := by dsimp [M];nlinarith only [near,mul_nonneg (show (0:ℤ) ≤ m by omega) (show (0:ℤ) ≤ m-2 by omega)]
  have Lp : 0  <  L := by nlinarith only [near,mul_nonneg (show (0:ℤ) ≤ m by omega) (show (0:ℤ) ≤ m-2 by omega),mz]
  let H := planar_anchor_lattice a b
  let G := (Fin 2 → ℤ) ⧸ H
  have cardG : Nat.card G = D.natAbs := by rw [hd];exact planar_anchor_quotient_card a b (hd ▸ dp.ne')
  letI : Finite G := Nat.finite_of_card_ne_zero (by rw [cardG];exact Int.natAbs_ne_zero.mpr dp.ne')
  letI : Fintype G := Fintype.ofFinite G
  letI : DecidableEq G := Classical.decEq _
  have cardEq : Fintype.card G = D.natAbs := by rwa [← Nat.card_eq_fintype_card]
  have cardInt : (Fintype.card G:ℤ) = D := by rw [cardEq,Int.natCast_natAbs,abs_of_pos dp]
  let phase (p : ℤ×ℤ) : G := H.mkQ ![p.1,p.2]
  let A (p : ℤ×ℤ) := (b.1-a.1)*(p.2-a.2)-(b.2-a.2)*(p.1-a.1)
  have mapSum (V : Multiset (ℤ×ℤ)) : (V.map phase).sum = phase V.sum := by
    induction V using Multiset.induction_on with
    | empty =>
      change 0 = H.mkQ ![0,0]
      rw [show (![0,0] : Fin 2 → ℤ) = 0 by funext i;fin_cases i <;> rfl,_root_.map_zero]
    | @cons v V ih =>
      rw [map_cons,sum_cons,sum_cons,ih]
      dsimp only [phase]
      rw [← _root_.map_add]
      congr 1;funext i;fin_cases i <;> rfl
  have phaseZero (p : ℤ×ℤ) : phase p = 0 ↔ ∃ u v : ℤ,p.1 = u*a.1+v*b.1 ∧ p.2 = u*a.2+v*b.2 := by
    dsimp only [phase];rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero];exact planar_anchor_lattice_mem ..
  have az := planar_multiset_signed_area a b O X Y eqx eqy
  change (O.map A).sum = _ at az
  rw [←hd,eqL] at az
  have bounds (p : ℤ×ℤ) (hp : p ∈ int_box_two m) : |p.1| ≤ (m:ℤ) ∧ |p.2| ≤ (m:ℤ) := by
    simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at hp
    exact ⟨abs_le.mpr hp.1,abs_le.mpr hp.2⟩
  have point (p : ℤ×ℤ) (hp : p ∈ int_box_two m) : -(m:ℤ) ≤ p.1 ∧ p.1 ≤ m ∧ -(m:ℤ) ≤ p.2 ∧ p.2 ≤ m := by
    have h := bounds p hp;exact ⟨(abs_le.mp h.1).1,(abs_le.mp h.1).2,abs_le.mp h.2⟩
  have weight (p : ℤ×ℤ) (full : addOrderOf (phase p) = Fintype.card G) : davenport_triangle_weight a b p = 1 := by
    have ind := planar_anchor_quotient_weight_le_index a b p (hd ▸ dp)
    change davenport_triangle_weight a b p ≤ (davenport_det a b).natAbs/addOrderOf (phase p) at ind
    rw [full,cardEq,←hd,Nat.div_self (Int.natAbs_pos.mpr dp.ne')] at ind
    have pos : 0  <  davenport_triangle_weight a b p := Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr (hd ▸ dp.ne'))
    omega
  have signedGap : ∀ V ≤ O,(V.map phase).sum = 0 → 0  <  (V.map A).sum → (Fintype.card G:ℤ)*L ≤ (V.map A).sum := by
    rw [cardInt]
    intro V vo vz positive
    rw [mapSum,phaseZero] at vz
    obtain ⟨u,v,xx,yy⟩ := vz
    have ix : -u*a.1 + -v*b.1+V.sum.1 = 0 := by linarith
    have iy : -u*a.2 + -v*b.2+V.sum.2 = 0 := by linarith
    have e := planar_multiset_signed_area a b V (-u) (-v) ix iy
    change (V.map A).sum = _ at e
    rw [←hd] at e
    rw [e] at positive ⊢
    exact mul_le_mul_of_nonneg_left (gap V vo (-u) (-v) ix iy ((mul_pos_iff_of_pos_left dp).mp positive)) dp.le
  have cap (z : ℤ×ℤ) (mem : z∈int_box_two m) : A z ≤ M := (le_abs_self _).trans
    (integer_square_triangle_determinant_bound m (by positivity) a b z (point a ha) (point b hb) (point z mem))
  have low (z : ℤ×ℤ) (mem : z∈int_box_two m) : 2*D-M ≤ A z := by
    let q : ℤ×ℤ := (-z.1,-z.2)
    have bb := bounds z mem
    have qm : q∈int_box_two m := by
      simp only [int_box_two,Finset.mem_product,Finset.mem_Icc,q]
      obtain ⟨x1,x2⟩ := abs_le.mp bb.1;obtain ⟨y1,y2⟩ := abs_le.mp bb.2;omega
    have h := cap q qm
    dsimp [A,q] at h ⊢;rw [hd];dsimp [davenport_det];nlinarith only [h]
  have four (U : Multiset (ℤ×ℤ)) (uo : U ≤ O) (cost : (Fintype.card G:ℤ)*L ≤ (U.map A).sum)
      (num : Fintype.card G=4) (len : U.card=3) : ∃ z : G,2 ≤ (U.map phase).count z := by
    have ub := Multiset.sum_le_card_nsmul (U.map A) M (by
      intro x hx;obtain ⟨z,hz,rfl⟩ := mem_map.mp hx;exact cap z (box z (mem_of_le uo hz)))
    simp only [card_map,nsmul_eq_mul,len] at ub
    rw [num] at cost
    have small : m=2 := by
      by_contra! wrong
      have pos := mul_pos (show (0:ℤ) <  m by omega) (show (0:ℤ) <  m-2 by omega)
      dsimp [M] at ub;push_cast at cost ub;nlinarith only [near,cost,ub,pos]
    subst m
    have hd4 : davenport_det a b=4 := by rw [←hd,←cardInt,num];norm_num
    have hits := swap_all_costs_hit_cap U A M (fun z hz => cap z (box z (mem_of_le uo hz))) (by
      rw [len];dsimp [M] at *;norm_num at near cost ⊢;omega)
    obtain ⟨z,hz⟩ := exists_mem_of_ne_zero (card_pos.mp (by omega : 0 < U.card))
    have all : U=replicate U.card z := eq_replicate_card.mpr (by
      intro w hw
      exact radius_two_four_minor_maximal_cost_point_unique a b w z (fun v hv => by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hv
        rcases hv with rfl|rfl|rfl|rfl
        · exact ha
        · exact hb
        · exact box _ (mem_of_le uo hw)
        · exact box _ (mem_of_le uo hz)) hd4 (by simpa [A,M] using hits w hw) (by simpa [A,M] using hits z hz))
    refine ⟨phase z,?_⟩;conv_rhs => rw [all]
    simp [len]
  obtain ⟨U,uo,uz,expensive,free,many,p,po,generator,hit,maxP,freq⟩ :=
    signed_gap_supplies_frequent_generator_and_maximal_point O phase A L M long
      (by rw [cardInt,hd];have h := square_pair_minor_bound m a b ha hb;dsimp [M];linarith only [(abs_le.mp h).2])
      (fun z hz => cap z (box z hz)) (by rw [mapSum,phaseZero];exact ⟨-X,-Y,by linarith,by linarith⟩)
      (az ▸ mul_pos dp Lp) four signedGap
  let W := A p
  have hp := box p po
  have pr := weight p generator
  have area : davenport_det a b+davenport_det b p+davenport_det p a=W := by dsimp [W,A,davenport_det];ring
  have wcap := cap p hp
  have nearW : M-2*m ≤ W := near.trans hit
  have separates (z : ℤ×ℤ) (zo : z∈O) (same : phase z=phase p) : A z ≤ W ∧ (A z=W → z=p) := by
    have le := maxP z zo same
    refine ⟨le,?_⟩
    intro eq;by_contra! ne
    have step := large_primitive_square_triangle_cost_separates_its_lattice_phase m (by exact_mod_cast hm) a b p z D dp hd
      (by intro v hv;simp only [Finset.mem_insert,Finset.mem_singleton] at hv
          rcases hv with rfl|rfl|rfl|rfl
          · exact bounds _ ha
          · exact bounds _ hb
          · exact bounds _ hp
          · exact bounds _ (box _ zo)) pr A (fun _ => rfl)
      (by dsimp [W,M] at nearW; nlinarith only [nearW,mz]) le ne same
    change A z ≤ W-D at step;omega
  have strict : M-2*m < W := by
    by_contra! no
    have eq : W=M-2*m := by omega
    have md : (m:ℤ) < D := by
      rw [hd];apply primitive_square_triangle_at_threshold_has_large_anchor_minor m hm a b p ha hb hp pr (hd ▸ dp)
      dsimp [M] at eq;linarith only [area,eq]
    have genOrder : 1 < Fintype.card G := by omega
    choose rep hrep using finite_group_full_order_has_least_representatives (phase p) generator
    let k (z : ℤ×ℤ) := rep (phase z)
    have eqL : W=L := by omega
    have support := near_signed_gap_on_equal_area_forces_one_phase_or_zero O U p (phase p) phase A k (Fintype.card G) W M
      genOrder (by omega) (by dsimp [M] at nearW ⊢;nlinarith only [nearW,mul_pos (by omega : (0:ℤ) <  m) (by omega : (0:ℤ) <  m-1)])
      rfl rfl generator (fun z _ => hrep (phase z)) (fun z hz => cap z (box z hz))
      (fun z hz => by have h := low z (box z hz);omega) separates (eqL ▸ signedGap) uo uz (eqL ▸ expensive) free freq (by omega)
    obtain ⟨z,zo,zp⟩ := distinct p po
    obtain ⟨phase0,line⟩ := (support z zo).resolve_left zp
    obtain ⟨u,v,xx,yy⟩ := (phaseZero z).mp phase0
    have impossible := planar_square_zero_phase_on_anchor_line_forces_anchor m a b p z (by
      intro w hw;simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl|rfl|rfl|rfl
      · exact ha
      · exact hb
      · exact hp
      · exact box _ zo) u v W xx yy (hd ▸ dp) line rfl
      (by dsimp [M] at nearW; nlinarith only [nearW,mul_pos (by omega : (0:ℤ) <  m) (by omega : (0:ℤ) <  m-1)]) (by omega)
    exact impossible.elim (others z zo).1 (others z zo).2.1
  have two (small : m=2) : W-L ≤ 1 := by
    subst m
    have h := primitive_signed_box_triangle_bound 2 hm a b p ha hb hp pr
    have q3 : 3 ≤ nat_least_prime_not_dvd 2 := by
      have s := nat_least_prime_not_dvd_spec_and_bounds 2 hm
      have qp := s.1.two_le
      have ne : nat_least_prime_not_dvd 2 ≠ 2 := by intro e;exact s.2.1 (by rw [e])
      omega
    change (A p).natAbs ≤ _ at h
    change (A p)-L ≤ 1
    have n : ((A p).natAbs:ℤ) ≤ 13 := by exact_mod_cast (show (A p).natAbs ≤ 13 by norm_num at h;omega)
    rw [Int.natCast_natAbs] at n
    have le := le_abs_self (A p);norm_num at near;omega
  obtain ⟨rp,sp,md,hD,covers,j,j12,budget,charge⟩ := primitive_near_square_triangle_has_swap_geometry m hm a b p ha hb hp pr W L area hit near strict two
  rw [←hd,abs_of_pos dp] at md hD budget
  let R := davenport_det b p
  let S := davenport_det p a
  have rep_choose (z : ℤ×ℤ) (hz : z∈O) : ∃ u v k : ℕ,
      (u:ℤ) ≤ R ∧ (v:ℤ) ≤ S ∧ (k:ℤ) < D ∧ square_swap_rep a b p z u v k ∧ (z=p → u=0 ∧ v=0 ∧ k=1) := by
    by_cases zz : z=p
    · subst z;exact ⟨0,0,1,by simpa using rp.le,by simpa using sp.le,by omega,by simp [square_swap_rep],by simp⟩
    obtain ⟨u,v,k,bu,bv,bk,rr⟩ := covers z (bounds z (box z hz)).1 (bounds z (box z hz)).2
    rw [abs_of_pos rp] at bu;rw [abs_of_pos sp] at bv;rw [←hd,abs_of_pos dp] at bk
    have kt : k < D := by
      by_contra! wrong
      have ek : k=D := by omega
      obtain ⟨xx,yy⟩ := rr
      have t1 : R*a.1+S*b.1+D*p.1=0 := by dsimp [R,S,davenport_det];rw [hd];dsimp [davenport_det];ring
      have t2 : R*a.2+S*b.2+D*p.2=0 := by dsimp [R,S,davenport_det];rw [hd];dsimp [davenport_det];ring
      have ax : (R-u)*a.1+(S-v)*b.1+({z}:Multiset (ℤ×ℤ)).sum.1=0 := by simp only [sum_singleton];rw [xx,ek];linear_combination t1
      have ay : (R-u)*a.2+(S-v)*b.2+({z}:Multiset (ℤ×ℤ)).sum.2=0 := by simp only [sum_singleton];rw [yy,ek];linear_combination t2
      have off : 1 ≤ u+v := by
        by_contra! bad
        have un : u=0 := by omega
        have vn : v=0 := by omega
        have b := charge z (bounds z (box z hz)).1 (bounds z (box z hz)).2 (others z hz).2.2 zz u v k bu.1 bv.1 bk.1 ⟨xx,yy⟩
        rcases j12 with rfl|rfl <;> nlinarith only [b,un,vn,bk.1]
      have bad := gap {z} (singleton_le.mpr hz) (R-u) (S-v) ax ay (by simp;dsimp [R,S];omega)
      simp only [card_singleton,Nat.cast_one] at bad
      dsimp only [R,S] at *;omega
    exact ⟨u.toNat,v.toNat,k.toNat,by simpa only [Int.toNat_of_nonneg bu.1] using bu.2,by simpa only [Int.toNat_of_nonneg bv.1] using bv.2,
      by simpa only [Int.toNat_of_nonneg bk.1] using kt,by simpa [Int.toNat_of_nonneg bu.1,Int.toNat_of_nonneg bv.1,Int.toNat_of_nonneg bk.1] using rr,
      fun eq => (zz eq).elim⟩
  choose! u v k facts using rep_choose
  have up := (facts p po).2.2.2.2 rfl
  let loss (z : ℤ×ℤ) := u z+v z+k z-1
  have nonempty (z) (zo : z∈O) : 1 ≤ u z+v z+k z := by
    by_contra! no
    obtain ⟨xx,yy⟩ := (facts z zo).2.2.2.1
    have e : u z=0 ∧ v z=0 ∧ k z=0 := by omega
    exact (others z zo).2.2 (Prod.ext (by simpa [e.1,e.2.1,e.2.2] using xx) (by simpa [e.1,e.2.1,e.2.2] using yy))
  have lossInt (z) (zo : z∈O) : (loss z:ℤ)=(u z:ℤ)+v z+k z-1 := by
    dsimp [loss];rw [Nat.cast_sub (nonempty z zo)];push_cast;ring
  have price (z) (zo : z∈O) : A z=(k z:ℤ)*W-D*loss z := by
    obtain ⟨xx,yy⟩ := (facts z zo).2.2.2.1
    rw [lossInt z zo,hd];dsimp [W,A,davenport_det]
    rw [xx,yy];ring
  have phase_eq (z) (zo : z∈O) : phase z=k z • phase p := by
    obtain ⟨xx,yy⟩ := (facts z zo).2.2.2.1
    let q : ℤ×ℤ := ((u z:ℤ)*a.1+(v z:ℤ)*b.1,(u z:ℤ)*a.2+(v z:ℤ)*b.2)
    have zeroPhase : phase q=0 := (phaseZero q).mpr ⟨u z,v z,rfl,rfl⟩
    have vect : (![z.1,z.2]:Fin 2 → ℤ)=![q.1,q.2]+k z • ![p.1,p.2] := by
      funext i;fin_cases i <;> first | simpa [q,nsmul_eq_mul] using xx | simpa [q,nsmul_eq_mul] using yy
    change H.mkQ ![z.1,z.2]=_
    rw [vect,_root_.map_add,_root_.map_nsmul];change phase q+_=_
    rw [zeroPhase,zero_add]
  let E := O.filter (fun z => z ≠ p)
  have memE (z) : z∈E ↔ z∈O ∧ z ≠ p := mem_filter
  have split : O=replicate (O.count p) p+E := by
    ext z;by_cases same : z=p
    · subst z;simp [E]
    · simp [E,same,Ne.symm same,count_replicate]
  let dn := Fintype.card G
  let wn := W.toNat
  let ln := L.toNat
  let hn := (W-L).toNat
  have ed : (dn:ℤ)=D := cardInt
  have ew : (wn:ℤ)=W := Int.toNat_of_nonneg (Lp.le.trans hit)
  have el : (ln:ℤ)=L := Int.toNat_of_nonneg Lp.le
  have eh : (hn:ℤ)=W-L := Int.toNat_of_nonneg (sub_nonneg.mpr hit)
  have sat := signed_cost_quotient_atom_saturates_covered_triangle_layer p E O U (O.count p) dn wn ln hn
    (phase p) phase A k loss split (fun inE => (memE _ |>.mp inE).2 rfl)
    (by omega) (by omega) (by omega) generator up.2.2 (by simp [loss,up.1,up.2.1,up.2.2])
    phase_eq (fun z zo => by have h := (facts z zo).2.2.1;omega)
    (fun z zo => by rw [ew,ed];exact price z zo) (by rw [el,ed];exact az)
    (by intro V vo ez pos;rw [el];exact signedGap V vo ez pos)
    uo uz (by rw [el];exact expensive) free freq (by omega)
    (by
      intro z hz
      obtain ⟨zo,zp⟩ := (memE z).mp hz
      have lim := (facts z zo).2.2.1
      have prc := price z zo
      have lower := low z (box z zo)
      have diff := mul_le_mul_of_nonneg_right (show (k z:ℤ) ≤ D-1 by omega) (Lp.le.trans hit)
      have step : D*loss z < D*W := by dsimp [M] at lower strict; nlinarith only [prc,lower,strict,md,diff]
      have lt := (mul_lt_mul_iff_right₀ dp).mp step
      omega)
    (by
      intro z hz half
      obtain ⟨zo,zp⟩ := (memE z).mp hz
      have kh : 2*(k z:ℤ) ≤ D := by omega
      by_cases m2 : m=2
      · have small := two m2
        have fu := (facts z zo).1
        have fv := (facts z zo).2.1
        have l := lossInt z zo
        have ee : D+R+S=W := by rw [hd];exact area
        dsimp only [R,S] at *;omega
      · have prc := price z zo
        have bounds := normalized_swap_loss_size_bounds m D W L (A z) (k z) (loss z) (by omega)
          md near hit wcap strict (low z (box z zo)) (facts z zo).2.2.1 (by linarith only [prc])
        have lt := bounds.2 kh
        omega)
    (by
      rcases j12 with rfl|rfl
      · left;refine ⟨by omega,?_⟩
        intro z hz;obtain ⟨zo,zp⟩ := (memE z).mp hz
        have h := charge z (bounds z (box z zo)).1 (bounds z (box z zo)).2 (others z zo).2.2 zp
          (u z) (v z) (k z) (by positivity) (by positivity) (by positivity) (facts z zo).2.2.2.1
        have b := lossInt z zo;omega
      · right;refine ⟨by omega,?_⟩
        intro z hz;obtain ⟨zo,zp⟩ := (memE z).mp hz
        have h := charge z (bounds z (box z zo)).1 (bounds z (box z zo)).2 (others z zo).2.2 zp
          (u z) (v z) (k z) (by positivity) (by positivity) (by positivity) (facts z zo).2.2.2.1
        have b := lossInt z zo;omega)
  have slots : ((O.map k).sum:ℤ)=D := by
    have e : (O.map k).sum=dn := by conv_lhs => rw [split]
                                    simpa [up.2.2,nsmul_eq_mul] using sat.1
    rw [e,ed]
  have coords (V : Multiset (ℤ×ℤ)) (le : V ≤ O) :
      ((V.map u).sum:ℤ)*a.1+((V.map v).sum:ℤ)*b.1+((V.map k).sum:ℤ)*p.1=V.sum.1 ∧
      ((V.map u).sum:ℤ)*a.2+((V.map v).sum:ℤ)*b.2+((V.map k).sum:ℤ)*p.2=V.sum.2 := by
    induction V using Multiset.induction_on with
    | empty => simp
    | cons z V ih =>
      obtain ⟨x,y⟩ := ih ((le_cons_self ..).trans le)
      obtain ⟨xx,yy⟩ := (facts z (mem_of_le le (mem_cons_self ..))).2.2.2.1
      simp only [map_cons,sum_cons,Prod.fst_add,Prod.snd_add,Nat.cast_add]
      constructor <;> first | linear_combination x-xx | linear_combination y-yy
  obtain ⟨cx,cy⟩ := coords O le_rfl
  rw [slots] at cx cy
  have seqa : X+(O.map u).sum=R := by
    apply mul_left_cancel₀ dp.ne'
    rw [hd] at cx cy ⊢
    dsimp [R,davenport_det] at cx cy ⊢
    linear_combination b.2*(cx+eqx)-b.1*(cy+eqy)
  have seqb : Y+(O.map v).sum=S := by
    apply mul_left_cancel₀ dp.ne'
    rw [hd] at cx cy ⊢
    dsimp [S,davenport_det] at cx cy ⊢
    linear_combination a.1*(cy+eqy)-a.2*(cx+eqx)
  refine ⟨p,po,pr,rp,sp,u,v,k,fun z zo => (facts z zo).2.2.2.1,seqa,seqb,slots,up,?_⟩
  have highNat : 4*m^2-2*m < (A p).natAbs := by
    apply (Nat.cast_lt (α:=ℤ)).mp
    rw [Int.natCast_natAbs,abs_of_pos (Lp.trans_le hit),Nat.cast_sub (by nlinarith : 2*m ≤ 4*m^2)]
    push_cast;exact strict
  have boundary := (integer_box_near_max_triangle_boundary_corner m (by omega) a b p ha hb hp highNat).1
  intro z zo zp
  obtain ⟨ex,ey⟩ := (facts z zo).2.2.2.1
  have bx := bounds z (box z zo)
  have exclude (w : ℤ×ℤ) (bd : |w.1|=(m:ℤ) ∨ |w.2|=m)
      (n : ℕ) (eqx : z.1=(n:ℤ)*w.1) (eqy : z.2=(n:ℤ)*w.2) (ne : z ≠ w) : False := by
    have q (r s : ℤ) (e : r=(n:ℤ)*s) (cap : |r| ≤ (m:ℤ)) (hit : |s|=(m:ℤ)) : n ≤ 1 := by
      rw [e,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ n),hit] at cap
      have h := (mul_le_mul_iff_left₀ (by omega : (0:ℤ) <  m)).mp (by simpa using cap : (n:ℤ)*m ≤ 1*m)
      omega
    have small : n ≤ 1 := bd.elim (q _ _ eqx bx.1) (q _ _ eqy bx.2)
    rcases (show n=0 ∨ n=1 by omega) with rfl|rfl
    · exact (others z zo).2.2 (Prod.ext (by simpa using eqx) (by simpa using eqy))
    · exact ne (Prod.ext (by simpa using eqx) (by simpa using eqy))
  have inc : ¬(u z=0 ∧ v z=0) := by
    rintro ⟨q,r⟩
    exact exclude p boundary.2.2 (k z) (by simpa [q,r] using ex) (by simpa [q,r] using ey) zp
  have ib : ¬(u z=0 ∧ k z=0) := by
    rintro ⟨q,r⟩
    exact exclude b boundary.2.1 (v z) (by simpa [q,r] using ex) (by simpa [q,r] using ey) (others z zo).2.1
  have ia : ¬(v z=0 ∧ k z=0) := by
    rintro ⟨q,r⟩
    exact exclude a boundary.1 (u z) (by simpa [q,r] using ex) (by simpa [q,r] using ey) (others z zo).1
  omega
