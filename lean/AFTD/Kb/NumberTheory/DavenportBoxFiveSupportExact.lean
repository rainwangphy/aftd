import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportBoxFiveSupportThreeBelow
import AFTD.Kb.NumberTheory.DavenportBoxRankOneMinimalZeroSumBound
import AFTD.Kb.NumberTheory.DavenportTrianglePrimitiveOfWeightOne
import AFTD.Kb.NumberTheory.DavenportTriangleWeight
import AFTD.Kb.NumberTheory.FivePointAtomHasTwoRemovableCoordinateIntervals
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.IntegerBoxNearMaxTriangleBoundaryCorner
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvdTwo
import AFTD.Kb.NumberTheory.PlanarFiveIntegralKernel
import AFTD.Kb.NumberTheory.PlanarIntegerCountsOfMinimalMultiset
import AFTD.Kb.NumberTheory.PlanarNearSignedGapImpliesRetainedTriangleCoarsening
import AFTD.Kb.NumberTheory.PrimitiveSignedBoxTriangleBound
import AFTD.Kb.NumberTheory.RadiusTwoSquareMaximumAndFiveSiteGap
import AFTD.Kb.Tcs.C
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd
import AFTD.Kb.NumberTheory.SubmultisetLiftsThroughMap
import AFTD.Kb.Tcs.Supp

/-!
# davenport_box_five_support_exact

Topic: elementary_number_theory   Node: 194a6d98d308

Provenance: original. Related work: AFTD research on arXiv:2610.16562, Theorem 1 and Conjecture 1.

For every natural number m at least two, the greatest cardinality among nonempty minimal zero-sum multisets of integer vectors in the closed square [-m,m]² with exactly five distinct vectors is 4m²−q(m)−3, where q(m) is the least prime not dividing m. A multiset with exactly five distinct vectors attains that value at every such radius.
-/

set_option maxHeartbeats 1500000

private def swap_square_map (e f : ℤ) (tr : Bool) (p : ℤ×ℤ) : ℤ×ℤ :=
  if tr then (f*p.2,e*p.1) else (e*p.1,f*p.2)


private def swap_triangle_order {α : Type*} (a b c A B C : α) : Prop :=
  (a=A ∧ b=B ∧ c=C) ∨ (a=A ∧ b=C ∧ c=B) ∨
  (a=B ∧ b=A ∧ c=C) ∨ (a=B ∧ b=C ∧ c=A) ∨
  (a=C ∧ b=A ∧ c=B) ∨ (a=C ∧ b=B ∧ c=A)


private theorem swap_positive_corner_sides (m : ℤ) (hm : 2 ≤ m) (b c : ℤ×ℤ)
    (bb : |b.1| ≤ m ∧ |b.2| ≤ m) (bc : |c.1| ≤ m ∧ |c.2| ≤ m)
    (W : ℤ) (large : 4*m^2-2*m < W)
    (area : (b.1-m)*(c.2-m)-(b.2-m)*(c.1-m)=W) :
    b.1= -m ∧ c.2= -m ∧ 0 ≤ m-b.2 ∧ 0 ≤ m-c.1 ∧ (m-b.2)*(m-c.1)=4*m^2-W := by
  obtain ⟨bx,by'⟩ := bb;obtain ⟨cx,cy⟩ := bc
  rw [abs_le] at bx by' cx cy
  have hi : 4*m^2-2*m < (m-b.1)*(m-c.2) := by
    nlinarith only [large,area,mul_nonneg (by omega : 0 ≤ m-b.2) (by omega : 0 ≤ m-c.1)]
  have full (x y : ℤ) (hx : -m ≤ x ∧ x ≤ m) (hy : -m ≤ y ∧ y ≤ m)
      (h : 4*m^2-2*m < (m-x)*(m-y)) : x= -m := by
    by_contra! different
    have cap := mul_le_mul (show m-x ≤ 2*m-1 by omega) (show m-y ≤ 2*m by omega)
      (show 0 ≤ m-y by omega) (show 0 ≤ 2*m-1 by omega)
    nlinarith only [cap,h]
  have ex := full _ _ bx cy hi
  have ey := full _ _ cy bx (by simpa [mul_comm] using hi)
  refine ⟨ex,ey,by omega,by omega,?_⟩
  rw [ex,ey] at area
  linear_combination -area


private theorem swap_square_map_abs_det (e f : ℤ) (tr : Bool) (he : e=1 ∨ e= -1) (hf : f=1 ∨ f= -1)
    (u v : ℤ×ℤ) : |davenport_det (swap_square_map e f tr u) (swap_square_map e f tr v)|=|davenport_det u v| := by
  rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> cases tr <;>
    dsimp [swap_square_map,davenport_det] <;>
    first | congr 1;ring;done | rw [← abs_neg (u.1*v.2-u.2*v.1)];congr 1;ring


private theorem large_primitive_square_triangle_has_ordered_offset_form (m : ℕ) (hm : 2 ≤ m) (a b c : ℤ×ℤ)
    (ba : a∈int_box_two m) (bb : b∈int_box_two m) (bc : c∈int_box_two m)
    (prim : davenport_triangle_weight a b c=1) (W : ℤ)
    (area : davenport_det a b+davenport_det b c+davenport_det c a=W) (big : 4*(m:ℤ)^2-2*m < W) :
    ∃ e f : ℤ,∃ tr : Bool,∃ s t : ℤ,(e=1 ∨ e= -1) ∧ (f=1 ∨ f= -1) ∧
      1 ≤ s ∧ s ≤ t ∧ s <  m ∧ s*t=4*(m:ℤ)^2-W ∧ 3 ≤ s+t ∧
      swap_triangle_order (swap_square_map e f tr a) (swap_square_map e f tr b) (swap_square_map e f tr c)
        (m,m) (-(m:ℤ),(m:ℤ)-s) ((m:ℤ)-t,-(m:ℤ)) := by
  have mh : (2:ℤ) ≤ m := by exact_mod_cast hm
  have wp : 0 < W := by nlinarith only [big,mul_nonneg (show (0:ℤ) ≤ m by omega) (show (0:ℤ) ≤ m-1 by omega)]
  have expr : (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)=W := by dsimp [davenport_det] at area;linear_combination area
  have bs : 2*m ≤ 4*m^2 := by nlinarith
  have high : 4*m^2-2*m < ((b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)).natAbs := by
    apply (Nat.cast_lt (α:=ℤ)).mp
    rw [Int.natCast_natAbs,expr,abs_of_pos wp,Nat.cast_sub bs];push_cast;omega
  obtain ⟨_,corner⟩ := integer_box_near_max_triangle_boundary_corner m (by omega) a b c ba bb bc high
  have box (v : ℤ×ℤ) (mem : v∈int_box_two m) : |v.1| ≤ (m:ℤ) ∧ |v.2| ≤ (m:ℤ) := by
    simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at mem;exact ⟨abs_le.mpr mem.1,abs_le.mpr mem.2⟩
  let A : ℤ×ℤ := (m,m)
  have make (x y z : ℤ×ℤ) (yc : |y.1| ≤ (m:ℤ) ∧ |y.2| ≤ m) (zc : |z.1| ≤ (m:ℤ) ∧ |z.2| ≤ m)
      (xc : |x.1|=(m:ℤ) ∧ |x.2|=m)
      (ar : (y.1-x.1)*(z.2-x.2)-(y.2-x.2)*(z.1-x.1)=W) :
      ∃ e f : ℤ,∃ tr : Bool,∃ s t : ℤ,(e=1 ∨ e= -1) ∧ (f=1 ∨ f= -1) ∧
      0 ≤ s ∧ s ≤ t ∧ s*t=4*(m:ℤ)^2-W ∧
      swap_triangle_order (swap_square_map e f tr x) (swap_square_map e f tr y) (swap_square_map e f tr z)
        A (-(m:ℤ),(m:ℤ)-s) ((m:ℤ)-t,-(m:ℤ)) := by
    have sign (v : ℤ) (h : |v|=(m:ℤ)) : ∃ e : ℤ,(e=1 ∨ e= -1) ∧ e*v=m := by
      rcases le_or_gt 0 v with p|n
      · exact ⟨1,Or.inl rfl,by simpa [abs_of_nonneg p] using h⟩
      · exact ⟨-1,Or.inr rfl,by simpa [abs_of_neg n] using h⟩
    obtain ⟨e,he,ex⟩ := sign _ xc.1
    obtain ⟨f,hf,fy⟩ := sign _ xc.2
    let T := swap_square_map e f false
    have tx : T x=A := Prod.ext ex fy
    have bounds (v : ℤ×ℤ) (h : |v.1| ≤ (m:ℤ) ∧ |v.2| ≤ m) : |(T v).1| ≤ (m:ℤ) ∧ |(T v).2| ≤ m := by
      rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> simpa [T,swap_square_map] using h
    have lhs : ((T y).1-m)*((T z).2-m)-((T y).2-m)*((T z).1-m)=(e*f)*W := by
      change (e*y.1-m)*(f*z.2-m)-(f*y.2-m)*(e*z.1-m)=_
      calc
        _ = (e*y.1-e*x.1)*(f*z.2-f*x.2)-(f*y.2-f*x.2)*(e*z.1-e*x.1) := by rw [ex,fy]
        _ = _ := by linear_combination (e*f)*ar
    have take (y z : ℤ×ℤ) (yy : |(T y).1| ≤ (m:ℤ) ∧ |(T y).2| ≤ m) (zz : |(T z).1| ≤ (m:ℤ) ∧ |(T z).2| ≤ m)
        (ar' : ((T y).1-m)*((T z).2-m)-((T y).2-m)*((T z).1-m)=W) :
        ∃ tr : Bool,∃ s t : ℤ,0 ≤ s ∧ s ≤ t ∧ s*t=4*(m:ℤ)^2-W ∧
          (swap_square_map e f tr x=A ∧
          ((swap_square_map e f tr y=(-(m:ℤ),(m:ℤ)-s) ∧ swap_square_map e f tr z=((m:ℤ)-t,-(m:ℤ))) ∨
           (swap_square_map e f tr z=(-(m:ℤ),(m:ℤ)-s) ∧ swap_square_map e f tr y=((m:ℤ)-t,-(m:ℤ))))) := by
      obtain ⟨px,py,sp,tp,prod⟩ := swap_positive_corner_sides m mh _ _ yy zz W big ar'
      let s := (m:ℤ)-(T y).2
      let t := (m:ℤ)-(T z).1
      by_cases order : s ≤ t
      · exact ⟨false,s,t,sp,order,prod,tx,Or.inl ⟨Prod.ext px (by dsimp [s,T,swap_square_map];omega),
          Prod.ext (by dsimp [t,T,swap_square_map];omega) py⟩⟩
      · refine ⟨true,t,s,tp,by omega,by dsimp [s,t];rwa [mul_comm],Prod.ext fy ex,Or.inr ⟨?_,?_⟩⟩
        · exact Prod.ext py (by dsimp [t,T,swap_square_map];omega)
        · exact Prod.ext (by dsimp [s,T,swap_square_map];omega) px
    have ef : e*f=1 ∨ e*f= -1 := by rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> decide
    rcases ef with eq|eq
    · obtain ⟨tr,s,t,sp,st,prod,xx,o⟩ := take y z (bounds y yc) (bounds z zc) (by rw [lhs,eq,one_mul])
      exact ⟨e,f,tr,s,t,he,hf,sp,st,prod,by rcases o with h|h; exact Or.inl ⟨xx,h⟩; exact Or.inr (Or.inl ⟨xx,h.2,h.1⟩)⟩
    · obtain ⟨tr,s,t,sp,st,prod,xx,o⟩ := take z y (bounds z zc) (bounds y yc) (by rw [eq,neg_one_mul] at lhs;linear_combination -lhs)
      exact ⟨e,f,tr,s,t,he,hf,sp,st,prod,by rcases o with h|h; exact Or.inr (Or.inl ⟨xx,h.2,h.1⟩); exact Or.inl ⟨xx,h⟩⟩
  have shape : ∃ e f : ℤ,∃ tr : Bool,∃ s t : ℤ,(e=1 ∨ e= -1) ∧ (f=1 ∨ f= -1) ∧
      0 ≤ s ∧ s ≤ t ∧ s*t=4*(m:ℤ)^2-W ∧
      swap_triangle_order (swap_square_map e f tr a) (swap_square_map e f tr b) (swap_square_map e f tr c)
        A (-(m:ℤ),(m:ℤ)-s) ((m:ℤ)-t,-(m:ℤ)) := by
    rcases corner with h|h|h
    · exact make a b c (box b bb) (box c bc) h expr
    · obtain ⟨e,f,tr,s,t,he,hf,hs,st,eq,ord⟩ := make b c a (box c bc) (box a ba) h (by linear_combination expr)
      exact ⟨e,f,tr,s,t,he,hf,hs,st,eq,by rcases ord with h|h|h|h|h|h <;> rcases h with ⟨x,y,z⟩ <;> simp [swap_triangle_order,x,y,z]⟩
    · obtain ⟨e,f,tr,s,t,he,hf,hs,st,eq,ord⟩ := make c a b (box a ba) (box b bb) h (by linear_combination expr)
      exact ⟨e,f,tr,s,t,he,hf,hs,st,eq,by rcases ord with h|h|h|h|h|h <;> rcases h with ⟨x,y,z⟩ <;> simp [swap_triangle_order,x,y,z]⟩
  obtain ⟨e,f,tr,s,t,he,hf,hs,st,eq,ord⟩ := shape
  have common (d : ℕ) (dv : ∀ x ∈ ({A,(-(m:ℤ),(m:ℤ)-s),((m:ℤ)-t,-(m:ℤ))}:Finset (ℤ×ℤ)),
      ∀ y ∈ ({A,(-(m:ℤ),(m:ℤ)-s),((m:ℤ)-t,-(m:ℤ))}:Finset (ℤ×ℤ)),(d:ℤ) ∣ davenport_det x y) : d=1 := by
    let T := swap_square_map e f tr
    have mem : T a ∈ ({A,(-(m:ℤ),(m:ℤ)-s),((m:ℤ)-t,-(m:ℤ))}:Finset (ℤ×ℤ)) ∧
        T b ∈ ({A,(-(m:ℤ),(m:ℤ)-s),((m:ℤ)-t,-(m:ℤ))}:Finset (ℤ×ℤ)) ∧
        T c ∈ ({A,(-(m:ℤ),(m:ℤ)-s),((m:ℤ)-t,-(m:ℤ))}:Finset (ℤ×ℤ)) := by
      dsimp only [T];simp only [Finset.mem_insert,Finset.mem_singleton];rcases ord with h|h|h|h|h|h <;> rcases h with ⟨x,y,z⟩ <;> simp [x,y,z]
    have lift (x y : ℤ×ℤ) (h : (d:ℤ) ∣ davenport_det (T x) (T y)) : (d:ℤ) ∣ davenport_det x y := by
      apply (dvd_abs _ _).mp
      rw [←swap_square_map_abs_det e f tr he hf x y]
      exact (dvd_abs _ _).mpr h
    exact Nat.dvd_one.mp (davenport_triangle_primitive_of_weight_one a b c prim d
      (lift a b (dv _ mem.1 _ mem.2.1)) (lift b c (dv _ mem.2.1 _ mem.2.2)) (lift c a (dv _ mem.2.2 _ mem.1)))
  have sp : 1 ≤ s := by
    by_contra! no
    have z : s=0 := by omega
    have one := common m (by
      intro x hx y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
      rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
        dsimp [A,davenport_det] <;> (try simp only [z,sub_zero]) <;>
        first | exact ⟨0,by ring1⟩ | exact ⟨2*(m:ℤ),by ring1⟩ | exact ⟨-2*(m:ℤ),by ring1⟩ |
          exact ⟨t-2*(m:ℤ),by ring1⟩ | exact ⟨2*(m:ℤ)-t,by ring1⟩ | exact ⟨t,by ring1⟩ | exact ⟨-t,by ring1⟩)
    omega
  have sm : s <  m := by
    by_contra! no
    have sq := mul_le_mul no (no.trans st) (show (0:ℤ) ≤ m by omega) (by omega : 0 ≤ s)
    nlinarith only [big,eq,sq,mul_nonneg (show (0:ℤ) ≤ m by omega) (show (0:ℤ) ≤ m-2 by omega)]
  have summ : 3 ≤ s+t := by
    by_contra! no
    have se : s=1 := by omega
    have te : t=1 := by omega
    let d := 2*m-1
    have de : (d:ℤ)=2*(m:ℤ)-1 := by dsimp [d];rw [Nat.cast_sub (by omega)];push_cast;ring
    have one := common d (by
      intro x hx y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
      rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
        dsimp [A,davenport_det] <;> (try simp only [se,te,de]) <;>
        first | exact ⟨0,by ring1⟩ | exact ⟨1,by ring1⟩ | exact ⟨-1,by ring1⟩ |
          exact ⟨(m:ℤ),by ring1⟩ | exact ⟨-(m:ℤ),by ring1⟩)
    dsimp [d] at one;omega
  exact ⟨e,f,tr,s,t,he,hf,sp,st,sm,eq,summ,ord⟩

private theorem primitive_near_square_triangle_has_at_most_one_in_box_pair_sum
    (m : ℕ) (hm : 2 ≤ m) (a b c : ℤ×ℤ)
    (ba : a ∈ int_box_two m) (bb : b ∈ int_box_two m) (bc : c ∈ int_box_two m)
    (prim : davenport_triangle_weight a b c=1)
    (large : 4*(m:ℤ)^2-2*m < davenport_det a b+davenport_det b c+davenport_det c a)
    (v w : ℤ×ℤ) (bv : v ∈ int_box_two m) (bw : w ∈ int_box_two m)
    (pv : v=a+b ∨ v=b+c ∨ v=c+a) (pw : w=a+b ∨ w=b+c ∨ w=c+a) : v=w := by
  obtain ⟨e,f,tr,s,t,he,hf,hs,st,sm,_,_,ord⟩ := large_primitive_square_triangle_has_ordered_offset_form
    m hm a b c ba bb bc prim _ rfl large
  let T := swap_square_map e f tr
  let A : ℤ×ℤ := (m,m)
  let B : ℤ×ℤ := (-(m:ℤ),(m:ℤ)-s)
  let C : ℤ×ℤ := ((m:ℤ)-t,-(m:ℤ))
  change swap_triangle_order (T a) (T b) (T c) A B C at ord
  have inj : Function.Injective T := by
    intro x y eq
    have h := congrArg Prod.fst eq
    have k := congrArg Prod.snd eq
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> cases tr <;>
      apply Prod.ext <;> simp [T,swap_square_map] at h k ⊢ <;> omega
  have add (x y : ℤ×ℤ) : T (x+y)=T x+T y := by
    cases tr <;> apply Prod.ext <;> simp [T,swap_square_map,mul_add]
  have inside (z : ℤ×ℤ) (hz : z ∈ int_box_two m) : T z ∈ int_box_two m := by
    simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at hz ⊢
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> cases tr <;>
      simp [T,swap_square_map] <;> omega
  have ne : t ≠ m := by
    intro eq
    have first : (m:ℤ) ∣ (T a).1 ∧ (m:ℤ) ∣ (T b).1 ∧ (m:ℤ) ∣ (T c).1 := by
      rcases ord with h|h|h|h|h|h <;> rcases h with ⟨x,y,z⟩ <;> simp [A,B,C,x,y,z,eq]
    have lift (x y : ℤ×ℤ) (xx : (m:ℤ) ∣ (T x).1) (yy : (m:ℤ) ∣ (T y).1) : (m:ℤ) ∣ davenport_det x y := by
      have dv : (m:ℤ) ∣ davenport_det (T x) (T y) :=
        dvd_sub (dvd_mul_of_dvd_left xx _) (dvd_mul_of_dvd_right yy _)
      apply (dvd_abs _ _).mp
      rw [← swap_square_map_abs_det e f tr he hf x y]
      exact (dvd_abs _ _).mpr dv
    have one := davenport_triangle_primitive_of_weight_one a b c prim m
      (lift a b first.1 first.2.1) (lift b c first.2.1 first.2.2) (lift c a first.2.2 first.1)
    have eqone := Nat.dvd_one.mp one
    omega
  have candidates (z : ℤ×ℤ) (h : z=a+b ∨ z=b+c ∨ z=c+a) :
      T z=A+B ∨ T z=B+C ∨ T z=C+A := by
    rcases h with rfl|rfl|rfl <;> rw [add] <;>
      rcases ord with h|h|h|h|h|h <;> rcases h with ⟨i,j,k⟩ <;>
      simp [i,j,k,add_comm]
  have onlyOne (z : ℤ×ℤ) (box : z ∈ int_box_two m)
      (p : z=A+B ∨ z=B+C ∨ z=C+A) : z=if t < m then B+C else C+A := by
    simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at box
    rcases p with rfl|rfl|rfl <;> split <;> first | rfl |
      (dsimp [A,B,C] at box; omega)
  exact inj ((onlyOne _ (inside v bv) (candidates v pv)).trans (onlyOne _ (inside w bw) (candidates w pw)).symm)

open Multiset

private theorem sum_fin_remove_two {n : ℕ} (a b : Fin n) (ne : a ≠ b) (g : Fin n → ℤ) :
    (∑ i,g i) = g a+g b+∑ i ∈ (Finset.univ.erase a).erase b,g i := by
  have e := Finset.sum_erase_add Finset.univ g (Finset.mem_univ a)
  have f := Finset.sum_erase_add (Finset.univ.erase a) g (show b ∈ Finset.univ.erase a by simp [ne.symm])
  omega


private theorem fin_multiset_count_dot {n : ℕ} (V : Multiset (Fin n)) (f : Fin n → ℤ) :
    (∑ i,(V.count i:ℤ)*f i)=(V.map f).sum := by
  classical
  induction V using Multiset.induction_on with
  | empty => simp
  | cons k V ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    rw [←ih]
    simp only [Multiset.count_cons,Nat.cast_add,add_mul,Finset.sum_add_distrib]
    simp [eq_comm,add_comm]


private theorem fin_multiset_expansion_count {n : ℕ} (s : Finset (Fin n)) (c : Fin n → ℕ) (k : Fin n) :
    (∑ i ∈ s,Multiset.replicate (c i) i).count k = if k ∈ s then c k else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s nv ih =>
    rw [Finset.sum_insert nv,Multiset.count_add,Multiset.count_replicate,ih]
    by_cases e : v=k
    · subst v;simp [nv]
    · simp [e,Ne.symm e]


private theorem five_positive_removable_pair_three_loss
    (m : ℕ) (hm : 2 ≤ m) (P : Fin 5 → ℤ×ℤ) (inj : Function.Injective P)
    (box : ∀ i,P i∈int_box_two m) (c : Fin 5 → ℕ) (pos : ∀ i,0 < c i)
    (nz : ∀ i,P i ≠ 0) (zero : (fun i => (c i:ℤ)) ∈ planar_five_integral_kernel P)
    (a b : Fin 5) (ab : a ≠ b) (dp : 0 < davenport_det (P a) (P b)) (L : ℤ)
    (len : ∑ i,(c i:ℤ)=L) (near : 4*(m:ℤ)^2-2*m ≤ L)
    (gap : ∀ y ∈ planar_five_integral_kernel P,(∀ i,i ≠ a → i ≠ b → 0 ≤ y i ∧ y i ≤ c i) →
      (∑ i,y i) ≤ 0 ∨ L ≤ ∑ i,y i) :
    L+3 ≤ ((4*m^2-nat_least_prime_not_dvd m:ℕ):ℤ) := by
  classical
  let S := (Finset.univ.erase a).erase b
  let I := ∑ i ∈ S,Multiset.replicate (c i) i
  let O := I.map P
  have memS (i : Fin 5) : i ∈ S ↔ i ≠ a ∧ i ≠ b := by simp [S,and_comm]
  have ci (k : Fin 5) : I.count k=if k∈S then c k else 0 := fin_multiset_expansion_count S c k
  let lift (u v : ℤ) (V : Multiset (Fin 5)) (i : Fin 5) : ℤ :=
    if i=a then u else if i=b then v else V.count i
  have dot (u v : ℤ) (V : Multiset (Fin 5)) (le : V ≤ I) (f : Fin 5 → ℤ) :
      (∑ i,lift u v V i*f i)=u*f a+v*f b+(V.map f).sum := by
    have za : V.count a=0 := Nat.le_zero.mp ((Multiset.count_le_of_le a le).trans (by rw [ci,if_neg (by simp [memS])]))
    have zb : V.count b=0 := Nat.le_zero.mp ((Multiset.count_le_of_le b le).trans (by rw [ci,if_neg (by simp [memS])]))
    rw [←fin_multiset_count_dot, sum_fin_remove_two a b ab (fun i => lift u v V i*f i),
      sum_fin_remove_two a b ab (fun i => (V.count i:ℤ)*f i),za,zb]
    simp only [lift,if_pos rfl,if_neg ab.symm,Nat.cast_zero,zero_mul,add_zero,zero_add]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨ia,ib⟩ := (memS i).mp hi
    simp [lift,ia,ib]
  have forms (u v : ℤ) (V : Multiset (Fin 5)) (le : V ≤ I) :
      (∑ i,lift u v V i*(P i).1)=u*(P a).1+v*(P b).1+(V.map P).sum.1 ∧
      (∑ i,lift u v V i*(P i).2)=u*(P a).2+v*(P b).2+(V.map P).sum.2 ∧
      (∑ i,lift u v V i)=u+v+(V.map P).card := by
    have sx : ((V.map P).map (AddMonoidHom.fst ℤ ℤ)).sum=(V.map P).sum.1 := (map_multiset_sum ..).symm
    have sy : ((V.map P).map (AddMonoidHom.snd ℤ ℤ)).sum=(V.map P).sum.2 := (map_multiset_sum ..).symm
    rw [Multiset.map_map] at sx sy
    refine ⟨(dot u v V le (fun i => (P i).1)).trans (congrArg (_+·) sx),
      (dot u v V le (fun i => (P i).2)).trans (congrArg (_+·) sy),?_⟩
    simpa using dot u v V le (fun _ => (1:ℤ))
  have orig : lift (c a) (c b) I=(fun i => (c i:ℤ)) := by
    funext i
    by_cases ia : i=a
    · subst i;simp [lift]
    by_cases ib : i=b
    · subst i;simp [lift,ia]
    simp [lift,ia,ib,ci,(memS i).mpr ⟨ia,ib⟩]
  obtain ⟨fx,fy,fl⟩ := forms (c a) (c b) I le_rfl
  rw [orig] at fx fy fl
  obtain ⟨zx,zy⟩ := zero
  have memb (i : Fin 5) : i ∈ I ↔ i ∈ S := by
    rw [←Multiset.count_pos,ci];by_cases yes : i ∈ S <;> simp [yes,pos]
  have mp (i : Fin 5) (si : i∈S) : P i ∈ O := mem_map_of_mem _ ((memb i).mpr si)
  have cardS : S.card=3 := by dsimp [S];rw [Finset.card_erase_of_mem (by simp [Ne.symm ab]),Finset.card_erase_of_mem (Finset.mem_univ a)];decide
  have mo (q) (qo : q∈O) : ∃ i∈S,P i=q := by
    obtain ⟨i,hi,e⟩ := mem_map.mp qo;exact ⟨i,(memb i).mp hi,e⟩
  have existsOther (q) (qo : q∈O) : ∃ z∈O,z ≠ q := by
    obtain ⟨i,si,rfl⟩ := mo q qo
    have card := Finset.card_erase_of_mem si
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (S.erase i).card by omega)
    obtain ⟨ji,js⟩ := Finset.mem_erase.mp hj
    exact ⟨P j,mp j js,inj.ne ji⟩
  have ogap : ∀ U ≤ O,∀ u v : ℤ,u*(P a).1+v*(P b).1+U.sum.1=0 →
      u*(P a).2+v*(P b).2+U.sum.2=0 → 0 < u+v+U.card → L ≤ u+v+U.card := by
    intro U hu u v xx yy pp
    obtain ⟨V,le,rfl⟩ := submultiset_lifts_through_map P I U hu
    obtain ⟨dx,dy,dl⟩ := forms u v V le
    have ker : lift u v V ∈ planar_five_integral_kernel P := ⟨dx.trans xx,dy.trans yy⟩
    have sel := gap (lift u v V) ker (by
      intro i ia ib
      have hi := Multiset.count_le_of_le i le
      rw [ci,if_pos ((memS i).mpr ⟨ia,ib⟩)] at hi
      simp [lift,ia,ib,hi])
    rw [dl] at sel
    omega
  obtain ⟨p,po,pr,d2,d3,u,v,k,rep,cu,cv,ck,pc,mixed⟩ :=
    planar_near_signed_gap_implies_retained_triangle_coarsening m hm (P a) (P b) (box a) (box b) O
      (fun q h => by obtain ⟨i,_,rfl⟩ := mo _ h;exact box i)
      (fun q h => by obtain ⟨i,hi,rfl⟩ := mo _ h;obtain ⟨ia,ib⟩ := (memS _).mp hi;exact ⟨inj.ne ia,inj.ne ib,nz i⟩)
      existsOther _ rfl dp (c a) (c b) L (fx.symm.trans zx) (fy.symm.trans zy) (fl.symm.trans len) ogap near

  let cost:=fun z => (u z:ℤ)+v z+k z-1
  have loss (z) (mem : z∈O) : 0 ≤ cost z := by
    by_cases e : z=p
    · simp [cost,e,pc.1,pc.2.1,pc.2.2]
    · have h:=(mixed z mem e).1;dsimp [cost];omega
  have lossPos (z) (mem : z∈O) (ne : z≠p) : 1 ≤ cost z := by
    have h:=(mixed z mem ne).1;dsimp [cost];omega
  have sum (R : Multiset (ℤ×ℤ)) :
      (R.map cost).sum=((R.map u).sum:ℤ)+((R.map v).sum:ℤ)+((R.map k).sum:ℤ)-R.card := by
    induction R using Multiset.induction_on with
    | empty => simp
    | cons z R ih => simp only [map_cons,sum_cons,card_cons,Nat.cast_add,Nat.cast_one,cost] at *;omega
  let W:=davenport_det (P a) (P b)+davenport_det (P b) p+davenport_det p (P a)
  have rel : L+(O.map cost).sum=W := by
    have hL : L=(c a:ℤ)+(c b:ℤ)+O.card := len.symm.trans fl
    rw [sum];dsimp [W];rw [←cu,←cv,←ck,hL];ring
  have maxW : W ≤ ((4*m^2-nat_least_prime_not_dvd m:ℕ):ℤ) := by
    have cap:=primitive_signed_box_triangle_bound m hm (P a) (P b) p (box a) (box b)
      (by obtain ⟨i,_,rfl⟩:=mo _ po;exact box i) pr
    have eq : davenport_det (P b-P a) (p-P a)=W := by dsimp [W,davenport_det];ring
    change (davenport_det (P b-P a) (p-P a)).natAbs ≤ _ at cap
    rw [eq] at cap
    have up : (W.natAbs:ℤ) ≤ ((4*m^2-nat_least_prime_not_dvd m:ℕ):ℤ) := by exact_mod_cast cap
    rw [Int.natCast_natAbs] at up;exact (le_abs_self _).trans up
  obtain ⟨i,si,rfl⟩:=mo p po
  have c3:=Finset.card_erase_of_mem si
  obtain ⟨j,z,jz,eq⟩:=Finset.card_eq_two.mp (show (S.erase i).card=2 by omega)
  have jm:=Finset.mem_erase.mp (eq ▸ Finset.mem_insert_self j {z} : j∈S.erase i)
  have zm:=Finset.mem_erase.mp (eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z) : z∈S.erase i)
  have jo:=mp j jm.2;have zo:=mp z zm.2
  obtain ⟨R,jR⟩:=exists_cons_of_mem jo
  have zr : P z∈R := by have t:=zo;rw [jR,mem_cons] at t;exact t.resolve_left (inj.ne jz.symm)
  obtain ⟨V,zV⟩:=exists_cons_of_mem zr
  have part : O=P j ::ₘ P z ::ₘ V := jR.trans (congrArg (fun r => P j ::ₘ r) zV)
  have cheap : 0 ≤ (V.map cost).sum := Multiset.sum_nonneg (by
    intro v hv;obtain ⟨r,rr,rfl⟩:=mem_map.mp hv
    exact loss r (part ▸ mem_cons_of_mem (mem_cons_of_mem rr)))
  have s1:=lossPos _ jo (inj.ne jm.1)
  have s2:=lossPos _ zo (inj.ne zm.1)
  have totalLoss : L+cost (P j)+cost (P z)+(V.map cost).sum=W := by
    rw [part,map_cons,sum_cons,map_cons,sum_cons] at rel;omega
  by_contra! bad
  have bj : cost (P j)=1 := by omega
  have bz : cost (P z)=1 := by omega
  have high : 4*(m:ℤ)^2-2*m < W := by omega
  have two (t : Fin 5) (mem : P t∈O) (ne : t≠i) (sz : cost (P t)=1) :
      P t=P a+P b ∨ P t=P b+P i ∨ P t=P i+P a := by
    have m:=(mixed (P t) mem (inj.ne ne)).2
    obtain ⟨ex,ey⟩:=rep _ mem
    have su : u (P t)+v (P t)+k (P t)=2 := by dsimp [cost] at sz;omega
    rcases m with m|m|m
    · have h1 : u (P t)=1 := by omega
      have h2 : v (P t)=1 := by omega
      have h3 : k (P t)=0 := by omega
      left;exact Prod.ext (by simpa [h1,h2,h3] using ex) (by simpa [h1,h2,h3] using ey)
    · have h1 : u (P t)=0 := by omega
      have h2 : v (P t)=1 := by omega
      have h3 : k (P t)=1 := by omega
      right;left;exact Prod.ext (by simpa [h1,h2,h3] using ex) (by simpa [h1,h2,h3] using ey)
    · have h1 : u (P t)=1 := by omega
      have h2 : v (P t)=0 := by omega
      have h3 : k (P t)=1 := by omega
      right;right;exact Prod.ext (by simpa [h1,h2,h3,add_comm] using ex) (by simpa [h1,h2,h3,add_comm] using ey)
  exact inj.ne jz (primitive_near_square_triangle_has_at_most_one_in_box_pair_sum m hm _ _ _ (box a) (box b)
    (box i) pr high _ _ (box j) (box z) (two j jo jm.1 bj) (two z zo zm.1 bz))

private theorem planar_five_near_extremal_atoms_lose_three_terms
    (m : ℕ) (hm : 2 ≤ m) (P : Fin 5 → ℤ × ℤ) (x : Fin 5 → ℤ)
    (hp : Function.Injective P) (hx : ∀ i, 0 < x i)
    (hbox : ∀ i, P i ∈ int_box_two m)
    (hrank : ∃ i j, davenport_det (P i) (P j) ≠ 0)
    (h1 : (∑ i, x i*(P i).1)=0) (h2 : (∑ i,x i*(P i).2)=0)
    (hmin : ∀ y : Fin 5 → ℤ, (∀ i,0≤y i) → (∀ i,y i≤x i) →
      (∑ i,y i*(P i).1)=0 → (∑ i,y i*(P i).2)=0 → y=0 ∨ y=x)
    (hlen : 4*(m:ℤ)^2-2*m ≤ ∑ i,x i) :
    (∑ i,x i)+3 ≤ ((4*m^2-nat_least_prime_not_dvd m:ℕ):ℤ) := by
  classical
  let c (i : Fin 5) := (x i).toNat
  have nat (i) : (c i:ℤ)=x i := Int.toNat_of_nonneg (hx i).le
  have cp (i) : 0 < c i := by have e := nat i;have h := hx i;omega
  have zero : (fun i => (c i:ℤ)) ∈ planar_five_integral_kernel P := by
    constructor <;> simp only [nat] <;> assumption
  have min : ∀ y ∈ planar_five_integral_kernel P,(∀ i,0 ≤ y i ∧ y i ≤ c i) → y=0 ∨ y=(fun i => (c i:ℤ)) := by
    intro y yy le
    simpa only [nat] using hmin y (fun i => (le i).1) (fun i => (nat i) ▸ (le i).2) yy.1 yy.2
  let L : ℤ := ∑ i,x i
  have len : ∑ i,(c i:ℤ)=L := by simp only [nat,L]
  have big : 2*(m:ℤ) < L := by
    change 4*(m:ℤ)^2-2*m ≤ L at hlen
    nlinarith only [hlen,mul_pos (show (0:ℤ) <  m by omega) (show (0:ℤ) <  m-1 by omega)]
  have nz (i) : P i ≠ 0 := by
    intro z
    let y (j : Fin 5) : ℤ := if j=i then 1 else 0
    have bounds (j) : 0 ≤ y j ∧ y j ≤ x j := by have pos := hx j;dsimp [y];split <;> omega
    have cases := hmin y (fun j => (bounds j).1) (fun j => (bounds j).2)
      (by simp [y,ite_mul,z]) (by simp [y,ite_mul,z])
    rcases cases with e|e
    · have h := congrFun e i;simp [y] at h
    · obtain ⟨j,ji⟩ := exists_ne i
      have h := congrFun e j;simp [y,ji] at h;have := hx j;omega
  obtain ⟨r,s,rank⟩ := hrank
  let w : Fin 5 → ℤ := fun _ => 1
  have point (i) : -(m:ℤ) ≤ (P i).1 ∧ (P i).1 ≤ m ∧ -(m:ℤ) ≤ (P i).2 ∧ (P i).2 ≤ m := by
    have h := hbox i
    simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at h
    exact ⟨h.1.1,h.1.2,h.2⟩
  have parallel (a b : Fin 5) (ab : a ≠ b) (z : davenport_det (P a) (P b) = 0) :
      ∃ u v : ℤ,u*(P a).1+v*(P b).1 = 0 ∧ u*(P a).2+v*(P b).2 = 0 ∧ 0  <  u*w a+v*w b ∧ u*w a+v*w b  <  L := by
    have h := big
    have decideSign (u v : ℤ) (xx : u*(P a).1+v*(P b).1 = 0) (yy : u*(P a).2+v*(P b).2 = 0)
        (ne : u+v ≠ 0) (lo : -(2*(m:ℤ)) ≤ u+v) (hi : u+v ≤ 2*(m:ℤ)) :
        ∃ u v : ℤ,u*(P a).1+v*(P b).1 = 0 ∧ u*(P a).2+v*(P b).2 = 0 ∧ 0  <  u*w a+v*w b ∧ u*w a+v*w b  <  L := by
      rcases lt_or_gt_of_ne ne with n|p
      · exact ⟨-u,-v,by linear_combination -xx,by linear_combination -yy,by simp [w];omega,by simp [w];omega⟩
      · exact ⟨u,v,xx,yy,by simpa [w] using p,by simp [w];omega⟩
    obtain ⟨ax,bx,ay,by'⟩ := point a
    obtain ⟨cx,dx,cy,dy⟩ := point b
    dsimp [davenport_det] at z
    by_cases eq : (P a).1 = (P b).1
    · have neq : (P a).2 ≠ (P b).2 := fun he => ab (hp (Prod.ext eq he))
      exact decideSign (P b).2 (-(P a).2) (by linear_combination z) (by ring) (by omega) (by omega) (by omega)
    · exact decideSign (P b).1 (-(P a).1) (by ring) (by linear_combination -z) (by omega) (by omega) (by omega)
  let gap (a b : Fin 5) := ∀ y ∈ planar_five_integral_kernel P,(∀ i,i ≠ a → i ≠ b → 0 ≤ y i ∧ y i ≤ c i) →
      (∑ i,y i) ≤ 0 ∨ L ≤ ∑ i,y i
  obtain ⟨a,b,ab,sel⟩ := five_point_atom_has_two_removable_coordinate_intervals P r s rank (fun i => (c i:ℤ))
    (fun i => by exact_mod_cast cp i) zero min w L (by simp [w,len]) (by omega)
  have rule : gap a b := by intro y yy le;simpa [w] using sel y yy le
  have nonzero : davenport_det (P a) (P b) ≠ 0 := by
    intro zz
    obtain ⟨u,v,xx,yy,pos,lt⟩ := parallel a b ab zz
    let y (i : Fin 5) := (if i=a then u else 0)+(if i=b then v else 0)
    have dot (f : Fin 5 → ℤ) : (∑ i,y i*f i)=u*f a+v*f b := by simp [y,add_mul,Finset.sum_add_distrib,ite_mul]
    have h := rule y ⟨(dot _).trans xx,(dot _).trans yy⟩ (by intro i ia ib;simp [y,ia,ib])
    have value : (∑ i,y i)=u+v := by simpa using dot (fun _ => 1)
    rw [value] at h;dsimp [w] at pos lt;omega
  have run (a b : Fin 5) (diff : a ≠ b) (dp : 0 < davenport_det (P a) (P b)) (g : gap a b) :=
    five_positive_removable_pair_three_loss m hm P hp hbox c cp nz zero a b diff dp L len hlen g
  rcases lt_or_gt_of_ne nonzero with neg|pos
  · exact run b a ab.symm (by dsimp [davenport_det] at neg ⊢;linarith)
      (fun y yy le => rule y yy (fun j ja jb => le j jb ja))
  · exact run a b ab pos rule

open scoped BigOperators

set_option maxHeartbeats 1000000

private theorem f5_qsmall (m : ℕ) (hm : 3 ≤ m) : nat_least_prime_not_dvd m ≤ m-1 := by
  obtain ⟨p,prime,div⟩:=Nat.exists_prime_and_dvd (show m-1≠1 by omega)
  have lo:=Nat.le_of_dvd (show 0 < m-1 by omega) div
  have nor : ¬p∣m := by
    intro h
    have one:=Nat.dvd_sub h div
    have eq : m-(m-1)=1 := by omega
    exact prime.one_lt.ne' (Nat.dvd_one.mp (eq ▸ one))
  exact (Nat.sInf_le (show p∈{r : ℕ|r.Prime ∧ ¬r∣m} from ⟨prime,nor⟩)).trans lo

theorem davenport_box_five_support_exact (m : ℕ) (hm : 2 ≤ m) :
    IsGreatest {n : ℕ | ∃ s : Multiset (ℤ×ℤ),multiset_is_minimal_zero_sum s ∧
      (∀ p∈s,p∈int_box_two m) ∧ s.toFinset.card=5 ∧ s.card=n}
      (4*m^2-nat_least_prime_not_dvd m-3) := by
  classical
  refine ⟨davenport_box_five_support_three_below m hm,?_⟩
  rintro n ⟨s,min,box,supp,rfl⟩
  by_cases small : m=2
  · subst m;simpa [nat_least_prime_not_dvd_two] using radius_two_square_maximum_and_five_site_gap.2.2 s box min supp
  have q:=f5_qsmall m (by omega)
  have base : 2*m ≤ 4*m^2 := by nlinarith
  have qq : nat_least_prime_not_dvd m ≤ 4*m^2 := by omega
  by_contra! high
  have near : 4*(m:ℤ)^2-2*m ≤ s.card := by
    have n : 4*m^2-2*m ≤ s.card := by omega
    have z : ((4*m^2-2*m:ℕ):ℤ) ≤ s.card := by exact_mod_cast n
    rw [Nat.cast_sub base] at z;push_cast at z;exact z
  by_cases line : ∀ u∈s,∀ v∈s,u.1*v.2-u.2*v.1=0
  · have h:=davenport_box_rank_one_minimal_zero_sum_bound m (by omega) s min box line
    have cap : 2*m+3 ≤ 4*m^2-nat_least_prime_not_dvd m := by
      have h : 4*m+3 ≤ 4*m^2 := by nlinarith
      omega
    omega
  push_neg at line
  obtain ⟨u,hu,v,hv,d⟩:=line
  let e : Fin 5 ≃ s.toFinset := (Finset.equivFinOfCardEq supp).symm
  let P : Fin 5 → ℤ×ℤ := fun i => (e i).val
  let c : Fin 5 → ℕ := fun i => s.count (P i)
  have mem (i) : P i∈s := mem_toFinset.mp (e i).property
  have orig : s=∑ i,replicate (c i) (P i) := by
    conv_lhs => rw [←Multiset.toFinset_sum_count_nsmul_eq s]
    rw [←Finset.sum_coe_sort]
    simpa only [Multiset.nsmul_singleton,c,P] using (e.sum_comp (fun p : s.toFinset => s.count p.val • ({p.val}:Multiset (ℤ×ℤ)))).symm
  obtain ⟨xx,yy,mi⟩:=planar_integer_counts_of_minimal_multiset P c s min orig
  let r:=e.symm ⟨u,mem_toFinset.mpr hu⟩;let t:=e.symm ⟨v,mem_toFinset.mpr hv⟩
  have rank : davenport_det (P r) (P t)≠0 := by simpa [P,r,t,davenport_det] using d
  have sz : ∑ i,c i=s.card := by conv_rhs => rw [orig];simp
  have cz : ∑ i,(c i:ℤ)=s.card := by exact_mod_cast sz
  have bound:=planar_five_near_extremal_atoms_lose_three_terms m hm P (fun i => (c i:ℤ))
    (Subtype.val_injective.comp e.injective) (fun i => by exact_mod_cast (Multiset.count_pos.mpr (mem i)))
    (fun i => box _ (mem i)) ⟨r,t,rank⟩ xx yy mi (cz ▸ near)
  rw [cz] at bound
  have n : s.card+3 ≤ 4*m^2-nat_least_prime_not_dvd m := by exact_mod_cast bound
  omega
