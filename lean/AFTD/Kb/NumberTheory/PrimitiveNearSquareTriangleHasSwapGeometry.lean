import AFTD.Prelude
import AFTD.Kb.NumberTheory.SquareSwapRep
import AFTD.Kb.NumberTheory.NearCornerTriangleSquareSubsum
import AFTD.Kb.NumberTheory.IntegerBoxNearMaxTriangleBoundaryCorner
import AFTD.Kb.NumberTheory.DavenportTrianglePrimitiveOfWeightOne
import AFTD.Kb.NumberTheory.DavenportTriangleWeight
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.M
import AFTD.Kb.GameTheoryEconomics.Strict

/-!
# primitive_near_square_triangle_has_swap_geometry

Topic: elementary_number_theory   Node: f50dd13ae7f0

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1.

A primitive square triangle of signed area W strictly above 4m²−2m has bounded block representatives and the uniform swap budget relative to any ordered pair of its vertices, with the stated smaller deficit at radius two.
-/

set_option maxHeartbeats 1800000

set_option maxRecDepth 12000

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

private theorem near_corner_cofactor_swap_budget (m s t H : ℤ)
    (hm : 3 ≤ m) (hs : 1 ≤ s) (order : s ≤ t) (hprod : s*t < 2*m)
    (sum : 3 ≤ s+t) (h : H ≤ 2*m-s*t) (hp : 0 ≤ H) :
    let R := m*(s+t)-s*t
    let S := m*(2*m-t)
    let D := m*(2*m-s)
    m ≤ R ∧ H+1 < R ∧ (2*H ≤ R ∨ (s=1 ∧ t=2)) ∧
    m ≤ S ∧ H+1 < S ∧ 2*H ≤ S ∧ m ≤ D ∧ H+1 < D ∧ 2*H ≤ D := by
  dsimp
  have tp : 1 ≤ t := by omega
  have stb : t ≤ s*t := by nlinarith only [mul_nonneg (show 0 ≤ s-1 by omega) (show 0 ≤ t by omega)]
  have rn : m+H ≤ m*(s+t)-s*t := by
    nlinarith only [h,mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ s+t-3 by omega)]
  have sc : m ≤ m*(2*m-t) := by
    nlinarith only [mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ 2*m-t-1 by omega)]
  have dc : m*(2*m-t) ≤ m*(2*m-s) := by
    nlinarith only [mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ t-s by omega)]
  have sh : 2*H ≤ m*(2*m-t) := by
    nlinarith only [h,mul_nonneg (show 0 ≤ m-2 by omega) (show 0 ≤ 2*m-t by omega),
      mul_nonneg (show 0 ≤ s-1 by omega) (show 0 ≤ t by omega)]
  refine ⟨by omega,by omega,?_,sc,by omega,sh,by omega,by omega,by omega⟩
  by_cases ss : 4 ≤ s+t
  · left;nlinarith only [h,mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ s+t-4 by omega),mul_nonneg (by omega : 0 ≤ s) (by omega : 0 ≤ t)]
  · right;omega

private theorem small_corner_cofactor_outsider_costs_twice_its_slot (m u v k : ℤ)
    (hm : 3 ≤ m) (up : 0 ≤ u) (vp : 0 ≤ v) (kp : 1 ≤ k)
    (x : -m ≤ k*m-u*m+v*(m-2) ∧ k*m-u*m+v*(m-2) ≤ m)
    (y : -m ≤ k*m+u*(m-1)-v*m ∧ k*m+u*(m-1)-v*m ≤ m)
    (different : k ≠ 1 ∨ u ≠ 0 ∨ v ≠ 0) : 2*k ≤ k+u+v-1 := by
  by_cases one : k=1
  · subst k
    by_contra! small
    have cases : (u=0 ∧ v=1) ∨ (u=1 ∧ v=0) := by omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp at x y <;> omega
  · have charge : 2*m*(k-1) ≤ u+2*v := by nlinarith only [x.2,y.2]
    have prod := mul_nonneg (show 0 ≤ m-3 by omega) (show 0 ≤ k-1 by omega)
    nlinarith only [charge,prod,up,show 2 ≤ k by omega]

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

private def square_swap_geometry (m H : ℤ) (a b p : ℤ×ℤ) : Prop :=
  m ≤ |davenport_det a b| ∧ H < |davenport_det a b| ∧
  (∀ z : ℤ×ℤ, |z.1| ≤ m → |z.2| ≤ m → ∃ u v k : ℤ,
    (0 ≤ u ∧ u ≤ |davenport_det b p|) ∧ (0 ≤ v ∧ v ≤ |davenport_det p a|) ∧
    (0 ≤ k ∧ k ≤ |davenport_det a b|) ∧ square_swap_rep a b p z u v k) ∧
  (∃ j : ℤ,(j=1 ∨ j=2) ∧ 2*H ≤ j * |davenport_det a b| ∧
    ∀ z : ℤ×ℤ, |z.1| ≤ m → |z.2| ≤ m → z ≠ 0 → z ≠ p → ∀ u v k : ℤ,
      0 ≤ u → 0 ≤ v → 0 ≤ k → square_swap_rep a b p z u v k → j*k ≤ u+v+k-1)

private theorem swap_nontrivial_boundary_block (m : ℤ) (hm : 0 <  m) (a b p z : ℤ×ℤ)
    (bd : |p.1|=m ∨ |p.2|=m) (x : |z.1| ≤ m) (y : |z.2| ≤ m)
    (nz : z ≠ 0) (np : z ≠ p) (u v k : ℤ) (up : 0 ≤ u) (vp : 0 ≤ v) (kp : 0 ≤ k)
    (rep : square_swap_rep a b p z u v k) : k ≤ u+v+k-1 := by
  by_contra! fail
  have u0 : u=0 := by omega
  have v0 : v=0 := by omega
  obtain ⟨ex,ey⟩ := rep
  rw [u0,v0] at ex ey
  simp only [zero_mul,zero_add] at ex ey
  have bound (s t : ℤ) (e : s=k*t) (b : |s| ≤ m) (cut : |t|=m) : k ≤ 1 := by
    rw [e,abs_mul,abs_of_nonneg kp,cut] at b
    exact (mul_le_mul_iff_left₀ hm).mp (by simpa using b : k*m ≤ 1*m)
  have hi : k ≤ 1 := bd.elim (bound _ _ ex x) (bound _ _ ey y)
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · exact nz (Prod.ext (by simpa using ex) (by simpa using ey))
  · exact np (Prod.ext (by simpa using ex) (by simpa using ey))

private theorem swap_geometry_for_canonical_permutation (m s t H : ℤ) (hm : 2 ≤ m)
    (sp : 1 ≤ s) (st : s ≤ t) (sm : s <  m) (near : s*t < 2*m) (sum : 3 ≤ s+t)
    (hp : 0 ≤ H) (cap : H ≤ 2*m-s*t) (two : m=2 → H ≤ 1)
    (a b p : ℤ×ℤ)
    (prim : davenport_triangle_weight a b p=1)
    (order : swap_triangle_order a b p (m,m) (-m,m-s) (m-t,-m)) : square_swap_geometry m H a b p := by
  let A : ℤ×ℤ := (m,m)
  let B : ℤ×ℤ := (-m,m-s)
  let C : ℤ×ℤ := (m-t,-m)
  let R := m*(s+t)-s*t
  let S := m*(2*m-t)
  let D := m*(2*m-s)
  have tp : 1 ≤ t := by omega
  have stk : t ≤ s*t := by nlinarith only [mul_nonneg (show 0 ≤ s-1 by omega) (show 0 ≤ t by omega)]
  have ts : t < 2*m := by omega
  have ssum : s+t ≤ 2*m := by nlinarith only [near,mul_nonneg (show 0 ≤ s-1 by omega) (show 0 ≤ t-1 by omega)]
  have cof : m ≤ R ∧ H < R ∧ (2*H ≤ R ∨ (s=1 ∧ t=2)) ∧ m ≤ S ∧ H < S ∧ 2*H ≤ S ∧ m ≤ D ∧ H < D ∧ 2*H ≤ D := by
    by_cases m2 : m=2
    · subst m
      have small := two rfl
      have sn : s=1 := by omega
      rw [sn,one_mul] at near cap
      dsimp [R,S,D];rw [sn]
      interval_cases t <;> omega
    · obtain ⟨r,rh,rr,v,vh,vv,d,dh,dd⟩ := near_corner_cofactor_swap_budget m s t H (by omega) sp st near sum cap hp
      exact ⟨r,by omega,rr,v,by omega,vv,d,by omega,dd⟩
  have r := cof.1;have v := cof.2.2.2.1;have d := cof.2.2.2.2.2.2.1
  have detBC : davenport_det B C=R := by dsimp [A,B,C,R,davenport_det];ring
  have detCA : davenport_det C A=S := by dsimp [A,B,C,S,davenport_det];ring
  have detAB : davenport_det A B=D := by dsimp [A,B,C,D,davenport_det];ring
  have detCB : davenport_det C B= -R := by dsimp [A,B,C,R,davenport_det];ring
  have detAC : davenport_det A C= -S := by dsimp [A,B,C,S,davenport_det];ring
  have detBA : davenport_det B A= -D := by dsimp [A,B,C,D,davenport_det];ring
  change swap_triangle_order a b p A B C at order
  have base : davenport_triangle_weight A B C=1 := by
    unfold davenport_triangle_weight at prim ⊢
    rcases order with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      simpa only [detAB,detBC,detCA,detAC,detCB,detBA,Int.natAbs_neg,Nat.gcd_comm,Nat.gcd_left_comm,Nat.gcd_assoc] using prim
  have cover (z : ℤ×ℤ) (x : |z.1| ≤ m) (y : |z.2| ≤ m) :
      ∃ u v k : ℤ,(0 ≤ u ∧ u ≤ R) ∧ (0 ≤ v ∧ v ≤ S) ∧ (0 ≤ k ∧ k ≤ D) ∧ square_swap_rep A B C z u v k := by
    obtain ⟨u,v,k,uu,vv,kk,xx,yy⟩ := primitive_corner_triangle_covers_square_by_subsums m s t hm sp sm tp ssum near z
      ⟨(abs_le.mp x).1,(abs_le.mp x).2,(abs_le.mp y).1,(abs_le.mp y).2⟩ A B C rfl rfl rfl base
    rw [detBC] at uu;rw [detCA] at vv;rw [detAB] at kk
    exact ⟨u,v,k,uu,vv,kk,xx,yy⟩
  have normal (a b p : ℤ×ℤ) (bd : |p.1|=m ∨ |p.2|=m) (enough : 2*H ≤ |davenport_det a b|) :
      ∃ j : ℤ,(j=1 ∨ j=2) ∧ 2*H ≤ j * |davenport_det a b| ∧
        ∀ z : ℤ×ℤ, |z.1| ≤ m → |z.2| ≤ m → z ≠ 0 → z ≠ p → ∀ u v k : ℤ,
          0 ≤ u → 0 ≤ v → 0 ≤ k → square_swap_rep a b p z u v k → j*k ≤ u+v+k-1 := by
    refine ⟨1,Or.inl rfl,by simpa,?_⟩
    intro z x y nz np u v k up vp kp rep
    simpa using swap_nontrivial_boundary_block m (by omega) a b p z bd x y nz np u v k up vp kp rep
  have bdA : |A.1|=m ∨ |A.2|=m := Or.inl (show |m|=m by exact abs_of_nonneg (by omega))
  have bdB : |B.1|=m ∨ |B.2|=m := Or.inl (by dsimp [B];rw [abs_neg,abs_of_nonneg (by omega)])
  have bdC : |C.1|=m ∨ |C.2|=m := Or.inr (by dsimp [C];rw [abs_neg,abs_of_nonneg (by omega)])
  have exceptional (a b : ℤ×ℤ) (ordered : (a=B ∧ b=C) ∨ (a=C ∧ b=B)) (absD : |davenport_det a b|=R) :
      ∃ j : ℤ,(j=1 ∨ j=2) ∧ 2*H ≤ j * |davenport_det a b| ∧
        ∀ z : ℤ×ℤ, |z.1| ≤ m → |z.2| ≤ m → z ≠ 0 → z ≠ A → ∀ u v k : ℤ,
          0 ≤ u → 0 ≤ v → 0 ≤ k → square_swap_rep a b A z u v k → j*k ≤ u+v+k-1 := by
    by_cases easy : 2*H ≤ R
    · exact normal a b A bdA (by rwa [absD])
    have ⟨se,te⟩ := cof.2.2.1.resolve_left easy
    have h3 : 3 ≤ m := by
      by_contra! low
      have e : m=2 := by omega
      have h := two e
      omega
    refine ⟨2,Or.inr rfl,by rw [absD];have := cof.2.1;omega,?_⟩
    intro z xx yy nz np u v k up vp kp pair
    by_cases nul : k=0
    · have h := swap_nontrivial_boundary_block m (by omega) a b A z bdA xx yy nz np u v k up vp kp pair
      omega
    obtain ⟨ex,ey⟩ := pair
    have diff : k ≠ 1 ∨ u ≠ 0 ∨ v ≠ 0 := by
      by_contra! bad;exact np (Prod.ext (by simpa [bad.1,bad.2.1,bad.2.2] using ex) (by simpa [bad.1,bad.2.1,bad.2.2] using ey))
    rw [ex,abs_le] at xx;rw [ey,abs_le] at yy
    rcases ordered with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [A,B,C] at xx yy <;> simp only [se,te] at xx yy
    · have h := small_corner_cofactor_outsider_costs_twice_its_slot m u v k h3 up vp (by omega)
        (by constructor <;> nlinarith only [xx.1,xx.2]) (by constructor <;> nlinarith only [yy.1,yy.2]) diff
      omega
    · have h := small_corner_cofactor_outsider_costs_twice_its_slot m v u k h3 vp up (by omega)
        (by constructor <;> nlinarith only [xx.1,xx.2]) (by constructor <;> nlinarith only [yy.1,yy.2])
        (by rcases diff with h|h|h <;> tauto)
      omega
  rcases order with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩

  · unfold square_swap_geometry
    have hAB : |davenport_det A B|=D := by rw [detAB]; simp only [abs_neg,abs_of_nonneg (by omega : 0 ≤ D)]
    have hBC : |davenport_det B C|=R := by rw [detBC]; simp only [abs_neg,abs_of_nonneg (by omega : 0 ≤ R)]
    have hCA : |davenport_det C A|=S := by rw [detCA]; simp only [abs_neg,abs_of_nonneg (by omega : 0 ≤ S)]
    rw [hAB,hBC,hCA]
    refine ⟨cof.2.2.2.2.2.2.1,cof.2.2.2.2.2.2.2.1,?_,?_⟩
    · intro z xx yy
      obtain ⟨u,v,k,uu,vv,kk,ex,ey⟩ := cover z xx yy
      exact ⟨u,v,k,uu,vv,kk,by dsimp only [square_swap_rep];constructor <;> first | linarith only [ex] | linarith only [ey]⟩
    · simpa only [hAB] using normal A B C bdC (by rw [hAB];exact cof.2.2.2.2.2.2.2.2)

  · unfold square_swap_geometry
    have hAC : |davenport_det A C|=S := by rw [detAC]; simp only [abs_neg,abs_of_nonneg (by omega : 0 ≤ S)]
    have hCB : |davenport_det C B|=R := by rw [detCB]; simp only [abs_neg,abs_of_nonneg (by omega : 0 ≤ R)]
    have hBA : |davenport_det B A|=D := by rw [detBA]; simp only [abs_neg,abs_of_nonneg (by omega : 0 ≤ D)]
    rw [hAC,hCB,hBA]
    refine ⟨cof.2.2.2.1,cof.2.2.2.2.1,?_,?_⟩
    · intro z xx yy
      obtain ⟨u,v,k,uu,vv,kk,ex,ey⟩ := cover z xx yy
      exact ⟨u,k,v,uu,kk,vv,by dsimp only [square_swap_rep];constructor <;> first | linarith only [ex] | linarith only [ey]⟩
    · simpa only [hAC] using normal A C B bdB (by rw [hAC];exact cof.2.2.2.2.2.1)

  · unfold square_swap_geometry
    have hBA : |davenport_det B A|=D := by rw [detBA]; simp only [abs_neg,abs_of_nonneg (by omega : 0 ≤ D)]
    have hAC : |davenport_det A C|=S := by rw [detAC]; simp only [abs_neg,abs_of_nonneg (by omega : 0 ≤ S)]
    have hCB : |davenport_det C B|=R := by rw [detCB]; simp only [abs_neg,abs_of_nonneg (by omega : 0 ≤ R)]
    rw [hBA,hAC,hCB]
    refine ⟨cof.2.2.2.2.2.2.1,cof.2.2.2.2.2.2.2.1,?_,?_⟩
    · intro z xx yy
      obtain ⟨u,v,k,uu,vv,kk,ex,ey⟩ := cover z xx yy
      exact ⟨v,u,k,vv,uu,kk,by dsimp only [square_swap_rep];constructor <;> first | linarith only [ex] | linarith only [ey]⟩
    · simpa only [hBA] using normal B A C bdC (by rw [hBA];exact cof.2.2.2.2.2.2.2.2)

  · unfold square_swap_geometry
    have hBC : |davenport_det B C|=R := by rw [detBC]; simp only [abs_neg,abs_of_nonneg (by omega : 0 ≤ R)]
    have hCA : |davenport_det C A|=S := by rw [detCA]; simp only [abs_neg,abs_of_nonneg (by omega : 0 ≤ S)]
    have hAB : |davenport_det A B|=D := by rw [detAB]; simp only [abs_neg,abs_of_nonneg (by omega : 0 ≤ D)]
    rw [hBC,hCA,hAB]
    refine ⟨cof.1,cof.2.1,?_,?_⟩
    · intro z xx yy
      obtain ⟨u,v,k,uu,vv,kk,ex,ey⟩ := cover z xx yy
      exact ⟨v,k,u,vv,kk,uu,by dsimp only [square_swap_rep];constructor <;> first | linarith only [ex] | linarith only [ey]⟩
    · simpa only [hBC] using exceptional B C (Or.inl ⟨rfl,rfl⟩) hBC

  · unfold square_swap_geometry
    have hCA : |davenport_det C A|=S := by rw [detCA]; simp only [abs_neg,abs_of_nonneg (by omega : 0 ≤ S)]
    have hAB : |davenport_det A B|=D := by rw [detAB]; simp only [abs_neg,abs_of_nonneg (by omega : 0 ≤ D)]
    have hBC : |davenport_det B C|=R := by rw [detBC]; simp only [abs_neg,abs_of_nonneg (by omega : 0 ≤ R)]
    rw [hCA,hAB,hBC]
    refine ⟨cof.2.2.2.1,cof.2.2.2.2.1,?_,?_⟩
    · intro z xx yy
      obtain ⟨u,v,k,uu,vv,kk,ex,ey⟩ := cover z xx yy
      exact ⟨k,u,v,kk,uu,vv,by dsimp only [square_swap_rep];constructor <;> first | linarith only [ex] | linarith only [ey]⟩
    · simpa only [hCA] using normal C A B bdB (by rw [hCA];exact cof.2.2.2.2.2.1)

  · unfold square_swap_geometry
    have hCB : |davenport_det C B|=R := by rw [detCB]; simp only [abs_neg,abs_of_nonneg (by omega : 0 ≤ R)]
    have hBA : |davenport_det B A|=D := by rw [detBA]; simp only [abs_neg,abs_of_nonneg (by omega : 0 ≤ D)]
    have hAC : |davenport_det A C|=S := by rw [detAC]; simp only [abs_neg,abs_of_nonneg (by omega : 0 ≤ S)]
    rw [hCB,hBA,hAC]
    refine ⟨cof.1,cof.2.1,?_,?_⟩
    · intro z xx yy
      obtain ⟨u,v,k,uu,vv,kk,ex,ey⟩ := cover z xx yy
      exact ⟨k,v,u,kk,vv,uu,by dsimp only [square_swap_rep];constructor <;> first | linarith only [ex] | linarith only [ey]⟩
    · simpa only [hCB] using exceptional C B (Or.inr ⟨rfl,rfl⟩) hCB

private theorem square_swap_geometry_of_near_maximal_area
    (m : ℕ) (hm : 2 ≤ m) (a b p : ℤ×ℤ)
    (ba : a∈int_box_two m) (bb : b∈int_box_two m) (bp : p∈int_box_two m)
    (pr : davenport_triangle_weight a b p=1) (W L : ℤ)
    (area : davenport_det a b+davenport_det b p+davenport_det p a=W)
    (lw : L ≤ W) (near : 4*(m:ℤ)^2-2*m ≤ L) (strict : 4*(m:ℤ)^2-2*m < W)
    (two : m=2 → W-L ≤ 1) : square_swap_geometry m (W-L) a b p := by
  obtain ⟨e,f,tr,s,t,he,hf,sp,st,sm,prod,su,perm⟩ := large_primitive_square_triangle_has_ordered_offset_form
    m hm a b p ba bb bp pr W area strict
  let T := swap_square_map e f tr
  have absD (x y : ℤ×ℤ) : |davenport_det (T x) (T y)|=|davenport_det x y| := swap_square_map_abs_det e f tr he hf x y
  have natD (x y : ℤ×ℤ) : (davenport_det (T x) (T y)).natAbs=(davenport_det x y).natAbs := by
    exact_mod_cast (show ((davenport_det (T x) (T y)).natAbs:ℤ)=((davenport_det x y).natAbs:ℤ) by
      simp only [Int.natCast_natAbs];exact absD x y)
  have pt : davenport_triangle_weight (T a) (T b) (T p)=1 := by simpa only [davenport_triangle_weight,natD] using pr
  have target := swap_geometry_for_canonical_permutation m s t (W-L) (by exact_mod_cast hm) sp st sm
    (by omega) su (by omega) (by omega) (fun h => two (by exact_mod_cast h)) (T a) (T b) (T p) pt perm
  obtain ⟨md,hd,covers,j,j12,bound,charge⟩ := target
  rw [absD] at md hd bound
  have inj : Function.Injective T := by
    rintro ⟨x,y⟩ ⟨u,v⟩ eq
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> cases tr <;> simpa [T,swap_square_map,Prod.ext_iff,and_comm] using eq
  have N : T 0=0 := by cases tr <;> simp [T,swap_square_map]
  have box (z : ℤ×ℤ) (hx : |z.1| ≤ (m:ℤ)) (hy : |z.2| ≤ (m:ℤ)) : |(T z).1| ≤ (m:ℤ) ∧ |(T z).2| ≤ (m:ℤ) := by
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> cases tr <;> simp_all [T,swap_square_map]
  have rep (z : ℤ×ℤ) (u v k : ℤ) : square_swap_rep (T a) (T b) (T p) (T z) u v k ↔ square_swap_rep a b p z u v k := by
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> cases tr <;>
      dsimp [square_swap_rep,T,swap_square_map] <;> constructor <;> rintro ⟨x,y⟩ <;>
      constructor <;> first | linear_combination x | linear_combination -x | linear_combination y | linear_combination -y
  refine ⟨md,hd,?_,j,j12,bound,?_⟩
  · intro z hx hy
    obtain ⟨u,v,k,bu,bv,bk,r⟩ := covers (T z) (box z hx hy).1 (box z hx hy).2
    rw [absD] at bu bv bk
    exact ⟨u,v,k,bu,bv,bk,(rep z u v k).mp r⟩
  · intro z hx hy nz np u v k up vp kp r
    exact charge (T z) (box z hx hy).1 (box z hx hy).2 (fun eq => nz (inj (eq.trans N.symm))) (inj.ne np)
      u v k up vp kp ((rep z u v k).mpr r)

private theorem primitive_large_square_signed_triangle_has_positive_cofactors
    (m : ℕ) (hm : 2 ≤ m) (a b p : ℤ×ℤ) (ba : a∈int_box_two m) (bb : b∈int_box_two m) (bp : p∈int_box_two m)
    (pr : davenport_triangle_weight a b p=1) (W : ℤ) (area : davenport_det a b+davenport_det b p+davenport_det p a=W)
    (strict : 4*(m:ℤ)^2-2*m < W) : 0 < davenport_det b p ∧ 0 < davenport_det p a ∧ 0 < davenport_det a b := by
  obtain ⟨e,f,tr,s,t,he,hf,sp,st,sm,prod,summ,perm⟩ := large_primitive_square_triangle_has_ordered_offset_form
    m hm a b p ba bb bp pr W area strict
  let M : ℤ := m
  let A : ℤ×ℤ := (M,M)
  let B : ℤ×ℤ := (-M,M-s)
  let C : ℤ×ℤ := (M-t,-M)
  have mh : 2 ≤ M := by dsimp [M];exact_mod_cast hm
  change s*t=4*M^2-W at prod
  change 4*M^2-2*M < W at strict
  have ts : t < 2*M := by nlinarith only [strict,prod,mul_nonneg (by omega : 0 ≤ s-1) (by omega : 0 ≤ t)]
  have r : 0 < M*(s+t)-s*t := by nlinarith only [prod,strict,mul_nonneg (by omega : 0 ≤ M) (by omega : 0 ≤ s+t-2)]
  have ss : 0 < M*(2*M-t) := mul_pos (by omega) (by omega)
  have dd : 0 < M*(2*M-s) := mul_pos (by omega) (by omega)
  let T := swap_square_map e f tr
  change swap_triangle_order (T a) (T b) (T p) A B C at perm
  have dif (x y : ℤ×ℤ) : |davenport_det (T x) (T y)| = |davenport_det x y| := swap_square_map_abs_det e f tr he hf x y
  have vals : |davenport_det (T a) (T b)| + |davenport_det (T b) (T p)| + |davenport_det (T p) (T a)|=W ∧
      0 < |davenport_det (T a) (T b)| ∧ 0 < |davenport_det (T b) (T p)| ∧ 0 < |davenport_det (T p) (T a)| := by
    have d1 : davenport_det A B=M*(2*M-s) := by dsimp [A,B,davenport_det];ring
    have d2 : davenport_det B C=M*(s+t)-s*t := by dsimp [B,C,davenport_det];ring
    have d3 : davenport_det C A=M*(2*M-t) := by dsimp [C,A,davenport_det];ring
    have rev (x y : ℤ×ℤ) : |davenport_det y x|=|davenport_det x y| := by
      rw [show davenport_det y x= -davenport_det x y by dsimp [davenport_det];ring,abs_neg]
    rcases perm with ⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩ <;>
      rw [x,y,z] <;> simp only [rev A B,rev B C,rev C A,d1,d2,d3,abs_of_pos r,abs_of_pos dd,abs_of_pos ss] <;>
      exact ⟨by nlinarith only [prod],by omega,by omega,by omega⟩
  simp only [dif] at vals
  have aa := le_abs_self (davenport_det a b);have ab := le_abs_self (davenport_det b p);have ap := le_abs_self (davenport_det p a)
  omega

theorem primitive_near_square_triangle_has_swap_geometry
    (m : ℕ) (hm : 2 ≤ m) (a b p : ℤ×ℤ)
    (ba : a∈int_box_two m) (bb : b∈int_box_two m) (bp : p∈int_box_two m)
    (pr : davenport_triangle_weight a b p=1) (W L : ℤ)
    (area : davenport_det a b+davenport_det b p+davenport_det p a=W)
    (lw : L ≤ W) (near : 4*(m:ℤ)^2-2*m ≤ L) (strict : 4*(m:ℤ)^2-2*m < W)
    (two : m=2 → W-L ≤ 1) : 0 < davenport_det b p ∧ 0 < davenport_det p a ∧
    (m:ℤ) ≤ |davenport_det a b| ∧ W-L < |davenport_det a b| ∧
    (∀ z : ℤ×ℤ, |z.1| ≤ m → |z.2| ≤ m → ∃ u v k : ℤ,
      (0 ≤ u ∧ u ≤ |davenport_det b p|) ∧ (0 ≤ v ∧ v ≤ |davenport_det p a|) ∧
      (0 ≤ k ∧ k ≤ |davenport_det a b|) ∧ square_swap_rep a b p z u v k) ∧
    (∃ j : ℤ,(j=1 ∨ j=2) ∧ 2*(W-L) ≤ j * |davenport_det a b| ∧
      ∀ z : ℤ×ℤ, |z.1| ≤ m → |z.2| ≤ m → z ≠ 0 → z ≠ p → ∀ u v k : ℤ,
        0 ≤ u → 0 ≤ v → 0 ≤ k → square_swap_rep a b p z u v k → j*k ≤ u+v+k-1) := by
  obtain ⟨rp,sp,_⟩ := primitive_large_square_signed_triangle_has_positive_cofactors m hm a b p ba bb bp pr W area strict
  exact ⟨rp,sp,square_swap_geometry_of_near_maximal_area m hm a b p ba bb bp pr W L area lw near strict two⟩
