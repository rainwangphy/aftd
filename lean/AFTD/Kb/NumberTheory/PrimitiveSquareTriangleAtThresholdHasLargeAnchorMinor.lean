import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntegerBoxNearMaxTriangleBoundaryCorner
import AFTD.Kb.NumberTheory.DavenportTrianglePrimitiveOfWeightOne
import AFTD.Kb.NumberTheory.DavenportTriangleWeight
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.Tcs.C
import AFTD.Kb.GameTheoryEconomics.Strict
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# primitive_square_triangle_at_threshold_has_large_anchor_minor

Topic: elementary_number_theory   Node: e2d7c4c043bb

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1.

At doubled area exactly 4m²−2m, each positive oriented anchor minor of a primitive square triangle is strictly greater than m.
-/

set_option maxHeartbeats 1800000

set_option maxRecDepth 12000

private theorem nocorner_at_threshold (m : ℕ) (hm : 2 ≤ m) (a b c : ℤ×ℤ)
    (pr : davenport_triangle_weight a b c=1)
    (area : davenport_det b c+davenport_det c a+davenport_det a b=4*(m:ℤ)^2-2*m)
    (z : ℤ×ℤ) (mem : z=a ∨ z=b ∨ z=c) : ¬ (|z.1|=(m:ℤ) ∧ |z.2|=(m:ℤ)) := by
  rintro ⟨x,y⟩
  have d1 (v : ℤ) (hv : |v|=(m:ℤ)) : (m:ℤ) ∣ v := by
    rcases le_or_gt 0 v with pos|neg
    · rw [abs_of_nonneg pos] at hv;rw [hv]
    · rw [abs_of_neg neg] at hv;exact ⟨-1,by linarith⟩
  have left (w : ℤ×ℤ) : (m:ℤ) ∣ davenport_det z w :=
    dvd_sub (dvd_mul_of_dvd_left (d1 _ x) _) (dvd_mul_of_dvd_left (d1 _ y) _)
  have right (w : ℤ×ℤ) : (m:ℤ) ∣ davenport_det w z :=
    dvd_sub (dvd_mul_of_dvd_right (d1 _ y) _) (dvd_mul_of_dvd_right (d1 _ x) _)
  have tot : (m:ℤ) ∣ davenport_det b c+davenport_det c a+davenport_det a b := by rw [area];exact ⟨4*m-2,by ring⟩
  have all : (m:ℤ) ∣ davenport_det a b ∧ (m:ℤ) ∣ davenport_det b c ∧ (m:ℤ) ∣ davenport_det c a := by
    rcases mem with rfl|rfl|rfl
    · refine ⟨left b,?_,right c⟩
      obtain ⟨k,hk⟩ := dvd_sub (dvd_sub tot (left b)) (right c)
      exact ⟨k,by linear_combination hk⟩
    · refine ⟨right a,left c,?_⟩
      obtain ⟨k,hk⟩ := dvd_sub (dvd_sub tot (right a)) (left c)
      exact ⟨k,by linear_combination hk⟩
    · refine ⟨?_,right b,left a⟩
      obtain ⟨k,hk⟩ := dvd_sub (dvd_sub tot (right b)) (left a)
      exact ⟨k,by linear_combination hk⟩
  have one := Nat.dvd_one.mp (davenport_triangle_primitive_of_weight_one a b c pr m all.1 all.2.1 all.2.2)
  omega

private theorem almost_antipodal_clipped_square_minor (m : ℤ) (hm : 2 ≤ m) (a b : ℤ×ℤ)
    (ax : |a.1| ≤ m) (ay : |a.2| ≤ m) (bx : |b.1| ≤ m) (by' : |b.2| ≤ m)
    (ca : ¬(|a.1|=m ∧ |a.2|=m)) (cb : ¬(|b.1|=m ∧ |b.2|=m))
    (diff : 4*m-2 ≤ |b.1-a.1| + |b.2-a.2|) :
    davenport_det a b=0 ∨ |davenport_det a b|=2*m-1 := by
  have solve (x y u v : ℤ) (xx : |x| ≤ m) (yy : |y| ≤ m) (uu : |u| ≤ m) (vv : |v| ≤ m)
      (nc : ¬(|x|=m ∧ |y|=m)) (nd : ¬(|u|=m ∧ |v|=m)) (far : 4*m-2 ≤ u-x+(v-y)) :
      x*v-y*u=0 ∨ |x*v-y*u|=2*m-1 := by
    have vi := abs_le.mp vv;have ui := abs_le.mp uu
    have xi := abs_le.mp xx;have yi := abs_le.mp yy
    have sum : u+v ≤ 2*m-1 := by
      by_contra! wrong
      have p : u=m ∧ v=m := by omega
      exact nd (by rw [p.1,p.2,abs_of_nonneg (by omega : 0 ≤ m)];exact ⟨rfl,rfl⟩)
    have low : -2*m+1 ≤ x+y := by
      by_contra! wrong
      have p : x= -m ∧ y= -m := by omega
      exact nc (by rw [p.1,p.2,abs_neg,abs_of_nonneg (by omega : 0 ≤ m)];exact ⟨rfl,rfl⟩)
    have first : (x= -m ∧ y=1-m) ∨ (x=1-m ∧ y= -m) := by omega
    have second : (u=m ∧ v=m-1) ∨ (u=m-1 ∧ v=m) := by omega
    have vals : x*v-y*u=0 ∨ x*v-y*u=2*m-1 ∨ x*v-y*u= -(2*m-1) := by
      rcases first with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases second with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        first | left;ring1 | right;left;ring1 | right;right;ring1
    rcases vals with h|h|h
    · exact Or.inl h
    · right;rw [h,abs_of_nonneg (by omega)]
    · right;rw [h,abs_neg,abs_of_nonneg (by omega)]
  have orient (v : ℤ) : ∃ e : ℤ,(e=1 ∨ e= -1) ∧ e*v=|v| := by
    rcases le_or_gt 0 v with l|l
    · exact ⟨1,Or.inl rfl,by simp [abs_of_nonneg l]⟩
    · exact ⟨-1,Or.inr rfl,by simp [abs_of_neg l]⟩
  obtain ⟨e,he,ex⟩ := orient (b.1-a.1)
  obtain ⟨f,hf,fy⟩ := orient (b.2-a.2)
  rw [←ex,←fy] at diff
  have result := solve (e*a.1) (f*a.2) (e*b.1) (f*b.2)
  rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;>
    simp only [one_mul,neg_one_mul,abs_neg] at result diff <;>
    have h := result ax ay bx by' ca cb (by linarith only [diff]) <;>
    rcases h with eq|eq <;> first
    | left;dsimp [davenport_det];linear_combination eq
    | left;dsimp [davenport_det];linear_combination -eq
    | right;simpa [davenport_det,neg_mul,mul_neg,sub_eq_add_neg,add_comm] using eq
    | right;rw [←abs_neg (davenport_det a b)];simpa [davenport_det,neg_mul,mul_neg,sub_eq_add_neg,add_comm] using eq

theorem primitive_square_triangle_at_threshold_has_large_anchor_minor (m : ℕ) (hm : 2 ≤ m) (a b p : ℤ×ℤ)
    (ba : a∈int_box_two m) (bb : b∈int_box_two m) (bp : p∈int_box_two m)
    (pr : davenport_triangle_weight a b p=1) (dp : 0 < davenport_det a b)
    (area : davenport_det b p+davenport_det p a+davenport_det a b=4*(m:ℤ)^2-2*m) :
    (m:ℤ) < davenport_det a b := by
  by_contra! small
  have bx (z : ℤ×ℤ) (hz : z∈int_box_two m) : |z.1| ≤ (m:ℤ) ∧ |z.2| ≤ (m:ℤ) := by
    simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at hz
    exact ⟨abs_le.mpr hz.1,abs_le.mpr hz.2⟩
  have nc := nocorner_at_threshold m hm a b p pr area
  let u := b.1-a.1
  let v := b.2-a.2
  have aa := bx a ba;have ab := bx b bb;have ap := bx p bp
  have ac := nc a (Or.inl rfl);have bc := nc b (Or.inr (Or.inl rfl));have pc := nc p (Or.inr (Or.inr rfl))
  have eq : 4*(m:ℤ)^2-2*m = davenport_det a b+u*p.2-v*p.1 := by dsimp [u,v,davenport_det] at *;linear_combination -area
  have dx : |u| ≤ 2*(m:ℤ) := (abs_sub ..).trans (by linarith only [aa.1,ab.1])
  have dy : |v| ≤ 2*(m:ℤ) := (abs_sub ..).trans (by linarith only [aa.2,ab.2])
  have est : 4*(m:ℤ)^2-2*m ≤ davenport_det a b+|u| * |p.2| + |v| * |p.1| := by
    have x := le_abs_self (u*p.2);have y := neg_le_abs (v*p.1);rw [abs_mul] at x y;linarith only [eq,x,y]
  have xc := mul_le_mul_of_nonneg_left ap.2 (abs_nonneg u)
  have yc := mul_le_mul_of_nonneg_left ap.1 (abs_nonneg v)
  have mh : (2:ℤ) ≤ m := by exact_mod_cast hm
  have uv : 0 < |u| ∧ 0 < |v| := by
    have stiff := mul_nonneg (show (0:ℤ) ≤ m-2 by omega) (show (0:ℤ) ≤ m by omega)
    have dx' := mul_le_mul_of_nonneg_right dx (show (0:ℤ) ≤ m by omega)
    have dy' := mul_le_mul_of_nonneg_right dy (show (0:ℤ) ≤ m by omega)
    constructor <;> by_contra! trivial <;> nlinarith only [xc,yc,est,small,dx',dy',stiff,
      mul_nonpos_of_nonpos_of_nonneg trivial (show (0:ℤ) ≤ m by omega),mh]
  have strict : 4*(m:ℤ)^2-2*m  <  davenport_det a b+(|u| + |v|)*m := by
    by_cases c : |p.2|=(m:ℤ)
    · have t : |p.1| < (m:ℤ) := lt_of_le_of_ne ap.1 (fun e => pc ⟨e,c⟩)
      have z := mul_lt_mul_of_pos_left t uv.2;nlinarith only [z,xc,est]
    · have z := mul_lt_mul_of_pos_left (lt_of_le_of_ne ap.2 c) uv.1;nlinarith only [z,yc,est]
  have far : 4*(m:ℤ)-2 ≤ |u| + |v| := by
    by_contra! no
    have e := mul_le_mul_of_nonneg_right (show |u| + |v| ≤ 4*(m:ℤ)-3 by omega) (show (0:ℤ) ≤ m by omega)
    nlinarith only [e,small,strict]
  rcases almost_antipodal_clipped_square_minor m mh a b aa.1 aa.2 ab.1 ab.2 ac bc far with z|z
  · omega
  · rw [abs_of_pos dp] at z;omega
