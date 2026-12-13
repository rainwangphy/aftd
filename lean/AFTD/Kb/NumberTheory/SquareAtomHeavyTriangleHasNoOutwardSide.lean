import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.SubmultisetLiftsThroughMap
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.G

/-!
# square_atom_heavy_triangle_has_no_outward_side

Topic: elementary_number_theory   Node: 3ec392a32e9b

Provenance: helper lemma. OP-197, arXiv:2610.16562, Theorem 1 and Conjecture 1. Concentration of minimal zero-sum sequences in the planar square.

Let m be a natural number and a,b,c distinct lattice vectors in the closed square of radius m about zero with det(a,b)>0. Suppose X,Y,Z copies respectively of these three sites together with a multiset O of h additional vectors of the square form a minimal zero-sum sequence of length at least 4m²−2m. The additional vectors may repeat any site. Assume 128(h+1)² ≤ m and 2X, 2Y, 2Z are each at least m. Then det(a,b)+det(b,c)+det(c,a)>0.
-/

open Multiset

open scoped BigOperators

set_option maxHeartbeats 2300000

set_option maxRecDepth 14000

namespace AftdMixed
private theorem near_diagonal_small_deficit (m u v w t : ℤ) (mp : 2≤ m)
    (up : 0≤u) (vp : 0≤v) (wp : 0≤w) (tp : 0≤t) (few : u+v+w+t≤3)
    (small : 0< |(m-u)*(-m+t)-(m-v)*(-m+w)|)
    (below : |(m-u)*(-m+t)-(m-v)*(-m+w)|< m) :
    u+v+w+t=3 ∧ m-1≤|(m-u)*(-m+t)-(m-v)*(-m+w)| := by
  have form : (m-u)*(-m+t)-(m-v)*(-m+w)=(t+u-w-v)*m+v*w-u*t := by ring
  rw [form] at small below ⊢
  have hu : u≤3 := by omega
  have hv : v≤3 := by omega
  have hw : w≤3 := by omega
  have ht : t≤3 := by omega
  clear form
  rcases le_total 0 ((t+u-w-v)*m+v*w-u*t) with sign|sign
  · rw [abs_of_nonneg sign] at small below ⊢
    interval_cases u <;> interval_cases v <;> interval_cases w <;> interval_cases t <;>
      norm_num at * <;> omega
  · rw [abs_of_nonpos sign] at small below ⊢
    interval_cases u <;> interval_cases v <;> interval_cases w <;> interval_cases t <;>
      norm_num at * <;> omega

private theorem square_pair_of_small_nonzero_determinant_misses_at_least_three_boundary_steps
    (m : ℤ) (mp : 2≤ m) (a b : ℤ×ℤ)
    (abox : |a.1|≤ m ∧ |a.2|≤ m) (bbox : |b.1|≤ m ∧ |b.2|≤ m)
    (D : ℤ) (dd : D=|davenport_det a b|) (pos : 0<D) (small : D< m)
    (S : ℤ) (span : S=|a.1-b.1|+|a.2-b.2|) :
    3≤4*m-S ∧ (4*m-S=3 → m-1≤D) := by
  obtain ⟨a1,a2⟩:=abox;obtain ⟨b1,b2⟩:=bbox
  rw [abs_le] at a1 a2 b1 b2
  have directed (x y z r : ℤ) (bx : -m≤x ∧ x≤ m) (by' : -m≤y ∧ y≤ m)
      (bz : -m≤z ∧ z≤ m) (br : -m≤r ∧ r≤ m) (xz : z≤x) (yr : r≤y)
      (det : D=|x*r-y*z|) (dif : S=(x-z)+(y-r)) : 3≤4*m-S ∧ (4*m-S=3 → m-1≤D) := by
    by_cases far : 4≤4*m-S
    · omega
    let u:=m-x;let v:=m-y;let w:=m+z;let t:=m+r
    have eq : (m-u)*(-m+t)-(m-v)*(-m+w)=x*r-y*z := by dsimp [u,v,w,t];ring
    have sum : u+v+w+t=4*m-S := by dsimp [u,v,w,t];omega
    have c:=near_diagonal_small_deficit m u v w t mp (by dsimp [u];omega) (by dsimp [v];omega)
      (by dsimp [w];omega) (by dsimp [t];omega) (by omega) (by rw [eq,←det];exact pos)
      (by rw [eq,←det];exact small)
    rw [eq,←det] at c
    omega
  change D=|a.1*b.2-a.2*b.1| at dd
  rcases le_total b.1 a.1 with ax|ax <;> rcases le_total b.2 a.2 with ay|ay
  · exact directed _ _ _ _ a1 a2 b1 b2 ax ay dd (by rw [span,abs_of_nonneg (by omega : 0≤a.1-b.1),abs_of_nonneg (by omega : 0≤a.2-b.2)])
  · apply directed a.1 (-a.2) b.1 (-b.2) a1 (by omega) b1 (by omega) ax (by omega)
    · rw [dd,show a.1*(-b.2)-(-a.2)*b.1= -(a.1*b.2-a.2*b.1) by ring,abs_neg]
    · rw [span,abs_of_nonneg (by omega : 0≤a.1-b.1),abs_of_nonpos (by omega : a.2-b.2≤0)];ring
  · apply directed (-a.1) a.2 (-b.1) b.2 (by omega) a2 (by omega) b2 (by omega) ay
    · rw [dd,show (-a.1)*b.2-a.2*(-b.1)= -(a.1*b.2-a.2*b.1) by ring,abs_neg]
    · rw [span,abs_of_nonpos (by omega : a.1-b.1≤0),abs_of_nonneg (by omega : 0≤a.2-b.2)];ring
  · apply directed (-a.1) (-a.2) (-b.1) (-b.2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [dd,show (-a.1)*(-b.2)-(-a.2)*(-b.1)=a.1*b.2-a.2*b.1 by ring]
    · rw [span,abs_of_nonpos (by omega : a.1-b.1≤0),abs_of_nonpos (by omega : a.2-b.2≤0)];ring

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


private def proper_multiset_subsums {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (T : Multiset G) : Finset G := T.powerset.toFinset.filter (fun U => U ≠ T) |>.image Multiset.sum

private theorem mem_proper_multiset_subsums {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (T : Multiset G) (v : G) : v ∈ proper_multiset_subsums T ↔ ∃ U < T,U.sum=v := by
  simp only [proper_multiset_subsums,Finset.mem_image,Finset.mem_filter,Multiset.mem_toFinset,
    Multiset.mem_powerset,lt_iff_le_and_ne]

private theorem atom_proper_subsums_card_superadditive {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S T : Multiset G) (hfree : ∀ U < S+T,U.sum=0 → U=0) :
    (proper_multiset_subsums S).card+(proper_multiset_subsums T).card ≤
      (proper_multiset_subsums (S+T)).card := by
  classical
  let A := proper_multiset_subsums S
  let B := (proper_multiset_subsums T).image (fun t => S.sum+t)
  have sub : A ∪ B ⊆ proper_multiset_subsums (S+T) := by
    intro z hz
    rcases Finset.mem_union.mp hz with a|b
    · obtain ⟨U,hU,eU⟩ := (mem_proper_multiset_subsums ..).mp a
      exact (mem_proper_multiset_subsums ..).mpr ⟨U,hU.trans_le (Multiset.le_add_right _ _),eU⟩
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp b
      obtain ⟨V,hV,rfl⟩ := (mem_proper_multiset_subsums ..).mp ht
      exact (mem_proper_multiset_subsums ..).mpr ⟨S+V,add_lt_add_right hV _,Multiset.sum_add ..⟩
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro z hz hb
    obtain ⟨U,hU,eU⟩ := (mem_proper_multiset_subsums ..).mp hz
    obtain ⟨t,ht,et⟩ := Finset.mem_image.mp hb
    obtain ⟨V,hV,ev⟩ := (mem_proper_multiset_subsums ..).mp ht
    let Q := S-U
    have part : Q+U=S := tsub_add_cancel_of_le hU.le
    have qs := congrArg Multiset.sum part
    rw [Multiset.sum_add] at qs
    have qz : (Q+V).sum=0 := by
      rw [Multiset.sum_add]
      apply add_left_cancel (a:=U.sum)
      calc
        _ = S.sum+V.sum := by rw [←qs]; abel
        _ = U.sum := by rw [ev]; exact et.trans eU.symm
        _ = U.sum+0 := (add_zero _).symm
    have qle : Q ≤ S := by rw [←part];exact Multiset.le_add_right _ _
    have qzero := hfree (Q+V) (add_lt_add_of_le_of_lt qle hV) qz
    have q0 : Q=0 := le_antisymm (by simpa only [qzero] using Multiset.le_add_right Q V) (Multiset.zero_le _)
    rw [q0,zero_add] at part
    exact hU.ne part
  have cardB : B.card=(proper_multiset_subsums T).card :=
    Finset.card_image_of_injective _ (fun _ _ e => add_left_cancel e)
  have H := Finset.card_le_card sub
  rwa [Finset.card_union_of_disjoint dis,cardB] at H

private theorem atom_proper_subsums_card_ge_length {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Multiset G) (hfree : ∀ U < S,U.sum=0 → U=0) : S.card ≤ (proper_multiset_subsums S).card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons a S ih =>
    have eq : a ::ₘ S = S+{a} := by rw [←Multiset.singleton_add,add_comm]
    rw [eq] at hfree ⊢
    have le : S ≤ S+{a} := Multiset.le_add_right _ _
    have old := ih (fun U h => hfree U (h.trans_le le))
    have mem : (0:G) ∈ proper_multiset_subsums {a} := (mem_proper_multiset_subsums ..).mpr
      ⟨0,lt_of_le_of_ne (Multiset.zero_le _) (by simp),by simp⟩
    have card := Finset.card_pos.mpr ⟨_,mem⟩
    have h := atom_proper_subsums_card_superadditive S {a} hfree
    simp only [Multiset.card_add,Multiset.card_singleton];omega


private theorem conc_box {m : ℕ} (z : ℤ×ℤ) (hz : z∈int_box_two m) :
    |z.1|≤(m:ℤ) ∧ |z.2|≤(m:ℤ) := by
  simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at hz
  exact ⟨abs_le.mpr hz.1,abs_le.mpr hz.2⟩

private theorem conc_sum {m : ℕ} (U : Multiset (ℤ×ℤ)) (inside : ∀ z∈U,z∈int_box_two m) :
    |U.sum.1|≤(m:ℤ)*U.card ∧ |U.sum.2|≤(m:ℤ)*U.card := by
  induction U using Multiset.induction_on with
  | empty => simp
  | cons z S ih =>
    obtain ⟨a,b⟩:=conc_box z (inside z (mem_cons_self ..))
    obtain ⟨x,y⟩:=ih (fun z hz => inside z (mem_cons_of_mem hz))
    have p:=(abs_add_le z.1 S.sum.1).trans (add_le_add a x)
    have q:=(abs_add_le z.2 S.sum.2).trans (add_le_add b y)
    rw [sum_cons,card_cons,Nat.cast_add,Nat.cast_one,Prod.fst_add,Prod.snd_add]
    constructor <;> linarith

end AftdMixed

namespace AftdMixed
private def cost (a b p : ℤ×ℤ) : ℤ := davenport_det b p + davenport_det p a
private def lift3 (a b c p : ℤ×ℤ) (x y z : ℤ) : Prop :=
  x*a.1+y*b.1+z*c.1+p.1=0 ∧ x*a.2+y*b.2+z*c.2+p.2=0
private def neutral (a b c p : ℤ×ℤ) : Prop := ∃ x y z : ℤ, lift3 a b c p x y z

private theorem cost_add (a b u v : ℤ×ℤ) : cost a b (u+v) = cost a b u + cost a b v := by
  simp only [cost,davenport_det,Prod.fst_add,Prod.snd_add]
  ring

private theorem det_bound {a b : ℤ×ℤ} {u v : ℤ}
    (ha : |a.1| ≤ u ∧ |a.2| ≤ u) (hb : |b.1| ≤ v ∧ |b.2| ≤ v) :
    |davenport_det a b| ≤ 2*u*v := by
  unfold davenport_det
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h:= (abs_nonneg _).trans ha.1
  have x:=mul_le_mul ha.1 hb.2 (abs_nonneg _) h
  have y:=mul_le_mul ha.2 hb.1 (abs_nonneg _) h
  linarith only [x,y]

private theorem balance {a b c p : ℤ×ℤ} {x y z : ℤ} (H : lift3 a b c p x y z) :
    cost a b p = davenport_det a b*(x+y+z) + (davenport_det c b + davenport_det a c - davenport_det a b)*z ∧
    davenport_det b p - davenport_det c p = davenport_det c b*(x+y+z) - (davenport_det c b + davenport_det a c - davenport_det a b)*x ∧
    davenport_det p a - davenport_det p c = davenport_det a c*(x+y+z) - (davenport_det c b + davenport_det a c - davenport_det a b)*y := by
  obtain ⟨hx,hy⟩:=H
  unfold cost davenport_det
  rw [show p.1= -(x*a.1+y*b.1+z*c.1) by omega,show p.2= -(x*a.2+y*b.2+z*c.2) by omega]
  exact ⟨by ring,by ring,by ring⟩

private theorem round {a b c p q : ℤ×ℤ} {X Y Z : ℤ} (full : lift3 a b c p X Y Z)
    (part : neutral a b c q) (pos : 0 < cost a b p) :
    ∃ x y z w : ℤ, lift3 a b c q x y z ∧ 0≤w ∧ w<cost a b p ∧
      cost a b p*x-cost a b q*X= -davenport_det p q-davenport_det c b*w ∧
      cost a b p*y-cost a b q*Y= davenport_det p q-davenport_det a c*w ∧
      cost a b p*z-cost a b q*Z= davenport_det a b*w := by
  obtain ⟨r,s,v,h⟩:=part
  let w0 := (X+Y+Z)*v-(r+s+v)*Z
  let k := w0 / cost a b p
  let x := r+davenport_det c b*k
  let y := s+davenport_det a c*k
  let z := v-davenport_det a b*k
  have h' : lift3 a b c q x y z := by
    obtain ⟨h1,h2⟩:=h
    dsimp [lift3,x,y,z,davenport_det]
    constructor
    · linear_combination h1
    · linear_combination h2
  have hw : (X+Y+Z)*z-(x+y+z)*Z=w0 % cost a b p := by
    calc
      _ = w0-cost a b p*k := by
        rw [(balance full).1]
        dsimp only [x,y,z,w0]
        ring
      _ = _ := by exact (Int.emod_def _ _).symm
  refine ⟨x,y,z,w0 % cost a b p,h',Int.emod_nonneg _ pos.ne',Int.emod_lt_of_pos _ pos,?_⟩
  rw [←hw]
  obtain ⟨p1,p2⟩:=full
  obtain ⟨q1,q2⟩:=h'
  unfold cost davenport_det
  rw [show p.1= -(X*a.1+Y*b.1+Z*c.1) by omega,show p.2= -(X*a.2+Y*b.2+Z*c.2) by omega,
      show q.1= -(x*a.1+y*b.1+z*c.1) by omega,show q.2= -(x*a.2+y*b.2+z*c.2) by omega]
  exact ⟨by ring,by ring,by ring⟩
end AftdMixed

namespace AftdMixed
private theorem small_minor {m h e L X Z u : ℤ} (mp : 0< m) (hp : 0≤h)
    (ell : 3*m^2 ≤ L) (xx : m≤2*X) (zz : m≤2*Z)
    (ep : 0≤e) (ed : e*Z ≤ 4*h*m^2) (bal : |u*L-e*X| ≤ 4*h*m^2) :
    m*|u| ≤ 6*h*X := by
  have xp : 0≤X := by omega
  have me : m*e ≤ 8*h*m^2 := by
    linarith only [ed,mul_le_mul_of_nonneg_left zz ep]
  have bn : |u| *L ≤ e*X+4*h*m^2 := by
    rw [← abs_of_nonneg (show 0≤L by nlinarith only [ell,sq_nonneg m])]
    rw [←abs_mul]
    have hn:=abs_sub_abs_le_abs_sub (u*L) (e*X)
    rw [abs_of_nonneg (mul_nonneg ep xp)] at hn
    linarith only [hn,bal]
  apply Int.le_of_mul_le_mul_left (a:=3*m^2) _ (by positivity)
  have lhs:=mul_le_mul_of_nonneg_left ell (abs_nonneg u)
  linarith only [mul_le_mul_of_nonneg_left (lhs.trans bn) mp.le,
    mul_le_mul_of_nonneg_right me xp,
    mul_le_mul_of_nonneg_right xx (show 0≤h*m^2 by positivity),
    show 0≤h*m^2*X by positivity]

private theorem bounded_error {m h D t X u w F x : ℤ} (mp : 0< m) (hp : 0≤h)
    (few : 128*h^2 ≤ m) (xx : m≤2*X) (dp : 0<D) (du : D ≤ 4*h*m^2)
    (wp : 0≤w) (wu : w<D) (ub : m*|u| ≤ 6*h*X) (fb : |F| ≤ 2*(m*h)*(m*h))
    (eq : D*x-t*X = F-u*w) (lo : m^2 ≤ 4*t) (hi : m^2 ≤ 4*(D-t)) :
    0≤x ∧ x≤X := by
  have xp : 0≤X := by omega
  have uw : |u*w| ≤ 24*h^2*m*X := by
    rw [abs_mul,abs_of_nonneg wp]
    linarith only [mul_le_mul_of_nonneg_left (wu.le.trans du) (abs_nonneg u),
      mul_le_mul_of_nonneg_right ub (show 0≤4*h*m by positivity)]
  have er : 4*|F-u*w| ≤ m^2*X := by
    linarith only [abs_sub F (u*w),fb,uw,
      mul_le_mul_of_nonneg_right xx (show 0≤h^2*m by positivity),
      mul_le_mul_of_nonneg_right few (show 0≤ m*X by positivity),
      show 0≤h^2*m*X by positivity]
  rw [←eq] at er
  constructor
  · apply Int.le_of_mul_le_mul_left (a:=D) _ dp
    linarith only [er,neg_le_abs (D*x-t*X),mul_le_mul_of_nonneg_right lo xp]
  · apply Int.le_of_mul_le_mul_left (a:=D) _ dp
    linarith only [er,le_abs_self (D*x-t*X),mul_le_mul_of_nonneg_right hi xp]

private theorem small_d {m h d L : ℤ} (mp : 0< m) (dp : 0<d)
    (ell : 3*m^2 ≤ L) (dl : d*L ≤ 4*h*m^2) : d≤2*h := by
  apply Int.le_of_mul_le_mul_right (a:=m^2) _ (by positivity)
  linarith only [dl,mul_le_mul_of_nonneg_left ell dp.le,show 0≤d*m^2 by positivity]
end AftdMixed

namespace AftdMixed
private theorem gap {a b c p q : ℤ×ℤ} {m h X Y Z : ℤ}
    (mp : 0< m) (hp : 0≤h) (few : 128*h^2 ≤ m)
    (ha : |a.1|≤ m ∧ |a.2|≤ m) (hb : |b.1|≤ m ∧ |b.2|≤ m) (hc : |c.1|≤ m ∧ |c.2|≤ m)
    (bp : |p.1|≤ m*h ∧ |p.2|≤ m*h) (bq : |q.1|≤ m*h ∧ |q.2|≤ m*h)
    (dp : 0<davenport_det a b) (far : davenport_det a b ≤ davenport_det c b + davenport_det a c)
    (ell : 3*m^2 ≤ X+Y+Z) (xx : m≤2*X) (yy : m≤2*Y) (zz : m≤2*Z)
    (full : lift3 a b c p X Y Z) (part : neutral a b c q)
    (lo : m^2 ≤ 4*cost a b q) (hi : m^2 ≤ 4*(cost a b p-cost a b q)) :
    ∃ x y z : ℤ, lift3 a b c q x y z ∧ 0≤x ∧ x≤X ∧ 0≤y ∧ y≤Y ∧ 0≤z ∧ z≤Z := by
  have pos : 0<cost a b p := by nlinarith only [lo,hi,mp]
  obtain ⟨x,y,z,w,hh,wp,wu,ex,ey,ez⟩:=round full part pos
  obtain ⟨bc,bx,by'⟩:=balance full
  have du : cost a b p ≤ 4*h*m^2 := by
    unfold cost
    linarith only [le_abs_self (davenport_det b p),det_bound hb bp,
      le_abs_self (davenport_det p a),det_bound bp ha]
  have ep:=sub_nonneg.mpr far
  have ineq := bc.symm.le.trans du
  have ec := (le_add_of_nonneg_left (mul_nonneg dp.le (show 0≤X+Y+Z by omega))).trans ineq
  have dc := (le_add_of_nonneg_right (mul_nonneg ep (show 0≤Z by omega))).trans ineq
  have dx:=small_minor (X:=X) (u:=davenport_det c b) mp hp ell xx zz ep ec (by
    rw [←bx]
    linarith only [abs_sub (davenport_det b p) (davenport_det c p),det_bound hb bp,det_bound hc bp])
  have dy:=small_minor (X:=Y) (u:=davenport_det a c) mp hp ell yy zz ep ec (by
    rw [←by']
    linarith only [abs_sub (davenport_det p a) (davenport_det p c),det_bound bp ha,det_bound bp hc])
  have dz : m * |(-davenport_det a b)| ≤ 6*h*Z := by
    rw [abs_neg,abs_of_pos dp]
    linarith only [mul_le_mul_of_nonneg_left (small_d mp dp ell dc) mp.le,
      mul_le_mul_of_nonneg_left zz hp,mul_nonneg hp mp.le]
  have ax:=bounded_error mp hp few xx pos du wp wu dx (F:= -davenport_det p q)
    (by rw [abs_neg];exact det_bound bp bq) ex lo hi
  have ay:=bounded_error mp hp few yy pos du wp wu dy (det_bound bp bq) ey lo hi
  have az:=bounded_error mp hp few zz pos du wp wu dz (F:=0) (x:=z) (by positivity)
    (by rw [ez];ring) lo hi
  exact ⟨x,y,z,hh,ax.1,ax.2,ay.1,ay.2,az⟩

private theorem extract {G : Type*} [AddCommGroup G] (O : Multiset (ℤ×ℤ))
    (a b : ℤ×ℤ) (phase : (ℤ×ℤ) → G) (M : ℤ)
    (zero : (O.map phase).sum=0) (pos : 3*M < 4*cost a b O.sum) (mp : 0<M)
    (nogap : ∀ U ≤ O,(U.map phase).sum=0 → M ≤ 4*cost a b U.sum →
       4*(cost a b O.sum-cost a b U.sum) < M) :
    ∃ U ≤ O, (U.map phase).sum=0 ∧ 4*(cost a b O.sum-cost a b U.sum) < M ∧
      ∀ V < U.map phase,V.sum=0 → V=0 := by
  classical
  let S := O.powerset.toFinset.filter (fun U => (U.map phase).sum=0 ∧ M ≤ 4*cost a b U.sum)
  have mem (U) : U ∈ S ↔ U ≤ O ∧ (U.map phase).sum=0 ∧ M ≤ 4*cost a b U.sum := by
    simp only [S,Finset.mem_filter,mem_toFinset,mem_powerset]
  obtain ⟨U,hm,minimal⟩ := S.exists_min_image Multiset.card ⟨O,(mem O).mpr ⟨le_rfl,zero,by omega⟩⟩
  obtain ⟨uo,uz,cp⟩ := (mem U).mp hm
  have big := nogap U uo uz cp
  refine ⟨U,uo,uz,big,?_⟩
  intro V lt z
  by_contra nonempty
  obtain ⟨W,wu,e⟩ := submultiset_lifts_through_map phase U V lt.le
  have wn : W ≠ 0 := by intro eq;rw [eq,map_zero] at e;exact nonempty e.symm
  have wz : (W.map phase).sum=0 := e ▸ z
  obtain ⟨R,eq⟩ := Multiset.le_iff_exists_add.mp wu
  have remain : R < U := eq ▸ lt_add_of_pos_left _ (lt_of_le_of_ne (zero_le _) wn.symm)
  have rz : (R.map phase).sum=0 := by simpa only [eq,map_add,sum_add,wz,zero_add] using uz
  by_cases wp : M ≤ 4*cost a b W.sum
  · have wm := minimal W ((mem W).mpr ⟨wu.trans uo,wz,wp⟩)
    have wc := card_lt_card lt
    rw [← e,card_map,card_map] at wc
    omega
  · have rp : M ≤ 4*cost a b R.sum := by rw [eq,sum_add,cost_add] at big;omega
    exact (card_lt_card remain).not_ge (minimal R ((mem R).mpr ⟨remain.le.trans uo,rz,rp⟩))
end AftdMixed

namespace AftdMixed
private theorem choose {a b c : ℤ×ℤ} {O : Multiset (ℤ×ℤ)} {M : ℤ}
    (dp : 0<davenport_det a b) (zero : neutral a b c O.sum)
    (pos : 3*M < 4*cost a b O.sum) (mp : 0<M)
    (nogap : ∀ U ≤ O,neutral a b c U.sum → M ≤ 4*cost a b U.sum →
       4*(cost a b O.sum-cost a b U.sum) < M) :
    ∃ U ≤ O, neutral a b c U.sum ∧ 4*(cost a b O.sum-cost a b U.sum) < M ∧
      (U.card:ℤ) ≤ davenport_det a b ∧ ((U.card:ℤ) = davenport_det a b →
        ∃ r s : ℤ,c.1=r*a.1+s*b.1 ∧ c.2=r*a.2+s*b.2) := by
  classical
  let H := planar_anchor_lattice a b
  let G := (Fin 2 → ℤ) ⧸ H
  have cardG : Nat.card G = (davenport_det a b).natAbs := planar_anchor_quotient_card a b dp.ne'
  letI : Finite G := Nat.finite_of_card_ne_zero (by rw [cardG];exact Int.natAbs_ne_zero.mpr dp.ne')
  letI : Fintype G := Fintype.ofFinite G
  have cardEq : Fintype.card G = (davenport_det a b).natAbs := by rwa [← Nat.card_eq_fintype_card]
  have cardInt : (Fintype.card G:ℤ)=davenport_det a b := by rw [cardEq,Int.natCast_natAbs,abs_of_pos dp]
  let g : (ℤ×ℤ) →+ G :=
    { toFun := fun p => H.mkQ ![p.1,p.2]
      map_zero' := by
        change H.mkQ ![0,0]=0
        rw [show (![0,0] : Fin 2 → ℤ) = 0 by funext i;fin_cases i <;> rfl,_root_.map_zero]
      map_add' := by
        intro p q
        rw [← _root_.map_add]
        congr 1;funext i;fin_cases i <;> rfl }
  have gz (p : ℤ×ℤ) : g p=0 ↔ ∃ u v : ℤ,p.1=u*a.1+v*b.1 ∧ p.2=u*a.2+v*b.2 := by
    change H.mkQ ![p.1,p.2]=0 ↔ _
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero];exact planar_anchor_lattice_mem ..
  let N := AddSubgroup.zmultiples (g c)
  let f := QuotientAddGroup.mk' N
  have sur : Function.Surjective f := QuotientAddGroup.mk'_surjective N
  letI : Finite (G ⧸ N) := Finite.of_surjective f sur
  letI : Fintype (G ⧸ N) := Fintype.ofFinite _
  let phase := f.comp g
  have test (U : Multiset (ℤ×ℤ)) : (U.map phase).sum=0 ↔ neutral a b c U.sum := by
    rw [← map_multiset_sum]
    change (↑(g U.sum) : G ⧸ N)=0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff]
    change g U.sum ∈ AddSubgroup.zmultiples (g c) ↔ _
    rw [AddSubgroup.mem_zmultiples_iff]
    have sub (k : ℤ) : k • g c=g U.sum ↔ g (U.sum-k • c)=0 := by
      rw [_root_.map_sub,_root_.map_zsmul,sub_eq_zero,eq_comm]
    constructor
    · rintro ⟨k,he⟩
      obtain ⟨r,s,hx,hy⟩:=(gz _).mp ((sub k).mp he)
      simp only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd] at hx hy
      simp only [zsmul_eq_mul,Int.cast_id] at hx hy
      exact ⟨-r,-s,-k,by unfold lift3;constructor <;> linarith only [hx,hy]⟩
    · rintro ⟨r,s,k,hx,hy⟩
      refine ⟨-k,(sub _).mpr ((gz _).mpr ⟨-r,-s,?_⟩)⟩
      simp only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd]
      simp only [zsmul_eq_mul,Int.cast_id]
      constructor <;> linarith only [hx,hy]
  obtain ⟨U,usb,uz,big,free⟩:=extract O a b phase M ((test O).mpr zero) pos mp
    (fun V sv z => nogap V sv ((test V).mp z))
  have n:=(atom_proper_subsums_card_ge_length (U.map phase) free).trans (Finset.card_le_univ _)
  rw [card_map] at n
  have le:=Fintype.card_le_of_surjective f sur
  refine ⟨U,usb,(test U).mp uz,big,by rw [←cardInt];exact_mod_cast n.trans le,?_⟩
  intro sat
  have eq : Fintype.card G=Fintype.card (G ⧸ N) := by omega
  have inj:=((Fintype.bijective_iff_surjective_and_card f).mpr ⟨sur,eq⟩).1
  apply (gz c).mp
  apply inj
  rw [_root_.map_zero]
  change (↑(g c) : G ⧸ N) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨1,one_zsmul _⟩
end AftdMixed

namespace AftdMixed
private theorem tight {m d h L j s e Z D t : ℤ}
    (mp : 0< m) (hp : 0≤h) (few : 32*(h+1) ≤ m)
    (dp : 0<d) (du : d≤2*h)
    (ell : 4*m^2-2*m-h ≤ L) (eq : D=d*L+e*Z) (ep : 0≤e) (zp : 0≤Z)
    (semi : 4*(D-t)< m^2) (span : s≤4*m-3) (jp : 0≤j) (ju : j≤d) (tu : t≤ s*(m*j)) :
    j=d ∧ 7*m<2*s ∧ 7*d*m^2 < 2*t ∧ d*(m-h)+e*Z ≤ D-t := by
  have low : d*(4*m^2-2*m-h)+e*Z ≤ D := by rw [eq];gcongr
  have ez:=mul_nonneg ep zp
  have tp : 7*d*m^2 < 2*t := by
    have d1 : 1≤d := dp
    linarith only [low,semi,ez,mul_le_mul_of_nonneg_left (show 12*m≤ m^2 by
      nlinarith only [mul_nonneg mp.le (show 0≤ m-12 by omega)]) dp.le,
      mul_le_mul_of_nonneg_left (show h≤ m by omega) dp.le,
      mul_le_mul_of_nonneg_right d1 (sq_nonneg m)]
  have td : t≤4*m*(m*j) := tu.trans (mul_le_mul_of_nonneg_right (by omega) (by positivity))
  have jj : j=d := by
    by_contra ne
    have j1 : j+1≤d:=by omega
    have dm : d*(2*m+h) ≤ m^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right (show 3*d≤ m by omega) mp.le,
        mul_le_mul_of_nonneg_left (show h≤ m by omega) dp.le]
    linarith only [low,semi,ez,td,dm,mul_le_mul_of_nonneg_right j1 (sq_nonneg m),sq_nonneg m]
  subst j
  have hi:=tu.trans (mul_le_mul_of_nonneg_right span (by positivity))
  refine ⟨rfl,?_,tp,?_⟩
  · apply lt_of_mul_lt_mul_right _ (show 0≤ m*d by positivity)
    linarith only [tp,tu]
  · linarith only [low,hi]

private theorem sign_aux {m a b r s c H : ℤ}
    (mp : 0< m) (ax : m<2*a) (bx : 2*b< -m) (eq : c=r*a+s*b)
    (low : H≤r+s) (pos : 0<H) (tiny : 2 * |c|≤H*m) :
    0≤r ∧ 0≤ s := by
  constructor
  · by_contra! neg
    have high : H≤ s := by omega
    linarith only [eq,tiny,neg_le_abs c,mul_le_mul_of_nonneg_right high mp.le,
      mul_nonpos_of_nonpos_of_nonneg neg.le (show 0≤a by omega),
      mul_lt_mul_of_pos_right bx (pos.trans_le high)]
  · by_contra! neg
    have high : H≤r := by omega
    linarith only [eq,tiny,le_abs_self c,mul_le_mul_of_nonneg_right high mp.le,
      mul_nonneg_of_nonpos_of_nonpos neg.le (show b≤0 by omega),
      mul_lt_mul_of_pos_right ax (pos.trans_le high)]

private theorem sign {m a b r s c H : ℤ}
    (mp : 0< m) (ab : |a|≤ m) (bb : |b|≤ m) (far : 3*m<2 * |a-b|) (eq : c=r*a+s*b)
    (low : H≤r+s) (pos : 0<H) (tiny : 2 * |c|≤H*m) :
    0≤r ∧ 0≤ s := by
  rw [abs_le] at ab bb
  rcases le_total b a with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)] at far
    exact sign_aux mp (by omega) (by omega) eq low pos tiny
  · rw [abs_of_nonpos (sub_nonpos.mpr he)] at far
    exact (sign_aux (a:=b) (b:=a) (r:=s) (s:=r) mp (by omega) (by omega)
      (by rw [add_comm];exact eq) (by omega) pos tiny).symm

private theorem corner {m : ℤ} {a b c : ℤ×ℤ} (mp : 0< m)
    (ha : |a.1|≤ m) (hb : |b.1|≤ m) (hc : |c.1|≤ m)
    (dp : 0<davenport_det a b) (far : davenport_det a b ≤ davenport_det c b + davenport_det a c)
    (spread : 3*m<2 * |a.1-b.1|) (ac : c≠a) (bc : c≠b)
    (lattice : ∃ r s : ℤ, c.1=r*a.1+s*b.1 ∧ c.2=r*a.2+s*b.2) :
    davenport_det a b≤ davenport_det c b ∧ davenport_det a b≤ davenport_det a c := by
  obtain ⟨r,s,rx,ry⟩:=lattice
  have ar : davenport_det c b=r*davenport_det a b := by unfold davenport_det;rw [rx,ry];ring
  have bs : davenport_det a c=s*davenport_det a b := by unfold davenport_det;rw [rx,ry];ring
  have low : 1≤r+s := by
    apply Int.le_of_mul_le_mul_right _ dp
    linarith only [far,ar,bs]
  have hn := sign mp ha hb spread rx (show 2≤r+s by
    by_contra! no
    have sum : s=1-r := by omega
    rw [sum] at rx
    have aa : |r*(a.1-b.1)|≤2*m := by
      rw [show r*(a.1-b.1)=c.1-b.1 by linarith only [rx]]
      linarith only [abs_sub c.1 b.1,hc,hb]
    rw [abs_mul] at aa
    have rr : |r|<2 := by
      by_contra! g
      linarith only [aa,spread,mul_le_mul_of_nonneg_right g (abs_nonneg (a.1-b.1)),mp]
    have rr' : |s|<2 := by
      by_contra! g
      have aa' : |s*(a.1-b.1)|≤2*m := by
        rw [show s*(a.1-b.1)=a.1-c.1 by rw [sum];linarith only [rx]]
        linarith only [abs_sub a.1 c.1,ha,hc]
      rw [abs_mul] at aa'
      linarith only [aa',spread,mul_le_mul_of_nonneg_right g (abs_nonneg (a.1-b.1)),mp]
    rw [abs_lt] at rr rr'
    rcases (show r=0 ∧ s=1 ∨ r=1 ∧ s=0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact bc (Prod.ext (by simpa using rx) (by simpa using ry))
    · exact ac (Prod.ext (by simpa using rx) (by simpa using ry))) (by decide) (by omega)
  have aa : m<2 * |a.1| := by linarith only [abs_sub a.1 b.1,hb,spread]
  have bb : m<2 * |b.1| := by linarith only [abs_sub a.1 b.1,ha,spread]
  have rp : 1≤r := by
    by_contra! no
    have rr : r=0:=by omega
    rw [rr,zero_mul,zero_add] at rx
    rw [rx,abs_mul,abs_of_nonneg hn.2] at hc
    by_cases ss : s=1
    · exact bc (Prod.ext (by simpa [ss] using rx) (by simpa [rr,ss] using ry))
    linarith only [hc,bb,mul_le_mul_of_nonneg_right (show 2≤ s by omega) (abs_nonneg b.1)]
  have sp : 1≤ s := by
    by_contra! no
    have ss : s=0:=by omega
    rw [ss,zero_mul,add_zero] at rx
    rw [rx,abs_mul,abs_of_nonneg hn.1] at hc
    by_cases rr : r=1
    · exact ac (Prod.ext (by simpa [rr] using rx) (by simpa [rr,ss] using ry))
    linarith only [hc,aa,mul_le_mul_of_nonneg_right (show 2≤r by omega) (abs_nonneg a.1)]
  rw [ar,bs]
  exact ⟨le_mul_of_one_le_left dp.le rp,le_mul_of_one_le_left dp.le sp⟩
end AftdMixed

namespace AftdMixed
private theorem rem_lift {m h X Y Z : ℤ} {a b c p q : ℤ×ℤ}
    (mp : 0< m) (hp : 0≤h) (few : 32*(h+1)≤ m)
    (ha : |a.1|≤ m ∧ |a.2|≤ m) (hb : |b.1|≤ m ∧ |b.2|≤ m) (hc : |c.1|≤ m)
    (dp : 0<davenport_det a b) (du : davenport_det a b≤2*h)
    (far : davenport_det a b≤davenport_det c b+davenport_det a c)
    (ac : c≠a) (bc : c≠b) (zp : 0≤Z)
    (ell : 4*m^2-2*m-h ≤ X+Y+Z)
    (full : lift3 a b c p X Y Z) (neutralq : neutral a b c q)
    (j : ℤ) (jp : 0≤j) (ju : j≤davenport_det a b)
    (sat : j=davenport_det a b → ∃ r s : ℤ,c.1=r*a.1+s*b.1 ∧ c.2=r*a.2+s*b.2)
    (bq : |q.1|≤ m*j ∧ |q.2|≤ m*j) (br : |p.1-q.1|≤ m*h)
    (semi : 4*(cost a b p-cost a b q)< m^2) :
    ∃ x y : ℤ, lift3 a b c (p-q) x y 0 ∧ 0<x+y ∧ 0≤x ∧ x≤X ∧ 0≤y ∧ y≤Y := by
  let d:=davenport_det a b
  let e:=davenport_det c b+davenport_det a c-d
  let S:=|a.1-b.1|+|a.2-b.2|
  have ep : 0≤e:=sub_nonneg.mpr far
  have span : S≤4*m-3 := by
    have bb:=square_pair_of_small_nonzero_determinant_misses_at_least_three_boundary_steps
      m (by omega) a b ha hb _ (abs_of_pos dp).symm dp (by omega) S rfl
    omega
  have tu : cost a b q≤ S*(m*j) := by
    have eq : cost a b q=(a.2-b.2)*q.1-(a.1-b.1)*q.2 := by unfold cost davenport_det;ring
    rw [eq]
    refine (le_abs_self _).trans ((abs_sub _ _).trans ?_)
    rw [abs_mul,abs_mul]
    dsimp [S]
    linarith only [mul_le_mul_of_nonneg_left bq.1 (abs_nonneg (a.2-b.2)),
      mul_le_mul_of_nonneg_left bq.2 (abs_nonneg (a.1-b.1))]
  obtain ⟨jj,ss,tp,low⟩:=tight mp hp few dp du ell (balance full).1 ep zp semi span jp ju tu
  have spread : 3*m<2 * |a.1-b.1| := by
    dsimp [S] at ss
    linarith only [ss,abs_sub a.2 b.2,ha.2,hb.2]
  have lattice:=sat jj
  obtain ⟨da,db⟩:=corner mp ha.1 hb.1 hc dp far spread ac bc lattice
  obtain ⟨u,v,ux,uy⟩:=lattice
  obtain ⟨r,s,k,qx,qy⟩:=neutralq
  let x:=X-r+(Z-k)*u
  let y:=Y-s+(Z-k)*v
  have rest : lift3 a b c (p-q) x y 0 := by
    obtain ⟨px,py⟩:=full
    dsimp [lift3,x,y]
    constructor
    · linear_combination px-qx-(Z-k)*ux
    · linear_combination py-qy-(Z-k)*uy
  have sum : d*(x+y) = cost a b p-cost a b q := by
    have eq:=cost_add a b (p-q) q
    rw [sub_add_cancel,(balance rest).1] at eq
    dsimp [d]
    linarith only [eq]
  have xyl : m-h≤x+y := by
    apply Int.le_of_mul_le_mul_left _ dp
    dsimp [d] at sum
    linarith only [sum,low,mul_nonneg ep zp]
  have eq : -(p.1-q.1)=x*a.1+y*b.1 := by
    have hx:=rest.1
    simp only [Prod.fst_sub,zero_mul,add_zero] at hx
    omega
  have signxy:=sign mp ha.1 hb.1 spread eq xyl (by omega)
    (by rw [abs_neg];linarith only [br,mul_le_mul_of_nonneg_right (show 3*h≤ m by omega) mp.le])
  have ea : davenport_det c b*Z ≤ e*Z := mul_le_mul_of_nonneg_right (by dsimp [e,d];omega) zp
  have eb : davenport_det a c*Z ≤ e*Z := mul_le_mul_of_nonneg_right (by dsimp [e,d];omega) zp
  have near : 4*(e*Z)< m^2 := by
    dsimp [e,d]
    linarith only [low,semi,mul_nonneg dp.le (show 0≤ m-h by omega)]
  have big : m^2≤d*m^2:=le_mul_of_one_le_left (sq_nonneg _) dp
  have eq' : lift3 a b c q (X-x) (Y-y) Z := by
    obtain ⟨px,py⟩:=full
    obtain ⟨rx,ry⟩:=rest
    simp only [Prod.fst_sub,Prod.snd_sub] at rx ry
    constructor
    · linear_combination px-rx
    · linear_combination py-ry
  have ex : d*(X-x) = davenport_det b q - davenport_det c b*Z := by
    obtain ⟨tx,ty⟩:=eq'
    dsimp [d,davenport_det]
    linear_combination b.2*tx-b.1*ty
  have ey : d*(Y-y) = davenport_det q a - davenport_det a c*Z := by
    obtain ⟨tx,ty⟩:=eq'
    dsimp [d,davenport_det]
    linear_combination a.1*ty-a.2*tx
  subst j
  unfold cost at tp
  refine ⟨x,y,rest,by omega,signxy.1,?_,signxy.2,?_⟩
  · apply Int.le_of_mul_le_mul_left _ dp
    dsimp [d] at ex big
    linarith only [ex,tp,big,det_bound bq ha,le_abs_self (davenport_det q a),near,ea,sq_nonneg m]
  · apply Int.le_of_mul_le_mul_left _ dp
    dsimp [d] at ey big
    linarith only [ey,tp,big,det_bound hb bq,le_abs_self (davenport_det b q),near,eb,sq_nonneg m]
end AftdMixed

namespace AftdMixed
private theorem subbalance {a b c : ℤ×ℤ} {O : Multiset (ℤ×ℤ)} {X Y Z : ℕ}
    (atom : multiset_is_minimal_zero_sum (replicate X a+replicate Y b+replicate Z c+O))
    (U : Multiset (ℤ×ℤ)) (us : U≤O) (x y z : ℤ) (sub : lift3 a b c U.sum x y z)
    (xp : 0≤x) (xu : x≤X) (yp : 0≤y) (yu : y≤Y) (zp : 0≤z) (zu : z≤Z) :
    (U=0 ∧ x=0 ∧ y=0 ∧ z=0) ∨ (U=O ∧ x=X ∧ y=Y ∧ z=Z) := by
  let K:=replicate x.toNat a+replicate y.toNat b+replicate z.toNat c+U
  have cx : (x.toNat:ℤ)=x := Int.toNat_of_nonneg xp
  have cy : (y.toNat:ℤ)=y := Int.toNat_of_nonneg yp
  have cz : (z.toNat:ℤ)=z := Int.toNat_of_nonneg zp
  have ksub : K≤replicate X a+replicate Y b+replicate Z c+O := add_le_add (add_le_add (add_le_add
    ((replicate_le_replicate _).mpr (by omega)) ((replicate_le_replicate _).mpr (by omega)))
    ((replicate_le_replicate _).mpr (by omega))) us
  have kz : K.sum=0 := by
    dsimp [K];rw [sum_add,sum_add,sum_add,sum_replicate,sum_replicate,sum_replicate]
    apply Prod.ext
    · simpa [nsmul_eq_mul,cx,cy,cz] using sub.1
    · simpa [nsmul_eq_mul,cx,cy,cz] using sub.2
  by_cases kn : K=0
  · have eq:=congrArg card kn
    simp only [K,card_add,card_replicate,card_zero] at eq
    left
    exact ⟨card_eq_zero.mp (by omega),by omega,by omega,by omega⟩
  have eq:=congrArg card (atom.2.2 _ ksub kn kz)
  simp only [K,card_add,card_replicate] at eq
  have big:=card_le_card us
  right
  refine ⟨?_,by omega,by omega,by omega⟩
  by_contra no
  have less:=Multiset.card_lt_card (lt_of_le_of_ne us no)
  omega
end AftdMixed

open AftdMixed

theorem square_atom_heavy_triangle_has_no_outward_side (m : ℕ) (a b c : ℤ×ℤ)
    (X Y Z : ℕ) (O : Multiset (ℤ×ℤ))
    (ha : a ∈ int_box_two m) (hb : b ∈ int_box_two m) (hc : c ∈ int_box_two m)
    (box : ∀ u∈O,u ∈ int_box_two m)
    (ac : c≠a) (bc : c≠b) (dp : 0<davenport_det a b)
    (few : 128*(O.card+1)^2 ≤ m)
    (xx : m≤2*X) (yy : m≤2*Y) (zz : m≤2*Z)
    (atom : multiset_is_minimal_zero_sum (replicate X a+replicate Y b+replicate Z c+O))
    (len : 4*m^2-2*m ≤ X+Y+Z+O.card) :
    0 < davenport_det a b+davenport_det b c+davenport_det c a := by
  by_contra! neg
  have far : davenport_det a b≤davenport_det c b+davenport_det a c := by
    unfold davenport_det at neg ⊢
    linarith only [neg]
  have sz : 128*((O.card:ℤ)+1)^2≤(m:ℤ) := by exact_mod_cast few
  have hp : 0≤(O.card:ℤ) := by positivity
  have large : 32*((O.card:ℤ)+1)≤(m:ℤ) := by nlinarith only [sz,hp,sq_nonneg (O.card:ℤ)]
  have mp : 0<(m:ℤ):=by omega
  have L : 4*(m:ℤ)^2-2*m-O.card≤(X:ℤ)+Y+Z := by
    have h : 4*(m:ℤ)^2≤(X:ℤ)+Y+Z+O.card+2*m := by exact_mod_cast (show 4*m^2≤X+Y+Z+O.card+2*m by omega)
    omega
  have ell : 3*(m:ℤ)^2 ≤ (X:ℤ)+Y+Z := by
    nlinarith only [L,mul_nonneg mp.le (show 0≤(m:ℤ)-3 by omega),show (O.card:ℤ)≤ m by omega]
  have full : lift3 a b c O.sum X Y Z := by
    have z:=atom.2.1
    rw [sum_add,sum_add,sum_add,sum_replicate,sum_replicate,sum_replicate] at z
    exact ⟨by simpa [nsmul_eq_mul] using congrArg Prod.fst z,by simpa [nsmul_eq_mul] using congrArg Prod.snd z⟩
  have ap:=conc_box a ha
  have bp:=conc_box b hb
  have cp:=conc_box c hc
  have op:=conc_sum O box
  have bsub (U) (us : U≤O) := conc_sum U (fun p pv => box p (mem_of_le us pv))
  have low : davenport_det a b*((X:ℤ)+Y+Z)≤cost a b O.sum := by
    rw [(balance full).1]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr far) (by positivity))
  have du : cost a b O.sum ≤ 4*O.card*(m:ℤ)^2 := by
    unfold cost
    linarith only [le_abs_self (davenport_det b O.sum),det_bound bp op,
      le_abs_self (davenport_det O.sum a),det_bound op ap]
  have pos : 3*(m:ℤ)^2 < 4*cost a b O.sum := by
    have dd:=le_mul_of_one_le_left (show 0≤(X:ℤ)+Y+Z by positivity) (show 1≤davenport_det a b from dp)
    nlinarith only [dd,ell,low,mp]
  have ng (U) (us : U≤O) (part : neutral a b c U.sum) (lo : (m:ℤ)^2≤4*cost a b U.sum) :
      4*(cost a b O.sum-cost a b U.sum)<(m:ℤ)^2 := by
    by_contra! hi
    have cm : (m:ℤ)*U.card≤(m:ℤ)*O.card:=mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card us) mp.le
    have bu:=bsub U us
    obtain ⟨x,y,z,sub,xp,xu,yp,yu,zp,zu⟩:=gap mp hp (by nlinarith only [sz,hp])
      ap bp cp op ⟨bu.1.trans cm,bu.2.trans cm⟩ dp far ell (by omega) (by omega) (by omega) full part lo hi
    rcases subbalance atom U us x y z sub xp xu yp yu zp zu with ⟨rfl,_⟩|⟨rfl,_⟩
    · simp [cost,davenport_det] at lo
      nlinarith only [lo,mp]
    · nlinarith only [hi,mp]
  obtain ⟨U,us,uq,semi,ju,sat⟩:=AftdMixed.choose dp ⟨X,Y,Z,full⟩ pos (by positivity) ng
  obtain ⟨R,eq⟩:=Multiset.le_iff_exists_add.mp us
  have rs : R≤O := eq ▸ Multiset.le_add_left _ _
  have sumR : O.sum-U.sum=R.sum := by rw [eq,sum_add,add_sub_cancel_left]
  have br : |O.sum.1-U.sum.1| ≤ (m:ℤ)*O.card := by
    rw [←Prod.fst_sub,sumR]
    exact (bsub R rs).1.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card rs) mp.le)
  obtain ⟨x,y,sub,plus,xp,xu,yp,yu⟩:=rem_lift mp hp large ap bp cp.1 dp
    (small_d mp dp ell (low.trans du)) far ac bc (by positivity) L full uq U.card (by positivity) ju sat (bsub U us) br semi
  rw [sumR] at sub
  rcases subbalance atom R rs x y 0 sub xp xu yp yu le_rfl (by positivity) with h|h <;> omega
