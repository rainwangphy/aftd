import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.SquareAtomTwoSiteConcentrationThresholdIsSharp
import AFTD.Kb.NumberTheory.LengthOfASquareAtomWithFewOccurrencesOffALineThroughZero
import AFTD.Kb.NumberTheory.PositiveCostQuotientSubatom
import AFTD.Kb.NumberTheory.DavenportTriangleWeight
import AFTD.Kb.NumberTheory.SquareSwapRep
import AFTD.Kb.NumberTheory.DavenportTriangleWeightDvdThirdCoefficient
import AFTD.Kb.NumberTheory.PrimitiveTrianglePositiveLatticeRepresentatives
import AFTD.Kb.NumberTheory.IntegerSquareTriangleDeterminantBound
import AFTD.Kb.NumberTheory.PrimitiveSignedBoxTriangleBound
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.M

/-!
# linear_outside_count_forces_primitive_expansion_and_three_removable_intervals

Topic: elementary_number_theory   Node: 0509b4b10942

Provenance: original. Related work: OP-197, arXiv:2610.16562, Theorem 1 and Conjecture 1. Concentration of minimal zero-sum sequences in the planar square.

Let m ≥ 3 be a natural number. Let P₀,P₁,P₂ be three distinct lattice sites in the closed square [−m,m]², in an order with nonnegative oriented doubled area. Take positive natural multiplicities Nᵢ of these sites and a finite indexed family Q of h further terms of the square, none equal to any of the three sites. Repetitions within Q are allowed. Suppose h ≥ 2 and 128(h+1) ≤ m, and assume the resulting multiset S is minimal zero-sum with length L ≥ 4m²−2m. Write Cᵢ = det(Pᵢ₊₁,Pᵢ₊₂), using indices modulo three. Then their gcd is one and each Cᵢ is strictly positive. Each Qⱼ can be expressed as a sum of at least two terms from these sites, with nonnegative integer coefficients wⱼᵢ, so that Nᵢ+Σⱼ wⱼᵢ = Cᵢ at every site. Also L+h ≤ 4m²−q, with q the least prime not dividing m. Finally, for any subset Z of indices of Q and any signed integer coefficients xᵢ on the three sites for which Σᵢ xᵢ Pᵢ + Σⱼ∈Z Qⱼ = 0, the integer Σᵢ xᵢ + |Z| is at most zero or at least L.
-/

open Multiset

open scoped BigOperators

set_option maxHeartbeats 2300000

set_option maxRecDepth 14000

namespace AftdLinearOuterCases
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

end AftdLinearOuterCases

namespace AftdLinearOuterCases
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
end AftdLinearOuterCases

namespace AftdLinearOuterCases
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
    (few : 128*h ≤ m) (xx : m≤2*X) (dp : 0<D) (wp : 0≤w) (wu : w<D)
    (ub : m*|u| ≤ 6*h*X) (fb : |F| ≤ h*D)
    (eq : D*x-t*X = F-u*w) (lo : D ≤ 16*t) (hi : D ≤ 16*(D-t)) :
    0≤x ∧ x≤X := by
  have xp : 0≤X := by omega
  have uw : m*|u*w| ≤ 6*h*X*D := by
    rw [abs_mul,abs_of_nonneg wp,←mul_assoc]
    exact mul_le_mul ub wu.le wp (by positivity)
  have er : 16*|F-u*w| ≤ D*X := by
    apply Int.le_of_mul_le_mul_left _ mp
    linarith only [mul_le_mul_of_nonneg_left (abs_sub F (u*w)) mp.le,
      mul_le_mul_of_nonneg_left fb mp.le,uw,
      mul_le_mul_of_nonneg_right xx (show 0≤h*D by positivity),
      mul_le_mul_of_nonneg_right few (show 0≤D*X by positivity)]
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
end AftdLinearOuterCases

namespace AftdLinearOuterCases
private theorem gap {a b c p q : ℤ×ℤ} {m h X Y Z : ℤ}
    (mp : 0< m) (hp : 0≤h) (few : 128*h ≤ m)
    (ha : |a.1|≤ m ∧ |a.2|≤ m) (hb : |b.1|≤ m ∧ |b.2|≤ m) (hc : |c.1|≤ m ∧ |c.2|≤ m)
    (bp : |p.1|≤ m*h ∧ |p.2|≤ m*h) (cross : |davenport_det p q|≤h*cost a b p) (pos : 0<cost a b p)
    (dp : 0<davenport_det a b) (far : davenport_det a b ≤ davenport_det c b + davenport_det a c)
    (ell : 3*m^2 ≤ X+Y+Z) (xx : m≤2*X) (yy : m≤2*Y) (zz : m≤2*Z)
    (full : lift3 a b c p X Y Z) (part : neutral a b c q)
    (lo : cost a b p ≤ 16*cost a b q) (hi : cost a b p ≤ 16*(cost a b p-cost a b q)) :
    ∃ x y z : ℤ, lift3 a b c q x y z ∧ 0≤x ∧ x≤X ∧ 0≤y ∧ y≤Y ∧ 0≤z ∧ z≤Z := by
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
  have ax:=bounded_error mp hp few xx pos wp wu dx (F:= -davenport_det p q)
    (by rw [abs_neg];exact cross) ex lo hi
  have ay:=bounded_error mp hp few yy pos wp wu dy (cross) ey lo hi
  have az:=bounded_error mp hp few zz pos wp wu dz (F:=0) (x:=z) (by positivity)
    (by rw [ez];ring) lo hi
  exact ⟨x,y,z,hh,ax.1,ax.2,ay.1,ay.2,az⟩

end AftdLinearOuterCases

namespace AftdLinearOuterCases
private theorem positive_piece {G : Type*} [AddCommGroup G] {α : Type*} (R : Multiset α)
    (phase : α → G) (f : α → ℤ) (zero : (R.map phase).sum=0) (pos : 0<(R.map f).sum) :
    ∃ A ≤ R, (A.map phase).sum=0 ∧ 1≤(A.map f).sum ∧
      ∀ V < A.map phase,V.sum=0 → V=0 :=
  positive_cost_quotient_subatom R phase f 1 zero pos (by intros;omega)

private theorem linear_sum (f : ℤ×ℤ → ℤ) (add : ∀ u v, f (u+v)=f u+f v)
    (R : Multiset (ℤ×ℤ)) : (R.map f).sum=f R.sum := by
  induction R using Multiset.induction_on with
  | empty =>
    have b:=add 0 0
    rw [add_zero] at b
    simp only [Multiset.map_zero,Multiset.sum_zero];omega
  | cons u R ih => rw [map_cons,sum_cons,sum_cons,add,ih]

private theorem walk {G : Type*} [AddCommGroup G] (O : Multiset (ℤ×ℤ))
    (a b : ℤ×ℤ) (phase : (ℤ×ℤ) → G) (K : ℤ) (kp : 0≤K)
    (zero : (O.map phase).sum=0) (pos : 0<cost a b O.sum)
    (bounds : ∀ A≤O,(∀ V < A.map phase,V.sum=0 → V=0) → |davenport_det O.sum A.sum|≤K)
    (nogap : ∀ U≤O,(U.map phase).sum=0 → |davenport_det O.sum U.sum|≤K →
      cost a b O.sum ≤ 16*cost a b U.sum → 16*(cost a b O.sum-cost a b U.sum)<cost a b O.sum) :
    ∃ A≤O, (A.map phase).sum=0 ∧ 16*(cost a b O.sum-cost a b A.sum)<cost a b O.sum ∧
      ∀ V < A.map phase,V.sum=0 → V=0 := by
  classical
  let f:=davenport_det O.sum
  let t:=cost a b
  have fa (u v) : f (u+v)=f u+f v:=by simp only [f,davenport_det,Prod.fst_add,Prod.snd_add];ring
  have fo : f O.sum=0:=by dsimp [f,davenport_det];ring
  let S:=O.powerset.toFinset.filter (fun U =>
    (U.map phase).sum=0 ∧ |f U.sum|≤K ∧ 16*t U.sum< t O.sum)
  have mem (U) : U∈S ↔ U≤O ∧ (U.map phase).sum=0 ∧ |f U.sum|≤K ∧ 16*t U.sum< t O.sum := by
    simp only [S,Finset.mem_filter,mem_toFinset,mem_powerset]
  have empty : 0∈S := (mem _).mpr ⟨zero_le _,by simp,by simpa [f,davenport_det] using kp,
    by simpa [t,cost,davenport_det] using pos⟩
  obtain ⟨U,um,maxU⟩:=S.exists_max_image Multiset.card ⟨0,empty⟩
  obtain ⟨le,z,ub,low⟩:=(mem U).mp um
  obtain ⟨R,eq⟩:=Multiset.le_iff_exists_add.mp le
  have rz : (R.map phase).sum=0:=by simpa only [eq,map_add,sum_add,z,zero_add] using zero
  have del : f R.sum= -f U.sum:=by
    have e : f (U+R).sum=0:=by rw [←eq];exact fo
    rw [sum_add,fa] at e;omega
  have remain : 0< t R.sum := by
    have h : t O.sum=t U.sum+t R.sum:=by rw [eq,sum_add];exact cost_add ..
    change 0< t O.sum at pos
    omega
  have get : ∃ A≤R, (A.map phase).sum=0 ∧ A≠0 ∧
      (∀ V < A.map phase,V.sum=0 → V=0) ∧
      (0< f U.sum → f A.sum<0) ∧ (f U.sum<0 → 0< f A.sum) := by
    rcases lt_trichotomy (f U.sum) 0 with neg|nil|plus
    · obtain ⟨A,s,n,h,v⟩:=positive_piece R phase f rz (by rw [linear_sum f fa];omega)
      rw [linear_sum f fa] at h
      exact ⟨A,s,n,by intro he; simp [he,f,davenport_det] at h,v,by omega,by omega⟩
    · obtain ⟨A,s,n,h,v⟩:=positive_piece R phase t rz (by rw [linear_sum t (cost_add a b)];exact remain)
      exact ⟨A,s,n,by intro he; simp [he] at h,v,by omega,by omega⟩
    · let g:=fun p => -f p
      have ga (u v) : g (u+v)=g u+g v:=by dsimp [g];rw [fa];ring
      obtain ⟨A,s,n,h,v⟩:=positive_piece R phase g rz (by rw [linear_sum g ga];dsimp [g];omega)
      rw [linear_sum g ga] at h
      dsimp [g] at h
      exact ⟨A,s,n,by intro he; simp [he,f,davenport_det] at h,v,by omega,by omega⟩
  obtain ⟨A,ar,az,nz,free,down,up⟩:=get
  have ao:=ar.trans (show R≤O from eq ▸ Multiset.le_add_left _ _)
  have ab : |f A.sum|≤K:=bounds A ao free
  refine ⟨A,ao,az,?_,free⟩
  apply nogap A ao az ab
  change t O.sum≤16*t A.sum
  by_contra! small
  have sub : U+A≤O:=by rw [eq];exact add_le_add le_rfl ar
  have h : ((U+A).map phase).sum=0:=by rw [map_add,sum_add,z,az,add_zero]
  have close : |f (U+A).sum|≤K:=by
    rw [sum_add,fa]
    rw [abs_le] at ub ab ⊢
    omega
  have add : t (U+A).sum=t U.sum+t A.sum:=by rw [sum_add];exact cost_add ..
  have next : 16*t (U+A).sum< t O.sum := by
    by_contra! high
    have hh : 16*(t O.sum-t (U+A).sum)< t O.sum:=nogap _ sub h close high
    change 0< t O.sum at pos
    omega
  have mx:=maxU _ ((mem _).mpr ⟨sub,h,close,next⟩)
  rw [card_add] at mx
  have n:=Multiset.card_pos.mpr nz
  omega
end AftdLinearOuterCases

namespace AftdLinearOuterCases
private theorem choose {a b c : ℤ×ℤ} {O : Multiset (ℤ×ℤ)}  {K : ℤ}
    (dp : 0<davenport_det a b) (zero : neutral a b c O.sum)
    (pos : 0<cost a b O.sum) (kp : 0≤K)
    (bound : ∀ A≤O,(A.card:ℤ)≤davenport_det a b → |davenport_det O.sum A.sum|≤K)
    (nogap : ∀ U ≤ O,neutral a b c U.sum → |davenport_det O.sum U.sum|≤K →
       cost a b O.sum ≤ 16*cost a b U.sum → 16*(cost a b O.sum-cost a b U.sum)<cost a b O.sum) :
    ∃ U ≤ O, neutral a b c U.sum ∧ 16*(cost a b O.sum-cost a b U.sum)<cost a b O.sum ∧
      (U.card:ℤ) ≤ davenport_det a b ∧ (davenport_det a b < 2*(U.card:ℤ) →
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
  have le:=Fintype.card_le_of_surjective f sur
  have size (A : Multiset (ℤ×ℤ)) (free : ∀ V < A.map phase,V.sum=0 → V=0) :
      A.card≤Fintype.card (G ⧸ N) := by
    have n:=(atom_proper_subsums_card_ge_length (A.map phase) free).trans (Finset.card_le_univ _)
    rw [card_map] at n
    exact n
  obtain ⟨U,usb,uz,big,free⟩:=walk O a b phase K kp ((test O).mpr zero) pos
    (fun A sub fr => bound A sub (by rw [←cardInt];exact_mod_cast (size A fr).trans le))
    (fun V sv z => nogap V sv ((test V).mp z))
  have n:=size U free
  refine ⟨U,usb,(test U).mp uz,big,by rw [←cardInt];exact_mod_cast n.trans le,?_⟩
  intro sat
  have eq : Fintype.card G=Fintype.card (G ⧸ N) := by
    have dv:=AddSubgroup.card_quotient_dvd_card N
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at dv
    obtain ⟨r,eq⟩:=dv
    by_cases e : r≤1
    · have h:=Nat.mul_le_mul_left (Fintype.card (G ⧸ N)) e;omega
    · have h:=Nat.mul_le_mul_left (Fintype.card (G ⧸ N)) (show 2≤r by omega);omega
  have inj:=((Fintype.bijective_iff_surjective_and_card f).mpr ⟨sur,eq⟩).1
  apply (gz c).mp
  apply inj
  rw [_root_.map_zero]
  change (↑(g c) : G ⧸ N) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨1,one_zsmul _⟩
end AftdLinearOuterCases

namespace AftdLinearOuterCases
private theorem tight {m d h L j s e Z D t : ℤ}
    (mp : 0< m) (hp : 0≤h) (few : 32*(h+1) ≤ m)
    (dp : 0<d) (du : d≤2*h)
    (ell : 4*m^2-2*m-h ≤ L) (eq : D=d*L+e*Z) (ep : 0≤e) (zp : 0≤Z)
    (semi : 16*(D-t)<D) (span : s≤4*m-3) (jp : 0≤j) (ju : j≤d) (tu : t≤ s*(m*j)) :
    d<2*j ∧ 7*m<2*s ∧ 7*d*m^2 < 2*t ∧ d*(m-h)+e*Z ≤ D-t ∧ e*Z≤d*m^2 := by
  have low : d*(4*m^2-2*m-h)+e*Z ≤ D := by rw [eq];gcongr
  have ez:=mul_nonneg ep zp
  have tp : 7*d*m^2 < 2*t := by
    linarith only [low,semi,ez,mul_le_mul_of_nonneg_left (show 12*m≤ m^2 by
      nlinarith only [mul_nonneg mp.le (show 0≤ m-12 by omega)]) dp.le,
      mul_le_mul_of_nonneg_left (show h≤ m by omega) dp.le,
      show 0<d*m^2 by positivity]
  have td : t≤4*m*(m*j) := tu.trans (mul_le_mul_of_nonneg_right (by omega) (by positivity))
  have hi : t≤(4*m-3)*(m*d) := by
    refine tu.trans ((mul_le_mul_of_nonneg_right span (by positivity)).trans ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ju mp.le) (by omega)
  have rest : d*(m-h)+e*Z ≤ D-t := by linarith only [low,hi]
  refine ⟨?_,?_,tp,rest,?_⟩
  · apply lt_of_mul_lt_mul_right _ (sq_nonneg m)
    linarith only [tp,td,show 0≤d*m^2 by positivity]
  · have sn : 0≤ s := by
      by_contra! h
      linarith only [tp,tu,mul_nonpos_of_nonpos_of_nonneg h.le (show 0≤ m*j by positivity),show 0≤d*m^2 by positivity]
    apply lt_of_mul_lt_mul_right _ (show 0≤ m*d by positivity)
    linarith only [tp,tu,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ju mp.le) sn]
  · linarith only [rest,semi,hi,mul_nonneg dp.le (show 0≤ m-h by omega),show 0≤d*m by positivity,show 0≤d*m^2 by positivity]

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
end AftdLinearOuterCases

namespace AftdLinearOuterCases
private theorem rem_lift {m h X Y Z : ℤ} {a b c p q : ℤ×ℤ}
    (mp : 0< m) (hp : 0≤h) (few : 32*(h+1)≤ m)
    (ha : |a.1|≤ m ∧ |a.2|≤ m) (hb : |b.1|≤ m ∧ |b.2|≤ m) (hc : |c.1|≤ m)
    (dp : 0<davenport_det a b) (du : davenport_det a b≤2*h)
    (far : davenport_det a b≤davenport_det c b+davenport_det a c)
    (ac : c≠a) (bc : c≠b) (zp : 0≤Z)
    (ell : 4*m^2-2*m-h ≤ X+Y+Z)
    (full : lift3 a b c p X Y Z) (neutralq : neutral a b c q)
    (j : ℤ) (jp : 0≤j) (ju : j≤davenport_det a b)
    (sat : davenport_det a b<2*j → ∃ r s : ℤ,c.1=r*a.1+s*b.1 ∧ c.2=r*a.2+s*b.2)
    (bq : |q.1|≤ m*j ∧ |q.2|≤ m*j) (br : |p.1-q.1|≤ m*h)
    (semi : 16*(cost a b p-cost a b q)<cost a b p) :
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
  obtain ⟨jj,ss,tp,low,near⟩:=tight mp hp few dp du ell (balance full).1 ep zp semi span jp ju tu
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
  have big : m^2≤d*m^2:=le_mul_of_one_le_left (sq_nonneg _) dp
  have cm:=mul_le_mul_of_nonneg_left ju mp.le
  have bqd : |q.1|≤ m*d ∧ |q.2|≤ m*d:=⟨bq.1.trans cm,bq.2.trans cm⟩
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
  dsimp [d] at bqd
  unfold cost at tp
  refine ⟨x,y,rest,by omega,signxy.1,?_,signxy.2,?_⟩
  · apply Int.le_of_mul_le_mul_left _ dp
    dsimp [d] at ex big
    linarith only [ex,tp,big,det_bound bqd ha,le_abs_self (davenport_det q a),near,ea,sq_nonneg m]
  · apply Int.le_of_mul_le_mul_left _ dp
    dsimp [d] at ey big
    linarith only [ey,tp,big,det_bound hb bqd,le_abs_self (davenport_det b q),near,eb,sq_nonneg m]
end AftdLinearOuterCases

namespace AftdLinearOuterCases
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
end AftdLinearOuterCases

open AftdLinearOuterCases
private theorem linear_no_outward_side (m : ℕ) (a b c : ℤ×ℤ)
    (X Y Z : ℕ) (O : Multiset (ℤ×ℤ))
    (ha : a ∈ int_box_two m) (hb : b ∈ int_box_two m) (hc : c ∈ int_box_two m)
    (box : ∀ u∈O,u ∈ int_box_two m)
    (ac : c≠a) (bc : c≠b) (dp : 0<davenport_det a b)
    (few : 128*(O.card+1) ≤ m)
    (xx : m≤2*X) (yy : m≤2*Y) (zz : m≤2*Z)
    (atom : multiset_is_minimal_zero_sum (replicate X a+replicate Y b+replicate Z c+O))
    (len : 4*m^2-2*m ≤ X+Y+Z+O.card) :
    0 < davenport_det a b+davenport_det b c+davenport_det c a := by
  by_contra! neg
  have far : davenport_det a b≤davenport_det c b+davenport_det a c := by
    unfold davenport_det at neg ⊢
    linarith only [neg]
  have sz : 128*((O.card:ℤ)+1)≤(m:ℤ) := by exact_mod_cast few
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
  have pos : 0<cost a b O.sum := by
    have dd:=le_mul_of_one_le_left (show 0≤(X:ℤ)+Y+Z by positivity) (show 1≤davenport_det a b from dp)
    nlinarith only [dd,ell,low,mp]
  have cross (A) (au : A≤O) (ad : (A.card:ℤ)≤davenport_det a b) :
      |davenport_det O.sum A.sum|≤(O.card:ℤ)*cost a b O.sum := by
    have lc : 2*davenport_det a b*(m:ℤ)^2 ≤ cost a b O.sum := by
      linarith only [low,mul_le_mul_of_nonneg_left ell dp.le,show 0≤davenport_det a b*(m:ℤ)^2 by positivity]
    linarith only [det_bound op (bsub A au),mul_le_mul_of_nonneg_left lc hp,
      mul_le_mul_of_nonneg_left ad (show 0≤(O.card:ℤ)*m^2 by positivity)]
  have ng (U) (us : U≤O) (part : neutral a b c U.sum)
      (cu : |davenport_det O.sum U.sum|≤(O.card:ℤ)*cost a b O.sum)
      (lo : cost a b O.sum≤16*cost a b U.sum) :
      16*(cost a b O.sum-cost a b U.sum)<cost a b O.sum := by
    by_contra! hi
    obtain ⟨x,y,z,sub,xp,xu,yp,yu,zp,zu⟩:=gap mp hp (by omega)
      ap bp cp op cu pos dp far ell (by omega) (by omega) (by omega) full part lo hi
    rcases subbalance atom U us x y z sub xp xu yp yu zp zu with ⟨rfl,_⟩|⟨rfl,_⟩
    · simp [cost,davenport_det] at lo
      simp [cost,davenport_det] at pos
      omega
    · omega
  obtain ⟨U,us,uq,semi,ju,sat⟩:=AftdLinearOuterCases.choose dp ⟨X,Y,Z,full⟩ pos (mul_nonneg hp pos.le) cross ng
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

open Multiset

open scoped BigOperators

set_option maxHeartbeats 2200000

set_option maxRecDepth 15000

namespace AftdLinearExpansion

private def planar_three_block_value (P : Fin 3 → ℤ × ℤ) (u : Fin 3 → ℤ) : ℤ × ℤ :=
  (u 0 * (P 0).1 + u 1 * (P 1).1 + u 2 * (P 2).1,
   u 0 * (P 0).2 + u 1 * (P 1).2 + u 2 * (P 2).2)

private def planar_three_cofactor (P : Fin 3 → ℤ × ℤ) (i : Fin 3) : ℤ :=
  davenport_det (P (i+1)) (P (i+2))

private theorem few_cofactor_vanishes (P : Fin 3 → ℤ × ℤ) :
    planar_three_block_value P (planar_three_cofactor P) = 0 := by
  apply Prod.ext <;> dsimp [planar_three_block_value,planar_three_cofactor,davenport_det] <;> ring

private theorem few_cofactor_multiple (P : Fin 3 → ℤ × ℤ) (u : Fin 3 → ℤ)
    (hD : 0 < planar_three_cofactor P 2)
    (prim : davenport_triangle_weight (P 0) (P 1) (P 2) = 1)
    (eq : planar_three_block_value P u = 0) :
    ∃ n : ℤ, ∀ i, u i=n*planar_three_cofactor P i := by
  let a := P 0
  let b := P 1
  let c := P 2
  let D := davenport_det a b
  change 0 < D at hD
  have e1 : u 0*a.1+u 1*b.1+u 2*c.1=0 := congrArg Prod.fst eq
  have e2 : u 0*a.2+u 1*b.2+u 2*c.2=0 := congrArg Prod.snd eq
  have dv := davenport_triangle_weight_dvd_third_coefficient a b c (0,0) (u 0) (u 1) (u 2) e1.symm e2.symm
  have w0 : davenport_triangle_weight a b (0,0)=D.natAbs := by simp [davenport_triangle_weight,davenport_det,D]
  change davenport_triangle_weight a b c=1 at prim
  rw [w0,prim,mul_one] at dv
  have dc : (D.natAbs:ℤ) ∣ ((u 2).natAbs:ℤ) := by exact_mod_cast dv
  rw [Int.natCast_natAbs,Int.natCast_natAbs,abs_of_pos hD] at dc
  obtain ⟨n,hn⟩ := (dvd_abs D (u 2)).mp dc
  refine ⟨n,?_⟩
  intro i
  fin_cases i
  · change u 0=n*davenport_det b c
    apply mul_left_cancel₀ hD.ne'
    rw [hn] at e1 e2
    dsimp [D,davenport_det] at *
    linear_combination b.2*e1-b.1*e2
  · change u 1=n*davenport_det c a
    apply mul_left_cancel₀ hD.ne'
    rw [hn] at e1 e2
    dsimp [D,davenport_det] at *
    linear_combination a.1*e2-a.2*e1
  · change u 2=n*D
    rw [hn,mul_comm]

private theorem few_box {m : ℕ} (p : ℤ×ℤ) (inside : p∈int_box_two m) :
    -(m:ℤ)≤p.1 ∧ p.1≤ m ∧ -(m:ℤ)≤p.2 ∧ p.2≤ m := by
  simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at inside
  exact ⟨inside.1.1,inside.1.2,inside.2⟩

private theorem few_error {m : ℕ} (b c p : ℤ×ℤ) (bb : b∈int_box_two m)
    (bc : c∈int_box_two m) (bp : p∈int_box_two m) :
    |davenport_det p (b-c)|≤4*(m:ℤ)^2 := by
  have x:=few_box b bb;have y:=few_box c bc;have z:=few_box p bp
  have x1 : |p.1| ≤ (m:ℤ) := abs_le.mpr ⟨z.1,z.2.1⟩
  have x2 : |p.2| ≤ (m:ℤ) := abs_le.mpr z.2.2
  have y1 : |b.1-c.1| ≤ 2*(m:ℤ) := abs_le.mpr (by constructor <;> omega)
  have y2 : |b.2-c.2| ≤ 2*(m:ℤ) := abs_le.mpr (by constructor <;> omega)
  have r:=mul_le_mul x1 y2 (abs_nonneg _) (by positivity)
  have s:=mul_le_mul x2 y1 (abs_nonneg _) (by positivity)
  have t:=abs_sub (p.1*(b.2-c.2)) (p.2*(b.1-c.1));rw [abs_mul,abs_mul] at t
  change |p.1*(b.2-c.2)-p.2*(b.1-c.1)|≤_
  nlinarith only [r,s,t]

private theorem few_weight (a b c p : ℤ×ℤ) (u v k W : ℤ)
    (area : davenport_det a b+davenport_det b c+davenport_det c a=W)
    (rep : square_swap_rep a b c p u v k) :
    W*u=davenport_det b c*(u+v+k)+davenport_det p (b-c) := by
  obtain ⟨x,y⟩:=rep
  dsimp [davenport_det] at area ⊢
  linear_combination -u*area+(c.2-b.2)*x+(b.1-c.1)*y

private theorem few_aff (b c p : ℤ×ℤ) :
    davenport_det (b-p) (c-p)=davenport_det b c+p.1*(b.2-c.2)-p.2*(b.1-c.1) := by
  dsimp [davenport_det];ring

private theorem few_reserve {ι : Type*} [Fintype ι] (m : ℕ) (a b c : ℤ×ℤ) (Q : ι → ℤ×ℤ)
    (bb : b∈int_box_two m) (bc : c∈int_box_two m) (box : ∀ j,Q j∈int_box_two m)
    (A B C W : ℤ) (area : davenport_det a b+davenport_det b c+davenport_det c a=W)
    (x : A*a.1+B*b.1+C*c.1+∑ j,(Q j).1=0) (y : A*a.2+B*b.2+C*c.2+∑ j,(Q j).2=0) :
    (A+B+C+Fintype.card ι)*davenport_det b c≤W*A+Fintype.card ι*(4*(m:ℤ)^2) := by
  have each (j) : davenport_det (b-Q j) (c-Q j)≤4*(m:ℤ)^2 :=
    (le_abs_self _).trans (integer_square_triangle_determinant_bound m (by positivity) (Q j) b c
      (few_box _ (box j)) (few_box _ bb) (few_box _ bc))
  have agg:=Finset.sum_le_sum (s:=Finset.univ) (fun j _ => each j)
  simp only [few_aff,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at agg
  dsimp [davenport_det] at agg area ⊢
  linear_combination agg+A*area-(b.2-c.2)*x+(b.1-c.1)*y

private theorem heavy_reverse_reserve {ι : Type*} [Fintype ι] (m : ℕ) (a b c : ℤ×ℤ) (Q : ι → ℤ×ℤ)
    (bb : b∈int_box_two m) (bc : c∈int_box_two m) (box : ∀ j,Q j∈int_box_two m)
    (A B C W : ℤ) (area : davenport_det a b+davenport_det b c+davenport_det c a=W)
    (x : A*a.1+B*b.1+C*c.1+∑ j,(Q j).1=0) (y : A*a.2+B*b.2+C*c.2+∑ j,(Q j).2=0) :
    W*A≤(A+B+C+Fintype.card ι)*davenport_det b c+Fintype.card ι*(4*(m:ℤ)^2) := by
  have each (j) : -davenport_det (b-Q j) (c-Q j)≤4*(m:ℤ)^2 :=
    (neg_le_abs _).trans (integer_square_triangle_determinant_bound m (by positivity) (Q j) b c
      (few_box _ (box j)) (few_box _ bb) (few_box _ bc))
  have agg:=Finset.sum_le_sum (s:=Finset.univ) (fun j _ => each j)
  simp only [Finset.sum_neg_distrib,few_aff,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at agg
  dsimp [davenport_det] at agg area ⊢
  linear_combination agg-A*area+(b.2-c.2)*x-(b.1-c.1)*y

private theorem heavy_lift (P : Fin 3 → ℤ×ℤ) (p : ℤ×ℤ) (C : Fin 3 → ℤ)
    (pos : ∀ i,0<C i) (co : C=planar_three_cofactor P)
    (prim : davenport_triangle_weight (P 0) (P 1) (P 2)=1) :
    ∃ u v k : ℤ,(∀ i, (![u,v,k] : Fin 3 → ℤ) i≤C i) ∧
      (∃ i,0<(![u,v,k] : Fin 3 → ℤ) i) ∧ square_swap_rep (P 0) (P 1) (P 2) p u v k := by
  classical
  obtain ⟨a,b,c,_,_,hx,hy⟩:=primitive_triangle_positive_lattice_representatives (P 0) (P 1) (P 2) p
    (by change 0<planar_three_cofactor P 2;rw [←co];exact pos 2) prim
  let V : Fin 3 → ℤ:=![a,b,c]
  let h (i) := (V i-1)/C i
  let j:=max (h 0) (max (h 1) (h 2))
  have le (i) : h i≤j := by
    fin_cases i
    · exact le_max_left .. 
    · exact (le_max_left ..).trans (le_max_right ..)
    · exact (le_max_right ..).trans (le_max_right ..)
  obtain ⟨l,hl⟩ : ∃ l,j=h l := by
    by_cases e : max (h 1) (h 2)≤h 0
    · exact ⟨0,max_eq_left e⟩
    · by_cases v : h 2≤h 1
      · exact ⟨1,(max_eq_right (by omega)).trans (max_eq_left v)⟩
      · exact ⟨2,(max_eq_right (by omega)).trans (max_eq_right (by omega))⟩
  let F (i) := V i-j*C i
  have cap (i) : F i≤C i := by
    have e:=Int.emod_add_mul_ediv (V i-1) (C i)
    have r:=Int.emod_lt_of_pos (V i-1) (pos i)
    have g:=mul_le_mul_of_nonneg_left (le i) (pos i).le
    dsimp [h] at g;dsimp [F];nlinarith only [e,r,g]
  have alive : 0<F l := by
    have e:=Int.emod_add_mul_ediv (V l-1) (C l)
    have q:=Int.emod_nonneg (V l-1) (pos l).ne'
    dsimp [F];rw [hl];dsimp [h];nlinarith only [e,q]
  have same : (![F 0,F 1,F 2]:Fin 3 → ℤ)=F := by funext i;fin_cases i <;> rfl
  have z:=few_cofactor_vanishes P
  have zx:=congrArg Prod.fst z;have zy:=congrArg Prod.snd z
  change planar_three_block_value P (planar_three_cofactor P)=0 at z
  rw [←co] at zx zy
  dsimp [planar_three_block_value] at zx zy
  refine ⟨F 0,F 1,F 2,by rw [same];exact cap,⟨l,by rw [same];exact alive⟩,?_,?_⟩
  · dsimp [F,V];linear_combination hx+j*zx
  · dsimp [F,V];linear_combination hy+j*zy


end AftdLinearExpansion

namespace AftdLinearExpansion
private theorem no_middle {ι : Type*} [Fintype ι] (m W L : ℤ) (C N : Fin 3 → ℤ)
    (r : ι → ℤ) (w : ι → Fin 3 → ℤ)
    (hp : 1 ≤ (Fintype.card ι:ℤ)) (size : 128*((Fintype.card ι:ℤ)+1) ≤ m)
    (area : 4*m^2-(8*(Fintype.card ι:ℤ)+2)*m ≤ W) (cap : W ≤ 4*m^2)
    (lo : 4*m^2-2*m ≤ L) (heavy : ∀ i,m ≤ 2*C i)
    (reserve : ∀ i,L*C i ≤ W*N i+(Fintype.card ι:ℤ)*(4*m^2))
    (low : ∀ j i,C i*r j ≤ W*w j i+4*m^2)
    (high : ∀ j i,W*w j i ≤ C i*r j+4*m^2)
    (bad : ∀ Z : Finset ι,(∀ i,0≤C i-∑ j∈Z,w j i ∧ C i-∑ j∈Z,w j i≤N i) → Z=∅ ∨ Z=Finset.univ)
    (many : 7*W ≤ 8*(∑ j,r j)) :
    ∀ Z : Finset ι, W≤3*(∑ j∈Z,r j) → 3*(∑ j∈Z,r j)≤2*W → False := by
  let h : ℤ:=Fintype.card ι
  change 1≤h at hp
  change 128*(h+1)≤ m at size
  change 4*m^2-(8*h+2)*m≤W at area
  have mp : 0< m:=by omega
  have wp : 3*m^2≤W:=by
    nlinarith only [area,mul_nonneg mp.le (show 0≤ m-8*h-2 by omega)]
  have pos : 0<W:=by nlinarith only [wp,mp]
  intro Z left right
  have sz : (Z.card:ℤ)≤h:=by dsimp only [h];exact_mod_cast Finset.card_le_univ Z
  have fit (i) : 0≤C i-∑ j∈Z,w j i ∧ C i-∑ j∈Z,w j i≤N i := by
    have ci:=heavy i
    have cp : 0<C i:=by omega
    have s:=Finset.sum_le_sum (s:=Z) (fun j _ => low j i)
    have t:=Finset.sum_le_sum (s:=Z) (fun j _ => high j i)
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at s t
    have large : 12*(h*(4*m^2)) ≤ W*C i := by
      linarith only [mul_le_mul_of_nonneg_right wp cp.le,
        mul_le_mul_of_nonneg_right (show 16*h≤C i by omega) (sq_nonneg m)]
    have near : 12*(W-L)≤W := by
      nlinarith only [lo,cap,wp,mul_nonneg (show 0≤ m-8 by omega) mp.le]
    have cardle:=mul_le_mul_of_nonneg_right sz (show 0≤4*m^2 by positivity)
    have re:=reserve i
    change L*C i ≤ W*N i+h*(4*m^2) at re
    constructor
    · apply Int.le_of_mul_le_mul_left _ pos
      linarith only [large,cardle,t,mul_le_mul_of_nonneg_left right cp.le,mul_nonneg pos.le cp.le]
    · apply Int.le_of_mul_le_mul_left _ pos
      linarith only [large,cardle,s,mul_le_mul_of_nonneg_left left cp.le,
        mul_le_mul_of_nonneg_right near cp.le,re,mul_nonneg pos.le cp.le]
  rcases bad Z fit with empty|full
  · rw [empty,Finset.sum_empty] at left;omega
  · rw [full] at right;omega

private theorem hit_middle {ι : Type*} [Fintype ι] {W : ℤ} (r : ι → ℤ)
    (pos : 0<W) (small : ∀ j,3*r j≤W) (enough : W≤3*(∑ j,r j)) :
    ∃ Z : Finset ι,W≤3*(∑ j∈Z,r j) ∧ 3*(∑ j∈Z,r j)≤2*W := by
  classical
  let T:=(Finset.univ : Finset ι).powerset.filter (fun Z => W≤3*(∑ j∈Z,r j))
  have mem (Z) : Z∈T ↔ W≤3*(∑ j∈Z,r j) := by simp [T]
  obtain ⟨Z,hz,mini⟩:=T.exists_min_image Finset.card ⟨Finset.univ,(mem _).mpr enough⟩
  have h:=(mem _).mp hz
  have ne : Z.Nonempty:=by
    by_contra! e;rw [e,Finset.sum_empty] at h;omega
  obtain ⟨j,hj⟩:=ne
  have early : 3*(∑ k∈Z.erase j,r k)<W := by
    by_contra! g
    exact (Finset.card_erase_lt_of_mem hj).not_ge (mini _ ((mem _).mpr g))
  have eq:=Finset.add_sum_erase Z r hj
  exact ⟨Z,h,by have:=small j;omega⟩
end AftdLinearExpansion

namespace AftdLinearExpansion
private theorem positive_heavy_triangle_has_primitive_large_area
    (m h W L g : ℤ) (C N : Fin 3 → ℤ)
    (hp : 1 ≤ h) (size : 128*(h+1) ≤ m)
    (gp : 1 ≤ g) (wp : 0< W) (cap : W ≤ 4*m^2)
    (lo : 4*m^2-2*m ≤ L)
    (pos : ∀ i,0≤ C i) (heavy : ∀ i,m-h ≤ N i)
    (short : ∃ i,g*N i< C i)
    (reserve : ∀ i,L*C i ≤ W*N i+h*(4*m^2))
    (reverse : ∀ i,W*N i ≤ L*C i+h*(4*m^2)) :
    g=1 ∧ L≤4*m^2+8*h*m ∧ 4*m^2-(8*h+2)*m ≤ W ∧ ∀ i,m ≤ 2*C i := by
  let M:=4*m^2
  have mh : 64*(h+1) ≤ m := by nlinarith only [size,sq_nonneg h,hp]
  have mp : 0< m := by omega
  obtain ⟨i,miss⟩:=short
  have ni:=heavy i
  have non:=mul_nonneg (show 0 ≤ g-1 by omega) (show 0 ≤ N i by omega)
  have c : m ≤ 2*C i := by nlinarith only [miss,non,ni,mh,hp]
  have e:=reserve i
  have gap (n : ℤ) (np : 1 ≤ n) (nmiss : n*N i< C i) : n*(L-8*h*m) ≤ W := by
    by_contra! no
    have pr:=mul_le_mul_of_nonneg_left (show W+1 ≤ n*(L-8*h*m) by omega) (show 0 ≤ C i by have a:=pos i;omega)
    have a:=mul_le_mul_of_nonneg_left (show n*N i+1 ≤ C i by omega) wp.le
    have b:=mul_le_mul_of_nonneg_left e (show 0 ≤ n by omega)
    have aux:=mul_le_mul_of_nonneg_left c (show 0 ≤ 4*n*h*m by positivity)
    nlinarith only [pr,a,b,aux,wp,pos i]
  have g1 : g=1 := by
    by_contra! bad
    have q:=gap g gp miss
    have f:=mul_nonneg (show 0 ≤ m-32*h-8 by omega) mp.le
    have u : 0 ≤ L-8*h*m := by nlinarith only [lo,f,mp]
    have t:=mul_le_mul_of_nonneg_right (show 2 ≤ g by omega) u
    nlinarith only [t,q,lo,cap,f,mp]
  subst g
  have lower:=gap 1 (by omega) (by simpa using miss)
  have Wlow : M-(8*h+2)*m ≤ W := by dsimp [M];nlinarith only [lower,lo,mp]
  have hu : L≤4*m^2+8*h*m := by linarith only [lower,cap]
  have hi : L≤5*m^2 := by
    nlinarith only [hu,mul_nonneg mp.le (show 0≤ m-8*h by omega)]
  refine ⟨rfl,hu,Wlow,?_⟩
  intro j
  by_contra! small
  have r:=reverse j
  have a:=mul_le_mul_of_nonneg_left (heavy j) wp.le
  have b:=mul_le_mul_of_nonneg_right hi (pos j)
  have c:=mul_le_mul_of_nonneg_left (show 2*C j+1 ≤ m by omega) (show 0 ≤ 5*m^2 by positivity)
  have d:=mul_le_mul_of_nonneg_right Wlow (show 0 ≤ m-h by omega)
  have v:=mul_nonneg (show 0 ≤ m-32*h-8 by omega) (sq_nonneg m)
  have z:=mul_nonneg (show 0 ≤ h by omega) (show 0 ≤ (8*h+2)*m by positivity)
  dsimp [M] at *
  nlinarith only [r,a,b,c,d,v,z,mp]

private theorem lifts_of_few_outsiders_force_area_above_near_threshold
    {ι : Type*} [Fintype ι] (m W L : ℤ) (C : Fin 3 → ℤ) (r : ι → ℤ)
    (hp : 1 ≤ (Fintype.card ι:ℤ)) (size : 128*((Fintype.card ι:ℤ)+1) ≤ m)
    (area : 4*m^2-(8*(Fintype.card ι:ℤ)+2)*m ≤ W) (cap : W ≤ 4*m^2)
    (lo : 4*m^2-2*m ≤ L) (hi : L ≤ 4*m^2+8*(Fintype.card ι:ℤ)*m)
    (heavy : ∀ i,m ≤ 2*C i)
    (lower : ∀ k,∃ i,W-4*m^2 ≤ C i*r k)
    (upper : ∀ k,∃ i,C i*(r k-(W-L)) ≤ ((Fintype.card ι:ℤ)+1)*(4*m^2)-W)
    (no : 7*W ≤ 8*(∑ j,r j) → ∀ Z : Finset ι,W≤3*(∑ j∈Z,r j) →
      3*(∑ j∈Z,r j)≤2*W → False)
    (dvd : W ∣ L-(Fintype.card ι:ℤ)+∑ k,r k) :
    16*m^2-9*m < 4*W ∧ W=L-(Fintype.card ι:ℤ)+∑ k,r k := by
  let h : ℤ:=Fintype.card ι
  change 1 ≤ h at hp
  change 128*(h+1) ≤ m at size
  change 4*m^2-(8*h+2)*m ≤ W at area
  have wide : 32*h+12 ≤ m := by omega
  have mp : 0< m := by omega
  have wp : 0< W := by
    have e:=mul_nonneg mp.le (show 0 ≤ m-8*h-2 by omega)
    nlinarith only [area,e,sq_pos_of_pos mp]
  have eachLo (k) : 2*(W-4*m^2) ≤ m*r k := by
    by_cases p : 0≤r k
    · linarith only [cap,mul_nonneg mp.le p]
    obtain ⟨i,z⟩:=lower k
    linarith only [z,mul_le_mul_of_nonpos_right (heavy i) (show r k≤0 by omega)]
  have eachHi (k) : r k ≤ (8*h+10)*m := by
    by_contra! no
    obtain ⟨i,z⟩:=upper k
    change C i*(r k-(W-L)) ≤ (h+1)*(4*m^2)-W at z
    have t:=mul_nonneg (show 0 ≤ 8*h+8 by omega) mp.le
    have pos : 0 ≤ r k-(W-L) := by nlinarith only [no,lo,cap,t,mp]
    have a:=mul_le_mul_of_nonneg_right (heavy i) pos
    have b:=mul_lt_mul_of_pos_left no mp
    have e:=mul_le_mul_of_nonneg_right (show W-L ≤ 2*m by nlinarith only [lo,cap,mp]) mp.le
    nlinarith only [a,b,e,z,wp]
  have low:=Finset.sum_le_sum (s:=Finset.univ) (fun k _ => eachLo k)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum] at low
  change h*(2*(W-4*m^2)) ≤ m*(∑ k,r k) at low
  let R:=L-h+∑ k,r k
  have m3 : 3*m^2≤W := by
    linarith only [area,mul_nonneg mp.le (show 0≤ m-8*h-2 by omega)]
  have rp : 0<R := by
    by_contra! bad
    have gap : 2*h*(4*m^2-W)≤ m*(4*m^2-W):=mul_le_mul_of_nonneg_right (by omega) (sub_nonneg.mpr cap)
    dsimp [R] at bad
    linarith only [low,gap,mul_nonpos_of_nonneg_of_nonpos mp.le bad,
      mul_le_mul_of_nonneg_left lo mp.le,mul_le_mul_of_nonneg_left m3 mp.le,
      mul_le_mul_of_nonneg_left (show h≤ m by omega) mp.le,
      mul_pos (show 0< m-1 by omega) (sq_pos_of_pos mp)]
  have second : R<2*W := by
    by_contra! too
    have many : 7*W≤8*(∑ j,r j) := by
      change L≤4*m^2+8*h*m at hi
      dsimp [R] at too
      linarith only [area,hi,too,hp,mul_nonneg mp.le (show 0≤ 4*m-136*h-18 by omega)]
    have small (j) : 3*r j≤W := by
      linarith only [eachHi j,m3,mul_nonneg mp.le (show 0≤ m-8*h-10 by omega)]
    obtain ⟨Z,l,u⟩:=hit_middle r wp small (by omega)
    exact no many Z l u
  obtain ⟨k,ke⟩:=dvd
  change R=W*k at ke
  have kpos : 0< k := by
    by_contra! bad
    have e:=mul_nonpos_of_nonneg_of_nonpos wp.le bad;omega
  have klt : k< 2 := by
    by_contra! bad
    have e:=mul_le_mul_of_nonneg_left bad wp.le
    nlinarith only [e,ke,second]
  have eq : k=1 := by omega
  rw [eq,mul_one] at ke
  refine ⟨?_,ke.symm⟩
  by_contra! bad
  dsimp [R] at ke
  have upper:=mul_le_mul_of_nonneg_left bad (show 0≤ m-2*h by omega)
  linarith only [upper,low,mul_le_mul_of_nonneg_left lo mp.le,
    congrArg (fun z => m*z) ke,mul_pos mp (show 0< m-22*h by omega)]
end AftdLinearExpansion

namespace AftdLinearExpansion
private theorem proper_positive_triangle_in_a_planar_atom_has_a_deficient_cofactor
    (P : Fin 3 → ℤ×ℤ) (N : Fin 3 → ℤ) (pos : ∀ i,0≤planar_three_cofactor P i) (wide : 0<planar_three_cofactor P 0+planar_three_cofactor P 1+planar_three_cofactor P 2)
    (pure : ∀ u : Fin 3 → ℤ,(∀ i,0≤u i ∧ u i≤N i) → planar_three_block_value P u=0 → u=0) :
    ∃ i,(davenport_triangle_weight (P 0) (P 1) (P 2):ℤ)*N i<planar_three_cofactor P i := by
  let C:=planar_three_cofactor P
  let g:=davenport_triangle_weight (P 0) (P 1) (P 2)
  have gp : 0<g := by
    change 0 < C 0+C 1+C 2 at wide
    change 0 < ((C 0).natAbs.gcd (C 1).natAbs).gcd (C 2).natAbs
    by_contra! h
    have z:=Nat.eq_zero_of_le_zero h
    simp [Nat.gcd_eq_zero_iff] at z
    omega
  have gpZ : 0<(g:ℤ) := by exact_mod_cast gp
  have dn (i) : g∣(C i).natAbs := by
    have h:=Nat.gcd_dvd_left ((C 0).natAbs.gcd (C 1).natAbs) (C 2).natAbs
    fin_cases i
    · exact h.trans (Nat.gcd_dvd_left ..)
    · exact h.trans (Nat.gcd_dvd_right ..)
    · exact Nat.gcd_dvd_right .. 
  have dv (i) : (g:ℤ)∣C i := by
    have z : (g:ℤ) ∣ (((C i).natAbs:ℕ):ℤ) := by exact_mod_cast dn i
    rwa [Int.natCast_natAbs,abs_of_nonneg (pos i)] at z
  choose u hu using dv
  have up (i) : 0≤u i := by
    have e:=hu i;have p:=pos i
    change 0≤C i at p
    rw [e] at p;exact (mul_nonneg_iff_of_pos_left gpZ).mp p
  by_contra! full
  have fit (i) : 0≤u i ∧ u i≤N i := by
    refine ⟨up i,?_⟩
    apply (mul_le_mul_iff_right₀ gpZ).mp
    rw [←hu];exact full i
  have zero : planar_three_block_value P C=0 := by
    apply Prod.ext <;> dsimp [C,planar_three_block_value,planar_three_cofactor,davenport_det] <;> ring
  have z : planar_three_block_value P u=0 := by
    have x:=congrArg Prod.fst zero;have y:=congrArg Prod.snd zero
    change C 0*(P 0).1+C 1*(P 1).1+C 2*(P 2).1=0 at x
    change C 0*(P 0).2+C 1*(P 1).2+C 2*(P 2).2=0 at y
    rw [hu 0,hu 1,hu 2] at x y
    apply Prod.ext
    · change u 0*(P 0).1+u 1*(P 1).1+u 2*(P 2).1=0
      apply mul_left_cancel₀ gpZ.ne';linear_combination x
    · change u 0*(P 0).2+u 1*(P 1).2+u 2*(P 2).2=0
      apply mul_left_cancel₀ gpZ.ne';linear_combination y
  have all:=pure u fit z
  change 0 < C 0+C 1+C 2 at wide
  simp [hu,all] at wide


end AftdLinearExpansion

namespace AftdLinearExpansion
private def ha_sequence {ι : Type*} (P : Fin 3 → ℤ×ℤ) (N : Fin 3 → ℕ) (Q : ι → ℤ×ℤ) (Z : Finset ι) :=
  replicate (N 0) (P 0)+replicate (N 1) (P 1)+replicate (N 2) (P 2)+Z.val.map Q

private theorem ha_card {ι : Type*} (P : Fin 3 → ℤ×ℤ) (N : Fin 3 → ℕ) (Q : ι → ℤ×ℤ) (Z : Finset ι) :
    (ha_sequence P N Q Z).card=N 0+N 1+N 2+Z.card := by simp [ha_sequence]

private theorem ha_coords {ι : Type*} (P : Fin 3 → ℤ×ℤ) (N : Fin 3 → ℕ) (Q : ι → ℤ×ℤ) (Z : Finset ι) :
    (ha_sequence P N Q Z).sum=((planar_three_block_value P (fun i => (N i:ℤ))).1+∑ j∈Z,(Q j).1,
      (planar_three_block_value P (fun i => (N i:ℤ))).2+∑ j∈Z,(Q j).2) := by
  have x : (Z.val.map Q).sum.1=∑ j∈Z,(Q j).1 := map_sum (AddMonoidHom.fst ℤ ℤ) Q Z
  have y : (Z.val.map Q).sum.2=∑ j∈Z,(Q j).2 := map_sum (AddMonoidHom.snd ℤ ℤ) Q Z
  simp only [ha_sequence,sum_add,sum_replicate]
  apply Prod.ext <;> simp [planar_three_block_value,nsmul_eq_mul] <;> first | exact x | exact y

private theorem ha_min {ι : Type*} [Fintype ι] (P : Fin 3 → ℤ×ℤ) (N : Fin 3 → ℕ) (Q : ι → ℤ×ℤ)
    (amin : multiset_is_minimal_zero_sum (ha_sequence P N Q Finset.univ))
    (y : Fin 3 → ℤ) (Z : Finset ι) (bounds : ∀ i,0≤y i ∧ y i≤N i)
    (sx : (planar_three_block_value P y).1+(∑ j∈Z,(Q j).1)=0)
    (sy : (planar_three_block_value P y).2+(∑ j∈Z,(Q j).2)=0) :
    (y=0 ∧ Z=∅) ∨ (y=(fun i => (N i:ℤ)) ∧ Z=Finset.univ) := by
  classical
  let n (i) := (y i).toNat
  have back (i) : (n i:ℤ)=y i:=Int.toNat_of_nonneg (bounds i).1
  have nn (i) : n i≤N i := by have b:=bounds i;have z:=back i;omega
  have sub : ha_sequence P n Q Z≤ha_sequence P N Q Finset.univ := by
    dsimp only [ha_sequence];apply add_le_add
    · exact add_le_add (add_le_add ((replicate_le_replicate _).mpr (nn 0)) ((replicate_le_replicate _).mpr (nn 1))) ((replicate_le_replicate _).mpr (nn 2))
    · exact map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ Z))
  have bal : (ha_sequence P n Q Z).sum=0 := by rw [ha_coords,funext back];exact Prod.ext sx sy
  have h0:=nn 0;have h1:=nn 1;have h2:=nn 2
  by_cases empty : ha_sequence P n Q Z=0
  · have c:=congrArg card empty;rw [ha_card,card_zero] at c
    refine Or.inl ⟨?_,Finset.card_eq_zero.mp (by omega)⟩
    funext i
    have v0:=back 0; have v1:=back 1; have v2:=back 2
    fin_cases i <;> first | change y 0=0 | change y 1=0 | change y 2=0
    all_goals omega
  · have c:=congrArg card (amin.2.2 _ sub empty bal)
    rw [ha_card,ha_card] at c
    have less : Z.card≤(Finset.univ : Finset ι).card:=Finset.card_le_card (Finset.subset_univ _)
    refine Or.inr ⟨?_,Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by omega)⟩
    funext i
    have v0:=back 0; have v1:=back 1; have v2:=back 2
    fin_cases i <;> first | change y 0=(N 0:ℤ) | change y 1=(N 1:ℤ) | change y 2=(N 2:ℤ)
    all_goals omega

private theorem near_square_atom_has_at_least_radius_occurrences_outside_any_two_support_sites
    (m : ℕ) (hm : 2≤ m) (S : Multiset (ℤ×ℤ)) (box : ∀ p∈S,p∈int_box_two m)
    (atom : multiset_is_minimal_zero_sum S) (near : 4*(m:ℤ)^2-2*m≤S.card)
    (a b : ℤ×ℤ) (av : a∈S) (bv : b∈S) (ne : a≠b) :
    m ≤ (S.filter (fun p => p≠a ∧ p≠b)).card := by
  by_contra! low
  have b:=(square_atom_two_site_concentration_threshold_is_sharp m hm).1 S box atom a av b bv ne low
  have ml : 2*m+1 ≤ 4*m^2 := by nlinarith [Nat.mul_le_mul_right m hm]
  have h : (S.card:ℤ)≤((4*m^2-2*m-1:ℕ):ℤ) := by exact_mod_cast b
  rw [Nat.cast_sub (by omega : 1≤4*m^2-2*m),Nat.cast_sub (by omega : 2*m≤4*m^2)] at h
  push_cast at h
  omega


end AftdLinearExpansion

namespace AftdLinearExpansion
private theorem grid_det {m : ℕ} {b c p : ℤ×ℤ}
    (bb : b∈int_box_two m) (bc : c∈int_box_two m) (bp : p∈int_box_two m)
    (mp : 2≤ m) (big : 4*(m:ℤ)^2-2*m < |davenport_det p (b-c)|) :
    m ∣ davenport_triangle_weight b c p := by
  have bx:=few_box b bb
  have cx:=few_box c bc
  have px:=few_box p bp
  have mx : 0<(m:ℤ) := by omega
  have x : |b.1-c.1|≤2*(m:ℤ) := abs_le.mpr (by omega)
  have y : |b.2-c.2|≤2*(m:ℤ) := abs_le.mpr (by omega)
  have u : |p.1|≤(m:ℤ) := abs_le.mpr (by omega)
  have v : |p.2|≤(m:ℤ) := abs_le.mpr (by omega)
  have t:=abs_sub (p.1*(b.2-c.2)) (p.2*(b.1-c.1))
  rw [abs_mul,abs_mul] at t
  change 4*(m:ℤ)^2-2*m < |p.1*(b.2-c.2)-p.2*(b.1-c.1)| at big
  have z:=big.trans_le t
  have q : 2*(m:ℤ) ≤ |p.1|+|p.2| := by
    by_contra! h
    linarith only [z,mul_le_mul_of_nonneg_left y (abs_nonneg p.1),
      mul_le_mul_of_nonneg_left x (abs_nonneg p.2),
      mul_le_mul_of_nonneg_left (show |p.1|+|p.2|≤2*(m:ℤ)-1 by omega) mx.le]
  have s : 4*(m:ℤ)-1 ≤ |b.1-c.1|+|b.2-c.2| := by
    by_contra! h
    linarith only [z,mul_le_mul_of_nonneg_right u (abs_nonneg (b.2-c.2)),
      mul_le_mul_of_nonneg_right v (abs_nonneg (b.1-c.1)),
      mul_le_mul_of_nonneg_left (show |b.1-c.1|+|b.2-c.2|≤4*(m:ℤ)-2 by omega) mx.le]
  have fact (a : ℤ) (e : |a|=(m:ℤ)) : (m:ℤ) ∣ a := (dvd_abs _ _).mp (e ▸ dvd_refl _)
  have one : (m:ℤ)∣p.1:=fact _ (by omega)
  have two : (m:ℤ)∣p.2:=fact _ (by omega)
  have axis : ((m:ℤ)∣b.1 ∧ (m:ℤ)∣c.1) ∨ ((m:ℤ)∣b.2 ∧ (m:ℤ)∣c.2) := by
    rcases (show |b.1-c.1|=2*(m:ℤ) ∨ |b.2-c.2|=2*(m:ℤ) by omega) with h|h
    · have f:=abs_sub b.1 c.1
      have k:=abs_le.mpr (show -(m:ℤ)≤b.1 ∧ b.1≤(m:ℤ) by omega)
      have l:=abs_le.mpr (show -(m:ℤ)≤c.1 ∧ c.1≤(m:ℤ) by omega)
      exact Or.inl ⟨fact _ (by omega),fact _ (by omega)⟩
    · have f:=abs_sub b.2 c.2
      have k:=abs_le.mpr bx.2.2
      have l:=abs_le.mpr cx.2.2
      exact Or.inr ⟨fact _ (by omega),fact _ (by omega)⟩
  have cast (z : ℤ) (h : (m:ℤ) ∣ z) : m ∣ z.natAbs := by
    have a : (m:ℤ) ∣ (z.natAbs:ℤ) := by rw [Int.natCast_natAbs];exact (dvd_abs _ _).mpr h
    exact_mod_cast a
  apply Nat.dvd_gcd
  · exact Nat.dvd_gcd (cast _ (dvd_sub (dvd_mul_of_dvd_right two _) (dvd_mul_of_dvd_right one _)))
      (cast _ (dvd_sub (dvd_mul_of_dvd_left one _) (dvd_mul_of_dvd_left two _)))
  · apply cast
    rcases axis with ⟨r,t⟩|⟨r,t⟩
    · exact dvd_sub (dvd_mul_of_dvd_left r _) (dvd_mul_of_dvd_right t _)
    · exact dvd_sub (dvd_mul_of_dvd_right t _) (dvd_mul_of_dvd_left r _)

private theorem good_sign {m : ℕ} {a b c p : ℤ×ℤ} {W u v k : ℤ}
    (bb : b∈int_box_two m) (bc : c∈int_box_two m) (bp : p∈int_box_two m)
    (mp : 2≤ m) (area : davenport_det a b+davenport_det b c+davenport_det c a=W)
    (wide : 16*(m:ℤ)^2-9*m < 4*W) (heavy : (m:ℤ) ≤ 2*davenport_det b c)
    (prim : davenport_triangle_weight a b c=1)
    (rep : square_swap_rep a b c p u v k) :
    (0<u → 0≤u+v+k) ∧ (0<u+v+k → 0≤u) := by
  have mx : 2≤(m:ℤ):=by omega
  have half : 2*(m:ℤ)^2<W := by nlinarith only [wide,mx]
  have wp : 0<W:=by nlinarith only [half,sq_nonneg (m:ℤ)]
  have eq:=few_weight a b c p u v k W area rep
  have err:=abs_le.mp (few_error b c p bb bc bp)
  have div (large : 4*(m:ℤ)^2-2*m < |davenport_det p (b-c)|) : m ∣ u.natAbs := by
    have cyc : davenport_triangle_weight b c a=1 := by
      unfold davenport_triangle_weight at prim ⊢
      rwa [Nat.gcd_assoc,Nat.gcd_comm] at prim
    have w:=davenport_triangle_weight_dvd_third_coefficient b c a p v k u
      (by linear_combination rep.1) (by linear_combination rep.2)
    rw [cyc,mul_one] at w
    exact (grid_det bb bc bp mp large).trans w
  constructor
  · intro pos
    by_contra! bad
    have neg:=mul_nonpos_of_nonneg_of_nonpos (show 0≤davenport_det b c by omega) bad.le
    have e : u=1 := by
      by_contra! h
      linarith only [err.2,neg,eq,half,mul_le_mul_of_nonneg_left (show 2≤u by omega) wp.le]
    have dvd:=div (by
      linarith only [eq,wide,heavy,mx,le_abs_self (davenport_det p (b-c)),
        mul_le_mul_of_nonneg_left (show u+v+k≤ -1 by omega) (show 0≤davenport_det b c by omega),
        mul_le_mul_of_nonneg_left (show 1≤u from pos) wp.le])
    rw [e,Int.natAbs_one] at dvd
    have:=Nat.le_of_dvd (by decide : 0<(1:ℕ)) dvd;omega
  · intro pos
    by_contra! bad
    have good:=mul_nonneg (show 0≤davenport_det b c by omega) pos.le
    have e : u= -1 := by
      by_contra! h
      linarith only [err.1,good,eq,half,mul_le_mul_of_nonneg_left (show u≤ -2 by omega) wp.le]
    have dvd:=div (by
      linarith only [eq,wide,heavy,mx,neg_le_abs (davenport_det p (b-c)),
        mul_le_mul_of_nonneg_left (show 1≤u+v+k from pos) (show 0≤davenport_det b c by omega),
        mul_le_mul_of_nonneg_left (show u≤ -1 by omega) wp.le])
    rw [e,Int.natAbs_neg,Int.natAbs_one] at dvd
    have:=Nat.le_of_dvd (by decide : 0<(1:ℕ)) dvd;omega
end AftdLinearExpansion

namespace AftdLinearExpansion
private theorem short_pair {m : ℤ} {a b : ℤ×ℤ}
    (mp : 0≤ m) (aa : |a.1|≤ m ∧ |a.2|≤ m) (bb : |b.1|≤ m ∧ |b.2|≤ m)
    (p : |a.1-b.1|≤ m ∧ |a.2-b.2|≤ m) : |davenport_det a b|≤ m^2 := by
  have aux (x y : ℤ) (hx : |x|≤ m) (hy : |y|≤ m) : |x*y|≤ m^2 := by
    rw [abs_mul,pow_two];exact mul_le_mul hx hy (abs_nonneg _) mp
  have l:=aux _ _ aa.1 bb.2
  have r:=aux _ _ aa.2 bb.1
  have basic (x y : ℤ) (dif : |x-y|≤ m) (op : x*y≤0) : |x|+|y|≤ m := by
    rcases mul_nonpos_iff.mp op with ⟨u,v⟩|⟨u,v⟩
    · rw [abs_of_nonneg u,abs_of_nonpos v];linarith only [(abs_le.mp dif).2]
    · rw [abs_of_nonpos u,abs_of_nonneg v];linarith only [(abs_le.mp dif).1]
  unfold davenport_det
  have t:=abs_sub (a.1*b.2) (a.2*b.1)
  rw [abs_mul,abs_mul] at t
  by_cases x : a.1*b.1≤0
  · linarith only [t,mul_le_mul_of_nonneg_right (basic _ _ p.1 x) mp,
      mul_le_mul_of_nonneg_left bb.2 (abs_nonneg a.1),mul_le_mul_of_nonneg_right aa.2 (abs_nonneg b.1)]
  by_cases y : a.2*b.2≤0
  · linarith only [t,mul_le_mul_of_nonneg_right (basic _ _ p.2 y) mp,
      mul_le_mul_of_nonneg_left bb.1 (abs_nonneg a.2),mul_le_mul_of_nonneg_right aa.1 (abs_nonneg b.2)]
  have z : 0<(a.1*b.2)*(a.2*b.1) := by
    nlinarith only [mul_pos (lt_of_not_ge x) (lt_of_not_ge y)]
  rw [abs_le] at l r ⊢
  rcases mul_pos_iff.mp z with ⟨u,v⟩|⟨u,v⟩ <;> omega

private theorem zero_mass {m : ℕ} {a b c p : ℤ×ℤ} {W u v k : ℤ}
    (ba : a∈int_box_two m) (bb : b∈int_box_two m) (bc : c∈int_box_two m) (bp : p∈int_box_two m)
    (area : davenport_det a b+davenport_det b c+davenport_det c a=W)
    (wide : 3*(m:ℤ)^2<W) (rep : square_swap_rep a b c p u v k)
    (alive : 0<u ∨ 0<v ∨ 0<k) (mass : u+v+k=0) : False := by
  have m0 : 0≤(m:ℤ):=by positivity
  have box (z : ℤ×ℤ) (h : z∈int_box_two m) : |z.1|≤(m:ℤ) ∧ |z.2|≤(m:ℤ) :=
    ⟨abs_le.mpr ⟨(few_box _ h).1,(few_box _ h).2.1⟩,abs_le.mpr (few_box _ h).2.2⟩
  have big (a b c : ℤ×ℤ) (A : a∈int_box_two m) (B : b∈int_box_two m) (C : c∈int_box_two m)
      (e : davenport_det a b+davenport_det b c+davenport_det c a=W)
      (x : ℤ) (x1 : |x|=1) (px : p.1=x*(a.1-b.1)) (py : p.2=x*(a.2-b.2)) : False := by
    have f:=box _ bp
    rw [px,py,abs_mul,abs_mul,x1,one_mul,one_mul] at f
    have d:=(abs_le.mp (short_pair m0 (box a A) (box b B) f)).2
    have h : davenport_det b c+davenport_det c a≤2*(m:ℤ)^2 := by
      have z:=abs_sub ((a.2-b.2)*c.1) ((a.1-b.1)*c.2)
      rw [abs_mul,abs_mul] at z
      have t:=(le_abs_self _).trans z
      unfold davenport_det
      linarith only [t,mul_le_mul f.2 (box _ C).1 (abs_nonneg _) m0,
        mul_le_mul f.1 (box _ C).2 (abs_nonneg _) m0]
    omega
  have bound (a b c : ℤ×ℤ) (B : b∈int_box_two m) (C : c∈int_box_two m)
      (e : davenport_det a b+davenport_det b c+davenport_det c a=W)
      (x y z : ℤ) (s : x+y+z=0) (h : square_swap_rep a b c p x y z) : |x|≤1 := by
    have f:=few_weight a b c p x y z W e h
    rw [s,mul_zero,zero_add] at f
    have r:=few_error b c p B C bp
    rw [←f,abs_mul,abs_of_nonneg (show 0≤W by nlinarith only [wide,sq_nonneg (m:ℤ)])] at r
    by_contra! no
    linarith only [r,wide,sq_nonneg (m:ℤ),
      mul_le_mul_of_nonneg_left (show 2≤|x| by omega) (show 0≤W by nlinarith only [wide,sq_nonneg (m:ℤ)])]
  have bc' : davenport_det b c+davenport_det c a+davenport_det a b=W:=by omega
  have ca' : davenport_det c a+davenport_det a b+davenport_det b c=W:=by omega
  obtain ⟨hx,hy⟩:=rep
  have ru:=bound a b c bb bc area u v k mass ⟨hx,hy⟩
  have rv:=bound b c a bc ba bc' v k u (by omega) ⟨by linear_combination hx,by linear_combination hy⟩
  have rk:=bound c a b ba bb ca' k u v (by omega) ⟨by linear_combination hx,by linear_combination hy⟩
  rw [abs_le] at ru rv rk
  by_cases kn : k=0
  · have ve : v= -u := by omega
    rw [kn,ve] at hx hy
    exact big a b c ba bb bc area u (by rcases le_total 0 u with h|h; rw [abs_of_nonneg h];omega;rw [abs_of_nonpos h];omega) (by linear_combination hx) (by linear_combination hy)
  by_cases un : u=0
  · have ke : k= -v := by omega
    rw [un,ke] at hx hy
    exact big b c a bb bc ba bc' v (by rcases le_total 0 v with h|h; rw [abs_of_nonneg h];omega;rw [abs_of_nonpos h];omega) (by linear_combination hx) (by linear_combination hy)
  have vn : v=0:=by omega
  have ue : u= -k:=by omega
  rw [vn,ue] at hx hy
  exact big c a b bc ba bb ca' k (by rcases le_total 0 k with h|h; rw [abs_of_nonneg h];omega;rw [abs_of_nonpos h];omega) (by linear_combination hx) (by linear_combination hy)
end AftdLinearExpansion

namespace AftdLinearExpansion
private theorem heavy_nonnegative {m : ℕ} {a b c p : ℤ×ℤ} {W u v k : ℤ}
    (ba : a∈int_box_two m) (bb : b∈int_box_two m) (bc : c∈int_box_two m) (bp : p∈int_box_two m)
    (mp : 3≤ m) (area : davenport_det a b+davenport_det b c+davenport_det c a=W)
    (wide : 16*(m:ℤ)^2-9*m < 4*W)
    (ha : (m:ℤ) ≤ 2*davenport_det b c) (hb : (m:ℤ) ≤ 2*davenport_det c a)
    (hc : (m:ℤ) ≤ 2*davenport_det a b)
    (prim : davenport_triangle_weight a b c=1)
    (rep : square_swap_rep a b c p u v k) (alive : 0<u ∨ 0<v ∨ 0<k) :
    0<u+v+k ∧ 0≤u ∧ 0≤v ∧ 0≤k := by
  have cyc (a b c : ℤ×ℤ) (e : davenport_triangle_weight a b c=1) :
      davenport_triangle_weight b c a=1 := by
    unfold davenport_triangle_weight at e ⊢
    rwa [Nat.gcd_assoc,Nat.gcd_comm] at e
  have bc' : davenport_det b c+davenport_det c a+davenport_det a b=W:=by omega
  have ca' : davenport_det c a+davenport_det a b+davenport_det b c=W:=by omega
  have ru:=good_sign bb bc bp (by omega) area wide ha prim rep
  have rv:=good_sign bc ba bp (by omega) bc' wide hb (cyc _ _ _ prim) (u:=v) (v:=k) (k:=u)
    ⟨by linear_combination rep.1,by linear_combination rep.2⟩
  have rk:=good_sign ba bb bp (by omega) ca' wide hc (cyc _ _ _ (cyc _ _ _ prim)) (u:=k) (v:=u) (k:=v)
    ⟨by linear_combination rep.1,by linear_combination rep.2⟩
  have small : 3*(m:ℤ)^2<W := by nlinarith only [wide,show 3≤(m:ℤ) by omega]
  have ne : u+v+k≠0:=zero_mass ba bb bc bp area small rep alive
  omega
end AftdLinearExpansion

namespace AftdLinearExpansion
private theorem heavy_expansion
    {ι : Type*} [Fintype ι] (m : ℕ) (hm : 3≤ m) (P : Fin 3 → ℤ×ℤ) (N : Fin 3 → ℤ)
    (Q : ι → ℤ×ℤ) (pb : ∀ i,P i∈int_box_two m) (qb : ∀ j,Q j∈int_box_two m)
    (n : ∀ i,0≤N i)
    (nonneg : ∀ i,0≤planar_three_cofactor P i)
    (heavy : ∀ i,(m:ℤ)-Fintype.card ι≤N i)
    (short : ∃ i,(davenport_triangle_weight (P 0) (P 1) (P 2):ℤ)*N i<planar_three_cofactor P i)
    (W : ℤ) (wp : 0<W) (area : davenport_det (P 0) (P 1)+davenport_det (P 1) (P 2)+davenport_det (P 2) (P 0)=W)
    (many : 2≤Fintype.card ι) (few : 128*(Fintype.card ι+1)≤ m)
    (lo : 4*(m:ℤ)^2-2*m≤(∑ i,N i)+Fintype.card ι)
    (sx : (planar_three_block_value P N).1+∑ j,(Q j).1=0)
    (sy : (planar_three_block_value P N).2+∑ j,(Q j).2=0)
    (minimal : ∀ y : Fin 3 → ℤ,∀ S : Finset ι,(∀ i,0≤y i ∧ y i≤N i) →
      (planar_three_block_value P y).1+(∑ j∈S,(Q j).1)=0 →
      (planar_three_block_value P y).2+(∑ j∈S,(Q j).2)=0 → S=∅ ∨ S=Finset.univ) :
    davenport_triangle_weight (P 0) (P 1) (P 2)=1 ∧
      (∀ i,0<planar_three_cofactor P i) ∧
      ∃ w : ι → Fin 3 → ℤ, (∀ j,(∀ i,0≤w j i) ∧ 0<∑ i,w j i ∧
         planar_three_block_value P (w j)=Q j) ∧
        ∀ i,N i+∑ j,w j i=planar_three_cofactor P i := by
  classical
  let a:=P 0;let b:=P 1;let c:=P 2
  let C:=planar_three_cofactor P
  let L:=(∑ i,N i)+(Fintype.card ι:ℤ)
  have e1 : davenport_det b c+davenport_det c a+davenport_det a b=W := by
    change davenport_det a b+davenport_det b c+davenport_det c a=W at area;omega
  have e2 : davenport_det c a+davenport_det a b+davenport_det b c=W := by omega
  have ident : (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)=W := by rw [←e1];dsimp [davenport_det];ring
  have cap : W≤4*(m:ℤ)^2 := by
    have z:=integer_square_triangle_determinant_bound m (by positivity) a b c (few_box _ (pb 0)) (few_box _ (pb 1)) (few_box _ (pb 2))
    rw [ident,abs_of_pos wp] at z;exact z
  have re (i) : L*C i ≤ W*N i+(Fintype.card ι:ℤ)*(4*(m:ℤ)^2) := by
    dsimp [L];rw [Fin.sum_univ_three]
    fin_cases i
    · exact few_reserve m a b c Q (pb 1) (pb 2) qb _ _ _ W area sx sy
    · have v:=few_reserve m b c a Q (pb 2) (pb 0) qb (N 1) (N 2) (N 0) W e1
        (by dsimp [planar_three_block_value] at sx;change N 1*b.1+N 2*c.1+N 0*a.1+_=0;linear_combination sx)
        (by dsimp [planar_three_block_value] at sy;change N 1*b.2+N 2*c.2+N 0*a.2+_=0;linear_combination sy)
      change (N 0+N 1+N 2+_)*davenport_det c a≤W*N 1+_;convert v using 1 <;> ring
    · have v:=few_reserve m c a b Q (pb 0) (pb 1) qb (N 2) (N 0) (N 1) W e2
        (by dsimp [planar_three_block_value] at sx;change N 2*c.1+N 0*a.1+N 1*b.1+_=0;linear_combination sx)
        (by dsimp [planar_three_block_value] at sy;change N 2*c.2+N 0*a.2+N 1*b.2+_=0;linear_combination sy)
      change (N 0+N 1+N 2+_)*davenport_det a b≤W*N 2+_;convert v using 1 <;> ring
  have reverse (i) : W*N i ≤ L*C i+(Fintype.card ι:ℤ)*(4*(m:ℤ)^2) := by
    dsimp [L];rw [Fin.sum_univ_three]
    fin_cases i
    · exact heavy_reverse_reserve m a b c Q (pb 1) (pb 2) qb _ _ _ W area sx sy
    · have v:=heavy_reverse_reserve m b c a Q (pb 2) (pb 0) qb (N 1) (N 2) (N 0) W e1
        (by dsimp [planar_three_block_value] at sx;change N 1*b.1+N 2*c.1+N 0*a.1+_=0;linear_combination sx)
        (by dsimp [planar_three_block_value] at sy;change N 1*b.2+N 2*c.2+N 0*a.2+_=0;linear_combination sy)
      change W*N 1≤(N 0+N 1+N 2+_)*davenport_det c a+_;convert v using 1 <;> ring
    · have v:=heavy_reverse_reserve m c a b Q (pb 0) (pb 1) qb (N 2) (N 0) (N 1) W e2
        (by dsimp [planar_three_block_value] at sx;change N 2*c.1+N 0*a.1+N 1*b.1+_=0;linear_combination sx)
        (by dsimp [planar_three_block_value] at sy;change N 2*c.2+N 0*a.2+N 1*b.2+_=0;linear_combination sy)
      change W*N 2≤(N 0+N 1+N 2+_)*davenport_det a b+_;convert v using 1 <;> ring


  have gn : 0<davenport_triangle_weight a b c := by
    by_contra! h
    have z:=Nat.eq_zero_of_le_zero h
    simp [davenport_triangle_weight,Nat.gcd_eq_zero_iff] at z
    omega
  have hpos : 1≤(Fintype.card ι:ℤ) := by exact_mod_cast (show 1≤Fintype.card ι by omega)
  have size : 128*((Fintype.card ι:ℤ)+1)≤ m := by exact_mod_cast few
  obtain ⟨one,hi,pre,weights⟩:=positive_heavy_triangle_has_primitive_large_area m (Fintype.card ι) W L
    (davenport_triangle_weight a b c) C N hpos size (by exact_mod_cast gn) wp cap lo nonneg heavy short re reverse

  have positive (i) : 0<planar_three_cofactor P i := by
    have hi : (m:ℤ)≤2*planar_three_cofactor P i := weights i
    omega
  have ab : 0<davenport_det a b:=positive 2
  have prim : davenport_triangle_weight a b c=1 := by exact_mod_cast one
  choose u v k ranges alive rep using fun j => heavy_lift P (Q j) C positive rfl prim
  let w : ι → Fin 3 → ℤ:=fun j => ![u j,v j,k j]
  let r:=fun j => u j+v j+k j
  have ex (j) : (planar_three_block_value P (w j)).1=(Q j).1 := (rep j).1.symm
  have ey (j) : (planar_three_block_value P (w j)).2=(Q j).2 := (rep j).2.symm
  have cz:=few_cofactor_vanishes P
  have shortage (j) : ∃ i,N i+w j i<C i := by
    by_contra! no
    let y:=fun i => C i-w j i
    have fits (i) : 0≤y i ∧ y i≤N i := by
      have f:=no i;have z : w j i≤C i:=ranges j i;dsimp only [y];omega
    have val : planar_three_block_value P y+Q j=0 := by
      change planar_three_block_value P C=0 at cz
      have g:=congrArg Prod.fst cz;have h:=congrArg Prod.snd cz
      apply Prod.ext
      · change (planar_three_block_value P y).1+(Q j).1=0
        rw [←ex];dsimp [planar_three_block_value,y] at g ⊢;linear_combination g
      · change (planar_three_block_value P y).2+(Q j).2=0
        rw [←ey];dsimp [planar_three_block_value,y] at h ⊢;linear_combination h
    have alt:=minimal y {j} fits (by simpa using congrArg Prod.fst val) (by simpa using congrArg Prod.snd val)
    have size:=alt.imp (congrArg Finset.card) (congrArg Finset.card);simp at size;omega
  let t:=fun i => N i+∑ j,w j i
  have zt : planar_three_block_value P t=0 := by
    have xx := congrArg (fun f : ι→ℤ => ∑ j,f j) (funext ex)
    have yy := congrArg (fun f : ι→ℤ => ∑ j,f j) (funext ey)
    dsimp only [planar_three_block_value] at xx yy sx sy
    simp only [Finset.sum_add_distrib,←Finset.sum_mul] at xx yy
    apply Prod.ext <;> dsimp [planar_three_block_value,t] <;> first | linear_combination sx+xx | linear_combination sy+yy
  obtain ⟨layer,proportional⟩:=few_cofactor_multiple P t ab prim zt
  have layerSum : W ∣ L-(Fintype.card ι:ℤ)+∑ j,r j := by
    refine ⟨layer,?_⟩
    have p0:=proportional 0;have p1:=proportional 1;have p2:=proportional 2
    change t 0=layer*davenport_det b c at p0
    change t 1=layer*davenport_det c a at p1
    change t 2=layer*davenport_det a b at p2
    dsimp [L,r];rw [Fin.sum_univ_three,Finset.sum_add_distrib,Finset.sum_add_distrib]
    change N 0+∑ j,u j=layer*davenport_det b c at p0
    change N 1+∑ j,v j=layer*davenport_det c a at p1
    change N 2+∑ j,k j=layer*davenport_det a b at p2
    change davenport_det a b+davenport_det b c+davenport_det c a=W at area
    linear_combination p0+p1+p2+layer*area
  have sp (j i) : C i*r j≤W*w j i+4*(m:ℤ)^2 := by
    have base (a b c : ℤ×ℤ) (bb : b∈int_box_two m) (bc : c∈int_box_two m)
        (u v k : ℤ) (e : davenport_det a b+davenport_det b c+davenport_det c a=W)
        (rep : square_swap_rep a b c (Q j) u v k) : davenport_det b c*(u+v+k)≤W*u+4*(m:ℤ)^2 := by
      have eq:=few_weight a b c (Q j) u v k W e rep
      have bound:=(abs_le.mp (few_error b c (Q j) bb bc (qb j))).1
      linarith only [eq,bound]
    obtain ⟨ex,ey⟩:=rep j
    fin_cases i
    · exact base a b c (pb 1) (pb 2) _ _ _ area (rep j)
    · have z:=base b c a (pb 2) (pb 0) (v j) (k j) (u j) e1
        ⟨by linear_combination ex,by linear_combination ey⟩
      change davenport_det c a*(u j+v j+k j)≤W*v j+_;convert z using 1 <;> ring
    · have z:=base c a b (pb 0) (pb 1) (k j) (u j) (v j) e2
        ⟨by linear_combination ex,by linear_combination ey⟩
      change davenport_det a b*(u j+v j+k j)≤W*k j+_;convert z using 1 <;> ring
  have spNeg (j i) : W*w j i≤C i*r j+4*(m:ℤ)^2 := by
    have base (a b c : ℤ×ℤ) (bb : b∈int_box_two m) (bc : c∈int_box_two m)
        (u v k : ℤ) (e : davenport_det a b+davenport_det b c+davenport_det c a=W)
        (rep : square_swap_rep a b c (Q j) u v k) : W*u≤davenport_det b c*(u+v+k)+4*(m:ℤ)^2 := by
      have eq:=few_weight a b c (Q j) u v k W e rep
      have bound:=(abs_le.mp (few_error b c (Q j) bb bc (qb j))).2
      linarith only [eq,bound]
    obtain ⟨ex,ey⟩:=rep j
    fin_cases i
    · exact base a b c (pb 1) (pb 2) _ _ _ area (rep j)
    · have z:=base b c a (pb 2) (pb 0) (v j) (k j) (u j) e1
        ⟨by linear_combination ex,by linear_combination ey⟩
      change W*v j≤davenport_det c a*(u j+v j+k j)+_;convert z using 1 <;> ring
    · have z:=base c a b (pb 0) (pb 1) (k j) (u j) (v j) e2
        ⟨by linear_combination ex,by linear_combination ey⟩
      change W*k j≤davenport_det a b*(u j+v j+k j)+_;convert z using 1 <;> ring

  have bot (j) : ∃ i,W-4*(m:ℤ)^2≤C i*r j := by
    obtain ⟨i,hp⟩:=alive j
    have one : 1≤w j i := by change 0<w j i at hp;omega
    have z:=mul_le_mul_of_nonneg_left one wp.le
    have e:=spNeg j i
    exact ⟨i,by nlinarith only [z,e]⟩
  have top (j) : ∃ i,C i*(r j-(W-L))≤((Fintype.card ι:ℤ)+1)*(4*(m:ℤ)^2)-W := by
    obtain ⟨i,h⟩:=shortage j
    have z:=mul_le_mul_of_nonneg_left (show N i+w j i+1≤C i by omega) wp.le
    refine ⟨i,?_⟩
    nlinarith only [z,re i,sp j i]

  have bad (Z : Finset ι)
      (fit : ∀ i,0≤C i-∑ j∈Z,w j i ∧ C i-∑ j∈Z,w j i≤N i) : Z=∅ ∨ Z=Finset.univ := by
    let y:=fun i => C i-∑ j∈Z,w j i
    have xx := congrArg (fun f : ι→ℤ => ∑ j∈Z,f j) (funext ex)
    have yy := congrArg (fun f : ι→ℤ => ∑ j∈Z,f j) (funext ey)
    change planar_three_block_value P C=0 at cz
    have g:=congrArg Prod.fst cz;have h:=congrArg Prod.snd cz
    dsimp [planar_three_block_value] at xx yy g h
    simp only [Finset.sum_add_distrib,←Finset.sum_mul] at xx yy
    clear * - xx yy g h fit minimal C w y
    apply minimal y Z fit
    · dsimp [planar_three_block_value,y];linear_combination g-xx
    · dsimp [planar_three_block_value,y];linear_combination h-yy
  have no:=no_middle m W L C N r w hpos size pre cap lo weights re sp spNeg bad
  obtain ⟨wide,total⟩:=lifts_of_few_outsiders_force_area_above_near_threshold m W L C r hpos size pre cap lo hi weights bot top no layerSum
  have single : layer=1 := by
    apply mul_left_cancel₀ wp.ne'
    have p0:=proportional 0;have p1:=proportional 1;have p2:=proportional 2
    change N 0+∑ j,u j=layer*davenport_det b c at p0
    change N 1+∑ j,v j=layer*davenport_det c a at p1
    change N 2+∑ j,k j=layer*davenport_det a b at p2
    dsimp [L,r] at total
    rw [Fin.sum_univ_three,Finset.sum_add_distrib,Finset.sum_add_distrib] at total
    linear_combination -p0-p1-p2-layer*e1-total
  refine ⟨prim,positive,w,?_,?_⟩
  · intro j
    have live : 0<u j ∨ 0<v j ∨ 0<k j := by
      obtain ⟨i,q⟩:=alive j
      fin_cases i
      · exact Or.inl q
      · exact Or.inr (Or.inl q)
      · exact Or.inr (Or.inr q)
    obtain ⟨pos,un,vn,kn⟩:=heavy_nonnegative (pb 0) (pb 1) (pb 2) (qb j) hm area wide
      (weights 0) (weights 1) (weights 2) prim (rep j) live
    refine ⟨?_,?_,Prod.ext (ex j) (ey j)⟩
    · intro i
      fin_cases i
      · exact un
      · exact vn
      · exact kn
    · rw [Fin.sum_univ_three];exact pos
  · intro i
    have q:=proportional i
    rw [single,one_mul] at q
    exact q

end AftdLinearExpansion

open AftdLinearExpansion
private theorem linear_near_expand
    {ι : Type*} [Fintype ι] (m : ℕ) (hm : 3 ≤ m) (P : Fin 3 → ℤ×ℤ) (N : Fin 3 → ℕ)
    (Q : ι → ℤ×ℤ) (pb : ∀ i,P i∈int_box_two m) (qb : ∀ j,Q j∈int_box_two m)
    (n : ∀ i,0<N i)
    (inj : Function.Injective P) 
    (many : 2≤Fintype.card ι) (few : 128*(Fintype.card ι+1) ≤ m)
    (S : Multiset (ℤ×ℤ)) (form : S=replicate (N 0) (P 0)+replicate (N 1) (P 1)+replicate (N 2) (P 2)+(Finset.univ : Finset ι).val.map Q)
    (amin : multiset_is_minimal_zero_sum S) (near : 4*(m:ℤ)^2-2*m≤S.card)
    (oriented : 0≤davenport_det (P 0) (P 1)+davenport_det (P 1) (P 2)+davenport_det (P 2) (P 0)) :
    davenport_triangle_weight (P 0) (P 1) (P 2)=1 ∧
      (∀ i : Fin 3,0<davenport_det (P (i+1)) (P (i+2))) ∧
      ∃ w : ι → Fin 3 → ℤ, (∀ j,(∀ i,0≤w j i) ∧ 0<∑ i,w j i ∧
         (Q j).1=∑ i,w j i*(P i).1 ∧ (Q j).2=∑ i,w j i*(P i).2) ∧
        ∀ i,(N i:ℤ)+∑ j,w j i=davenport_det (P (i+1)) (P (i+2)) := by
  classical
  let O:=(Finset.univ : Finset ι).val.map Q
  have oc : O.card=Fintype.card ι := by simp [O]
  have sform : S=ha_sequence P N Q Finset.univ := form
  have nat : S.card=N 0+N 1+N 2+Fintype.card ι := by rw [sform,ha_card];simp
  have atom : multiset_is_minimal_zero_sum (ha_sequence P N Q Finset.univ):=sform ▸ amin
  have z:=atom.2.1
  rw [ha_coords] at z
  have sx:=congrArg Prod.fst z;have sy:=congrArg Prod.snd z
  have g : ∀ p∈S,p∈int_box_two m := by
    intro p pv
    rw [form] at pv
    simp only [mem_add,mem_replicate,mem_map] at pv
    rcases pv with (((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩)|⟨j,_,rfl⟩)
    exact pb 0
    exact pb 1
    exact pb 2
    exact qb j
  have mv (i) : P i∈S := by
    rw [form]
    fin_cases i <;> simp [Multiset.mem_replicate,(n _).ne']
  have bound (a b : Fin 3) (ne : a≠b) := near_square_atom_has_at_least_radius_occurrences_outside_any_two_support_sites m (by omega) S g amin near (P a) (P b) (mv a) (mv b) (inj.ne ne)
  have filt (p : ℤ×ℤ → Prop) [DecidablePred p] : (O.filter p).card≤Fintype.card ι := oc ▸ card_le_card (filter_le p O)
  have frep (p : ℤ×ℤ → Prop) [DecidablePred p] (k : ℕ) (v : ℤ×ℤ) :
      (replicate k v).filter p = if p v then replicate k v else 0 := by
    by_cases h : p v
    · rw [if_pos h,filter_eq_self]
      intro x hx
      exact (mem_replicate.mp hx).2.symm ▸ h
    · rw [if_neg h,filter_eq_nil]
      intro x hx
      exact (mem_replicate.mp hx).2.symm ▸ h
  have heavy (i) : (m:ℤ)-Fintype.card ι≤N i := by
    have e01:=inj.ne (by decide : (0:Fin 3)≠1);have e02:=inj.ne (by decide : (0:Fin 3)≠2)
    have e12:=inj.ne (by decide : (1:Fin 3)≠2)
    have bh (a b : Fin 3) (ab : a≠b) := bound a b ab
    change S=replicate (N 0) (P 0)+replicate (N 1) (P 1)+replicate (N 2) (P 2)+O at form
    fin_cases i
    · have b:=bh 1 2 (by decide);have f:=filt (fun p => p≠P 1 ∧ p≠P 2)
      simp [form,filter_add,frep,e01,e02,e12] at b
      have c : m≤N 0+Fintype.card ι := b.trans (Nat.add_le_add_left f _)
      change (m:ℤ)-Fintype.card ι ≤ (N 0:ℤ)
      omega
    · have b:=bh 0 2 (by decide);have f:=filt (fun p => p≠P 0 ∧ p≠P 2)
      simp [form,filter_add,frep,e01.symm,e02,e12] at b
      have c : m≤N 1+Fintype.card ι := b.trans (Nat.add_le_add_left f _)
      change (m:ℤ)-Fintype.card ι ≤ (N 1:ℤ)
      omega
    · have b:=bh 0 1 (by decide);have f:=filt (fun p => p≠P 0 ∧ p≠P 1)
      simp [form,filter_add,frep,e01,e02.symm,e12.symm] at b
      have c : m≤N 2+Fintype.card ι := b.trans (Nat.add_le_add_left f _)
      change (m:ℤ)-Fintype.card ι ≤ (N 2:ℤ)
      omega
  let W:=davenport_det (P 0) (P 1)+davenport_det (P 1) (P 2)+davenport_det (P 2) (P 0)
  have hsize : 128*((Fintype.card ι:ℤ)+1) ≤ (m:ℤ) := by exact_mod_cast few
  have hnon : 0≤(Fintype.card ι:ℤ) := by positivity
  have small : 4*(Fintype.card ι:ℤ) ≤ (m:ℤ) := by nlinarith only [hsize,hnon,sq_nonneg (Fintype.card ι:ℤ)]
  have count (i) : m≤2*N i := by have r:=heavy i;omega
  have obox (p) (pv : p∈O) : p ∈ int_box_two m := by
    obtain ⟨j,_,rfl⟩:=mem_map.mp pv
    exact qb j
  have side (i j k : Fin 3) (ki : k≠i) (kj : k≠j)
      (order : S=replicate (N i) (P i)+replicate (N j) (P j)+replicate (N k) (P k)+O)
      (rev : davenport_det (P i) (P j)+davenport_det (P j) (P k)+davenport_det (P k) (P i)= -W) :
      0≤davenport_det (P j) (P i) := by
    by_contra! neg
    have d : 0<davenport_det (P i) (P j) := by unfold davenport_det at neg ⊢;linarith only [neg]
    have L : 4*m^2-2*m≤N i+N j+N k+O.card := by
      have len : S.card=N i+N j+N k+O.card:=by rw [order];simp
      have aux : 4*m^2≤S.card+2*m := by exact_mod_cast (show 4*(m:ℤ)^2≤(S.card:ℤ)+2*m by omega)
      omega
    have big:=linear_no_outward_side m _ _ _ _ _ _ O (pb i) (pb j) (pb k) obox
      (inj.ne ki) (inj.ne kj) d (by rw [oc];exact few) (count i) (count j) (count k) (order ▸ amin) L
    change 0≤W at oriented
    omega
  change S=replicate (N 0) (P 0)+replicate (N 1) (P 1)+replicate (N 2) (P 2)+O at form
  have ab:=side 1 0 2 (by decide) (by decide) (by rw [form];ac_rfl) (by dsimp [W,davenport_det];ring)
  have bc:=side 2 1 0 (by decide) (by decide) (by rw [form];ac_rfl) (by dsimp [W,davenport_det];ring)
  have ca:=side 0 2 1 (by decide) (by decide) (by rw [form];ac_rfl) (by dsimp [W,davenport_det];ring)
  have nonneg (i) : 0≤planar_three_cofactor P i := by
    fin_cases i
    · exact bc
    · exact ca
    · exact ab
  have wp : 0<W := by
    by_contra! no
    dsimp [W] at no
    let R:=replicate (N 0) (P 0)+replicate (N 1) (P 1)+replicate (N 2) (P 2)
    change S=R+O at form
    have ab0 : davenport_det (P 0) (P 1)=0:=by omega
    have bc0 : davenport_det (P 1) (P 2)=0:=by omega
    have ca0 : davenport_det (P 2) (P 0)=0:=by omega
    have get : ∃ v : ℤ×ℤ, v≠0 ∧ ∀ i,davenport_det v (P i)=0 := by
      unfold davenport_det at ab0 bc0 ca0
      by_cases nz : P 0=0
      · refine ⟨P 1,fun z => inj.ne (by decide : (1:Fin 3)≠0) (z.trans nz.symm),?_⟩
        intro i;fin_cases i <;> dsimp [davenport_det] <;> linarith only [ab0,bc0,ca0]
      · refine ⟨P 0,nz,?_⟩
        intro i;fin_cases i <;> dsimp [davenport_det] <;> linarith only [ab0,bc0,ca0]
    obtain ⟨v,nv,hv⟩:=get
    have line (p) (pv : p∈R) : davenport_det v p=0 := by
      simp only [R,mem_add,mem_replicate] at pv
      rcases pv with ((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩) <;> exact hv _
    have short:=length_of_a_square_atom_with_few_occurrences_off_a_line_through_zero
      m (by omega) v nv R O (form ▸ g) (form ▸ amin) line (by omega)
    rw [←form,oc] at short
    have hi : (S.card:ℤ)≤((m:ℤ)+1)*Fintype.card ι:=by exact_mod_cast short
    nlinarith only [near,hi,small,show 3≤(m:ℤ) by omega,
      mul_le_mul_of_nonneg_left small (Nat.cast_nonneg m : 0≤(m:ℤ))]
  let M:=fun i => (N i:ℤ)
  have pure (y) (bounds : ∀ i,0≤y i ∧ y i≤M i) (zero : planar_three_block_value P y=0) : y=0 := by
    have h:=ha_min P N Q atom y ∅ bounds (by simpa using congrArg Prod.fst zero) (by simpa using congrArg Prod.snd zero)
    rcases h with h|h
    · exact h.1
    · have e:=congrArg Finset.card h.2;simp at e;omega
  have short:=proper_positive_triangle_in_a_planar_atom_has_a_deficient_cofactor P M nonneg
    (by change 0<davenport_det (P 1) (P 2)+davenport_det (P 2) (P 0)+davenport_det (P 0) (P 1)
        dsimp [W] at wp;omega) pure
  have lo : 4*(m:ℤ)^2-2*m≤(∑ i,M i)+Fintype.card ι := by
    rw [nat] at near
    push_cast at near
    rw [Fin.sum_univ_three];exact near
  obtain ⟨prim,pos,w,good,fill⟩:=heavy_expansion m hm P M Q pb qb (fun i => Nat.cast_nonneg _) nonneg
    heavy short W wp rfl many few lo sx sy (fun y Z b x z => (ha_min P N Q atom y Z b x z).imp And.right And.right)
  refine ⟨prim,pos,w,?_,fill⟩
  intro j
  obtain ⟨u,v,e⟩:=good j
  rw [Fin.sum_univ_three] at v
  simp only [Fin.sum_univ_three]
  exact ⟨u,v,congrArg Prod.fst e.symm,congrArg Prod.snd e.symm⟩

open AftdLinearExpansion

theorem linear_outside_count_forces_primitive_expansion_and_three_removable_intervals
    {ι : Type*} [Fintype ι] (m : ℕ) (hm : 3 ≤ m) (P : Fin 3 → ℤ×ℤ) (N : Fin 3 → ℕ)
    (Q : ι → ℤ×ℤ) (pb : ∀ i,P i∈int_box_two m) (qb : ∀ j,Q j∈int_box_two m)
    (n : ∀ i,0<N i)
    (inj : Function.Injective P) 
    (many : 2≤Fintype.card ι) (few : 128*(Fintype.card ι+1) ≤ m)
    (S : Multiset (ℤ×ℤ)) (form : S=replicate (N 0) (P 0)+replicate (N 1) (P 1)+replicate (N 2) (P 2)+(Finset.univ : Finset ι).val.map Q)
    (amin : multiset_is_minimal_zero_sum S) (near : 4*(m:ℤ)^2-2*m≤S.card)
    (oriented : 0≤davenport_det (P 0) (P 1)+davenport_det (P 1) (P 2)+davenport_det (P 2) (P 0))
    (outside : ∀ j i,Q j≠P i) :
    davenport_triangle_weight (P 0) (P 1) (P 2)=1 ∧
    (∀ i : Fin 3,0<davenport_det (P (i+1)) (P (i+2))) ∧
    (∃ w : ι → Fin 3 → ℤ, (∀ j,(∀ i,0≤w j i) ∧ 2≤∑ i,w j i ∧
       (Q j).1=∑ i,w j i*(P i).1 ∧ (Q j).2=∑ i,w j i*(P i).2) ∧
      ∀ i,(N i:ℤ)+∑ j,w j i=davenport_det (P (i+1)) (P (i+2))) ∧
    S.card+Fintype.card ι ≤ 4*m^2-nat_least_prime_not_dvd m ∧
    ∀ (Z : Finset ι) (x : Fin 3 → ℤ),
      (∑ i,x i*(P i).1)+(∑ j∈Z,(Q j).1)=0 →
      (∑ i,x i*(P i).2)+(∑ j∈Z,(Q j).2)=0 →
      (∑ i,x i)+Z.card≤0 ∨ (S.card:ℤ)≤(∑ i,x i)+Z.card := by
  classical
  obtain ⟨prim,pos,w,lift,filled⟩:=linear_near_expand
    m hm P N Q pb qb n inj many few S form amin near oriented
  let r (j) := ∑ i,w j i
  let C:=planar_three_cofactor P
  let W:=∑ i,C i
  have live (j) : 2≤r j := by
    obtain ⟨nn,pp,x,y⟩:=lift j
    have a:=nn 0;have b:=nn 1;have c:=nn 2
    dsimp [r]
    rw [Fin.sum_univ_three] at pp x y ⊢
    by_contra! small
    rcases (show w j 0=1 ∧ w j 1=0 ∧ w j 2=0 ∨ w j 0=0 ∧ w j 1=1 ∧ w j 2=0 ∨
        w j 0=0 ∧ w j 1=0 ∧ w j 2=1 by omega) with ⟨h,k,l⟩|⟨h,k,l⟩|⟨h,k,l⟩
    · exact outside j 0 (Prod.ext (by simpa [h,k,l] using x) (by simpa [h,k,l] using y))
    · exact outside j 1 (Prod.ext (by simpa [h,k,l] using x) (by simpa [h,k,l] using y))
    · exact outside j 2 (Prod.ext (by simpa [h,k,l] using x) (by simpa [h,k,l] using y))
  refine ⟨prim,pos,⟨w,fun j => ⟨(lift j).1,live j,(lift j).2.2⟩,filled⟩,?_⟩
  have total : W=(S.card:ℤ)+∑ j,(r j-1) := by
    have h : S.card=N 0+N 1+N 2+Fintype.card ι:=by rw [form];simp
    have v : (∑ i,((N i:ℤ)+∑ j,w j i))=W:=Finset.sum_congr rfl (fun i _ => filled i)
    rw [Finset.sum_add_distrib,Finset.sum_comm,Fin.sum_univ_three] at v
    rw [h,Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Nat.cast_add]
    dsimp only [r]
    linarith only [v]
  constructor
  · have ld:=Finset.sum_le_sum (s:=(Finset.univ:Finset ι)) (f:=fun _ => (1:ℤ)) (g:=fun j => r j-1)
      (fun j _ => by have:=live j;omega)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at ld
    have cap:=primitive_signed_box_triangle_bound m (by omega) _ _ _ (pb 0) (pb 1) (pb 2) prim
    have eq : ((P 1).1-(P 0).1)*((P 2).2-(P 0).2)-((P 1).2-(P 0).2)*((P 2).1-(P 0).1)=W := by
      dsimp [W]
      rw [Fin.sum_univ_three]
      dsimp [C,planar_three_cofactor,davenport_det];ring
    rw [eq] at cap
    omega
  intro Z x sx sy
  let t (i) := x i + ∑ j∈Z,w j i
  have value (f : (ℤ×ℤ) → ℤ) (hf : ∀ j,f (Q j)=∑ i,w j i*f (P i))
      (h : (∑ i,x i*f (P i))+(∑ j∈Z,f (Q j))=0) : ∑ i,t i*f (P i)=0 := by
    simp only [t,add_mul,Finset.sum_mul,Finset.sum_add_distrib]
    rw [Finset.sum_comm (s:=Finset.univ) (t:=Z)]
    simp_rw [←hf]
    exact h
  have zx:=value Prod.fst (fun j => (lift j).2.2.1) sx
  have zy:=value Prod.snd (fun j => (lift j).2.2.2) sy
  have zero : planar_three_block_value P t=0 := by
    rw [Fin.sum_univ_three] at zx zy;exact Prod.ext zx zy
  obtain ⟨k,hk⟩:=few_cofactor_multiple P t (pos 2) prim zero
  have adj : (∑ i,x i)+Z.card+(∑ j∈Z,(r j-1))=k*W := by
    have u : ∑ i,t i=∑ i,k*C i:=Finset.sum_congr rfl (fun i _=>hk i)
    dsimp only [t] at u
    rw [Finset.sum_add_distrib,Finset.sum_comm,←Finset.mul_sum] at u
    rw [Finset.sum_sub_distrib]
    simp only [r,Finset.sum_const,nsmul_eq_mul,mul_one,W]
    linarith only [u]
  have lower (j) : 0≤r j-1:=by have:=live j;omega
  have wp : 0≤W := Finset.sum_nonneg fun i _ => (pos i).le
  by_cases kp : k≤0
  · have h:=mul_nonpos_of_nonpos_of_nonneg kp wp
    have lo : 0≤∑ j∈Z,(r j-1):=Finset.sum_nonneg fun j _ => lower j
    left;omega
  · have h:=le_mul_of_one_le_left wp (show 1≤k by omega)
    have hi : ∑ j∈Z,(r j-1)≤∑ j,(r j-1) := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun j _ _ => lower j)
    right;omega
