import AFTD.Prelude
import AFTD.Kb.NumberTheory.FrequentPlanarSitesRealizeIntermediatePricesForSmallTargets
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.SubmultisetLiftsThroughMap
import AFTD.Kb.NumberTheory.IntegerSquareTriangleDeterminantBound
import AFTD.Kb.GameTheoryEconomics.Strict
import AFTD.Kb.Tcs.F

/-!
# planar_frequent_core_square_length_bound

Topic: elementary_number_theory   Node: 23211cced64f

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1. Theorem 1 of the paper gives the exact three-site maximum. This step concerns the reduction to a primitive triangle with no fixed upper limit on the number of sites.

Fix a finite index type, a natural h, and a rational 0 < ε ≤ 1/3. There is a natural threshold N. For any positive natural m, let P be integer sites in the closed square of radius m with a pair of nonzero determinant and counts xᵢ>N totaling at least m². Assume their sum equals the sum of a multiset T of at most h square points. The only zero sum with counts nonnegative and strictly below x everywhere must be the zero vector. No submultiset of T may have its sum represented with counts strictly between 0 and x everywhere. Then (1−ε)∑xᵢ < 4m².
-/

open scoped BigOperators
namespace Tipping
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

private def corePivotPrice (x y : ℚ) (p : ℤ × ℤ) : ℚ := x*p.1 + y*p.2

private theorem ht_pivot {ι : Type*} [Fintype ι] (h v : ι → ℚ) (a : ι)
    (least : ∀ i, h a ≤ h i) (dir : 0 ≤ v a) (drop : ∃ j, v j < v a) :
    ∃ t : ℚ, ∃ b : ι, 0 ≤ t ∧ v b < v a ∧
      h b+t*v b = h a+t*v a ∧ h a ≤ h a+t*v a ∧
      ∀ i, h a+t*v a ≤ h i+t*v i := by
  classical
  let D := Finset.univ.filter (fun i => v i < v a)
  have dn : D.Nonempty := by
    obtain ⟨i,hi⟩ := drop
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let ratio := fun i => (h i-h a)/(v a-v i)
  obtain ⟨b,hb,order⟩ := Finset.exists_min_image D ratio dn
  have bd := (Finset.mem_filter.mp hb).2
  have denom : 0 < v a-v b := by linarith
  have nonneg : 0 ≤ ratio b := div_nonneg (sub_nonneg.mpr (least b)) denom.le
  have eq : ratio b*(v a-v b)=h b-h a := div_mul_cancel₀ _ denom.ne'
  refine ⟨ratio b,b,nonneg,bd,by linarith only [eq],by nlinarith only [mul_nonneg nonneg dir],?_⟩
  intro i
  by_cases vi : v i < v a
  · have cmp := order i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,vi⟩)
    have m := (le_div_iff₀ (show 0 < v a-v i by linarith)).mp (show ratio b ≤ (h i-h a)/(v a-v i) from cmp)
    linarith only [m]
  · have v0 : 0 ≤ v i-v a := by linarith
    nlinarith only [mul_nonneg nonneg v0,least i]


private theorem orient {ι : Type*} [Fintype ι] (P : ι → ℤ × ℤ) (a : ι) (u v : ℚ)
    (cl : ∀ r s : ℚ, ∃ i, corePivotPrice r s (P i) ≤ 0)
    (span : ∃ i j, davenport_det (P i) (P j) ≠ 0) (nonzero : u ≠ 0 ∨ v ≠ 0) :
    ∃ S : ℚ, 0 ≤ corePivotPrice (S*u) (S*v) (P a) ∧
      ∃ j, corePivotPrice (S*u) (S*v) (P j) < corePivotPrice (S*u) (S*v) (P a) := by
  rcases lt_trichotomy (corePivotPrice u v (P a)) 0 with neg|eq|pos
  · obtain ⟨j,hj⟩:=cl (-u) (-v)
    have plus : 0 < corePivotPrice (-u) (-v) (P a):=by dsimp [corePivotPrice] at neg ⊢;linarith
    exact ⟨-1,by simpa using plus.le,j,by simpa using hj.trans_lt plus⟩
  · by_contra! bad
    have hz (i) : corePivotPrice u v (P i)=0:=by
      have e : corePivotPrice (-u) (-v) (P a)=0:=by dsimp [corePivotPrice] at eq ⊢;linarith
      have h₁:=bad 1 (by simpa using eq.ge) i
      have h₂:=bad (-1) (by simpa using e.ge) i
      simp only [one_mul,neg_mul,eq,e] at h₁ h₂
      dsimp [corePivotPrice] at h₁ h₂ ⊢;linarith
    obtain ⟨i,j,det⟩ := span
    have D : ((P i).1:ℚ)*(P j).2-((P i).2:ℚ)*(P j).1 ≠ 0 := by
      dsimp [davenport_det] at det;exact_mod_cast det
    have hi := hz i
    have hj := hz j
    dsimp [corePivotPrice] at hi hj
    rcases nonzero with hu|hv
    · apply (mul_ne_zero hu D)
      linear_combination ((P j).2:ℚ)*hi-((P i).2:ℚ)*hj
    · apply (mul_ne_zero hv D)
      linear_combination ((P i).1:ℚ)*hj-((P j).1:ℚ)*hi

  · obtain ⟨j,hj⟩:=cl u v
    exact ⟨1,by simpa using pos.le,j,by simpa using hj.trans_lt pos⟩

private theorem ht_three {ι : Type*} [Fintype ι] (P : ι → ℤ × ℤ)
    (w : ι → ℚ) (x y : ℚ) (cl : ∀ r s : ℚ, ∃ i, corePivotPrice r s (P i) ≤ 0)
    (span : ∃ i j, davenport_det (P i) (P j) ≠ 0)
    (positive : ∀ i, 0 < (x*(P i).1+y*(P i).2)+w i) :
    ∃ (X Y : ℚ) (a b c : ι) (z : ℚ),
      0 < z ∧ (∀ i, z ≤ (X*(P i).1+Y*(P i).2)+w i) ∧
      (X*(P a).1+Y*(P a).2)+w a=z ∧ (X*(P b).1+Y*(P b).2)+w b=z ∧ (X*(P c).1+Y*(P c).2)+w c=z ∧
      davenport_det (P b-P a) (P c-P a) ≠ 0 := by
  classical
  have nonempty : (Finset.univ : Finset ι).Nonempty := by
    obtain ⟨i,_,_⟩ := span;exact ⟨i,Finset.mem_univ _⟩
  let h := fun i => corePivotPrice x y (P i)+w i
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ h nonempty

  obtain ⟨u,va,hj⟩:=orient P a 1 0 cl span (Or.inl one_ne_zero)
  simp only [mul_one,mul_zero] at va hj
  let v := fun i => corePivotPrice u 0 (P i)
  obtain ⟨t,b,_,vb,bt,up,hb⟩ := ht_pivot h v a (fun i => ha i (Finset.mem_univ _))
    va hj
  let X := x+t*u
  let H := fun i => corePivotPrice X y (P i)+w i
  have id (i) : H i=h i+t*v i := by dsimp [H,X,h,v,corePivotPrice];ring
  have eqb : H b=H a := by rw [id,id,bt]
  have minH (i) : H a ≤ H i := by rw [id,id];exact hb i
  have pos : 0 < H a := by rw [id];exact lt_of_lt_of_le (positive a) up
  have bx : (P b).1 ≠ (P a).1 := by
    intro eq;change corePivotPrice u 0 (P b) < corePivotPrice u 0 (P a) at vb
    simp only [corePivotPrice,eq,zero_mul,add_zero,lt_self_iff_false] at vb
  let d := P b-P a
  let r : ℚ := -((d.2:ℤ):ℚ)
  let s : ℚ := d.1

  have sp : s ≠ 0 := by change ((P b).1-(P a).1:ℤ) ≠ (0:ℚ);exact_mod_cast sub_ne_zero.mpr bx
  obtain ⟨sign,nonneg,drop⟩:=orient P a r s cl span (Or.inr sp)
  let V := fun i => corePivotPrice (sign*r) (sign*s) (P i)
  have vs (i) : V i=sign*corePivotPrice r s (P i) := by dsimp [V,corePivotPrice];ring
  obtain ⟨T,c,_,vc,ct,up2,hc⟩ := ht_pivot H V a minH nonneg drop
  have slope (i) : V i-V a = sign*(davenport_det d (P i-P a):ℚ) := by
    simp only [vs,corePivotPrice,r,s,d,davenport_det,Prod.fst_sub,Prod.snd_sub]
    push_cast;ring
  have tie : V b=V a := by
    have L := slope b
    have z : davenport_det d (P b-P a)=0 := by dsimp [d,davenport_det];ring
    rw [z,Int.cast_zero,mul_zero] at L;linarith
  have det : davenport_det d (P c-P a) ≠ 0 := by
    intro z;have L := slope c;rw [z,Int.cast_zero,mul_zero] at L;linarith
  have rep (i) :
      corePivotPrice (X+T*(sign*r)) (y+T*(sign*s)) (P i)+w i = H i+T*V i := by
    dsimp [H,V,corePivotPrice];ring
  refine ⟨_,_,a,b,c,H a+T*V a,lt_of_lt_of_le pos up2,fun i => (hc i).trans_eq (rep i).symm,
    rep a,?_,(rep c).trans ct,det⟩
  exact (rep b).trans (by rw [eqb,tie])

variable {ι : Type*} [Fintype ι]

private theorem signed (P : ι → ℤ × ℤ) (a b c : ι) :
    ∃ y : ι → ℤ, (∑ i,(P i).1*y i)=0 ∧ (∑ i,(P i).2*y i)=0 ∧
    ∀ r : ι → ℚ,r a=1 → r b=1 → r c=1 →
      ∑ i,r i*y i=(davenport_det (P b-P a) (P c-P a):ℚ) := by
  classical
  let A:=davenport_det (P b) (P c)
  let B:=davenport_det (P c) (P a)
  let C:=davenport_det (P a) (P b)
  let y:=fun i => (if i=a then A else 0)+(if i=b then B else 0)+(if i=c then C else 0)
  have eq (U : ι → ℤ) : (∑ i,U i*y i)=U a*A+U b*B+U c*C :=by
    simp [y,mul_add,mul_ite,Finset.sum_add_distrib]
  refine ⟨y,?_,?_,?_⟩
  · rw [eq];dsimp [A,B,C,davenport_det];ring
  · rw [eq];dsimp [A,B,C,davenport_det];ring
  intro r ra rb rc
  have id : davenport_det (P b-P a) (P c-P a)=A+B+C:=by dsimp [A,B,C,davenport_det];ring
  rw [id]
  simp [y,mul_add,mul_ite,Finset.sum_add_distrib,ra,rb,rc]

private theorem ratio (P : ι → ℤ × ℤ) (w : ι → ℚ) (X Y z : ℚ)
    (h : ι → ℚ) (hx : ∑ i,h i*(P i).1=0) (hy : ∑ i,h i*(P i).2=0)
    (zp : 0< z) :
    z * ∑ i,((X*(P i).1+Y*(P i).2+w i)/z)*h i=∑ i,w i*h i := by
  calc
    _=X*(∑ i,h i*(P i).1)+Y*(∑ i,h i*(P i).2)+∑ i,w i*h i:=by
      rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl;intro i _
      rw [←mul_assoc,mul_div_cancel₀ _ zp.ne'];ring
    _=_:=by rw [hx,hy];ring


end Tipping

open scoped BigOperators
namespace Tipping
variable {ι : Type*} [Fintype ι]
set_option maxHeartbeats 1000000

private theorem pair (P : ι → ℤ × ℤ) (span : ∃ i j, davenport_det (P i) (P j) ≠ 0)
    (p q : ℚ) (pos : ∀ i, 0 < corePivotPrice p q (P i)) :
    ∃ (a b : ι) (u v : ℚ), davenport_det (P a) (P b) ≠ 0 ∧
       corePivotPrice u v (P a)=1 ∧ corePivotPrice u v (P b)=1 ∧ (∀ i,1 ≤ corePivotPrice u v (P i)) := by
  classical
  obtain ⟨i,j,ij⟩:=span
  let h := fun k => corePivotPrice p q (P k)
  obtain ⟨a,_,least⟩ := Finset.exists_min_image Finset.univ h ⟨i,Finset.mem_univ _⟩
  have n : ∃ k,davenport_det (P a) (P k) ≠ 0:=by
    by_contra! no
    have A:=no i;have B:=no j
    have pa:=pos a
    have x : (P a).1=0:=by
      apply (mul_eq_zero.mp (show (P a).1*davenport_det (P i) (P j)=0 by
        unfold davenport_det at *;linear_combination (P i).1*B-(P j).1*A)).resolve_right ij
    have y : (P a).2=0:=by
      apply (mul_eq_zero.mp (show (P a).2*davenport_det (P i) (P j)=0 by
        unfold davenport_det at *;linear_combination (P i).2*B-(P j).2*A)).resolve_right ij
    simp [corePivotPrice,x,y] at pa
  obtain ⟨k,hk⟩:=n
  let S : ℚ:=if davenport_det (P a) (P k)<0 then 1 else -1
  let X : ℚ:=-S*(P a).2
  let Y : ℚ:=S*(P a).1
  let V := fun l => corePivotPrice X Y (P l)
  have ev (l) : V l=S*davenport_det (P a) (P l):=by
    dsimp [V,corePivotPrice,X,Y,davenport_det];push_cast;ring
  have va : V a=0:=by rw [ev];dsimp [davenport_det];ring_nf;simp
  have vk : V k < V a:=by
    rw [va,ev];dsimp [S];split <;> rename_i h'
    · rw [one_mul];exact_mod_cast h'
    · rw [neg_mul,one_mul,neg_lt_zero];exact_mod_cast (show 0 < davenport_det (P a) (P k) by omega)
  obtain ⟨t,b,_,vb,bt,_,lower⟩:=ht_pivot h V a (fun l=> least l (Finset.mem_univ _)) va.ge ⟨k,vk⟩
  have ind : davenport_det (P a) (P b)≠0:=by intro z;rw [va,ev,z] at vb;simp at vb
  let u := (p+t*X)/h a
  let v := (q+t*Y)/h a
  have id (l) : corePivotPrice u v (P l)=(h l+t*V l)/h a:=by dsimp [u,v,h,V,corePivotPrice];ring
  rw [va,mul_zero,add_zero] at bt lower
  have hp : 0< h a:=pos a
  refine ⟨a,b,u,v,ind,?_,?_,?_⟩
  · rw [id,va,mul_zero,add_zero,div_self hp.ne']
  · rw [id,bt,div_self hp.ne']
  · intro l;rw [id,le_div_iff₀ hp,one_mul];exact lower l

private theorem linear_bound {m : ℕ} (a b p : ℤ×ℤ) (u v : ℚ)
    (eq : corePivotPrice u v a=1) (eq' : corePivotPrice u v b=1)
    (boxa : |a.1|≤ m ∧ |a.2|≤ m) (boxb : |b.1|≤ m ∧ |b.2|≤ m) (boxp : |p.1|≤ m ∧ |p.2|≤ m) :
    corePivotPrice u v p*|(davenport_det a b : ℚ)| ≤ 4*(m:ℚ)^2 := by
  have id : corePivotPrice u v p*(davenport_det a b : ℚ) = (davenport_det p b:ℚ)+(davenport_det a p:ℚ):=by
    dsimp [corePivotPrice,davenport_det] at *;push_cast
    linear_combination ((p.1:ℚ)*b.2-(p.2:ℚ)*b.1)*eq+((a.1:ℚ)*p.2-(a.2:ℚ)*p.1)*eq'
  have bound (x y : ℤ×ℤ) (bx : |x.1|≤ m ∧ |x.2|≤ m) (by' : |y.1|≤ m ∧ |y.2|≤ m) :
      |(davenport_det x y:ℚ)| ≤ 2*(m:ℚ)^2:=by
    suffices |davenport_det x y| ≤ 2*(m:ℤ)^2 by exact_mod_cast this
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    have n:=Int.natCast_nonneg m
    linarith only [mul_le_mul bx.1 by'.2 (abs_nonneg _) n,mul_le_mul bx.2 by'.1 (abs_nonneg _) n]
  have big:=abs_add_le (davenport_det p b:ℚ) (davenport_det a p:ℚ)
  rw [← id,abs_mul] at big
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)).trans
    (big.trans (by linarith only [bound p b boxp boxb,bound a p boxa boxp]))

private theorem ht_sum (P : ι → ℤ×ℤ) (u v : ℚ) (z : ι → ℤ) (p : ℤ×ℤ)
    (hx : ∑ i,(P i).1*z i=p.1) (hy : ∑ i,(P i).2*z i=p.2) :
    (∑ i,corePivotPrice u v (P i)*z i)=corePivotPrice u v p := by
  simp only [corePivotPrice,←hx,←hy,Int.cast_sum,Int.cast_mul,Finset.mul_sum,add_mul,Finset.sum_add_distrib,mul_assoc]

private theorem ht_add (u v : ℚ) (p q : ℤ×ℤ) :
    corePivotPrice u v (p+q)=corePivotPrice u v p+corePivotPrice u v q:=by dsimp [corePivotPrice];push_cast;ring

end Tipping

namespace Tipping
open Multiset
open scoped BigOperators
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000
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


private theorem size_by_det (a b : ℤ×ℤ) (ne : davenport_det a b≠0)
    (T : Multiset (ℤ×ℤ))
    (minimal : ∀ U< T, ∀ r s : ℤ, U.sum.1=r*a.1+s*b.1 → U.sum.2=r*a.2+s*b.2 → U=0) :
    (T.card:ℚ) ≤ |(davenport_det a b:ℚ)| := by
  classical
  let H := planar_anchor_lattice a b
  let G := (Fin 2 → ℤ) ⧸ H
  have cardG : Nat.card G = (davenport_det a b).natAbs := planar_anchor_quotient_card a b ne
  letI : Finite G := Nat.finite_of_card_ne_zero (by rw [cardG];exact Int.natAbs_ne_zero.mpr ne)
  letI : Fintype G := Fintype.ofFinite G
  letI : DecidableEq G := Classical.decEq _
  have cardEq : Fintype.card G = (davenport_det a b).natAbs := by rwa [← Nat.card_eq_fintype_card]
  let phase (p : ℤ×ℤ) : G := H.mkQ ![p.1,p.2]
  have mapSum (V : Multiset (ℤ×ℤ)) : (V.map phase).sum=phase V.sum := by
    induction V using Multiset.induction_on with
    | empty =>
      change 0 = H.mkQ ![0,0]
      rw [show (![0,0] : Fin 2 → ℤ) = 0 by funext i;fin_cases i <;> rfl,_root_.map_zero]
    | @cons v V ih =>
      rw [map_cons,sum_cons,sum_cons,ih]
      dsimp only [phase]
      rw [← _root_.map_add]
      congr 1;funext i;fin_cases i <;> rfl
  have phaseZero (p : ℤ×ℤ) : phase p=0 ↔ ∃ u v : ℤ,p.1=u*a.1+v*b.1 ∧ p.2=u*a.2+v*b.2 := by
    dsimp only [phase];rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero];exact planar_anchor_lattice_mem ..
  have free (V : Multiset G) (le : V< T.map phase) (z : V.sum=0) : V=0:=by
    obtain ⟨U,ut,rfl⟩:=submultiset_lifts_through_map phase T V le.le
    rw [mapSum,phaseZero] at z
    obtain ⟨r,s,eq,eq'⟩:=z
    have strict : U< T:=lt_of_le_of_ne ut (fun e=> le.ne (by rw [e]))
    rw [minimal U strict r s eq eq',map_zero]
  have len:=(atom_proper_subsums_card_ge_length (T.map phase) free).trans (Finset.card_le_univ _)
  rw [card_map,cardEq] at len
  have h : (T.card:ℤ)≤ |davenport_det a b| := by
    simpa [Int.natCast_natAbs] using (Int.ofNat_le.mpr len)
  exact_mod_cast h

variable {ι : Type*} [Fintype ι]

private def lifted (P : ι → ℤ×ℤ) (T : Multiset (ℤ×ℤ)) : Prop :=
  ∃ y : ι → ℤ,(∑ i,(P i).1*y i)=T.sum.1 ∧ (∑ i,(P i).2*y i)=T.sum.2

private theorem packet (P : ι → ℤ×ℤ) (T : Multiset (ℤ×ℤ)) (a b : ι)
    (u v ε : ℚ) (ep : 0<ε) (el : 3*ε≤1)
    (total : lifted P T) (pos : 0< corePivotPrice u v T.sum)
    (gap : ∀ U ≤ T, lifted P U →
       corePivotPrice u v U.sum < ε*corePivotPrice u v T.sum ∨ (1-ε)*corePivotPrice u v T.sum < corePivotPrice u v U.sum) :
    ∃ U≤ T, lifted P U ∧ (1-ε)*corePivotPrice u v T.sum < corePivotPrice u v U.sum ∧
      ∀ V< U, ∀ r s : ℤ, V.sum.1=r*(P a).1+s*(P b).1 → V.sum.2=r*(P a).2+s*(P b).2 → V=0 := by
  classical
  let X := corePivotPrice u v T.sum
  let F := T.powerset.toFinset.filter (fun U=> lifted P U ∧ (1-ε)*X < corePivotPrice u v U.sum)
  have mem (U) : U∈F ↔ U≤ T ∧ lifted P U ∧ (1-ε)*X < corePivotPrice u v U.sum := by
    simp only [F,Finset.mem_filter,mem_toFinset,mem_powerset]
  have xp : 0< X:=pos
  obtain ⟨U,um,best⟩:= F.exists_min_image Multiset.card ⟨T,(mem T).mpr
    ⟨le_rfl,total,show (1-ε)*X < X by linarith [mul_pos ep xp]⟩⟩
  obtain ⟨ut,lift,big⟩:=(mem U).mp um
  refine ⟨U,ut,lift,big,?_⟩
  have small (R : Multiset (ℤ×ℤ)) (ru : R< U) (l : lifted P R) : corePivotPrice u v R.sum<ε*X :=
    (gap R (ru.le.trans ut) l).resolve_right
      (fun c=> (card_lt_card ru).not_ge (best R ((mem R).mpr ⟨ru.le.trans ut,l,c⟩)))
  intro V vu r s p q
  by_contra ne
  obtain ⟨R,eq⟩:=Multiset.le_iff_exists_add.mp vu.le
  have ru : R< U:=eq ▸ lt_add_of_pos_left _ (lt_of_le_of_ne (zero_le _) (Ne.symm ne))
  have liftV : lifted P V:=by
    refine ⟨fun i=> (if i=a then r else 0)+(if i=b then s else 0),?_,?_⟩
    · simp [p,mul_add,mul_ite,Finset.sum_add_distrib,mul_comm]
    · simp [q,mul_add,mul_ite,Finset.sum_add_distrib,mul_comm]
  have liftR : lifted P R:=by
    obtain ⟨y,h,k⟩:=lift
    obtain ⟨z,h',k'⟩:=liftV
    rw [eq,sum_add,Prod.fst_add] at h
    rw [eq,sum_add,Prod.snd_add] at k
    refine ⟨y-z,?_,?_⟩
    · simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,h,h'];ring
    · simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,k,k'];ring
  rw [eq,sum_add,ht_add] at big
  linarith only [big,small R ru liftR,small V vu liftV,mul_le_mul_of_nonneg_right el xp.le]

private theorem big_linear {m : ℕ} (P : ι → ℤ×ℤ) (T : Multiset (ℤ×ℤ)) (a b : ι)
    (u v ε : ℚ) (ep : 0<ε) (el : 3*ε≤1)
    (total : lifted P T) (pos : 0< corePivotPrice u v T.sum)
    (gap : ∀ U ≤ T, lifted P U →
       corePivotPrice u v U.sum < ε*corePivotPrice u v T.sum ∨ (1-ε)*corePivotPrice u v T.sum < corePivotPrice u v U.sum)
    (ind : davenport_det (P a) (P b)≠0) (ea : corePivotPrice u v (P a)=1) (eb : corePivotPrice u v (P b)=1)
    (box : ∀ i, |(P i).1|≤ m ∧ |(P i).2|≤ m) (rest : ∀ p ∈ T, |p.1|≤ m ∧ |p.2|≤ m) :
    (1-ε)*corePivotPrice u v T.sum < 4*(m:ℚ)^2 := by
  obtain ⟨U,ut,_,large,free⟩:=packet P T a b u v ε ep el total pos gap
  let D := |(davenport_det (P a) (P b):ℚ)|
  have dp : 0< D:=abs_pos.mpr (by exact_mod_cast ind)
  have le : (U.card:ℚ) ≤ D := size_by_det _ _ ind U free
  have bound (R : Multiset (ℤ×ℤ)) (rt : R≤ T) :
      corePivotPrice u v R.sum*D ≤ (R.card:ℚ)*(4*(m:ℚ)^2):=by
    induction R using Multiset.induction_on with
    | empty => simp [corePivotPrice]
    | @cons p R ih =>
      rw [sum_cons,ht_add,add_mul,card_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (_*_)]
      have sub:=le_trans (le_cons_self _ _) rt
      have hp:=rest p (mem_of_le rt (mem_cons_self ..))
      exact add_le_add (ih sub) (linear_bound _ _ _ _ _ ea eb (box a) (box b) hp)
  apply lt_of_mul_lt_mul_right _ dp.le
  exact (mul_lt_mul_of_pos_right large dp).trans_le ((bound U ut).trans
    (by rw [mul_comm (4*_ )];exact mul_le_mul_of_nonneg_right le (by positivity)))
end Tipping

open scoped BigOperators
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
namespace Tipping
variable {ι : Type*} [Fintype ι]

private theorem prod_abs {m h : ℕ} (T : Multiset (ℤ×ℤ))
    (box : ∀ p ∈ T, |p.1|≤ m ∧ |p.2|≤ m) (U : Multiset (ℤ×ℤ)) (sub : U≤ T) (small : T.card≤ h) :
    |U.sum.1|≤ (h:ℤ)*m ∧ |U.sum.2|≤ (h:ℤ)*m := by
  have cl : (U.card:ℤ)*m ≤ (h:ℤ)*m:=by
    apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
    exact_mod_cast (Multiset.card_le_card sub).trans small
  suffices |U.sum.1|≤ (U.card:ℤ)*m ∧ |U.sum.2|≤ (U.card:ℤ)*m from
    ⟨this.1.trans cl,this.2.trans cl⟩
  clear cl
  induction U using Multiset.induction_on with
  | empty => simp
  | @cons p U ih =>
    have hp:=box p (Multiset.mem_of_le sub (Multiset.mem_cons_self ..))
    have hu:=ih (le_trans (Multiset.le_cons_self _ _) sub)
    simp only [Multiset.sum_cons,Prod.fst_add,Prod.snd_add,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    exact ⟨(abs_add_le ..).trans (by linarith [hp.1,hu.1]),(abs_add_le ..).trans (by linarith [hp.2,hu.2])⟩

private theorem triangle_case {m : ℕ} (P : ι → ℤ×ℤ) (x : ι → ℤ) (w : ι → ℚ) (ε : ℚ)
    (box : ∀ i, |(P i).1|≤ m ∧ |(P i).2|≤ m)
    (span : ∃ i j, davenport_det (P i) (P j) ≠ 0)
    (wp : ∀ i, 0 < w i) (cl : ∀ r s : ℚ, ∃ i, corePivotPrice r s (P i) ≤ 0)
    (gap : ∀ f : ι → ℚ,(∀ i,0< f i) →
        (∀ y : ι → ℤ,(∑ i,(P i).1*y i)=0 → (∑ i,(P i).2*y i)=0 → (∑ i,w i*y i)=0 → (∑ i,f i*y i)=0) →
        ∀ y : ι → ℤ,(∑ i,(P i).1*y i)=0 → (∑ i,(P i).2*y i)=0 →
          0 < ∑ i,f i*y i → (1-ε)*(∑ i,f i*x i)<∑ i,f i*y i) :
    ∃ f : ι → ℚ,(∀ i,1≤ f i) ∧ (1-ε)*(∑ i,f i*x i)<4*(m:ℚ)^2 := by
  obtain ⟨X,Y,a,b,c,z,zp,least,ha,hb,hc,ind⟩:=ht_three P w 0 0 cl span (by simpa using wp)
  let r:=fun i=>(X*(P i).1+Y*(P i).2+w i)/z
  have ra : r a=1:=div_eq_of_eq_mul zp.ne' (by rw [one_mul];exact ha)
  have rb : r b=1:=div_eq_of_eq_mul zp.ne' (by rw [one_mul];exact hb)
  have rc : r c=1:=div_eq_of_eq_mul zp.ne' (by rw [one_mul];exact hc)
  have rp (i) : 1≤ r i:=(le_div_iff₀ zp).mpr (by rw [one_mul];exact least i)
  have rg:=gap r (fun i=> lt_of_lt_of_le zero_lt_one (rp i)) (by
    intro y py qy zero
    apply (mul_eq_zero.mp (show z*(∑ i,r i*y i)=0 by
      rw [←zero]
      exact ratio P w X Y z (fun i=> y i)
        (by simp_rw [mul_comm (↑(y _) : ℚ)]; exact_mod_cast py)
        (by simp_rw [mul_comm (↑(y _) : ℚ)]; exact_mod_cast qy) zp)).resolve_left zp.ne')
  obtain ⟨y,py,qy,id⟩:=signed P a b c
  have small (i) : -(m:ℤ)≤(P i).1 ∧ (P i).1≤ m ∧ -(m:ℤ)≤(P i).2 ∧ (P i).2≤ m:=
    ⟨(abs_le.mp (box i).1).1,(abs_le.mp (box i).1).2,abs_le.mp (box i).2⟩
  have upper : |(davenport_det (P b-P a) (P c-P a):ℚ)| ≤ 4*(m:ℚ)^2:=by
    have t : |davenport_det (P b-P a) (P c-P a)| ≤ 4*(m:ℤ)^2:=
      integer_square_triangle_determinant_bound _ (Int.natCast_nonneg m) _ _ _ (small a) (small b) (small c)
    exact_mod_cast t
  have ne : (∑ i,r i*y i)≠0:=by rw [id r ra rb rc];exact_mod_cast ind
  refine ⟨r,rp,lt_of_lt_of_le ?_ upper⟩
  rw [←id r ra rb rc]
  rcases ne.lt_or_gt with neg|pos
  · rw [abs_of_neg neg]
    have h:=rg (-y) (by simpa [Finset.sum_neg_distrib] using py)
      (by simpa [Finset.sum_neg_distrib] using qy) (by simpa [Finset.sum_neg_distrib] using neg)
    simpa [Finset.sum_neg_distrib] using h
  · rw [abs_of_pos pos];exact rg y py qy pos

end Tipping
open Tipping

theorem planar_frequent_core_square_length_bound
    {ι : Type*} [Fintype ι] (h : ℕ) (ε : ℚ) (ep : 0<ε) (el : 3*ε≤1) :
    ∃ N : ℕ,∀ (m : ℕ) (P : ι → ℤ×ℤ) (x : ι → ℤ) (T : Multiset (ℤ×ℤ)), 0< m →
      (∀ i,|(P i).1|≤ m ∧ |(P i).2|≤ m) → (∀ i,(N:ℤ)< x i) →
      (∃ i j,davenport_det (P i) (P j)≠0) → (m:ℤ)^2≤∑ i,x i →
      T.card≤ h → (∀ p ∈ T, |p.1|≤ m ∧ |p.2|≤ m) →
      (∑ i,(P i).1*x i)=T.sum.1 → (∑ i,(P i).2*x i)=T.sum.2 →
      (∀ y : ι → ℤ,(∀ i,0≤ y i ∧ y i< x i) →
        (∑ i,(P i).1*y i)=0 → (∑ i,(P i).2*y i)=0 → y=0) →
      (∀ U ≤ T,∀ y : ι → ℤ,(∀ i,0< y i ∧ y i< x i) →
        (∑ i,(P i).1*y i)=U.sum.1 → (∑ i,(P i).2*y i)=U.sum.2 → False) →
      (1-ε)*(∑ i,(x i:ℚ))<4*(m:ℚ)^2 := by
  obtain ⟨N,cover⟩:=frequent_planar_sites_realize_intermediate_prices_for_small_targets (ι:=ι) h ε ep el
  refine ⟨N,?_⟩
  intro m P x T mp box size span long tiny rest p q minimal avoids
  have xp (i) : 0<(x i:ℚ):=by exact_mod_cast (by have:=size i;omega : 0< x i)
  have total:=Tipping.prod_abs T rest T le_rfl tiny
  obtain ⟨w,wp,good⟩:=cover m (fun i=>(P i).1) (fun i=>(P i).2) x mp box size long
    (by rw [p];exact total.1) (by rw [q];exact total.2) minimal
  suffices ∃ f : ι → ℚ,(∀ i,1≤ f i) ∧ (1-ε)*(∑ i,f i*x i)<4*(m:ℚ)^2 by
    obtain ⟨f,fp,up⟩:=this
    apply lt_of_le_of_lt _ up
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact Finset.sum_le_sum (fun i _=> le_mul_of_one_le_left (xp i).le (fp i))
  by_cases cl : ∀ r s : ℚ, ∃ i, Tipping.corePivotPrice r s (P i) ≤ 0
  · exact Tipping.triangle_case P x w ε box span wp cl (fun f fp zero=>(good f fp zero).1)
  push Not at cl
  obtain ⟨r,s,pos⟩:=cl
  obtain ⟨a,b,u,v,ind,ea,eb,low⟩:=Tipping.pair P span r s pos
  let f:=fun i=> Tipping.corePivotPrice u v (P i)
  have fp (i) : 0< f i:=lt_of_lt_of_le zero_lt_one (low i)
  have realize:=(good f fp (by
    intro y py qy _
    rw [show (∑ i,f i*y i)=Tipping.corePivotPrice u v 0 from Tipping.ht_sum P u v y 0 py qy]
    simp [Tipping.corePivotPrice])).2
  have cost : (∑ i,f i*x i)=Tipping.corePivotPrice u v T.sum:=Tipping.ht_sum P u v x _ p q
  have tp : 0< Tipping.corePivotPrice u v T.sum:=by
    rw [←cost]
    obtain ⟨i,_,_⟩:=span
    exact Finset.sum_pos (fun i _=> mul_pos (fp i) (xp i)) ⟨i,Finset.mem_univ _⟩
  refine ⟨f,low,?_⟩
  rw [cost]
  apply Tipping.big_linear P T a b u v ε ep el ⟨x,p,q⟩ tp _ ind ea eb box rest
  rintro U ut ⟨y,py,qy⟩
  by_contra! both
  have subterm:=Tipping.prod_abs T rest U ut tiny
  have sum : (∑ i,f i*y i)=Tipping.corePivotPrice u v U.sum:=Tipping.ht_sum P u v y _ py qy
  obtain ⟨z,zp,pz,qz,_⟩:=realize y (by rw [py];exact subterm.1) (by rw [qy];exact subterm.2)
    (by rw [cost,sum];exact both.1) (by rw [cost,sum];exact both.2)
  exact avoids U ut z zp (pz.trans py) (qz.trans qy)
