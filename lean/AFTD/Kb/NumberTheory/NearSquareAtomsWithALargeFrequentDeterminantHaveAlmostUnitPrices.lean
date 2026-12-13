import AFTD.Prelude
import AFTD.Kb.NumberTheory.SquareAtomLowMultiplicityTailIsUniformlySmall
import AFTD.Kb.NumberTheory.FrequentPlanarSitesRealizeIntermediatePricesForSmallTargets
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.ThreeEqualPricesWithARelationGapGiveAPrimitiveCharacter
import AFTD.Kb.NumberTheory.IntegerSquareTriangleDeterminantBound
import AFTD.Kb.NumberTheory.SubmultisetLiftsThroughMap
import AFTD.Kb.NumberTheory.PlanarAtomSmallSumsOnDisjointBlocks
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G

/-!
# near_square_atoms_with_a_large_frequent_determinant_have_almost_unit_prices

Topic: elementary_number_theory   Node: 7ee899130f3e

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1. Theorem 1 gives the sharp three-site value and the asymptotic lower bound for unrestricted support.

For all positive rationals δ and ε, once the natural radius m is sufficiently large, take any minimal zero-sum multiset S of integer pairs in the square of radius m of length at least 4m²−2m. Assume some two sites each occur at least δm² times and their determinant has absolute value at least δm². Then for some positive integer W at most 4m² and some integral linear form, there are integer prices on sites congruent to this form modulo W whose sum over S is W and whose total absolute deviation from one, counted with multiplicity, is at most εm².
-/

open scoped BigOperators
namespace HighPricePivot
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

private def highCostPrice (x y : ℚ) (p : ℤ × ℤ) : ℚ := x*p.1 + y*p.2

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
    (cl : ∀ r s : ℚ, ∃ i, highCostPrice r s (P i) ≤ 0)
    (span : ∃ i j, davenport_det (P i) (P j) ≠ 0) (nonzero : u ≠ 0 ∨ v ≠ 0) :
    ∃ S : ℚ, 0 ≤ highCostPrice (S*u) (S*v) (P a) ∧
      ∃ j, highCostPrice (S*u) (S*v) (P j) < highCostPrice (S*u) (S*v) (P a) := by
  rcases lt_trichotomy (highCostPrice u v (P a)) 0 with neg|eq|pos
  · obtain ⟨j,hj⟩:=cl (-u) (-v)
    have plus : 0 < highCostPrice (-u) (-v) (P a):=by dsimp [highCostPrice] at neg ⊢;linarith
    exact ⟨-1,by simpa using plus.le,j,by simpa using hj.trans_lt plus⟩
  · by_contra! bad
    have hz (i) : highCostPrice u v (P i)=0:=by
      have e : highCostPrice (-u) (-v) (P a)=0:=by dsimp [highCostPrice] at eq ⊢;linarith
      have h₁:=bad 1 (by simpa using eq.ge) i
      have h₂:=bad (-1) (by simpa using e.ge) i
      simp only [one_mul,neg_mul,eq,e] at h₁ h₂
      dsimp [highCostPrice] at h₁ h₂ ⊢;linarith
    obtain ⟨i,j,det⟩ := span
    have D : ((P i).1:ℚ)*(P j).2-((P i).2:ℚ)*(P j).1 ≠ 0 := by
      dsimp [davenport_det] at det;exact_mod_cast det
    have hi := hz i
    have hj := hz j
    dsimp [highCostPrice] at hi hj
    rcases nonzero with hu|hv
    · apply (mul_ne_zero hu D)
      linear_combination ((P j).2:ℚ)*hi-((P i).2:ℚ)*hj
    · apply (mul_ne_zero hv D)
      linear_combination ((P i).1:ℚ)*hj-((P j).1:ℚ)*hi

  · obtain ⟨j,hj⟩:=cl u v
    exact ⟨1,by simpa using pos.le,j,by simpa using hj.trans_lt pos⟩

private theorem ht_three {ι : Type*} [Fintype ι] (P : ι → ℤ × ℤ)
    (w : ι → ℚ) (x y : ℚ) (cl : ∀ r s : ℚ, ∃ i, highCostPrice r s (P i) ≤ 0)
    (span : ∃ i j, davenport_det (P i) (P j) ≠ 0)
    (positive : ∀ i, 0 < (x*(P i).1+y*(P i).2)+w i) :
    ∃ (X Y : ℚ) (a b c : ι) (z : ℚ),
      0 < z ∧ (∀ i, z ≤ (X*(P i).1+Y*(P i).2)+w i) ∧
      (X*(P a).1+Y*(P a).2)+w a=z ∧ (X*(P b).1+Y*(P b).2)+w b=z ∧ (X*(P c).1+Y*(P c).2)+w c=z ∧
      davenport_det (P b-P a) (P c-P a) ≠ 0 := by
  classical
  have nonempty : (Finset.univ : Finset ι).Nonempty := by
    obtain ⟨i,_,_⟩ := span;exact ⟨i,Finset.mem_univ _⟩
  let h := fun i => highCostPrice x y (P i)+w i
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ h nonempty

  obtain ⟨u,va,hj⟩:=orient P a 1 0 cl span (Or.inl one_ne_zero)
  simp only [mul_one,mul_zero] at va hj
  let v := fun i => highCostPrice u 0 (P i)
  obtain ⟨t,b,_,vb,bt,up,hb⟩ := ht_pivot h v a (fun i => ha i (Finset.mem_univ _))
    va hj
  let X := x+t*u
  let H := fun i => highCostPrice X y (P i)+w i
  have id (i) : H i=h i+t*v i := by dsimp [H,X,h,v,highCostPrice];ring
  have eqb : H b=H a := by rw [id,id,bt]
  have minH (i) : H a ≤ H i := by rw [id,id];exact hb i
  have pos : 0 < H a := by rw [id];exact lt_of_lt_of_le (positive a) up
  have bx : (P b).1 ≠ (P a).1 := by
    intro eq;change highCostPrice u 0 (P b) < highCostPrice u 0 (P a) at vb
    simp only [highCostPrice,eq,zero_mul,add_zero,lt_self_iff_false] at vb
  let d := P b-P a
  let r : ℚ := -((d.2:ℤ):ℚ)
  let s : ℚ := d.1

  have sp : s ≠ 0 := by change ((P b).1-(P a).1:ℤ) ≠ (0:ℚ);exact_mod_cast sub_ne_zero.mpr bx
  obtain ⟨sign,nonneg,drop⟩:=orient P a r s cl span (Or.inr sp)
  let V := fun i => highCostPrice (sign*r) (sign*s) (P i)
  have vs (i) : V i=sign*highCostPrice r s (P i) := by dsimp [V,highCostPrice];ring
  obtain ⟨T,c,_,vc,ct,up2,hc⟩ := ht_pivot H V a minH nonneg drop
  have slope (i) : V i-V a = sign*(davenport_det d (P i-P a):ℚ) := by
    simp only [vs,highCostPrice,r,s,d,davenport_det,Prod.fst_sub,Prod.snd_sub]
    push_cast;ring
  have tie : V b=V a := by
    have L := slope b
    have z : davenport_det d (P b-P a)=0 := by dsimp [d,davenport_det];ring
    rw [z,Int.cast_zero,mul_zero] at L;linarith
  have det : davenport_det d (P c-P a) ≠ 0 := by
    intro z;have L := slope c;rw [z,Int.cast_zero,mul_zero] at L;linarith
  have rep (i) :
      highCostPrice (X+T*(sign*r)) (y+T*(sign*s)) (P i)+w i = H i+T*V i := by
    dsimp [H,V,highCostPrice];ring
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


end HighPricePivot
open scoped BigOperators
namespace HighPricePivot
variable {ι : Type*} [Fintype ι]
set_option maxHeartbeats 1000000

private theorem ht_sum (P : ι → ℤ×ℤ) (u v : ℚ) (z : ι → ℤ) (p : ℤ×ℤ)
    (hx : ∑ i,(P i).1*z i=p.1) (hy : ∑ i,(P i).2*z i=p.2) :
    (∑ i,highCostPrice u v (P i)*z i)=highCostPrice u v p := by
  simp only [highCostPrice,←hx,←hy,Int.cast_sum,Int.cast_mul,Finset.mul_sum,add_mul,Finset.sum_add_distrib,mul_assoc]

private theorem ht_add (u v : ℚ) (p q : ℤ×ℤ) :
    highCostPrice u v (p+q)=highCostPrice u v p+highCostPrice u v q:=by dsimp [highCostPrice];push_cast;ring

end HighPricePivot
open scoped BigOperators
namespace HighSqueeze
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
variable {n m : ℕ}
private def balance (P : Fin n → ℤ×ℤ) (x : Fin n → ℤ) :=
  (∑ i,(P i).1*x i,∑ i,(P i).2*x i)

private theorem step (P : Fin n → ℤ×ℤ) (x : Fin n → ℤ) (t : ℚ) (C : ℚ)
    (tp : 0 ≤ t) (tl : t≤1) (bound : ∀ i,|(P i).1|≤ m ∧ |(P i).2|≤ m)
    (size : (n:ℚ)≤C/2)
    (bx : |((balance P x).1:ℚ)|≤C/2*m) (by' : |((balance P x).2:ℚ)|≤C/2*m) :
    ∃ y : Fin n → ℤ,(∀ i,|(y i:ℚ)-t*x i|≤1/2) ∧
        |((balance P y).1:ℚ)|≤C*m ∧ |((balance P y).2:ℚ)|≤C*m:=by
  let y:=fun i=>round (t*x i)
  have approx (i) : |(y i:ℚ)-t*x i|≤1/2:=by rw [abs_sub_comm];exact abs_sub_round _
  have bound' (f : Fin n → ℤ) (b : ∀ i,|f i|≤ m)
      (prev : |((∑ i,f i*x i:ℤ):ℚ)|≤C/2*m) : |((∑ i,f i*y i:ℤ):ℚ)|≤C*m:=by
    have er : |∑ i,(f i:ℚ)*((y i:ℚ)-t*x i)|≤C/2*m:=by
      apply (Finset.abs_sum_le_sum_abs ..).trans
      refine (Finset.sum_le_sum (g:=fun _=>(m:ℚ)) ?_).trans ?_
      · intro i _
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) ((approx i).trans (by norm_num))).trans
          (by exact_mod_cast b i)
      · simpa using mul_le_mul_of_nonneg_right size (Nat.cast_nonneg (α:=ℚ) m)
    have e : ((∑ i,f i*y i:ℤ):ℚ)=
        (∑ i,(f i:ℚ)*((y i:ℚ)-t*x i))+t*((∑ i,f i*x i:ℤ):ℚ):=by
      push_cast;rw [Finset.mul_sum,←Finset.sum_add_distrib];exact Finset.sum_congr rfl (by intros;ring)
    rw [e];apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg tp]
    linarith only [er,prev,mul_le_of_le_one_left (abs_nonneg ((∑ i,f i*x i:ℤ):ℚ)) tl]
  exact ⟨y,approx,bound' _ (fun i=>(bound i).1) bx,bound' _ (fun i=>(bound i).2) by'⟩

private theorem estimate (p u : ℤ×ℤ) (C : ℚ)
    (b : |p.1|≤ m ∧ |p.2|≤ m) (h : |(u.1:ℚ)|≤C*m) (k : |(u.2:ℚ)|≤C*m) :
    |(davenport_det u p:ℚ)|≤2*C*(m:ℚ)^2 ∧ |(davenport_det p u:ℚ)|≤2*C*(m:ℚ)^2:=by
  have box : |(p.1:ℚ)|≤ m ∧ |(p.2:ℚ)|≤ m:=by exact_mod_cast b
  have a:=mul_le_mul h box.2 (abs_nonneg _) (le_trans (abs_nonneg _) h)
  have c:=mul_le_mul k box.1 (abs_nonneg _) (le_trans (abs_nonneg _) k)
  dsimp [davenport_det];push_cast
  constructor <;> apply (abs_sub _ _).trans <;> rw [abs_mul,abs_mul] <;> linarith only [a,c]

private theorem trimmed (P : Fin n → ℤ×ℤ) (x : Fin n → ℤ) (a b : Fin n)
    (θ δ : ℚ) (tp : 0<θ) (tl : 8*θ≤1) (dp : 0<δ) (mp : 0< m)
    (box : ∀ i,|(P i).1|≤ m ∧ |(P i).2|≤ m) (size : ∀ i, 2≤ θ*x i)
    (ha : δ*(m:ℚ)^2≤x a) (hb : δ*(m:ℚ)^2≤x b)
    (hd : δ*(m:ℚ)^2≤|(davenport_det (P a) (P b):ℚ)|)
    (C : ℚ) (cap : 2*C≤θ*(δ*(m:ℚ)^2)*δ) (dim : (n:ℚ)≤C/2)
    (bx : |((balance P x).1:ℚ)|≤C/2*m) (by' : |((balance P x).2:ℚ)|≤C/2*m) :
    ∃ z : Fin n → ℤ,(∀ i,(1-4*θ)*x i ≤ (z i:ℚ) ∧ z i≤x i) ∧
      |(balance P z).1|≤ m ∧ |(balance P z).2|≤ m:=by
  classical
  obtain ⟨y,near,ys,yt⟩:=step P x (1-2*θ) C (by linarith) (by linarith) box dim bx by'
  let u:=balance P y
  let D:ℚ:=davenport_det (P a) (P b)
  have d0 : 0< δ*(m:ℚ)^2:=by positivity
  have ne : D≠0:=abs_pos.mp (d0.trans_le hd)
  have ab : a≠b:=by rintro rfl;apply ne;dsimp [D,davenport_det];push_cast;ring
  let r:ℚ:=davenport_det u (P b)/D
  let s:ℚ:=davenport_det (P a) u/D
  have est (i) (hi : δ*(m:ℚ)^2≤ x i) (q : ℚ) (hq : |q|≤2*C*(m:ℚ)^2) :
      |(round (q/D):ℚ)|≤θ*x i+1/2:=by
    have small : |q/D|≤θ*x i:=by
      rw [abs_div];apply (div_le_iff₀ (abs_pos.mpr ne)).mpr
      apply hq.trans
      have h:=mul_le_mul (mul_le_mul_of_nonneg_left hi tp.le) hd d0.le (by linarith [size i])
      linarith only [h,mul_le_mul_of_nonneg_right cap (sq_nonneg (m:ℚ)),show D=(davenport_det (P a) (P b):ℚ) from rfl]
    rw [show (round (q/D):ℚ)=q/D-(q/D-round (q/D)) by ring]
    exact (abs_sub _ _).trans (add_le_add small (abs_sub_round _))
  have er : |(round r:ℚ)|≤θ*x a+1/2:=est a ha _ (estimate _ u C (box b) ys yt).1
  have es : |(round s:ℚ)|≤θ*x b+1/2:=est b hb _ (estimate _ u C (box a) ys yt).2
  let z:=fun i=>y i-(if i=a then round r else 0)-(if i=b then round s else 0)
  have small (f : Fin n → ℤ) (hf : ∀ i,|f i|≤ m)
      (id : ((∑ i,f i*y i:ℤ):ℚ)*D=(f a:ℚ)*davenport_det u (P b)+(f b:ℚ)*davenport_det (P a) u) :
      |∑ i,f i*z i|≤ m:=by
    have eq : ((∑ i,f i*y i:ℤ):ℚ)=f a*r+f b*s:=by
      dsimp [r,s];rw [←mul_div_assoc,←mul_div_assoc,←add_div,←id,mul_div_cancel_right₀ _ ne]
    have pe : ((∑ i,f i*z i:ℤ):ℚ)=(f a:ℚ)*(r-round r)+(f b:ℚ)*(s-round s):=by
      simp only [z,mul_sub,mul_ite,mul_zero,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      rw [Int.cast_sub,Int.cast_sub,eq,Int.cast_mul,Int.cast_mul]
      ring
    have e : |((∑ i,f i*z i:ℤ):ℚ)|≤ m:=by
      rw [pe];apply (abs_add_le _ _).trans;rw [abs_mul,abs_mul]
      have h (i) (q : ℚ) : |(f i:ℚ)| *|q-round q|≤ m*(1/2:ℚ):=
        mul_le_mul (by exact_mod_cast hf i) (abs_sub_round _) (abs_nonneg _) (by positivity)
      linarith only [h a r,h b s]
    exact_mod_cast e
  refine ⟨z,?_,small (fun i=>(P i).1) (fun i=>(box i).1) ?_,
    small (fun i=>(P i).2) (fun i=>(box i).2) ?_⟩
  · intro i
    have h : |(z i:ℚ)-y i|≤θ*x i+1/2:=by
      by_cases ia : i=a
      · subst i;simpa [z,ab] using er
      by_cases ib : i=b
      · subst i;simpa [z,ab.symm] using es
      simp only [z,if_neg ia,if_neg ib,sub_zero,sub_self,abs_zero]
      linarith [size i]
    have le : (z i:ℚ)≤x i:=by linarith only [size i,abs_le.mp h,abs_le.mp (near i)]
    exact ⟨by linarith only [size i,abs_le.mp h,abs_le.mp (near i)],by exact_mod_cast le⟩
  · dsimp [D,u,balance,davenport_det];push_cast;ring
  · dsimp [D,u,balance,davenport_det];push_cast;ring

end HighSqueeze

open scoped BigOperators
namespace HighGrowth
open Multiset
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
private theorem enumeration {α : Type*} (S : Multiset α) :
    ∃ n : ℕ, ∃ f : Fin n → α, Finset.univ.val.map f = S := by
  classical
  have bind {n : ℕ} (f : Fin n → α) (u : Finset (Fin n)) :
      u.val.map f=∑ i∈u,({f i} : Multiset α):=by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert i u ni ih =>
      rw [Finset.sum_insert ni,←ih,Finset.insert_val_of_notMem ni,Multiset.map_cons,Multiset.singleton_add]
  induction S using Multiset.induction_on with
  | empty => exact ⟨0,Fin.elim0,by simp⟩
  | @cons a S ih =>
    obtain ⟨n,f,e⟩:=ih
    refine ⟨n+1,Fin.cons a f,?_⟩
    rw [bind,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,←bind,e,Multiset.singleton_add]
private theorem singles {α : Type*} {n : ℕ} (f : Fin n → α) (s : Finset (Fin n)) :
    (∑ i∈s,({f i} : Multiset α))=s.val.map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s ni ih =>
    rw [Finset.sum_insert ni,ih,Finset.insert_val_of_notMem ni,Multiset.map_cons,Multiset.singleton_add]

private theorem atoms_bound (m : ℕ) (mp : 0< m) (S : Multiset (ℤ×ℤ))
    (atom : multiset_is_minimal_zero_sum S) (box : ∀ p∈S,|p.1|≤ m ∧ |p.2|≤ m) :
    S.card ≤ 289*m^2:=by
  obtain ⟨n,f,eq⟩:=enumeration S
  have mem (i) : f i∈S:=by rw [←eq];exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩
  have sum : (∑ i,({f i} : Multiset (ℤ×ℤ)))=S:=by
    rw [singles,eq]
  have h:=planar_atom_small_sums_on_disjoint_blocks m m (fun i=>{f i}) (sum.symm ▸ atom)
    (fun i=> by simpa using box _ (mem i)) (fun i=>{f i}) (by
      intro i p hp
      obtain rfl:=Finset.mem_singleton.mp hp
      exact ⟨(box _ (mem i)).1,(box _ (mem i)).2,_,le_rfl,by simp,Multiset.sum_singleton _⟩)
  have e : S.card=n:=by rw [←eq,Multiset.card_map];simp
  simp only [Finset.card_singleton,Finset.sum_const,smul_eq_mul,Finset.card_univ,Fintype.card_fin,mul_one] at h
  rw [e]
  exact h.trans (by nlinarith)

private theorem neg_sum (O : Multiset (ℤ×ℤ)) :
    (O.map Neg.neg).sum= -O.sum := by
  induction O using Multiset.induction_on with
  | empty => simp
  | cons a T ih => simp only [Multiset.map_cons,Multiset.sum_cons,ih,neg_add]

private theorem abs_box {m : ℕ} (p : ℤ×ℤ) (hp : p∈int_box_two m) :
    |p.1|≤ m ∧ |p.2|≤ m := by
  simpa only [int_box_two,Finset.mem_product,Finset.mem_Icc,abs_le] using hp

private def long (m : ℕ) (S : Multiset (ℤ×ℤ)) :=
  0< m ∧ multiset_is_minimal_zero_sum S ∧ (∀ p∈S,p∈int_box_two m) ∧ 3*m^2+1≤S.card

private def cut (m : ℕ) (S : Multiset (ℤ×ℤ)) (ρ ε : ℚ)
    (R O : Multiset (ℤ×ℤ)) :=
  S=R+O ∧ (O.card:ℚ)≤ε*(m:ℚ)^2 ∧ 2*m^2+1≤R.card ∧
  (∀ p∈R,ρ*(m:ℚ)^2≤S.count p ∧ R.count p=S.count p) ∧
  (∀ p∈S,ρ*(m:ℚ)^2≤S.count p → p∈R)

private theorem take_cut (ε δ : ℚ) (ep : 0<ε) (el : ε≤1) (dp : 0<δ) :
    ∃ (ρ : ℚ) (M : ℕ),0<ρ ∧ ρ≤δ ∧ ∀ m≥M,∀ S,long m S → ∃ R O,cut m S ρ ε R O:=by
  obtain ⟨q,M,p,work⟩:=square_atom_low_multiplicity_tail_is_uniformly_small ε ep
  let ρ:=min q δ
  refine ⟨ρ,M,lt_min p dp,min_le_right ..,?_⟩
  rintro m hm S ⟨mp,atom,box,len⟩
  let f:=fun p=>(S.count p:ℚ)<ρ*(m:ℚ)^2
  let R:=S.filter (fun p=>¬f p)
  let O:=S.filter f
  have eq : S=R+O:=by rw [add_comm];exact (filter_add_not f S).symm
  have l : (O.card:ℚ)≤ε*(m:ℚ)^2:=by
    apply le_trans _ (work m hm S atom box)
    exact_mod_cast card_le_card (monotone_filter_right S (p:=f) (q:=fun p=>(S.count p:ℚ)<q*(m:ℚ)^2)
      (fun _ h=>lt_of_lt_of_le h (mul_le_mul_of_nonneg_right (min_le_left q δ) (sq_nonneg (m:ℚ)))))
  have le : O.card≤ m^2:=by exact_mod_cast l.trans (mul_le_of_le_one_left (sq_nonneg (m:ℚ)) el)
  have card : S.card=R.card+O.card:=by rw [eq,card_add]
  refine ⟨R,O,eq,l,by omega,?_,?_⟩
  · intro p hp
    have h : ¬f p:=(mem_filter.mp hp).2
    exact ⟨le_of_not_gt h,count_filter_of_pos h⟩
  · intro p hp h
    exact mem_filter.mpr ⟨hp,h.not_gt⟩

private theorem large_for (c : ℚ) (cp : 0< c) (a : ℕ) :
    ∃ M : ℕ,∀ m≥M,(a:ℚ)+m< c*(m:ℚ)^2:=by
  obtain ⟨M,hM⟩:=exists_nat_gt (((a:ℚ)+1)/c)
  refine ⟨M+1,?_⟩
  intro m hm
  have v : (1:ℚ)≤ m:=by exact_mod_cast (by omega : 1≤ m)
  have h : (a:ℚ)+1< m*c:=(div_lt_iff₀ cp).mp (hM.trans_le (by exact_mod_cast (by omega : M≤ m)))
  linarith only [mul_lt_mul_of_pos_right h (show (0:ℚ)< m by linarith),
    le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℚ) a) v]

private theorem pack {m : ℕ} {S R O : Multiset (ℤ×ℤ)} {ρ ε : ℚ} (a : long m S)
    (q : cut m S ρ ε R O) (rp : 0<ρ) {K : ℕ} (hk : 289/ρ≤(K:ℚ)) :
    ∃ n≤K, ∃ (v : Fin n → ℤ×ℤ) (x : Fin n → ℤ) (T : Multiset (ℤ×ℤ)),
      R=∑ i,replicate (x i).toNat (v i) ∧ T=O.map Neg.neg ∧ Function.Injective v ∧ (∀ i,v i∈S) ∧ (∀ i,x i=(S.count (v i):ℤ)) ∧ (∀ i,ρ*(m:ℚ)^2≤x i) ∧
      (∀ p∈S,ρ*(m:ℚ)^2≤S.count p → ∃ i,v i=p) ∧
      (R.card:ℤ)=(∑ i,x i) ∧
      T.card=O.card ∧ (∀ p∈T,p∈int_box_two m) ∧
      ((∑ i,(v i).1*x i)=T.sum.1 ∧ (∑ i,(v i).2*x i)=T.sum.2) ∧
      (∀ U≤T,∀ y : Fin n → ℤ,(∀ i,0≤y i ∧ y i<x i) →
        (∑ i,(v i).1*y i)=U.sum.1 → (∑ i,(v i).2*y i)=U.sum.2 → y=0):=by
  classical
  obtain ⟨e,small,len,hd,back⟩:=q
  obtain ⟨mp,atom,box,_⟩:=a
  have cap:=atoms_bound m mp S atom (fun p hp=>abs_box p (box p hp))
  let n:=R.toFinset.card
  let E : Fin n ≃ R.toFinset := (Finset.equivFinOfCardEq (show R.toFinset.card=n from rfl)).symm
  let v : Fin n → ℤ×ℤ := fun i=>(E i).val
  let x : Fin n → ℕ := fun i=>R.count (v i)
  have mem (i) : v i∈R:=mem_toFinset.mp (E i).property
  have ex (p) (hp : p∈S) (hc : ρ*(m:ℚ)^2≤S.count p) : ∃ i,v i=p:=by
    exact ⟨E.symm ⟨p,mem_toFinset.mpr (back p hp hc)⟩,by simp [v]⟩
  have orig : R=∑ i,Multiset.replicate (x i) (v i):=by
    conv_lhs => rw [← Multiset.toFinset_sum_count_nsmul_eq R]
    rw [← Finset.sum_coe_sort]
    simpa only [Multiset.nsmul_singleton,x,v] using
      (E.sum_comp (fun p : R.toFinset => R.count p.val • ({p.val} : Multiset (ℤ×ℤ)))).symm
  have big (i) : ρ*(m:ℚ)^2≤x i:=by
    have h:=hd _ (mem i)
    dsimp [x];rw [h.2];exact h.1
  have card : R.card=∑ i,x i:=by rw [orig];simp [Multiset.card_sum]
  have bound : n≤K:=by
    have up : (R.card:ℚ)≤289*(m:ℚ)^2:=by
      exact_mod_cast (show R.card≤289*m^2 by rw [e,card_add] at cap;omega)
    have low : (n:ℚ)*(ρ*(m:ℚ)^2)≤R.card:=by
      rw [card,Nat.cast_sum]
      simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>big i)
    have nc : (n:ℚ)≤289/ρ:=by
      apply (le_div_iff₀ rp).mpr
      apply le_of_mul_le_mul_right _ (show 0<(m:ℚ)^2 by positivity)
      rw [mul_assoc];exact low.trans up
    exact_mod_cast nc.trans hk
  refine ⟨n,bound,v,(fun i=>x i),O.map Neg.neg,(by simpa using orig),rfl,(fun _ _ e => E.injective (Subtype.ext e)),fun i=>by rw [e];exact mem_add.mpr (Or.inl (mem i)),
    (fun i=>by simp [x,(hd _ (mem i)).2]),(fun i=>by exact_mod_cast big i),ex,by rw [card,Nat.cast_sum],card_map _ _,?_,?_⟩
  · intro p hp
    obtain ⟨r,hr,rfl⟩:=mem_map.mp hp
    have h:=box r (by rw [e];exact mem_add.mpr (Or.inr hr))
    simpa only [int_box_two,Finset.mem_product,Finset.mem_Icc,←abs_le,Prod.fst_neg,Prod.snd_neg,abs_neg] using h
  have np : 0<n:=by
    by_contra! no
    have u : n=0:=by omega
    have hh : R=0:=by simpa [n] using u
    rw [hh,card_zero] at len;nlinarith
  let a : Fin n:=⟨0,np⟩
  rw [e] at atom
  let M (z : Fin n → ℕ) := ∑ i, Multiset.replicate (z i) (v i)
  have sumM (z : Fin n → ℕ) : (M z).sum = ∑ i, (z i) • v i := by
    change Multiset.sumAddMonoidHom _ = _
    rw [map_sum]
    simp [Multiset.coe_sumAddMonoidHom]
  have components (z : Fin n → ℕ) :
      (M z).sum = (∑ i,(v i).1*(z i:ℤ), ∑ i,(v i).2*(z i:ℤ)) := by
    rw [sumM]
    ext <;> simp [Prod.fst_sum,Prod.snd_sum,nsmul_eq_mul,mul_comm]
  have cards (t : Fin n → ℕ) : (M t).card = ∑ i,t i:=by simp [M,Multiset.card_sum]
  have hM : R=M x:=orig
  have length : R.card=∑ i,x i:=by rw [hM,cards]
  have eq : R.sum=(O.map Neg.neg).sum:=by
    have total:=atom.2.1
    rw [Multiset.sum_add] at total
    rw [neg_sum];exact eq_neg_of_add_eq_zero_left total
  rw [hM,components] at eq
  have avoid (U : Multiset (ℤ×ℤ)) (ut : U≤ O.map Neg.neg) (y : Fin n → ℤ)
      (hy : ∀ i,0≤ y i ∧ y i< x i)
      (p : (∑ i,(v i).1*y i)=U.sum.1) (q : (∑ i,(v i).2*y i)=U.sum.2) : y=0:=by
    obtain ⟨part,ro,rfl⟩:=submultiset_lifts_through_map Neg.neg O U ut
    let z := fun i => (y i).toNat
    have zcast (i) : (z i:ℤ)=y i := Int.toNat_of_nonneg (hy i).1
    have lt (i) : z i< x i:=by have:=hy i;dsimp [z];omega
    have sub : M z ≤ R:=by
      rw [hM]
      exact Finset.sum_le_sum (fun i _=>(Multiset.replicate_le_replicate _).mpr (lt i).le)
    have free : (M z+part).sum=0:=by
      rw [Multiset.sum_add,components]
      simp only [zcast,p,q,neg_sum,Prod.mk.eta,neg_add_cancel]
    by_cases zero : M z+part=0
    · have sz:=congrArg Multiset.card zero
      rw [Multiset.card_add,cards,Multiset.card_zero] at sz
      funext i
      have hi : z i=0:=Finset.sum_eq_zero_iff.mp (by omega : (∑ i,z i)=0) i (Finset.mem_univ i)
      have:=zcast i
      change y i=(0:ℤ)
      omega
    · have full:=atom.2.2 _ (add_le_add sub ro) zero free
      have sizes:=congrArg Multiset.card full
      rw [Multiset.card_add,Multiset.card_add,cards,length] at sizes
      have smaller : (∑ i,z i)<∑ i,x i:=Finset.sum_lt_sum
        (fun i _=>(lt i).le) ⟨a,Finset.mem_univ _,lt a⟩
      have:=Multiset.card_le_card ro
      omega
  exact ⟨⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩,avoid⟩
end HighGrowth
namespace HighScatter
open Multiset
private theorem lengths (S : Multiset (ℤ×ℤ)) (m : ℕ) (box : ∀ p∈S,p∈int_box_two m) :
    |S.sum.1|≤(S.card:ℤ)*m ∧ |S.sum.2|≤(S.card:ℤ)*m:=by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons p T ih =>
    have hp:=HighGrowth.abs_box p (box p (mem_cons_self ..))
    have h:=ih (fun r hr=>box r (mem_cons_of_mem hr))
    simp only [sum_cons,Prod.fst_add,Prod.snd_add,card_cons,Nat.cast_add,Nat.cast_one]
    exact ⟨(abs_add_le ..).trans (by linarith [hp.1,h.1]),(abs_add_le ..).trans (by linarith [hp.2,h.2])⟩


end HighScatter

open scoped BigOperators
namespace HighSqueeze
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
variable {n m : ℕ}

private def pay (f : Fin n → ℚ) (y : Fin n → ℤ) : ℚ:=∑ i,f i*y i

private theorem outside (P : Fin n → ℤ×ℤ) (a b : Fin n) (δ : ℚ) (mp : 0< m) (dp : 0<δ)
    (box : ∀ i, |(P i).1|≤ m ∧ |(P i).2|≤ m)
    (hd : δ*(m:ℚ)^2≤|(davenport_det (P a) (P b):ℚ)|)
    (C : ℚ) (p : ℤ×ℤ) (u : |(p.1:ℚ)|≤C*m) (v : |(p.2:ℚ)|≤C*m) :
    ∃ r s : ℚ, |r|≤2*C/δ ∧ |s|≤2*C/δ ∧
      (p.1:ℚ)=r*(P a).1+s*(P b).1 ∧ (p.2:ℚ)=r*(P a).2+s*(P b).2:=by
  let D:ℚ:=davenport_det (P a) (P b)
  have pos : 0<δ*(m:ℚ)^2:=by positivity
  have ne : D≠0:=abs_pos.mp (pos.trans_le hd)
  have cap (Z : ℚ) (h : |Z|≤2*C*(m:ℚ)^2) : |Z/D|≤2*C/δ:=by
    have cn : 0≤C:=nonneg_of_mul_nonneg_left ((abs_nonneg _).trans u) (by positivity : (0:ℚ)< m)
    rw [abs_div,div_le_iff₀ (abs_pos.mpr ne)]
    apply h.trans
    calc
      _=2*C/δ*(δ*(m:ℚ)^2):=by field_simp
      _≤_:=mul_le_mul_of_nonneg_left hd (by positivity)
  refine ⟨davenport_det p (P b)/D,davenport_det (P a) p/D,
    cap _ (estimate _ p C (box b) u v).1,cap _ (estimate _ p C (box a) u v).2,?_,?_⟩ <;>
    field_simp <;> dsimp [D,davenport_det] <;> push_cast <;> ring

private theorem surround (P : Fin n → ℤ×ℤ) (z : Fin n → ℤ) (a b : Fin n)
    (δ : ℚ) (mp : 0< m) (dp : 0<δ)
    (box : ∀ i, |(P i).1|≤ m ∧ |(P i).2|≤ m)
    (hd : δ*(m:ℚ)^2≤|(davenport_det (P a) (P b):ℚ)|)
    (big : ∀ i,4/δ<(z i:ℚ)) (hx : |(balance P z).1|≤ m) (hy : |(balance P z).2|≤ m) :
    ∀ x y : ℚ,∃ i,HighPricePivot.highCostPrice x y (P i)≤0:=by
  intro x y
  by_contra! pos
  obtain ⟨r,s,hr,hs,e,g⟩:=outside P a b δ mp dp box hd 1 (balance P z)
    (by rw [one_mul];exact_mod_cast hx) (by rw [one_mul];exact_mod_cast hy)
  let f (i):=HighPricePivot.highCostPrice x y (P i)
  have tot : pay f z=r*f a+s*f b:=by
    have t:=HighPricePivot.ht_sum P x y z (balance P z) rfl rfl
    change pay f z=HighPricePivot.highCostPrice x y (balance P z) at t
    rw [t];dsimp [HighPricePivot.highCostPrice,f]
    linear_combination x*e+y*g
  have le (i) : f i*z i≤pay f z:=Finset.single_le_sum
    (f:=fun j=>f j*(z j:ℚ)) (fun j _=>mul_nonneg (pos j).le (le_trans (by positivity) (big j).le)) (Finset.mem_univ _)
  have h (i) (q : ℚ) (hq : |q|≤2*1/δ) : 2*(q*f i)<pay f z:=by
    have l : 2*q<(z i:ℚ):=by
      have : 4/δ=2*(2*1/δ):=by ring
      linarith only [big i,(abs_le.mp hq).2,this]
    apply lt_of_lt_of_le _ (le i);linarith only [mul_lt_mul_of_pos_left l (show 0<f i from pos i)]
  linarith only [tot,h a r hr,h b s hs]

private theorem adjust (P : Fin n → ℤ×ℤ) (z : Fin n → ℤ) (a b : Fin n)
    (δ θ : ℚ) (mp : 0< m) (dp : 0<δ) (tp : 0<θ)
    (box : ∀ i, |(P i).1|≤ m ∧ |(P i).2|≤ m)
    (hd : δ*(m:ℚ)^2≤|(davenport_det (P a) (P b):ℚ)|)
    (ha : δ*(m:ℚ)^2≤2*z a) (hb : δ*(m:ℚ)^2≤2*z b)
    (sz : ∀ i,12≤θ*z i)
    (p : ℤ×ℤ) (u : |(p.1:ℚ)|≤θ*δ^2/1000*(m:ℚ)^2*m) (v : |(p.2:ℚ)|≤θ*δ^2/1000*(m:ℚ)^2*m) :
    ∃ t : Fin n → ℤ,(∀ i,|(t i:ℚ)|≤θ*z i/12) ∧
      |p.1-(balance P t).1|≤ m ∧ |p.2-(balance P t).2|≤ m:=by
  classical
  let C:=θ*δ^2/1000*(m:ℚ)^2
  obtain ⟨r,s,hr,hs,e,g⟩:=outside P a b δ mp dp box hd C p u v
  have ab : a≠b:=by
    rintro rfl
    have h : davenport_det (P a) (P a)=0:=by dsimp [davenport_det];ring
    rw [h,Int.cast_zero,abs_zero] at hd
    exact (show 0<δ*(m:ℚ)^2 by positivity).not_ge hd
  let t := fun i=> (if i=a then round r else (0:ℤ))+(if i=b then round s else 0)
  have small (f : Fin n → ℤ) (hf : ∀ i,|f i|≤ m) (w : ℤ) (hw : (w:ℚ)=r*f a+s*f b) :
      |w-∑ i,f i*t i|≤ m:=by
    have pe : ((w-∑ i,f i*t i:ℤ):ℚ)=(f a:ℚ)*(r-round r)+(f b:ℚ)*(s-round s):=by
      simp only [t,mul_add,mul_ite,mul_zero,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      push_cast;rw [hw];ring
    suffices |((w-∑ i,f i*t i:ℤ):ℚ)|≤ m by exact_mod_cast this
    rw [pe];apply (abs_add_le _ _).trans;rw [abs_mul,abs_mul]
    have h (i) (q : ℚ) : |(f i:ℚ)| *|q-round q|≤ m*(1/2:ℚ):=
      mul_le_mul (by exact_mod_cast hf i) (abs_sub_round _) (abs_nonneg _) (by positivity)
    linarith only [h a r,h b s]
  refine ⟨t,?_,small (fun i=>(P i).1) (fun i=>(box i).1) _ e,small (fun i=>(P i).2) (fun i=>(box i).2) _ g⟩
  have rnd (q : ℚ) (hq : |q|≤2*C/δ) (i) (hi : δ*(m:ℚ)^2≤2*z i) :
      |(round q:ℚ)|≤θ*z i/12:=by
    have h : 2*C/δ=θ*(δ*(m:ℚ)^2)/500:=by dsimp [C];field_simp;ring
    have ht:=abs_sub_round q
    rw [abs_sub_comm] at ht
    rw [show (round q:ℚ)=(round q-q)+q by ring]
    apply (abs_add_le _ _).trans
    linarith only [ht,hq,h,sz i,mul_le_mul_of_nonneg_left hi tp.le]
  intro i
  by_cases ia : i=a
  · subst i;simpa [t,ab] using rnd r hr a ha
  by_cases ib : i=b
  · subst i;simpa [t,ab.symm] using rnd s hs b hb
  simp only [t,if_neg ia,if_neg ib,add_zero,Int.cast_zero,abs_zero]
  linarith only [sz i]
end HighSqueeze

open scoped BigOperators
namespace HighSqueeze
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
variable {n m : ℕ}

private theorem intermediate (P : Fin n → ℤ×ℤ) (z : Fin n → ℤ)
    (θ : ℚ) (tp : 0<θ) (tl : 10000*θ≤1) (mp : 0< m)
    (w : Fin n → ℚ) (low : ∀ i,1≤w i)
    (mn : (4-18*θ)*(m:ℚ)^2≤pay w z) (mx : pay w z≤5*(m:ℚ)^2)
    (step : ∀ y : Fin n → ℤ,|(balance P y).1|≤ m → |(balance P y).2|≤ m →
      θ*pay w z≤pay w y → pay w y≤(1-θ)*pay w z →
      ∃ v : Fin n → ℤ,balance P v=balance P y ∧
        ∀ i,θ*z i/6 < v i ∧ (v i:ℚ)< (1-θ/6)*z i)
    (p : ℤ×ℤ)
    (avoid : ∀ y : Fin n → ℤ,(∀ i,0<y i ∧ y i<z i) → balance P y=p → False)
    (cor : ∃ t : Fin n → ℤ,(∀ i,|(t i:ℚ)|≤θ*z i/12) ∧
      |p.1-(balance P t).1|≤ m ∧ |p.2-(balance P t).2|≤ m)
    (R : ℤ) (lift : ∃ y : Fin n → ℤ,balance P y=p ∧ pay w y=R) :
    (R:ℚ)<50*θ*(m:ℚ)^2 ∨ 4*(m:ℚ)^2-50*θ*(m:ℚ)^2<R:=by
  by_contra! bad
  obtain ⟨t,ts,hx,hy⟩:=cor
  obtain ⟨y,ye,yc⟩:=lift
  have small : |pay w t|≤θ*pay w z/12:=by
    rw [pay,pay,Finset.mul_sum,Finset.sum_div]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    refine Finset.sum_le_sum ?_
    intro i _
    have wp : 0≤w i:=(by linarith [low i])
    rw [abs_mul,abs_of_nonneg wp]
    linarith only [mul_le_mul_of_nonneg_left (ts i) wp]
  have vec : balance P (y-t)=p-balance P t:=by
    rw [←ye];ext <;> simp [balance,mul_sub,Finset.sum_sub_distrib]
  have val : pay w (y-t)=R-pay w t:=by
    rw [←yc];simp [pay,mul_sub,Finset.sum_sub_distrib]
  have high:=mul_le_mul_of_nonneg_left mx tp.le
  have me : 0<θ*(m:ℚ)^2:=by positivity
  obtain ⟨v,ve,inside⟩:=step (y-t)
    (by rw [vec];exact hx) (by rw [vec];exact hy)
    (by rw [val];linarith only [high,me,bad.1,(abs_le.mp small).2])
    (by rw [val];linarith only [high,me,bad.2,mn,(abs_le.mp small).1])
  apply avoid (v+t)
  · intro i
    have l : 0<(v i:ℚ)+t i:=by
      linarith only [(inside i).1,(abs_le.mp (ts i)).1,(abs_nonneg _).trans (ts i)]
    have u : (v i:ℚ)+t i<z i:=by
      linarith only [(inside i).2,(abs_le.mp (ts i)).2,(abs_nonneg _).trans (ts i)]
    simp only [Pi.add_apply];exact_mod_cast And.intro l u
  · have h : balance P (v+t)=balance P v+balance P t:=by
      ext <;> simp [balance,mul_add,Finset.sum_add_distrib]
    rw [h,ve,vec,sub_add_cancel]

private theorem arithmetic (M θ V X W : ℚ) (mp : 0<M) (tp : 0<θ) (tl : 10000*θ≤1)
    (long : (4-2*θ)*M≤X)
    (cap : (1-4*θ)*X≤V) (hi : (1-θ)*V<W) (ub : W≤4*M) :
    (4-18*θ)*M≤V ∧ V≤5*M ∧ (4-22*θ)*M≤W ∧ W<2*((1-θ)*V) ∧ X≤(4+25*θ)*M:=by
  have b:=mul_le_mul_of_nonneg_right tl mp.le
  have t:=mul_pos tp mp
  have l:=mul_le_mul_of_nonneg_left long (show 0≤1-4*θ by linarith)
  have mn : (4-18*θ)*M≤V:=by linarith only [cap,l,mul_nonneg (sq_nonneg θ) mp.le]
  have mx : V≤5*M:=by
    apply le_of_mul_le_mul_left _ (by linarith : 0<1-θ)
    linarith only [hi,ub,b,mp]
  have w : (4-22*θ)*M≤W:=by
    linarith only [hi,mul_le_mul_of_nonneg_left mn (show 0≤1-θ by linarith),mul_nonneg (sq_nonneg θ) mp.le]
  refine ⟨mn,mx,w,?_,?_⟩
  · linarith only [ub,mn,mul_le_mul_of_nonneg_left mx tp.le,mp,b]
  have k : (1-5*θ)*X≤(1-θ)*V:=by
    have xp : 0≤X:=by linarith only [long,b,mp]
    linarith only [mul_nonneg (sq_nonneg θ) xp,mul_le_mul_of_nonneg_left cap (by linarith : 0≤1-θ)]
  apply le_of_mul_le_mul_left _ (by linarith : 0<1-5*θ)
  linarith only [k,hi,ub,t,mul_le_mul_of_nonneg_left b tp.le]
end HighSqueeze

open scoped BigOperators
namespace HighSqueeze
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000
variable {n m : ℕ}

private def pricing (P : Fin n → ℤ×ℤ) (x : Fin n → ℤ) (T : Multiset (ℤ×ℤ))
    (m : ℕ) (θ : ℚ) :=
  ∃ (W u v : ℤ) (r : Fin n → ℤ),0<W ∧ W≤4*(m:ℤ)^2 ∧ (4-22*θ)*(m:ℚ)^2≤W ∧
    (∀ i,1≤r i ∧ W ∣ r i-(u*(P i).1+v*(P i).2)) ∧
    (∑ i,(r i:ℚ)*x i)≤(4+25*θ)*(m:ℚ)^2 ∧
    ∀ U≤T,∀ k : ℤ, W ∣ k-(u*U.sum.1+v*U.sum.2) →
       (k:ℚ)<50*θ*(m:ℚ)^2 ∨ 4*(m:ℚ)^2-50*θ*(m:ℚ)^2<k

private theorem cost_core (P : Fin n → ℤ×ℤ) (x z : Fin n → ℤ) (a b : Fin n) (T : Multiset (ℤ×ℤ))
    (δ θ : ℚ) (mp : 0< m) (dp : 0<δ) (tp : 0<θ) (tl : 10000*θ≤1)
    (box : ∀ i, |(P i).1|≤ m ∧ |(P i).2|≤ m)
    (hd : δ*(m:ℚ)^2≤|(davenport_det (P a) (P b):ℚ)|)
    (ha : δ*(m:ℚ)^2≤2*z a) (hb : δ*(m:ℚ)^2≤2*z b)
    (sz : ∀ i,12≤θ*z i) (xp : ∀ i,0<(x i:ℚ))
    (long : (4-2*θ)*(m:ℚ)^2≤∑ i,(x i:ℚ))
    (est : ∀ i,(1-4*θ)*x i≤(z i:ℚ) ∧ z i≤x i)
    (rest : ∀ U≤T,|(U.sum.1:ℚ)|≤θ*δ^2/1000*(m:ℚ)^2*m ∧ |(U.sum.2:ℚ)|≤θ*δ^2/1000*(m:ℚ)^2*m)
    (avoid : ∀ U≤T,∀ y : Fin n → ℤ,(∀ i,0<y i ∧ y i<x i) → balance P y=U.sum → False)
    (cl : ∀ r s : ℚ,∃ i,HighPricePivot.highCostPrice r s (P i)≤0)
    (w : Fin n → ℚ) (wp : ∀ i,0<w i)
    (gap : ∀ f : Fin n → ℚ,(∀ i,0< f i) →
        (∀ y : Fin n → ℤ,(∑ i,(P i).1*y i)=0 → (∑ i,(P i).2*y i)=0 → (∑ i,w i*y i)=0 → (∑ i,f i*y i)=0) →
        (∀ y : Fin n → ℤ,(∑ i,(P i).1*y i)=0 → (∑ i,(P i).2*y i)=0 →
          0 < ∑ i,f i*y i → (1-θ)*(∑ i,f i*z i)<∑ i,f i*y i) ∧
        ∀ y : Fin n → ℤ,|(balance P y).1|≤ m → |(balance P y).2|≤ m →
          θ*pay f z≤pay f y → pay f y≤(1-θ)*pay f z →
          ∃ t : Fin n → ℤ,balance P t=balance P y ∧
            ∀ i,θ*z i/6 < t i ∧ (t i:ℚ)< (1-θ/6)*z i) : pricing P x T m θ:=by
  have span : ∃ i j,davenport_det (P i) (P j)≠0:=by
    exact ⟨a,b,by exact_mod_cast abs_pos.mp (lt_of_lt_of_le (by positivity) hd)⟩
  obtain ⟨X,Y,iA,iB,iC,Z,zp,least,haA,hbB,hc,ind⟩:=HighPricePivot.ht_three P w 0 0 cl span (by simpa using wp)
  let r:=fun i=>(X*(P i).1+Y*(P i).2+w i)/Z
  have ra : r iA=1:=div_eq_of_eq_mul zp.ne' (by rw [one_mul];exact haA)
  have rb : r iB=1:=div_eq_of_eq_mul zp.ne' (by rw [one_mul];exact hbB)
  have rc : r iC=1:=div_eq_of_eq_mul zp.ne' (by rw [one_mul];exact hc)
  have rp (i) : 1≤ r i:=(le_div_iff₀ zp).mpr (by rw [one_mul];exact least i)
  have rg:=gap r (fun i=> lt_of_lt_of_le zero_lt_one (rp i)) (by
    intro y py qy zero
    apply (mul_eq_zero.mp (show Z*(∑ i,r i*y i)=0 by
      rw [←zero]
      exact HighPricePivot.ratio P w X Y Z (fun i=> y i)
        (by simp_rw [mul_comm (↑(y _) : ℚ)]; exact_mod_cast py)
        (by simp_rw [mul_comm (↑(y _) : ℚ)]; exact_mod_cast qy) zp)).resolve_left zp.ne')
  obtain ⟨y,py,qy,id⟩:=HighPricePivot.signed P iA iB iC
  have small (i) : -(m:ℤ)≤(P i).1 ∧ (P i).1≤ m ∧ -(m:ℤ)≤(P i).2 ∧ (P i).2≤ m:=
    ⟨(abs_le.mp (box i).1).1,(abs_le.mp (box i).1).2,abs_le.mp (box i).2⟩
  have upper : |(davenport_det (P iB-P iA) (P iC-P iA):ℚ)| ≤ 4*(m:ℚ)^2:=by
    have t : |davenport_det (P iB-P iA) (P iC-P iA)| ≤ 4*(m:ℤ)^2:=
      integer_square_triangle_determinant_bound _ (Int.natCast_nonneg m) _ _ _ (small iA) (small iB) (small iC)
    exact_mod_cast t
  have ne : (∑ i,r i*y i)≠0:=by rw [id r ra rb rc];exact_mod_cast ind
  let D:=davenport_det (P iB-P iA) (P iC-P iA)
  have high : (1-θ)*pay r z< |(D:ℚ)|:=by
    change (1-θ)*(∑ i,r i*z i)< |(davenport_det (P iB-P iA) (P iC-P iA):ℚ)|
    rw [←id r ra rb rc]
    rcases ne.lt_or_gt with neg|pos
    · rw [abs_of_neg neg]
      have h:=rg.1 (-y) (by simpa [Finset.sum_neg_distrib] using py)
        (by simpa [Finset.sum_neg_distrib] using qy) (by simpa [Finset.sum_neg_distrib] using neg)
      simpa [Finset.sum_neg_distrib] using h
    · rw [abs_of_pos pos];exact rg.1 y py qy pos
  have lo : (4-2*θ)*(m:ℚ)^2≤pay r x:=by
    apply long.trans
    exact Finset.sum_le_sum (fun i _=>le_mul_of_one_le_left (xp i).le (rp i))
  have lb : (1-4*θ)*pay r x≤pay r z:=by
    unfold pay;rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (est i).1 (by linarith [rp i])
  obtain ⟨mn,mx,L,twice,U⟩:=arithmetic _ θ _ _ _ (by positivity : 0<(m:ℚ)^2) tp tl lo lb high upper
  obtain ⟨u,v,cost,rep⟩:=three_equal_prices_with_a_relation_gap_give_a_primitive_character
    P r iA iB iC ra rb rc D rfl ind (fun y hy ky pos=>by
      have h : (1-θ)*pay r z<∑ i,r i*y i:=rg.1 y hy ky pos
      linarith only [twice,h])
  choose f hf div using cost
  refine ⟨|D|,u,v,f,abs_pos.mpr ind,by exact_mod_cast upper,by exact_mod_cast L,?_,?_,?_⟩
  · intro i;rw [abs_dvd];exact ⟨by exact_mod_cast (show (1:ℚ)≤f i by rw [←hf];exact rp i),div i⟩
  · simp_rw [←hf];exact U
  intro R rt k h
  rw [abs_dvd] at h
  obtain ⟨t,p,q,g⟩:=rep R.sum.1 R.sum.2 k h
  exact intermediate P z θ tp tl mp r rp mn mx rg.2 R.sum
    (fun y hy=>avoid R rt y (fun i=>⟨(hy i).1,(hy i).2.trans_le (est i).2⟩))
    (adjust P z a b δ θ mp dp tp box hd ha hb sz R.sum (rest R rt).1 (rest R rt).2)
    k ⟨t,Prod.ext p q,g⟩
end HighSqueeze

open scoped BigOperators
namespace HighSqueeze
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

private theorem separated_price (n : ℕ) (θ δ : ℚ) (tp : 0<θ) (tl : 10000*θ≤1) (dp : 0<δ) :
    ∃ N : ℕ,∀ (m : ℕ) (P : Fin n → ℤ×ℤ) (x : Fin n → ℤ) (a b : Fin n) (T : Multiset (ℤ×ℤ)), 0< m →
      (∀ i,|(P i).1|≤ m ∧ |(P i).2|≤ m) → (∀ i, (N:ℤ)<x i) →
      δ*(m:ℚ)^2≤x a → δ*(m:ℚ)^2≤x b →
      δ*(m:ℚ)^2≤|(davenport_det (P a) (P b):ℚ)| →
      2*(m:ℤ)^2≤ (∑ i,x i) →
      (n:ℚ)≤θ*δ^2/4*(m:ℚ)^2 →
      (4-2*θ)*(m:ℚ)^2≤∑ i,(x i:ℚ) →
      balance P x=T.sum →
      (∀ U≤T,|(U.sum.1:ℚ)|≤θ*δ^2/1000*(m:ℚ)^2*m ∧ |(U.sum.2:ℚ)|≤θ*δ^2/1000*(m:ℚ)^2*m) →
      (∀ U≤T,∀ y : Fin n → ℤ,(∀ i,0≤y i ∧ y i<x i) → balance P y=U.sum → y=0) →
      pricing P x T m θ:=by
  obtain ⟨N,h⟩:=frequent_planar_sites_realize_intermediate_prices_for_small_targets (ι:=Fin n) 1 θ tp (by linarith)
  obtain ⟨L,big⟩:=exists_nat_gt (24/θ)
  obtain ⟨K,more⟩:=exists_nat_gt (8/δ)
  refine ⟨L+K+2*N,?_⟩
  intro m P x a b T mp box size ha hb hd many dim lng eq rest avoid
  have bigX (i) : 24< θ*x i:=by
    rw [mul_comm];apply (div_lt_iff₀ tp).mp
    exact big.trans_le (by exact_mod_cast (by have:=size i;omega : (L:ℤ)≤x i))
  have p (i) : 2≤ θ*x i:=by linarith [bigX i]
  have bd : θ*δ^2/1000*(m:ℚ)^2*m≤θ*δ^2/4*(m:ℚ)^2*m:=by
    linarith only [show 0<θ*δ^2*(m:ℚ)^2*m by positivity]
  have bx:= (rest T le_rfl).1.trans bd
  have by':=(rest T le_rfl).2.trans bd
  rw [←eq] at bx by'
  let C:=θ*δ^2/4*(m:ℚ)^2
  obtain ⟨z,est,z1,z2⟩:=trimmed P x a b θ δ tp (by linarith) dp mp box p ha hb hd (2*C) (by dsimp [C];exact le_of_eq (by ring))
    (by rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℚ)≠0)];exact dim)
    (by rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℚ)≠0)];exact bx)
    (by rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℚ)≠0)];exact by')
  have xl (i) : (0:ℚ)≤x i:=by exact_mod_cast (by have:=size i;omega : 0≤x i)
  have zbig (i) : x i≤2*z i:=by
    have zq : (x i:ℚ)≤2*z i:=by linarith only [(est i).1,mul_le_mul_of_nonneg_right (show 8*θ≤1 by linarith only [tl]) (xl i)]
    exact_mod_cast zq
  have sz (i) : (N:ℤ)<z i:=by have:=zbig i;have:=size i;omega
  have long : (m:ℤ)^2≤∑ i,z i:=by
    have v:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>zbig i)
    rw [←Finset.mul_sum] at v;omega
  have span : davenport_det (P a) (P b)≠0:=by
    exact_mod_cast abs_pos.mp (lt_of_lt_of_le (by positivity) hd)
  have high (i) : (x i:ℚ)≤2*z i:=by exact_mod_cast zbig i
  have zs (i) : 12≤θ*z i:=by linarith only [bigX i,mul_le_mul_of_nonneg_left (high i) tp.le]
  have manyZ (i) : 4/δ<(z i:ℚ):=by
    have t:=more.trans_le (show (K:ℚ)≤x i by exact_mod_cast (by have:=size i;omega : (K:ℤ)≤x i))
    have r : 8/δ=2*(4/δ):=by ring
    linarith only [r,t,high i]
  have cl:=surround P z a b δ mp dp box hd manyZ z1 z2
  obtain ⟨w,wp,gap⟩:=h m (fun i=>(P i).1) (fun i=>(P i).2) z mp box sz long
    (by simpa only [balance,Nat.cast_one,one_mul] using z1) (by simpa only [balance,Nat.cast_one,one_mul] using z2)
    (by
      intro y hy p q
      exact avoid 0 (Multiset.zero_le _) y (fun i=>⟨(hy i).1,(hy i).2.trans_le (est i).2⟩)
        (Prod.ext (by simpa [balance] using p) (by simpa [balance] using q)))
  refine cost_core P x z a b T δ θ mp dp tp tl box hd (ha.trans (high a)) (hb.trans (high b))
    zs (fun i=>by exact_mod_cast (by have:=size i;omega : 0<x i)) lng est rest ?_ cl w wp ?_
  · intro U ut y hy e
    have zero:=avoid U ut y (fun i=>⟨(hy i).1.le,(hy i).2⟩) e
    have:=(hy a).1;simp [zero] at this
  intro f fp lift
  obtain ⟨small,step⟩:=gap f fp lift
  refine ⟨small,?_⟩
  intro y hx hy l u
  obtain ⟨v,_,r,s,_,t⟩:=step y (by simpa only [balance,Nat.cast_one,one_mul] using hx)
    (by simpa only [balance,Nat.cast_one,one_mul] using hy) l u
  exact ⟨v,Prod.ext r s,t⟩
end HighSqueeze

open scoped BigOperators
namespace HighSqueeze
open Multiset
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

private theorem congr (S : Multiset (ℤ×ℤ)) (r : ℤ×ℤ → ℤ) (W u v : ℤ)
    (h : ∀ p,W∣r p-(u*p.1+v*p.2)) :
    W∣(S.map r).sum-(u*S.sum.1+v*S.sum.2):=by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons p S ih =>
    rw [map_cons,sum_cons,sum_cons,Prod.fst_add,Prod.snd_add]
    rw [show r p+(S.map r).sum-(u*(p.1+S.sum.1)+v*(p.2+S.sum.2))=
      (r p-(u*p.1+v*p.2))+((S.map r).sum-(u*S.sum.1+v*S.sum.2)) by ring]
    exact dvd_add (h p) ih

private def center (W q : ℤ) := if 2*(q%W)≤W then q%W else q%W-W
private theorem bound (W q : ℤ) (wp : 0<W) :
    W∣center W q-q ∧ 2*|center W q|≤W:=by
  obtain ⟨z,e⟩:=show W∣q-q%W from ⟨q/W,by linarith only [Int.emod_add_mul_ediv q W]⟩
  have h:=Int.emod_nonneg q wp.ne'
  have l:=Int.emod_lt_of_pos q wp
  unfold center;split
  · exact ⟨⟨-z,by linarith only [e]⟩,by simp only [abs_eq_max_neg];omega⟩
  exact ⟨⟨-z-1,by linarith only [e]⟩,by simp only [abs_eq_max_neg];omega⟩

private theorem tail_bound (O : Multiset (ℤ×ℤ)) (r : ℤ×ℤ → ℤ) (W u v : ℤ)
    (wp : 0<W) (E : ℚ) (ep : 0<E) (el : 4*E≤W)
    (h : ∀ p,W∣r p-(u*p.1+v*p.2))
    (cap : ∀ p∈O,2*|r p|≤W)
    (gap : ∀ U≤O.map Neg.neg,∀ k : ℤ, W ∣ k-(u*U.sum.1+v*U.sum.2) →
       (k:ℚ)<E ∨ (W:ℚ)-E<k) :
    ((O.map (fun p=>|r p|)).sum:ℚ)≤2*E:=by
  have near (S) (so : S≤O) (small : 2*|((S.map r).sum:ℚ)|≤W) : |((S.map r).sum:ℚ)|≤E:=by
    have t:=congr S r W u v h
    have sub : S.map Neg.neg≤O.map Neg.neg:=Multiset.map_le_map so
    have dv (k : ℤ) (a : W∣k+(S.map r).sum) :
        W∣k-(u*(S.map Neg.neg).sum.1+v*(S.map Neg.neg).sum.2):=by
      rw [HighGrowth.neg_sum,Prod.fst_neg,Prod.snd_neg]
      rw [show k-(u* -S.sum.1+v* -S.sum.2)=(k+(S.map r).sum)-((S.map r).sum-(u*S.sum.1+v*S.sum.2)) by ring]
      exact dvd_sub a t
    have z:=gap _ sub (-(S.map r).sum) (dv _ (by simp))
    have y:=gap _ sub (W-(S.map r).sum) (dv _ (by simp))
    rw [Int.cast_neg] at z
    rw [Int.cast_sub] at y
    have l:=(abs_le.mp (show |((S.map r).sum:ℚ)|≤(W:ℚ)/2 by linarith only [small]))
    rw [abs_le]
    rcases z with z|z <;> rcases y with y|y <;> constructor <;> linarith
  have single (p) (hp : p∈O) : |(r p:ℚ)|≤E:=by
    have s:=near {p} (singleton_le.mpr hp) (by simp only [map_singleton,sum_singleton];exact_mod_cast cap p hp)
    simpa using s
  have every (S) (so : S≤O) : |((S.map r).sum:ℚ)|≤E:=by
    induction S using Multiset.induction_on with
    | empty => simpa using ep.le
    | @cons p S ih =>
      have b:=ih (le_trans (le_cons_self ..) so)
      have l:=single p (mem_of_le so (mem_cons_self ..))
      apply near _ so
      rw [map_cons,sum_cons,Int.cast_add]
      linarith only [l,b,el,abs_add_le (r p:ℚ) ((S.map r).sum:ℚ)]
  let P:=fun p=>0≤r p
  have e (S : Multiset (ℤ×ℤ)) :
      (S.map (fun p=>|r p|)).sum= ((S.filter P).map r).sum-((S.filter (fun p=>¬P p)).map r).sum:=by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons p S ih =>
      by_cases l : P p
      · rw [filter_cons_of_pos _ l,filter_cons_of_neg (p:=fun p=>¬P p) _ (not_not.mpr l),map_cons,map_cons,sum_cons,sum_cons,ih,
          abs_of_nonneg l];ring
      rw [filter_cons_of_neg _ l,filter_cons_of_pos (p:=fun p=>¬P p) _ l,map_cons,map_cons,sum_cons,sum_cons,ih,
        abs_of_neg (lt_of_not_ge l)];ring
  rw [e,Int.cast_sub]
  linarith only [(abs_le.mp (every _ (filter_le P O))).2,
    (abs_le.mp (every _ (filter_le (fun p=>¬P p) O))).1]

private theorem deviations (S : Multiset (ℤ×ℤ)) (r : ℤ×ℤ → ℤ) :
    |((S.map r).sum:ℚ)|≤((S.map (fun p=>|r p|)).sum:ℚ) ∧
    ((S.map (fun p=>|r p-1|)).sum:ℚ)≤((S.map (fun p=>|r p|)).sum:ℚ)+S.card:=by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons p S ih =>
    simp only [map_cons,sum_cons,card_cons,Nat.cast_add,Nat.cast_one,Int.cast_add,Int.cast_abs,
      Int.cast_sub,Int.cast_one]
    exact ⟨(abs_add_le _ _).trans (add_le_add le_rfl ih.1),
      by linarith only [ih.2,abs_sub (r p:ℚ) 1,abs_one (α:=ℚ)]⟩

private theorem summing {n : ℕ} (P : Fin n → ℤ×ℤ) (x : Fin n → ℤ) (xp : ∀ i,0≤x i)
    (R : Multiset (ℤ×ℤ)) (eq : R=∑ i,replicate (x i).toNat (P i)) (r : ℤ×ℤ → ℤ) :
    ((R.map r).sum:ℚ)=∑ i,(r (P i):ℚ)*x i:=by
  rw [eq]
  let f : Multiset (ℤ×ℤ) →+ ℤ:=
    { toFun := fun S=>(S.map r).sum
      map_zero' := by simp
      map_add' := by intros;simp }
  change (f _:ℚ)=_
  rw [_root_.map_sum,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (((replicate _ _).map r).sum:ℚ)=_
  rw [map_replicate,sum_replicate,nsmul_eq_mul,Int.toNat_of_nonneg (xp i)]
  push_cast;ring
end HighSqueeze

open scoped BigOperators
namespace HighSqueeze
open Multiset
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

private theorem join_price {n m : ℕ} (P : Fin n → ℤ×ℤ) (x : Fin n → ℤ)
    (S R O : Multiset (ℤ×ℤ)) (T : Multiset (ℤ×ℤ)) (θ : ℚ)
    (mp : 0< m) (tp : 0<θ) (tl : 10000*θ≤1)
    (total : S=R+O) (zero : S.sum=0) (xp : ∀ i,0≤x i) (inj : Function.Injective P)
    (eq : R=∑ i,replicate (x i).toNat (P i)) (outside : ∀ p∈O,¬∃ i,P i=p) (neg : T=O.map Neg.neg)
    (len : (R.card:ℚ)=∑ i,(x i:ℚ)) (long : (4-2*θ)*(m:ℚ)^2≤R.card)
    (few : (O.card:ℚ)≤θ*(m:ℚ)^2) (give : pricing P x T m θ) :
    ∃ (W u v : ℤ) (r : ℤ×ℤ → ℤ),0<W ∧ W≤4*(m:ℤ)^2 ∧
       (∀ p∈S,W ∣ r p-(u*p.1+v*p.2)) ∧ (S.map r).sum=W ∧
       ((S.map (fun p=>|r p-1|)).sum:ℚ)≤128*θ*(m:ℚ)^2:=by
  classical
  obtain ⟨W,u,v,f,wp,wu,wl,hf,upper,gap⟩:=give
  let r:=fun p : ℤ×ℤ=>if h : ∃ i,P i=p then f h.choose else center W (u*p.1+v*p.2)
  have good (i) : r (P i)=f i:=by
    have h : ∃ j,P j=P i:=⟨i,rfl⟩
    rw [show r (P i)=_ from dif_pos h,inj h.choose_spec]
  have modr (p) : W∣r p-(u*p.1+v*p.2):=by
    by_cases h : ∃ i,P i=p
    · obtain ⟨i,rfl⟩:=h;rw [good];exact (hf i).2
    dsimp only [r];rw [dif_neg h];exact (bound W _ wp).1
  have cap (p) (hp : p∈O) : 2*|r p|≤W:=by
    dsimp only [r];rw [dif_neg (outside p hp)];exact (bound W _ wp).2
  have e : (0:ℚ)<θ*(m:ℚ)^2:=by positivity
  have l:=mul_le_mul_of_nonneg_right tl (sq_nonneg (m:ℚ))
  have wq : (W:ℚ)≤4*(m:ℚ)^2:=by exact_mod_cast wu
  have tail:=tail_bound O r W u v wp (50*θ*(m:ℚ)^2) (by positivity)
    (by linarith only [wl,l,e]) modr cap (by
      rw [neg] at gap
      intro U uo k hk
      exact (gap U uo k hk).imp_right (fun h=>by linarith only [h,wq]))
  have q:=deviations O r
  have q1 : (4+25*θ)*(m:ℚ)^2≥((R.map r).sum:ℚ):=by
    rw [summing P x xp R eq];simp_rw [good];exact upper
  have q2 : ((R.map (fun p=>|r p-1|)).sum:ℚ)=((R.map r).sum:ℚ)-R.card:=by
    rw [summing P x xp R eq,summing P x xp R eq,len,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [good,abs_of_nonneg (sub_nonneg.mpr (hf i).1)]
    push_cast;ring
  have q3 : (R.card:ℚ)≤((R.map r).sum:ℚ):=by
    rw [summing P x xp R eq,len]
    apply Finset.sum_le_sum;intro i _
    rw [good]
    exact le_mul_of_one_le_left (by exact_mod_cast xp i) (by exact_mod_cast (hf i).1)
  refine ⟨W,u,v,r,wp,wu,fun p _=>modr p,?_,?_⟩
  · have dvd:=congr S r W u v modr
    simp only [zero,Prod.fst_zero,Prod.snd_zero,mul_zero,add_zero,sub_zero] at dvd
    have eqs : ((S.map r).sum:ℚ)=((R.map r).sum:ℚ)+((O.map r).sum:ℚ):=by
      rw [total,map_add,sum_add,Int.cast_add]
    have lo : 0<(S.map r).sum:=by
      have h : 0<((S.map r).sum:ℚ):=by
        linarith only [eqs,(abs_le.mp q.1).1,tail,q3,long,e,l]
      exact_mod_cast h
    have hi : (S.map r).sum<2*W:=by
      have h : ((S.map r).sum:ℚ)<2*W:=by
        linarith only [eqs,(abs_le.mp q.1).2,tail,q1,wl,e,l]
      exact_mod_cast h
    obtain ⟨k,hk⟩:=dvd
    have kp:=pos_of_mul_pos_right (hk ▸ lo : 0<W*k) wp.le
    have ku : k<2:=lt_of_mul_lt_mul_left (by rw [←hk,mul_comm W];exact hi) wp.le
    rw [hk,show k=1 by omega,mul_one]
  · rw [total,map_add,sum_add,Int.cast_add]
    linarith only [q.2,few,q2,q1,tail,long]
end HighSqueeze

open scoped BigOperators
open HighSqueeze HighGrowth
set_option maxHeartbeats 2500000
set_option maxRecDepth 13000

theorem near_square_atoms_with_a_large_frequent_determinant_have_almost_unit_prices
    (δ ε : ℚ) (dp : 0<δ) (ep : 0<ε) :
    ∃ N : ℕ,∀ m≥N,∀ S : Multiset (ℤ×ℤ),
      multiset_is_minimal_zero_sum S → (∀ p∈S,p∈int_box_two m) → 4*m^2≤S.card+2*m →
      (∃ a∈S,∃ b∈S,δ*(m:ℚ)^2≤S.count a ∧ δ*(m:ℚ)^2≤S.count b ∧
        δ*(m:ℚ)^2≤|(davenport_det a b:ℚ)|) →
      ∃ (W u v : ℤ) (r : ℤ×ℤ → ℤ),0<W ∧ W≤4*(m:ℤ)^2 ∧
        (∀ p∈S,W ∣ r p - (u*p.1+v*p.2)) ∧ (S.map r).sum=W ∧
        ((S.map (fun p => |r p-1|)).sum:ℚ)≤ε*(m:ℚ)^2 := by
  classical
  let θ:=min (1/10000:ℚ) (ε/200)
  have tp : 0<θ:=by dsimp [θ];positivity
  have tl : 10000*θ≤1:=by linarith [show θ≤1/10000 from min_le_left ..]
  let η:=min θ (θ*δ^2/1000)
  have ηp : 0<η:=by dsimp [η];positivity
  have el : η≤θ:=min_le_left ..
  obtain ⟨ρ,M,rp,rd,give⟩:=HighGrowth.take_cut η δ ηp (by linarith) dp
  obtain ⟨K,hK⟩:=exists_nat_gt (289/ρ)
  choose N work using (fun n=>HighSqueeze.separated_price n θ δ tp tl dp)
  let B:=(Finset.range (K+1)).sup N
  obtain ⟨L,hL⟩:=HighGrowth.large_for ρ rp B
  obtain ⟨J,hJ⟩:=HighGrowth.large_for (θ*δ^2/4) (by positivity) K
  obtain ⟨I,hI⟩:=HighGrowth.large_for (θ/2) (by positivity) 0
  refine ⟨M+L+J+I+3,?_⟩
  rintro m hm S atom box lng ⟨a,ha,b,hb,av,bv,hd⟩
  have mp : 0< m:=by omega
  have h : HighGrowth.long m S:=⟨mp,atom,box,by nlinarith [show 3≤ m by omega]⟩
  obtain ⟨R,O,cut'⟩:=give m (by omega) S h
  obtain ⟨n,nk,P,x,T,orig,neg,inj,mem,ct,lb,cover,len,tc,rest,moment,avoid⟩:=HighGrowth.pack h cut' rp hK.le
  have le:=mul_le_mul_of_nonneg_right rd (sq_nonneg (m:ℚ))
  obtain ⟨i,rfl⟩:=cover a ha (le.trans av)
  obtain ⟨j,rfl⟩:=cover b hb (le.trans bv)
  have dim : (n:ℚ)≤θ*δ^2/4*(m:ℚ)^2:=by
    have nn : (n:ℚ)≤K:=by exact_mod_cast nk
    linarith only [nn,hJ m (by omega),Nat.cast_nonneg (α:=ℚ) m]
  have big (i) : (N n:ℤ)<x i:=by
    have bound : N n≤B:=Finset.le_sup (f:=N) (Finset.mem_range.mpr (by omega : n<K+1))
    have q : (N n:ℚ)≤B:=by exact_mod_cast bound
    have e : (N n:ℚ)<x i:=by linarith only [q,hL m (by omega),lb i,Nat.cast_nonneg (α:=ℚ) m]
    exact_mod_cast e
  have many : 2*(m:ℤ)^2≤∑ i,x i:=by
    rw [←len];exact_mod_cast (by have:=cut'.2.2.1;omega : 2*m^2≤R.card)
  have up : (T.card:ℚ)≤θ*δ^2/1000*(m:ℚ)^2:=by
    rw [tc];exact cut'.2.1.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _))
  have few : (O.card:ℚ)≤θ*(m:ℚ)^2:=(cut'.2.1).trans (mul_le_mul_of_nonneg_right el (sq_nonneg _))
  have long : (4-2*θ)*(m:ℚ)^2≤R.card:=by
    have v : 4*(m:ℚ)^2≤S.card+2*(m:ℚ):=by exact_mod_cast lng
    rw [cut'.1,Multiset.card_add,Nat.cast_add] at v
    linarith only [v,few,hI m (by omega),Nat.cast_zero (R:=ℚ)]
  have cnt : (R.card:ℚ)=(∑ i,(x i:ℚ)):=by exact_mod_cast len
  have give:=work n m P x i j T mp (fun t=>HighGrowth.abs_box _ (box _ (mem t))) big
    (by rw [ct];exact_mod_cast av) (by rw [ct];exact_mod_cast bv) hd many dim
    (by rw [←cnt];exact long) (Prod.ext moment.1 moment.2)
    (by
      intro U ut
      have s : (U.card:ℚ)≤T.card:=by exact_mod_cast Multiset.card_le_card ut
      have l : |(U.sum.1:ℚ)|≤(U.card:ℚ)*m ∧ |(U.sum.2:ℚ)|≤(U.card:ℚ)*m:=by
        exact_mod_cast HighScatter.lengths U m (fun p hp=>rest p (Multiset.mem_of_le ut hp))
      have b:=mul_le_mul_of_nonneg_right (s.trans up) (Nat.cast_nonneg (α:=ℚ) m)
      exact ⟨l.1.trans b,l.2.trans b⟩)
    (fun U ut y hy z=>avoid U ut y hy (congrArg Prod.fst z) (congrArg Prod.snd z))
  have xp (t) : 0≤x t:=by rw [ct];omega
  have off (p) (hp : p∈O) : ¬∃ i,P i=p:=by
    rintro ⟨t,rfl⟩
    have hi:=lb t;rw [ct,Int.cast_natCast] at hi
    have hr:=cut'.2.2.2.2 _ (mem t) hi
    have w:=(cut'.2.2.2.1 _ hr).2
    rw [cut'.1,Multiset.count_add] at w
    have hO:=Multiset.count_pos.mpr hp
    omega
  obtain ⟨W,u,v,r,wp,wu,good,sum,err⟩:=HighSqueeze.join_price P x S R O T θ mp tp tl cut'.1
    atom.2.1 xp inj orig off neg cnt long few give
  refine ⟨W,u,v,r,wp,wu,good,sum,err.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))⟩
  linarith only [show θ≤ε/200 from min_le_right ..,ep]
