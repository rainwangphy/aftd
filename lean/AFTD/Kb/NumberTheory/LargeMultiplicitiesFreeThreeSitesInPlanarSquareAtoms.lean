import AFTD.Prelude
import AFTD.Kb.NumberTheory.PlanarLargeMultiplicitiesAdmitPositiveWeightsWithNearUnitGap
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.V

/-!
# large_multiplicities_free_three_sites_in_planar_square_atoms

Topic: elementary_number_theory   Node: df6d3d40cbe5

Provenance: original. Related work: AFTD research on arXiv:2610.16562, Conjecture 1. Theorem 1 of the paper gives the exact three-site maximum. This step concerns the reduction to a primitive triangle with no fixed upper limit on the number of sites.

For each finite index type ι there exists a natural number N such that the following holds for every positive natural m, every family P indexed by ι of integer pairs in the closed square [−m,m]², and integer counts x indexed by ι. Suppose xᵢ > N at each index, some pair of vectors has nonzero determinant, ∑xᵢPᵢ = 0 in both coordinates, and the only integer y with 0 ≤ yᵢ < xᵢ at every index and ∑yᵢPᵢ = 0 is zero. Assume ∑xᵢ ≥ m². Then there are indices a,b,c with det(P_b−P_a,P_c−P_a) nonzero such that for every integer array v satisfying ∑vᵢPᵢ=0 and 0 ≤ vᵢ ≤ xᵢ at all indices other than a,b,c, either ∑vᵢ ≤ 0 or ∑vᵢ ≥ ∑xᵢ. No bounds on v at the three distinguished indices are imposed.
-/

open scoped BigOperators
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

private def htDot (x y : ℚ) (p : ℤ × ℤ) : ℚ := x*p.1 + y*p.2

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

private theorem ht_negative {ι : Type*} [Fintype ι] (P : ι → ℤ × ℤ) (u v : ℚ)
    (bx : ∑ i, (P i).1 = 0) (by' : ∑ i, (P i).2 = 0)
    (span : ∃ i j, davenport_det (P i) (P j) ≠ 0) (nonzero : u ≠ 0 ∨ v ≠ 0) :
    ∃ i, htDot u v (P i) < 0 := by
  classical
  by_contra! bad
  have xx : ∑ i, ((P i).1:ℚ) = 0 := by exact_mod_cast bx
  have yy : ∑ i, ((P i).2:ℚ) = 0 := by exact_mod_cast by'
  have tot : ∑ i, htDot u v (P i) = 0 := by
    simp only [htDot,Finset.sum_add_distrib,←Finset.mul_sum,xx,yy,mul_zero,add_zero]
  have hz (i) : htDot u v (P i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => bad i)).mp tot i (Finset.mem_univ _)
  obtain ⟨i,j,det⟩ := span
  have D : ((P i).1:ℚ)*(P j).2-((P i).2:ℚ)*(P j).1 ≠ 0 := by
    dsimp [davenport_det] at det;exact_mod_cast det
  have hi := hz i
  have hj := hz j
  dsimp [htDot] at hi hj
  rcases nonzero with hu|hv
  · apply (mul_ne_zero hu D)
    linear_combination ((P j).2:ℚ)*hi-((P i).2:ℚ)*hj
  · apply (mul_ne_zero hv D)
    linear_combination ((P i).1:ℚ)*hj-((P j).1:ℚ)*hi

private theorem ht_three {ι : Type*} [Fintype ι] (P : ι → ℤ × ℤ)
    (w : ι → ℚ) (x y : ℚ) (hx : ∑ i, (P i).1 = 0) (hy : ∑ i, (P i).2 = 0)
    (span : ∃ i j, davenport_det (P i) (P j) ≠ 0)
    (positive : ∀ i, 0 < (x*(P i).1+y*(P i).2)+w i) :
    ∃ (X Y : ℚ) (a b c : ι) (z : ℚ),
      0 < z ∧ (∀ i, z ≤ (X*(P i).1+Y*(P i).2)+w i) ∧
      (X*(P a).1+Y*(P a).2)+w a=z ∧ (X*(P b).1+Y*(P b).2)+w b=z ∧ (X*(P c).1+Y*(P c).2)+w c=z ∧
      davenport_det (P b-P a) (P c-P a) ≠ 0 := by
  classical
  have nonempty : (Finset.univ : Finset ι).Nonempty := by
    obtain ⟨i,_,_⟩ := span;exact ⟨i,Finset.mem_univ _⟩
  let h := fun i => htDot x y (P i)+w i
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ h nonempty
  let u : ℚ := if 0 ≤ (P a).1 then 1 else -1
  have unit : u ≠ 0 := by dsimp [u];split <;> norm_num
  let v := fun i => htDot u 0 (P i)
  have va : 0 ≤ v a := by
    dsimp [v,htDot,u]
    split <;> rename_i cond
    · simpa using (show (0:ℚ) ≤ (P a).1 by exact_mod_cast cond)
    · simp only [neg_mul,one_mul,zero_mul,add_zero,Left.nonneg_neg_iff];exact_mod_cast (show (P a).1 ≤ 0 by omega)
  obtain ⟨j,hj⟩ := ht_negative P u 0 hx hy span (Or.inl unit)
  obtain ⟨t,b,_,vb,bt,up,hb⟩ := ht_pivot h v a (fun i => ha i (Finset.mem_univ _))
    va ⟨j,lt_of_lt_of_le hj va⟩
  let X := x+t*u
  let H := fun i => htDot X y (P i)+w i
  have id (i) : H i=h i+t*v i := by dsimp [H,X,h,v,htDot];ring
  have eqb : H b=H a := by rw [id,id,bt]
  have minH (i) : H a ≤ H i := by rw [id,id];exact hb i
  have pos : 0 < H a := by rw [id];exact lt_of_lt_of_le (positive a) up
  have bx : (P b).1 ≠ (P a).1 := by
    intro eq;change htDot u 0 (P b) < htDot u 0 (P a) at vb
    simp only [htDot,eq,zero_mul,add_zero,lt_self_iff_false] at vb
  let d := P b-P a
  let r : ℚ := -((d.2:ℤ):ℚ)
  let s : ℚ := d.1
  let sign : ℚ := if 0 ≤ htDot r s (P a) then 1 else -1
  let V := fun i => htDot (sign*r) (sign*s) (P i)
  have vs (i) : V i=sign*htDot r s (P i) := by dsimp [V,htDot];ring
  have orient : 0 ≤ V a := by rw [vs];dsimp [sign];split <;> rename_i cond <;> linarith
  have ss : sign ≠ 0 := by dsimp [sign];split <;> norm_num
  have sp : s ≠ 0 := by change ((P b).1-(P a).1:ℤ) ≠ (0:ℚ);exact_mod_cast sub_ne_zero.mpr bx
  obtain ⟨j,hj⟩ := ht_negative P (sign*r) (sign*s) hx hy span (Or.inr (mul_ne_zero ss sp))
  obtain ⟨T,c,_,vc,ct,up2,hc⟩ := ht_pivot H V a minH orient ⟨j,lt_of_lt_of_le hj orient⟩
  have slope (i) : V i-V a = sign*(davenport_det d (P i-P a):ℚ) := by
    simp only [vs,htDot,r,s,d,davenport_det,Prod.fst_sub,Prod.snd_sub]
    push_cast;ring
  have tie : V b=V a := by
    have L := slope b
    have z : davenport_det d (P b-P a)=0 := by dsimp [d,davenport_det];ring
    rw [z,Int.cast_zero,mul_zero] at L;linarith
  have det : davenport_det d (P c-P a) ≠ 0 := by
    intro z;have L := slope c;rw [z,Int.cast_zero,mul_zero] at L;linarith
  have rep (i) :
      htDot (X+T*(sign*r)) (y+T*(sign*s)) (P i)+w i = H i+T*V i := by
    dsimp [H,V,htDot];ring
  refine ⟨_,_,a,b,c,H a+T*V a,lt_of_lt_of_le pos up2,fun i => (hc i).trans_eq (rep i).symm,
    rep a,?_,(rep c).trans ct,det⟩
  exact (rep b).trans (by rw [eqb,tie])

private theorem hg_sum {ι : Type*} [Fintype ι] (P : ι → ℤ×ℤ) (v : ι → ℤ) (w : ι → ℚ) (X Y : ℚ)
    (hx : ∑ i,v i*(P i).1=0) (hy : ∑ i,v i*(P i).2=0) :
    ∑ i,(v i:ℚ)*(X*(P i).1+Y*(P i).2+w i)=(∑ i,w i*(v i:ℚ)) := by
  have x : ∑ i,(v i:ℚ)*(P i).1=0 := by exact_mod_cast hx
  have y : ∑ i,(v i:ℚ)*(P i).2=0 := by exact_mod_cast hy
  calc
    _=X*(∑ i,(v i:ℚ)*(P i).1)+Y*(∑ i,(v i:ℚ)*(P i).2)+∑ i,w i*(v i:ℚ) := by
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl;intro i _;ring
    _=_ := by rw [x,y];ring

private theorem hg_positive {ι : Type*} [Fintype ι] (h : ι → ℚ) (z : ℚ) (zp : 0 < z)
    (v : ι → ℤ) (min : ∀ i,z ≤ h i) (bound : ∀ i,h i≠z → 0 ≤ v i)
    (length : 0 < ∑ i,v i) : 0 < ∑ i,(v i:ℚ)*h i := by
  have extra : 0 ≤ ∑ i,(v i:ℚ)*(h i-z) := Finset.sum_nonneg (fun i _ => by
    by_cases eq : h i=z
    · simp [eq]
    · exact mul_nonneg (by exact_mod_cast bound i eq) (sub_nonneg.mpr (min i)))
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul] at extra
  have l : (0:ℚ) < ∑ i,(v i:ℚ) := by exact_mod_cast length
  linarith only [mul_pos l zp,extra]

private theorem ht_free
    {ι : Type*} [Fintype ι] (P : ι → ℤ×ℤ) (n : ι → ℤ) (np : ∀ i,0 < n i)
    (hx : ∑ i,n i*(P i).1=0) (hy : ∑ i,n i*(P i).2=0)
    (span : ∃ i j,davenport_det (P i) (P j)≠0)
    (w : ι → ℚ) (x y : ℚ) (total : 0 < ∑ i,w i*n i)
    (gap : ∀ v : ι → ℤ, (∑ i,(P i).1*v i)=0 → (∑ i,(P i).2*v i)=0 →
        0 < ∑ i,w i*v i → (1-(1:ℚ)/3)*(∑ i,w i*n i)<∑ i,w i*v i)
    (positive : ∀ i,0 < x*(P i).1+y*(P i).2+w i) :
    ∃ a b c : ι,davenport_det (P b-P a) (P c-P a)≠0 ∧
      ∀ v : ι → ℤ,(∀ i,i≠a → i≠b → i≠c → 0 ≤ v i ∧ v i ≤ n i) →
        (∑ i,v i*(P i).1)=0 → (∑ i,v i*(P i).2)=0 → (∑ i,v i) ≤ 0 ∨ (∑ i,n i) ≤ ∑ i,v i := by
  classical
  let J:=Σ i,Fin (n i).toNat
  let I : J → ι := Sigma.fst
  let j0 (i : ι) : J := ⟨i,⟨0,by have h:=np i;omega⟩⟩
  have replicate_sum (g : ι → ℤ) : (∑ j : J,g (I j))=∑ i,n i*g i := by
    change (∑ j : Σ i,Fin (n i).toNat,g j.1)=_
    simp only [Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply Finset.sum_congr rfl;intro i _
    rw [Int.toNat_of_nonneg (np i).le]
  have sx:=(replicate_sum (fun i => (P i).1)).trans hx
  have sy:=(replicate_sum (fun i => (P i).2)).trans hy
  have sp : ∃ i j : J,davenport_det (P (I i)) (P (I j))≠0 := by
    obtain ⟨a,b,h⟩:=span;exact ⟨j0 a,j0 b,h⟩
  obtain ⟨X,Y,a,b,c,z,zp,min,ha,hb,hc,indep⟩:=
    ht_three (fun j : J => P (I j)) (fun j => w (I j))
      x y sx sy sp (fun j => positive (I j))
  let h:=fun i => X*(P i).1+Y*(P i).2+w i
  have least (i) : z ≤ h i := min (j0 i)
  change h (I a)=z at ha
  change h (I b)=z at hb
  change h (I c)=z at hc
  refine ⟨I a,I b,I c,indep,?_⟩
  intro v bounds vx vy
  by_contra! bad
  have nonneg (i) (ne : h i≠z) : 0 ≤ v i ∧ v i ≤ n i := bounds i
    (fun e => ne (e ▸ ha)) (fun e => ne (e ▸ hb)) (fun e => ne (e ▸ hc))
  have a0:=hg_positive h z zp v least (fun i e => (nonneg i e).1) bad.1
  let comp := fun i => n i-v i
  have compL : 0 < ∑ i,comp i := by dsimp [comp];rw [Finset.sum_sub_distrib];omega
  have cp:=hg_positive h z zp comp least (fun i e => sub_nonneg.mpr (nonneg i e).2) compL
  have cx : (∑ i,comp i*(P i).1)=0 := by simp only [comp,sub_mul,Finset.sum_sub_distrib,hx,vx,sub_self]
  have cy : (∑ i,comp i*(P i).2)=0 := by simp only [comp,sub_mul,Finset.sum_sub_distrib,hy,vy,sub_self]
  change 0 < ∑ i,(v i:ℚ)*(X*(P i).1+Y*(P i).2+w i) at a0
  change 0 < ∑ i,(comp i:ℚ)*(X*(P i).1+Y*(P i).2+w i) at cp
  rw [hg_sum P v w X Y vx vy] at a0
  rw [hg_sum P comp w X Y cx cy] at cp
  have l := gap v (by simpa [mul_comm] using vx) (by simpa [mul_comm] using vy) a0
  have r := gap comp (by simpa [mul_comm] using cx) (by simpa [mul_comm] using cy) cp
  simp only [comp,Int.cast_sub,mul_sub,Finset.sum_sub_distrib] at r
  linarith only [l,r,total]

theorem large_multiplicities_free_three_sites_in_planar_square_atoms
    {ι : Type*} [Fintype ι] :
    ∃ N : ℕ,∀ (m : ℕ) (P : ι → ℤ × ℤ) (x : ι → ℤ), 0< m →
      (∀ i, |(P i).1|≤ m ∧ |(P i).2|≤ m) →
      (∀ i,(N:ℤ)< x i) → (∃ i j,davenport_det (P i) (P j)≠0) →
      (∑ i,x i*(P i).1)=0 → (∑ i,x i*(P i).2)=0 →
      (∀ y : ι → ℤ,(∀ i,0≤ y i ∧ y i< x i) →
        (∑ i,y i*(P i).1)=0 → (∑ i,y i*(P i).2)=0 → y=0) →
      (m:ℤ)^2≤∑ i,x i →
      ∃ a b c : ι,davenport_det (P b-P a) (P c-P a)≠0 ∧
      ∀ v : ι → ℤ,(∀ i,i≠a → i≠b → i≠c → 0 ≤ v i ∧ v i ≤ x i) →
        (∑ i,v i*(P i).1)=0 → (∑ i,v i*(P i).2)=0 → (∑ i,v i) ≤ 0 ∨ (∑ i,x i) ≤ ∑ i,v i := by
  obtain ⟨N,h⟩:=planar_large_multiplicities_admit_positive_weights_with_near_unit_gap
    (ι:=ι) 0 (1/3) (by norm_num) (by norm_num)
  refine ⟨N,?_⟩
  intro m P x mp inside heavy span sx sy minimal big
  have p : (∑ i,(P i).1*x i)=0:=by simpa [mul_comm] using sx
  have q : (∑ i,(P i).2*x i)=0:=by simpa [mul_comm] using sy
  obtain ⟨w,wp,gap⟩:=h m (fun i=>(P i).1) (fun i=>(P i).2) x mp inside heavy big
    (by simp [p]) (by simp [q]) (fun y b u v=> minimal y b
      (by simpa [mul_comm] using u) (by simpa [mul_comm] using v))
  have np (i) : 0< x i:=by have:=heavy i;omega
  have ne : (Finset.univ : Finset ι).Nonempty:=by
    obtain ⟨i,_,_⟩:=span;exact ⟨i,Finset.mem_univ _⟩
  exact ht_free P x np sx sy span w 0 0 (Finset.sum_pos (fun i _=>
    mul_pos (wp i) (by exact_mod_cast np i)) ne) gap (by simpa using wp)
