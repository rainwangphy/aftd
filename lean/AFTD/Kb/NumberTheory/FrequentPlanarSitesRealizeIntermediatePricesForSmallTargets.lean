import AFTD.Prelude
import AFTD.Kb.NumberTheory.PlanarLargeMultiplicitiesAdmitPositiveWeightsWithNearUnitGap
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Wt

/-!
# frequent_planar_sites_realize_intermediate_prices_for_small_targets

Topic: elementary_number_theory   Node: 29c07106c7cd

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1. Theorem 1 of the paper gives the exact three-site maximum. This step concerns the reduction to a primitive triangle with no fixed upper limit on the number of sites.

Fix a finite index type, a natural h, and a rational 0 < ε ≤ 1/3. For some natural threshold N consider any positive natural m, columns (Pᵢ,Qᵢ) of integers in the closed square of radius m, and integer counts xᵢ>N. Assume total count at least m², the two coordinates of the sum bounded in magnitude by hm, and no nonzero zero sum with counts everywhere nonnegative and strictly below x. There are strictly positive rational weights w such that the following holds for every strictly positive rational f vanishing on every integer relation of w-cost zero. Any integer relation of positive f-cost has cost greater than (1−ε) times the full f-cost. Furthermore, any signed integer vector with both moments bounded by hm in magnitude and f-cost in the closed interval from ε to 1−ε times full f-cost has an integer representative strictly between 0 and x everywhere with identical moments and f-cost. The representative has every coordinate strictly between ε/6 and 1−ε/6 times the corresponding count.
-/

open scoped BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

namespace BoxInterior
variable {ι : Type*} [Fintype ι]
private def dot (P y : ι → ℤ) : ℤ := ∑ i,P i*y i
private def qdot (P : ι → ℤ) (d : ι → ℚ) : ℚ := ∑ i,(P i:ℚ)*d i
private def grid (x : ι → ℤ) (d : ι → ℚ) (a t : ℚ) (i : ι) : ℤ := ⌊a*d i+t*x i⌋

private theorem dot_sub (P y v : ι → ℤ) : dot P (y-v) = dot P y-dot P v := by
  simp [dot,mul_sub,Finset.sum_sub_distrib]

private theorem image (x P : ι → ℤ) (d : ι → ℚ) (a t : ℚ) (m r : ℕ)
    (pp : ∀ i, |P i|≤ m) (sx : |dot P x|≤ r) (sd : |qdot P d|≤ r)
    (ab : |a|≤1) (tb : |t|≤1) :
    |dot P (grid x d a t)|≤ ((Fintype.card ι*m+2*r:ℕ):ℤ) := by
  let e:=fun i=>(grid x d a t i:ℚ)-(a*d i+t*x i)
  have h (i : ι) : |e i|≤1 := by
    dsimp [e,grid]
    have f:=Int.floor_le (a*d i+t*x i)
    have g:=Int.lt_floor_add_one (a*d i+t*x i)
    rw [abs_le];constructor <;> linarith
  have z : (dot P (grid x d a t):ℚ) = (∑ i,(P i:ℚ)*e i)+a*qdot P d+t*(dot P x:ℚ) := by
    unfold dot qdot
    push_cast
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [e];ring
  have cap : |∑ i,(P i:ℚ)*e i|≤(Fintype.card ι:ℚ)*m := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : ι,(m:ℚ) := by
        apply Finset.sum_le_sum;intro i _
        rw [abs_mul]
        simpa using mul_le_mul (by exact_mod_cast pp i : |(P i:ℚ)|≤ m) (h i) (abs_nonneg _) (by positivity)
      _ = _ := by simp
  have s : |(dot P x:ℚ)|≤ r:=by exact_mod_cast sx
  have k : |(dot P (grid x d a t):ℚ)|≤ ((Fintype.card ι*m+2*r:ℕ):ℚ) := by
    rw [z]
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    rw [abs_mul,abs_mul]
    push_cast
    linarith only [cap,mul_le_mul ab sd (abs_nonneg _) zero_le_one,mul_le_mul tb s (abs_nonneg _) zero_le_one]
  exact_mod_cast k

private theorem same (x P Q : ι → ℤ) (d : ι → ℚ) (j : ι) (xp : ∀ i,2≤ x i)
    (minimal : ∀ y : ι → ℤ,(∀ i,0≤ y i ∧ y i< x i) → dot P y=0 → dot Q y=0 → y=0)
    (a t s : ℚ) (lt : s< t) (lo : 0≤ s) (hi : t≤1/2) (sep : 1≤ (t-s)*x j)
    (eq : dot P (grid x d a t)=dot P (grid x d a s))
    (eq' : dot Q (grid x d a t)=dot Q (grid x d a s)) : False := by
  let y:=grid x d a t-grid x d a s
  have bound (i : ι) : 0≤ y i ∧ y i< x i := by
    have p : (2:ℚ)≤ x i:=by exact_mod_cast xp i
    have h:=Int.floor_le (a*d i+t*x i)
    have k:=Int.lt_floor_add_one (a*d i+s*x i)
    change 0≤⌊a*d i+t*x i⌋-⌊a*d i+s*x i⌋ ∧ ⌊a*d i+t*x i⌋-⌊a*d i+s*x i⌋< x i
    constructor
    · exact sub_nonneg.mpr (Int.floor_mono (by nlinarith))
    · have le : (⌊a*d i+t*x i⌋:ℚ)-(⌊a*d i+s*x i⌋:ℚ)< x i:=by nlinarith
      exact_mod_cast le
  have e:=minimal y bound (by dsimp [y];rw [dot_sub,eq,sub_self])
    (by dsimp [y];rw [dot_sub,eq',sub_self])
  have v : ⌊a*d j+t*x j⌋-⌊a*d j+s*x j⌋=(0:ℤ):=congrFun e j
  have l:=sub_eq_zero.mp v
  have k:=Int.lt_floor_add_one (a*d j+t*x j)
  rw [l] at k
  nlinarith [Int.floor_le (a*d j+s*x j)]

private theorem collision (x P Q : ι → ℤ) (d : ι → ℚ) (j : ι) (xp : ∀ i,2≤ x i)
    (minimal : ∀ y : ι → ℤ,(∀ i,0≤ y i ∧ y i< x i) → dot P y=0 → dot Q y=0 → y=0)
    (m r B J : ℕ) (b : 0< B) (slots : 2*(J:ℤ)≤ x j)
    (many : (2*(Fintype.card ι*m+2*r)+1)^2 < B*J)
    (pp : ∀ i, |P i|≤ m) (qq : ∀ i, |Q i|≤ m)
    (px : |dot P x|≤ r) (qx : |dot Q x|≤ r)
    (pd : |qdot P d|≤ r) (qd : |qdot Q d|≤ r) :
    ∃ (y : ι → ℤ) (a t : ℚ), dot P y=0 ∧ dot Q y=0 ∧ 1≤ a*B ∧ a≤1 ∧ |t|≤1/2 ∧
      ∀ i, |(y i:ℚ)-(a*d i+t*x i)|<1 := by
  classical
  let W:=Fintype.card ι*m+2*r
  let D:=Fin B × Fin J
  let u:=fun h : D=>(h.1.val:ℚ)/B
  let v:=fun h : D=>(h.2.val:ℚ)/x j
  let y:=fun h=> grid x d (u h) (v h)
  have bp : (0:ℚ)< B:=by exact_mod_cast b
  have xj : (0:ℚ)< x j:=by exact_mod_cast (by have:=xp j;omega : 0< x j)
  have ub (h : D) : 0≤ u h ∧ u h≤1:=by
    refine ⟨div_nonneg (by positivity) bp.le,(div_le_iff₀ bp).mpr ?_⟩
    rw [one_mul];exact_mod_cast h.1.isLt.le
  have vb (h : D) : 0≤ v h ∧ v h≤1/2:=by
    refine ⟨div_nonneg (by positivity) xj.le,(div_le_iff₀ xj).mpr ?_⟩
    have le : (2:ℚ)*h.2.val≤ x j:=by exact_mod_cast (by have:=h.2.isLt;omega : 2*(h.2.val:ℤ)≤ x j)
    linarith
  let I:=Finset.Icc (-(W:ℤ)) W
  have bound (h : D) (A : ι → ℤ) (p : ∀ i,|A i|≤ m) (e : |dot A x|≤ r)
      (s : |qdot A d|≤ r) : dot A (y h)∈I := by
    apply Finset.mem_Icc.mpr
    exact abs_le.mp (image x A d (u h) (v h) m r p e s
      (by rw [abs_of_nonneg (ub h).1];exact (ub h).2)
      (by rw [abs_of_nonneg (vb h).1];linarith [(vb h).2]))
  let f : D → ↥I × ↥I:=fun h=> (⟨dot P (y h),bound h P pp px pd⟩,⟨dot Q (y h),bound h Q qq qx qd⟩)
  have size : I.card=2*W+1:=by rw [show I=Finset.Icc (-(W:ℤ)) W from rfl,Int.card_Icc];omega
  have card : Fintype.card (↥I × ↥I)< Fintype.card D:=by
    simp only [D,Fintype.card_prod,Fintype.card_coe,size,Fintype.card_fin,←pow_two]
    exact many
  have forbid (h k : D) (lt : k.2.val< h.2.val) (eq : k.1=h.1) (fe : f h=f k) : False := by
    have pp' : dot P (y h)=dot P (y k):=congrArg (fun z : ↥I × ↥I=> z.1.val) fe
    have qq' : dot Q (y h)=dot Q (y k):=congrArg (fun z : ↥I × ↥I=> z.2.val) fe
    have he : u k=u h:=by dsimp [u];rw [eq]
    change dot P (grid x d (u h) (v h))=dot P (grid x d (u k) (v k)) at pp'
    change dot Q (grid x d (u h) (v h))=dot Q (grid x d (u k) (v k)) at qq'
    rw [he] at pp' qq'
    have sep : 1≤(v h-v k)*x j:=by
      dsimp [v];rw [←sub_div,div_mul_cancel₀ _ xj.ne']
      linarith [show (k.2.val:ℚ)+1≤ h.2.val by exact_mod_cast (show k.2.val+1≤ h.2.val from lt)]
    exact same x P Q d j xp minimal (u h) (v h) (v k)
      (div_lt_div_of_pos_right (by exact_mod_cast lt) xj) (vb k).1 (vb h).2 sep pp' qq'
  obtain ⟨h,k,ne,eq⟩:=Fintype.exists_ne_map_eq_of_card_lt f card
  have diff : h.1≠k.1:=by
    intro e
    rcases lt_trichotomy h.2.val k.2.val with l|q|l
    · exact forbid k h l e eq.symm
    · exact ne (Prod.ext e (Fin.ext q))
    · exact forbid h k l e.symm eq
  obtain ⟨h,k,lt,fe⟩ : ∃ h k : D,k.1.val< h.1.val ∧ f h=f k:=by
    rcases lt_or_gt_of_ne diff with l|l
    · exact ⟨k,h,l,eq.symm⟩
    · exact ⟨h,k,l,eq⟩
  have pe : dot P (y h)=dot P (y k):=congrArg (fun z : ↥I × ↥I=> z.1.val) fe
  have qe : dot Q (y h)=dot Q (y k):=congrArg (fun z : ↥I × ↥I=> z.2.val) fe
  refine ⟨y h-y k,u h-u k,v h-v k,by rw [dot_sub,pe,sub_self],by rw [dot_sub,qe,sub_self],
    ?_,by linarith [(ub h).2,(ub k).1],?_,?_⟩
  · dsimp [u];rw [←sub_div,div_mul_cancel₀ _ bp.ne']
    linarith [show (k.1.val:ℚ)+1≤ h.1.val by exact_mod_cast (show k.1.val+1≤ h.1.val from lt)]
  · rw [abs_le];constructor <;> linarith [(vb h).1,(vb h).2,(vb k).1,(vb k).2]
  · intro i
    let H:=u h*d i+v h*x i
    let K:=u k*d i+v k*x i
    have ee : (u h-u k)*d i+(v h-v k)*x i=H-K:=by dsimp [H,K];ring
    rw [ee,Pi.sub_apply,Int.cast_sub]
    change |(⌊H⌋:ℚ)-(⌊K⌋:ℚ)-(H-K)|<1
    rw [abs_lt]
    constructor <;> linarith [Int.floor_le H,Int.floor_le K,Int.lt_floor_add_one H,Int.lt_floor_add_one K]

end BoxInterior

open scoped BigOperators
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

namespace BoxInterior
variable {ι : Type*} [Fintype ι]

private def value (w : ι → ℚ) (y : ι → ℤ) := ∑ i, w i*y i

private theorem distance {x y : ι → ℤ} {w : ι → ℚ} {t D : ℚ} (wp : ∀ i,0< w i)
    (e : ∀ i, |(y i:ℚ)-t*x i|≤ D) :
    |value w y-t*value w x|≤ D*∑ i,w i := by
  have eq : value w y-t*value w x = ∑ i,w i*((y i:ℚ)-t*x i):=by
    simp only [value,Finset.mul_sum,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (by intros;ring)
  rw [eq,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_of_pos (wp i),mul_comm D]
  exact mul_le_mul_of_nonneg_left (e i) (wp i).le

private theorem basic_bounds {B : ℕ} {ε t D : ℚ} {w : ι → ℚ} {x y : ι → ℤ}
    (bp : 0< B) (ep : 0<ε) (el : ε≤1)
    (wp : ∀ i,0< w i) (X : 0< value w x) (large : ∀ i,(12:ℚ)*B<ε*x i)
    (lo : ε*value w x ≤ value w y) (hi : value w y ≤ (1-ε)*value w x)
    (e : ∀ i,|(y i:ℚ)-t*x i|≤ D) :
    (D≤4*B → ∀ i, (0< y i ∧ y i< x i) ∧ (ε*x i/6 < y i ∧ (y i:ℚ) < (1-ε/6)*x i)) ∧
    (4*B< D → |2*(B:ℚ)/D*t|≤1) := by
  have bq : (0:ℚ)< B:=by exact_mod_cast bp
  have wt : 12*(B:ℚ)*(∑ i,w i) ≤ ε*value w x:=by
    simp only [value,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_right (large i).le (wp i).le]
  have p : 0≤∑ i,w i:=Finset.sum_nonneg (fun i _=>(wp i).le)
  have abs:=abs_le.mp (distance wp e)
  constructor
  · intro h i
    have tx : (ε/2)≤ t ∧ t≤1-ε/2 := by
      have g:=mul_le_mul_of_nonneg_right h p
      constructor
      · apply le_of_mul_le_mul_right _ X; linarith
      · apply le_of_mul_le_mul_right _ X; linarith
    have xi : 0<(x i:ℚ):=pos_of_mul_pos_right (by linarith [large i] : 0<ε*x i) ep.le
    have d:=abs_le.mp (e i)
    have z : 0<(y i:ℚ) ∧ (y i:ℚ)< x i := by
      constructor <;> linarith [large i,mul_le_mul_of_nonneg_right tx.1 xi.le,
        mul_le_mul_of_nonneg_right tx.2 xi.le]
    refine ⟨by exact_mod_cast z,?_⟩
    constructor <;> linarith [large i,mul_le_mul_of_nonneg_right tx.1 xi.le,
        mul_le_mul_of_nonneg_right tx.2 xi.le]
  · intro h
    have dp : 0< D:=by linarith
    have wle : 12*(B:ℚ)*(∑ i,w i)≤ value w x:=wt.trans (mul_le_of_le_one_left X.le el)
    have z :=mul_le_mul_of_nonneg_left wle dp.le
    have dx:=mul_lt_mul_of_pos_right h X
    rw [div_mul_eq_mul_div,abs_div,abs_of_pos dp,div_le_iff₀ dp,one_mul,abs_le]
    constructor
    · apply le_of_mul_le_mul_right _ X
      linarith only [z,mul_le_mul_of_nonneg_left abs.2 bq.le,mul_le_mul_of_nonneg_left
        ((mul_nonneg ep.le X.le).trans lo) bq.le,mul_pos dp X]
    · apply le_of_mul_le_mul_right _ X
      have h' : value w y≤ value w x:=hi.trans (mul_le_of_le_one_left X.le (by linarith))
      linarith only [z,dx,mul_pos dp X,mul_le_mul_of_nonneg_left abs.1 bq.le,mul_le_mul_of_nonneg_left h' bq.le]

private theorem interior (x P Q : ι → ℤ) (j : ι) (xp : ∀ i,2≤ x i)
    (minimal : ∀ y : ι → ℤ,(∀ i,0≤ y i ∧ y i< x i) → dot P y=0 → dot Q y=0 → y=0)
    (m r B J : ℕ) (b : 0< B) (slots : 2*(J:ℤ)≤ x j)
    (many : (2*(Fintype.card ι*m+2*(2*r))+1)^2 < B*J)
    (pp : ∀ i, |P i|≤ m) (qq : ∀ i, |Q i|≤ m)
    (px : |dot P x|≤ r) (qx : |dot Q x|≤ r)
    (ε : ℚ) (ep : 0<ε) (el : ε≤1) (large : ∀ i,(12:ℚ)*B<ε*x i)
    (w : ι → ℚ) (wp : ∀ i,0< w i)
    (ann : ∀ y : ι → ℤ,dot P y=0 → dot Q y=0 → ∀ t : ℚ,|t|≤1/2 →
      (∀ i,|(y i:ℚ)-t*x i|≤((2*B+1:ℕ):ℚ)) → value w y=0) :
    ∀ y : ι → ℤ,|dot P y|≤ r → |dot Q y|≤ r → ε*value w x ≤ value w y →
        value w y≤(1-ε)*value w x →
        ∃ v : ι → ℤ, (∀ i,0< v i ∧ v i< x i) ∧ dot P v=dot P y ∧ dot Q v=dot Q y ∧ value w v=value w y ∧
          ∀ i,ε*x i/6 < v i ∧ (v i:ℚ)< (1-ε/6)*x i := by
  classical
  haveI : Nonempty ι:=⟨j⟩
  have X : 0< value w x:=Finset.sum_pos (fun i _=> mul_pos (wp i)
    (by exact_mod_cast (by have:=xp i;omega : 0< x i))) Finset.univ_nonempty
  intro y yp yq lo hi
  let Good (D : ℕ) := ∃ (v : ι → ℤ) (t : ℚ), dot P v=dot P y ∧ dot Q v=dot Q y ∧ value w v=value w y ∧
    ∀ i, |(v i:ℚ)-t*x i|≤ D
  have ex : ∃ D,Good D := by
    obtain ⟨i,_,best⟩:=Finset.univ.exists_max_image (fun i=> |(y i:ℚ)|) Finset.univ_nonempty
    obtain ⟨D,hD⟩:=exists_nat_gt |(y i:ℚ)|
    refine ⟨D,y,0,rfl,rfl,rfl,fun k=>?_⟩
    rw [zero_mul,sub_zero];exact (best k (Finset.mem_univ _)).trans hD.le
  let D:=Nat.find ex
  obtain ⟨v,t,vp,vq,vy,e⟩:=show Good D from Nat.find_spec ex
  obtain ⟨small,big⟩:=basic_bounds b ep el wp X large (by rw [vy];exact lo : ε*value w x≤ value w v)
    (by rw [vy];exact hi) e
  rcases le_or_gt (D:ℚ) (4*B) with le|lt
  · exact ⟨v,fun i => (small le i).1,vp,vq,vy,fun i => (small le i).2⟩
  have bp : (0:ℚ)< B:=by exact_mod_cast b
  have dp : (0:ℚ)< D:=by linarith
  let k:=2*(B:ℚ)/D
  let d:=fun i=> k*((v i:ℚ)-t*x i)
  have eq : k*D=2*(B:ℚ):=div_mul_cancel₀ _ dp.ne'
  have kp : 0< k:=by dsimp [k];positivity
  have id (A : ι → ℤ) (av : |dot A v|≤ r) (ax : |dot A x|≤ r) : |qdot A d|≤ ((2*r:ℕ):ℚ) := by
    have hh : qdot A d = k*(dot A v:ℚ)-k*t*(dot A x:ℚ) := by
      unfold qdot dot;push_cast
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl;intro i _;dsimp [d];ring
    have k1 : k≤1:=by apply le_of_mul_le_mul_right _ dp;linarith only [eq,lt,dp]
    rw [hh]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul, abs_of_pos kp]
    push_cast
    linarith only [mul_le_mul k1 (show |(dot A v:ℚ)|≤ r by exact_mod_cast av) (abs_nonneg _) zero_le_one,
      mul_le_mul (show |k*t|≤1 from big lt) (show |(dot A x:ℚ)|≤ r by exact_mod_cast ax)
        (abs_nonneg _) zero_le_one]
  obtain ⟨z,a,s,zp,zq,ab,al,sl,err⟩:=collision x P Q d j xp minimal m (2*r) B J b slots many pp qq
    (by omega) (by omega) (id P (vp.symm ▸ yp) px) (id Q (vq.symm ▸ yq) qx)
  have ap : 0≤ a:=by by_contra! neg; linarith only [mul_neg_of_neg_of_pos neg bp,ab]
  have db (i : ι) : |a*d i|≤2*(B:ℚ):=by
    rw [abs_mul,abs_of_nonneg ap]
    apply (mul_le_of_le_one_left (abs_nonneg _) al).trans
    rw [show d i=k*_ from rfl,abs_mul,abs_of_pos kp,←eq]
    exact mul_le_mul_of_nonneg_left (e i) kp.le
  have zw : value w z=0:=by
    apply ann z zp zq s sl
    intro i
    push_cast
    rw [abs_le]
    constructor <;> linarith only [abs_lt.mp (err i),abs_le.mp (db i)]
  have smaller : Good (D-1):=by
    refine ⟨v-z,t-s,by rw [dot_sub,vp,zp,sub_zero],by rw [dot_sub,vq,zq,sub_zero],?_,?_⟩
    · have sub : value w (v-z)=value w v-value w z:=by simp [value,mul_sub,Finset.sum_sub_distrib]
      rw [sub,zw,sub_zero,vy]
    intro i
    have nn : 0≤1-a*k:=by
      have k1 : k≤1:=by apply le_of_mul_le_mul_right _ dp;linarith only [eq,lt,dp]
      linarith only [mul_le_mul_of_nonneg_right al kp.le,k1]
    have bound :=mul_le_mul_of_nonneg_left (e i) nn
    have l : (1-a*k)*D≤(D:ℚ)-2:=by
      linear_combination -a*eq+2*ab
    have id' : ((v-z) i:ℚ)-(t-s)*x i =
        (1-a*k)*((v i:ℚ)-t*x i)-((z i:ℚ)-(a*d i+s*x i)):=by
      dsimp [d];push_cast;ring
    have D1 : 1≤ D:=Nat.succ_le_of_lt (by exact_mod_cast dp)
    rw [Nat.cast_sub D1,Nat.cast_one,id']
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg nn]
    linarith only [err i,bound,l]
  have p:=Nat.find_min' ex smaller
  have nz : 0< D:=by exact_mod_cast dp
  change D≤ D-1 at p
  omega

end BoxInterior

open scoped BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
namespace BoxInterior
variable {ι : Type*} [Fintype ι]

private theorem mult_gap (P Q : ι → ℤ) (w : ι → ℚ) (M ε : ℚ) (ep : 0<ε) (el : 3*ε≤1)
    (mp : 0< M)
    (miss : ∀ y : ι → ℤ,dot P y=0 → dot Q y=0 → ε*M ≤ value w y → (1-ε)*M < value w y)
    (y : ι → ℤ) (p : dot P y=0) (q : dot Q y=0) (pos : 0< value w y) :
    (1-ε)*M < value w y := by
  by_cases large : ε*M ≤ value w y
  · exact miss y p q large
  let k:=⌈ε*M/value w y⌉
  have lb : ε*M≤ k*value w y:=(div_le_iff₀ pos).mp (Int.le_ceil _)
  have ub : ((k:ℚ)-1)*value w y<ε*M:=(lt_div_iff₀ pos).mp (Int.ceil_lt_add_one (ε*M/value w y) |> fun h=> by dsimp [k];linarith)
  have mul (A : ι → ℤ) (e : dot A y=0) : dot A (k • y)=0:=by
    rw [show dot A (k • y)=k*dot A y from ?_,e,mul_zero]
    unfold dot
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (by intro i _;simp [mul_left_comm])
  have v : value w (k • y)=(k:ℚ)*value w y:=by
    unfold value
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (by intro i _;simp [mul_left_comm])
  have h:=miss _ (mul P p) (mul Q q) (by rw [v];exact lb)
  rw [v] at h
  exfalso
  linarith [mul_le_mul_of_nonneg_right el mp.le]

private def kernel (P Q : ι → ℤ) : AddSubgroup (ι → ℤ) where
  carrier:={y|dot P y=0 ∧ dot Q y=0}
  zero_mem':=by simp [dot]
  add_mem':=by
    rintro y z ⟨p,q⟩ ⟨r,s⟩
    have add (A : ι → ℤ) : dot A (y+z)=dot A y+dot A z:=by simp [dot,mul_add,Finset.sum_add_distrib]
    exact ⟨by rw [add,p,r,add_zero],by rw [add,q,s,add_zero]⟩
  neg_mem':=by
    rintro y ⟨p,q⟩
    have neg (A : ι → ℤ) : dot A (-y)= -dot A y:=by simp [dot,Finset.sum_neg_distrib]
    exact ⟨by rw [neg,p,neg_zero],by rw [neg,q,neg_zero]⟩

private theorem count_grid (n h m J : ℕ) (mp : 0< m) (big : m^2≤ n*(3*J)) (jp : 0< J) :
    (2*(n*m+2*(h*m))+1)^2 < ((3*n+1)*(2*(n+2*h)+1)^2)*J := by
  have cmp : 2*(n*m+2*(h*m))+1≤(2*(n+2*h)+1)*m:=by nlinarith
  have w:=Nat.pow_le_pow_left cmp 2
  rw [mul_pow] at w
  refine w.trans_lt ?_
  have d : m^2 < (3*n+1)*J:=by nlinarith
  nlinarith only [Nat.mul_lt_mul_of_pos_left d (show 0<(2*(n+2*h)+1)^2 by positivity)]

end BoxInterior
open scoped BigOperators
open BoxInterior
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

theorem frequent_planar_sites_realize_intermediate_prices_for_small_targets
    {ι : Type*} [Fintype ι] (h : ℕ) (ε : ℚ) (ep : 0<ε) (el : 3*ε≤1) :
    ∃ N : ℕ,∀ (m : ℕ) (P Q x : ι → ℤ), 0< m →
      (∀ i,|P i|≤ m ∧ |Q i|≤ m) → (∀ i,(N:ℤ)< x i) →
      (m:ℤ)^2≤∑ i,x i → |∑ i,P i*x i|≤ (h:ℤ)*m → |∑ i,Q i*x i|≤ (h:ℤ)*m →
      (∀ y : ι → ℤ,(∀ i,0≤ y i ∧ y i< x i) →
        (∑ i,P i*y i)=0 → (∑ i,Q i*y i)=0 → y=0) →
      ∃ w : ι → ℚ,(∀ i,0< w i) ∧ ∀ f : ι → ℚ,(∀ i,0< f i) →
        (∀ y : ι → ℤ,(∑ i,P i*y i)=0 → (∑ i,Q i*y i)=0 → (∑ i,w i*y i)=0 → (∑ i,f i*y i)=0) →
        (∀ y : ι → ℤ,(∑ i,P i*y i)=0 → (∑ i,Q i*y i)=0 →
          0 < ∑ i,f i*y i → (1-ε)*(∑ i,f i*x i)<∑ i,f i*y i) ∧
        ∀ y : ι → ℤ,|∑ i,P i*y i|≤ (h:ℤ)*m → |∑ i,Q i*y i|≤ (h:ℤ)*m →
          ε*(∑ i,f i*x i)≤∑ i,f i*y i → (∑ i,f i*y i)≤(1-ε)*(∑ i,f i*x i) →
          ∃ v : ι → ℤ,(∀ i,0< v i ∧ v i< x i) ∧
            (∑ i,P i*v i)=(∑ i,P i*y i) ∧ (∑ i,Q i*v i)=(∑ i,Q i*y i) ∧ (∑ i,f i*v i)=(∑ i,f i*y i) ∧
            ∀ i, ε*x i/6 < v i ∧ (v i:ℚ)< (1-ε/6)*x i := by
  classical
  let n:=Fintype.card ι
  let B:=(3*n+1)*(2*(n+2*(2*h))+1)^2
  have b : 0< B:=by dsimp [B];positivity
  obtain ⟨C,sep⟩:=planar_large_multiplicities_admit_positive_weights_with_near_unit_gap (ι:=ι) h ε ep el
  obtain ⟨R,hr⟩:=exists_nat_gt (12*(B:ℚ)/ε)
  refine ⟨C+R+16*(2*B+1)+2,?_⟩
  intro m P Q x mp box size long sx sy avoid
  have xp (i) : 2≤ x i:=by have:=size i;omega
  haveI : Nonempty ι := by
    by_contra! none
    simp at long
    have : (0:ℤ)< m:=by exact_mod_cast mp
    nlinarith
  obtain ⟨j,_,best⟩:=Finset.univ.exists_max_image x Finset.univ_nonempty
  have L : (m:ℤ)^2 ≤ (n:ℤ)*x j:=by
    apply long.trans
    simpa [n] using Finset.sum_le_sum (s:=Finset.univ) (fun i hi=> best i hi)
  let J:=(x j).toNat/2
  have slots : 2*(J:ℤ)≤ x j:=by dsimp [J];have:=xp j;omega
  have bound : x j≤3*(J:ℤ):=by dsimp [J];have:=xp j;omega
  have jp : 0< J:=by dsimp [J];have:=xp j;omega
  have many:=count_grid n (2*h) m J mp (by
    have g:=L.trans (mul_le_mul_of_nonneg_left bound (Int.natCast_nonneg n))
    exact_mod_cast g) jp
  rw [mul_assoc 2 h m] at many
  obtain ⟨w,wp,g⟩:=sep m P Q x mp box (fun i=> by have:=size i;omega) long sx sy avoid
  refine ⟨w,wp,?_⟩
  intro f fp respects
  have ann (y : ι → ℤ) (p : dot P y=0) (q : dot Q y=0)
      (t : ℚ) (ht : |t|≤1/2) (e : ∀ i,|(y i:ℚ)-t*x i|≤((2*B+1:ℕ):ℚ)) :
      value f y=0 := by
    apply respects y p q
    have L : 16*((2*B+1:ℕ):ℚ)*(∑ i,w i)≤ value w x:=by
      unfold value
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum;intro i _
      rw [mul_comm _ (w i)]
      apply mul_le_mul_of_nonneg_left _ (wp i).le
      exact_mod_cast (by have:=size i;omega : (16:ℤ)*(2*B+1)≤ x i)
    have X : 0< value w x:=Finset.sum_pos (fun i _=> mul_pos (wp i)
      (by exact_mod_cast (by have:=xp i;omega : 0< x i))) Finset.univ_nonempty
    have cl:=abs_le.mp (distance wp e)
    have e1:=mul_le_mul_of_nonneg_right el X.le
    have t1:=mul_le_mul_of_nonneg_right (abs_le.mp ht).1 X.le
    have t2:=mul_le_mul_of_nonneg_right (abs_le.mp ht).2 X.le
    change value w y=0
    rcases lt_trichotomy (value w y) 0 with neg|eq|pos
    · have ny : 0< value w (-y):=by simpa [value,Finset.sum_neg_distrib] using neg
      have ng:=g (-y) (by simpa [dot,Finset.sum_neg_distrib] using p) (by simpa [dot,Finset.sum_neg_distrib] using q) ny
      have ng' : (1-ε)*value w x< -value w y:=by simpa [value,Finset.sum_neg_distrib] using ng
      linarith only [L,X,cl,e1,t1,ng']
    · exact eq
    · have high : (1-ε)*value w x< value w y:=g y p q pos
      linarith only [L,X,cl,e1,t2,high]
  have large (i) : (12:ℚ)*B<ε*x i:=by
    rw [mul_comm ε]
    apply (div_lt_iff₀ ep).mp
    exact hr.trans (by exact_mod_cast (by have:=size i;omega : (R:ℤ)< x i))
  have realize:=interior x P Q j xp avoid m (h*m) B J b slots many (fun i=>(box i).1)
    (fun i=>(box i).2) (by simpa [dot] using sx) (by simpa [dot] using sy)
    ε ep (by linarith) large f fp ann
  have X : 0< value f x:=Finset.sum_pos (fun i _=> mul_pos (fp i)
    (by exact_mod_cast (by have:=xp i;omega : 0< x i))) Finset.univ_nonempty
  constructor
  · apply mult_gap P Q f _ ε ep el X
    intro y p q lo
    by_contra! hi
    obtain ⟨v,bnd,pv,qv,c⟩:=realize y (by rw [p];simp;positivity) (by rw [q];simp;positivity) lo hi
    have z:=avoid v (fun i=>⟨(bnd i).1.le,(bnd i).2⟩) (pv.trans p) (qv.trans q)
    exact (lt_irrefl (0:ℤ)) (by simpa [z] using (bnd j).1)
  · intro y p q
    exact realize y (by simpa [dot] using p) (by simpa [dot] using q)
