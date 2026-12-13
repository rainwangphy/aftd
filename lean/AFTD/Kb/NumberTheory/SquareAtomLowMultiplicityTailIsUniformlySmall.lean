import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.PlanarAtomSmallSumsOnDisjointBlocks
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Weight

/-!
# square_atom_low_multiplicity_tail_is_uniformly_small

Topic: elementary_number_theory   Node: 2657b66d2ba7

Provenance: original. Related work: AFTD research on arXiv:2610.16562, Conjecture 1. Theorem 1 treats three occupied sites. Here the number of occupied sites can grow with the radius.

For every positive rational ε there exist a rational ρ and a natural N with ρ > 0 such that for every natural m ≥ N and every minimal zero-sum multiset S of integer pairs in the closed square of radius m, the cardinality with repetitions of all terms p in S satisfying count(p) < ρm² is at most εm².
-/

open scoped BigOperators
namespace SquareConcentration
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000
variable {ι : Type*}

private theorem direction (s : Finset ι) (P Q : ι → ℚ) (many : 3< s.card) :
    ∃ f : ι → ℚ, (∑ i ∈ s,f i)=0 ∧ (∑ i ∈ s,P i*f i)=0 ∧ (∑ i ∈ s,Q i*f i)=0 ∧
      ∃ i∈s, f i≠0 := by
  classical
  let A : ι → Fin 3 → ℚ := fun i => ![1,P i,Q i]
  have dep : ¬ LinearIndepOn ℚ A (s : Set ι) := by
    intro ind
    have h : s.card≤Module.finrank ℚ (Fin 3 → ℚ) := by simpa using LinearIndependent.fintype_card_le_finrank ind
    have eq : Module.finrank ℚ (Fin 3 → ℚ)=3:=by simp
    omega
  obtain ⟨f,eq,ne⟩:=not_linearIndepOn_finset_iff.mp dep
  refine ⟨f,?_,?_,?_,ne⟩
  · simpa [Finset.sum_apply,A] using congrFun eq 0
  · simpa [Finset.sum_apply,A,mul_comm] using congrFun eq 1
  · simpa [Finset.sum_apply,A,mul_comm] using congrFun eq 2

private theorem edge (s : Finset ι) (x f : ι → ℚ) (small : ∀ i∈s,0< x i ∧ x i<1)
    (ne : ∃ i∈s,f i≠0) :
    ∃ t : ℚ,(∀ i∈s,0≤ x i+t*f i ∧ x i+t*f i≤1) ∧
       ∃ i∈s,x i+t*f i=0 ∨ x i+t*f i=1:=by
  classical
  let r := fun i => if 0< f i then (1-x i)/f i else x i/(-f i)
  let T:=s.filter (fun i=> f i≠0)
  obtain ⟨k,hk,nk⟩:=ne
  obtain ⟨j,hj,best⟩:=T.exists_min_image r ⟨k,Finset.mem_filter.mpr ⟨hk,nk⟩⟩
  obtain ⟨js,nj⟩:=Finset.mem_filter.mp hj
  obtain ⟨xj,yj⟩:=small j js
  have step : 0< r j ∧ (x j+r j*f j=0 ∨ x j+r j*f j=1):=by
    dsimp [r];split <;> rename_i c
    · rw [div_mul_cancel₀ _ c.ne']
      exact ⟨div_pos (by linarith) c,Or.inr (by ring)⟩
    · have h : 0< -f j:=by rcases nj.lt_or_gt with a|b <;> linarith
      exact ⟨div_pos xj h,Or.inl (by linarith only [div_mul_cancel₀ (x j) h.ne'])⟩
  refine ⟨r j,?_,j,js,step.2⟩
  intro i hi
  obtain ⟨xp,xl⟩:=small i hi
  by_cases z : f i=0
  · simpa [z] using And.intro xp.le xl.le
  have h:=best i (Finset.mem_filter.mpr ⟨hi,z⟩)
  rcases lt_or_gt_of_ne z with neg|pos
  · have n : 0< -f i:=by linarith
    have e : r j≤ x i/(-f i):=by simpa only [show r i=x i/(-f i) by simp [r,not_lt.mpr neg.le]] using h
    constructor <;> linarith [(le_div_iff₀ n).mp e,mul_neg_of_pos_of_neg step.1 neg]
  · have e : r j≤(1-x i)/f i:=by simpa only [show r i=(1-x i)/f i by simp [r,pos]] using h
    constructor <;> linarith [(le_div_iff₀ pos).mp e,mul_pos step.1 pos]

private theorem round (s : Finset ι) (P Q x : ι → ℚ)
    (bound : ∀ i∈s,0≤ x i ∧ x i≤1) :
    ∃ y : ι → ℚ,(∀ i∈s,0≤ y i ∧ y i≤1) ∧
      (∑ i∈s,y i)=∑ i∈s,x i ∧ (∑ i∈s,P i*y i)=∑ i∈s,P i*x i ∧
      (∑ i∈s,Q i*y i)=∑ i∈s,Q i*x i ∧
      (s.filter (fun i=>0< y i ∧ y i<1)).card≤3:=by
  classical
  let F := fun y : ι → ℚ => s.filter (fun i=>0< y i ∧ y i<1)
  let ok := fun y : ι → ℚ => (∀ i∈s,0≤ y i ∧ y i≤1) ∧
      (∑ i∈s,y i)=∑ i∈s,x i ∧ (∑ i∈s,P i*y i)=∑ i∈s,P i*x i ∧
      (∑ i∈s,Q i*y i)=∑ i∈s,Q i*x i
  have ex : ∃ n,∃ y,ok y ∧ (F y).card=n:=⟨_,x,⟨bound,rfl,rfl,rfl⟩,rfl⟩
  obtain ⟨y,⟨b,l,u,v⟩,card⟩:=Nat.find_spec ex
  refine ⟨y,b,l,u,v,?_⟩
  by_contra! many
  let S:=F y
  obtain ⟨f,hf,pf,qf,ne⟩:=direction S P Q many
  obtain ⟨t,valid,j,hj,eq⟩:=edge S y f (fun i hi=>(Finset.mem_filter.mp hi).2) ne
  let z:=fun i => y i+(if i∈S then t*f i else 0)
  have zmem (i) (h : i∈S) : z i=y i+t*f i:=by simp [z,h]
  have zn (i) (h : i∉S) : z i=y i:=by simp [z,h]
  have zero (U : ι → ℚ) (e : (∑ i∈S,U i*f i)=0) :
      (∑ i∈s,U i*z i)=(∑ i∈s,U i*y i):=by
    simp only [z,mul_add,mul_ite,mul_zero,Finset.sum_add_distrib,←Finset.sum_filter]
    have same : s.filter (fun i=> i∈S)=S:=Finset.filter_mem_eq_inter .. |>.trans
      (Finset.inter_eq_right.mpr (Finset.filter_subset ..))
    rw [same]
    simp_rw [mul_left_comm (U _) t]
    rw [←Finset.mul_sum,e,mul_zero,add_zero]
  have oz : ok z:=by
    refine ⟨?_,?_,(zero P pf).trans u,(zero Q qf).trans v⟩
    · intro i hi;by_cases h : i∈S
      · rw [zmem i h];exact valid i h
      · rw [zn i h];exact b i hi
    · apply Eq.trans _ l
      simpa using zero (fun _=>1) (by simpa using hf)
  have ss : F z ⊂ S:=by
    constructor
    · intro i hi
      by_contra hn
      obtain ⟨h,lt⟩:=Finset.mem_filter.mp hi
      rw [zn i hn] at lt
      exact hn (Finset.mem_filter.mpr ⟨h,lt⟩)
    · intro incl
      have h:=(Finset.mem_filter.mp (incl hj)).2
      rw [zmem j hj] at h
      rcases eq with e|e <;> linarith
  have less:=Finset.card_lt_card ss
  exact less.not_ge (card.trans_le (Nat.find_min' ex ⟨z,oz,rfl⟩))
end SquareConcentration

open scoped BigOperators
namespace SquareConcentration
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

private theorem choices {G : Type*} [AddCommGroup G] [DecidableEq G] (φ : G →+ ℤ)
    (s : Finset G) (inj : Set.InjOn φ s) (k : ℕ) (le : k≤ s.card) :
    k*(s.card-k)+1 ≤ ((s.powersetCard k).image (fun u=>∑ p∈u,p)).card:=by
  classical
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    obtain ⟨a,ha,least⟩:=s.exists_min_image φ (Finset.card_pos.mp (by omega))
    let t:=s.erase a
    have size : t.card=s.card-1:=Finset.card_erase_of_mem ha
    have kl : k≤ t.card:=by omega
    have sub : t⊆s:=Finset.erase_subset _ _
    let V:=t.powersetCard k
    let w:=fun u : Finset G=>∑ p∈u,p
    let A:=(V.image w).image (fun x=> a+x)
    obtain ⟨u,hu,max⟩:=V.exists_max_image (fun v=>φ (w v)) (Finset.powersetCard_nonempty.mpr kl)
    obtain ⟨ut,ku⟩:=Finset.mem_powersetCard.mp hu
    let B:=(t\u).image (fun p=> p+w u)
    have cardA : k*(t.card-k)+1 ≤ A.card:=by
      have e : A.card=(V.image w).card:=Finset.card_image_of_injective _ (fun _ _ h=> add_left_cancel h)
      rw [e];exact ih t (inj.mono sub) kl
    have cardB : B.card=t.card-k:=by
      rw [show B.card=(t\u).card from Finset.card_image_of_injective _ (fun _ _ h=> add_right_cancel h),
        Finset.card_sdiff_of_subset ut,ku]
    have dis : Disjoint A B:=by
      apply Finset.disjoint_left.mpr
      intro z hz hb
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hz
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hq
      obtain ⟨p,hp,e⟩:=Finset.mem_image.mp hb
      have pt:=(Finset.mem_sdiff.mp hp).1
      have ne:= (Finset.mem_erase.mp pt).1
      have big : φ a<φ p:=lt_of_le_of_ne (least p (sub pt))
        (fun same=> ne (inj (sub pt) ha same.symm))
      have m:=max v hv
      have eq:=congrArg φ e
      rw [_root_.map_add,_root_.map_add] at eq
      linarith
    have inside : A∪B⊆(s.powersetCard (k+1)).image w:=by
      intro z hz
      rcases Finset.mem_union.mp hz with x|x
      · obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp x
        obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hq
        obtain ⟨vt,eq⟩:=Finset.mem_powersetCard.mp hv
        have nv : a∉v:=fun h=> Finset.notMem_erase _ _ (vt h)
        exact Finset.mem_image.mpr ⟨insert a v,Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset ha (vt.trans sub),by rw [Finset.card_insert_of_notMem nv,eq]⟩,
          Finset.sum_insert nv⟩
      · obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp x
        obtain ⟨pt,nu⟩:=Finset.mem_sdiff.mp hp
        exact Finset.mem_image.mpr ⟨insert p u,Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset (sub pt) (ut.trans sub),by rw [Finset.card_insert_of_notMem nu,ku]⟩,
          Finset.sum_insert nu⟩
    apply le_trans _ (Finset.card_le_card inside)
    rw [Finset.card_union_of_disjoint dis,cardB,show s.card-(k+1)=t.card-k by omega,add_mul,one_mul]
    omega
end SquareConcentration

open scoped BigOperators
namespace SquareConcentration
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {ι : Type*} [Fintype ι]

private theorem simplex (P Q x : ι → ℚ) (xp : ∀ i,0≤ x i) (n : ∃ i,0< x i)
    (p : ∑ i,P i*x i=0) (q : ∑ i,Q i*x i=0) :
    ∃ w : ι → ℚ, (∀ i,0≤ w i) ∧ (∀ i,0< w i → 0< x i) ∧ (∑ i,w i)=1 ∧
      (∑ i,P i*w i)=0 ∧ (∑ i,Q i*w i)=0 ∧ (Finset.univ.filter (fun i=>0< w i)).card≤4:=by
  classical
  let s:=Finset.univ.filter (fun i=>0< x i)
  have sx : 0<∑ i,x i:=Finset.sum_pos' (fun i _=> xp i)
    (by obtain ⟨i,hi⟩:=n;exact ⟨i,Finset.mem_univ _,hi⟩)
  have xs (i) (hi : i∉s) : x i=0:=
    le_antisymm (le_of_not_gt (fun h=> hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))) (xp i)
  obtain ⟨y,b,l,u,v,f⟩:=round s P Q (fun i=> x i/(∑ i,x i)) (by
    intro i _
    exact ⟨div_nonneg (xp i) sx.le,(div_le_one sx).mpr
      (Finset.single_le_sum (f:=x) (fun j _=> xp j) (Finset.mem_univ i))⟩)
  rw [←Finset.sum_div,Finset.sum_subset (Finset.subset_univ s) (fun i _=> xs i),div_self sx.ne'] at l
  let w:=fun i=> if i∈s then y i else 0
  have moment (R : ι → ℚ) (z : ∑ i,R i*x i=0)
      (e : (∑ i∈s,R i*y i)=∑ i∈s,R i*(x i/(∑ i,x i))) : (∑ i,R i*w i)=0:=by
    have id : (∑ i,R i*w i)=∑ i∈s,R i*y i:=by
      simp only [w,mul_ite,mul_zero,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    rw [id,e]
    simp_rw [←mul_div_assoc]
    rw [←Finset.sum_div,Finset.sum_subset (Finset.subset_univ s) (fun i _ hi=> by rw [xs i hi,mul_zero]),z,zero_div]
  refine ⟨w,?_,?_,?_,moment P p u,moment Q q v,?_⟩
  · intro i;dsimp [w];split
    · exact (b i (by assumption)).1
    · exact le_rfl
  · intro i hi;by_cases m : i∈s
    · exact (Finset.mem_filter.mp m).2
    · simp [w,m] at hi
  · simpa only [w,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter] using
      (show (∑ i,w i)=1 by simpa [w,←Finset.sum_filter] using l)
  · let t:=s.filter (fun i=> y i=1)
    have card : t.card≤1:=by
      have sum : (∑ i∈t,y i)=(t.card:ℚ):=by
        rw [Finset.sum_congr (s₂:=t) (g:=fun _=> (1:ℚ)) rfl
          (fun i hi=>(Finset.mem_filter.mp hi).2)];simp
      have le:=Finset.sum_le_sum_of_subset_of_nonneg (show t⊆s from Finset.filter_subset ..)
        (f:=y) (fun i hi _=>(b i hi).1)
      rw [l,sum] at le;exact_mod_cast le
    have sub : Finset.univ.filter (fun i=>0< w i) ⊆ (s.filter (fun i=>0< y i ∧ y i<1))∪t:=by
      intro i hi
      have g:=(Finset.mem_filter.mp hi).2
      by_cases m : i∈s
      · rw [show w i=y i from if_pos m] at g
        rcases (b i m).2.lt_or_eq with lt|eq
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨m,g,lt⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m,eq⟩)
      · simp [w,m] at g
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (by omega))

private theorem peel (P Q x : ι → ℚ) (xp : ∀ i,0≤ x i) (n : ∃ i,0< x i)
    (p : ∑ i,P i*x i=0) (q : ∑ i,Q i*x i=0) :
    ∃ (w y : ι → ℚ) (a : ℚ), 0< a ∧ (∀ i,0≤ w i) ∧ (∀ i,0≤ y i) ∧
      (∀ i,x i=y i+a*w i) ∧ (∑ i,w i)=1 ∧
      (∑ i,P i*w i)=0 ∧ (∑ i,Q i*w i)=0 ∧ (Finset.univ.filter (fun i=>0< w i)).card≤4 ∧
      (∑ i,P i*y i)=0 ∧ (∑ i,Q i*y i)=0 ∧
      (Finset.univ.filter (fun i=>0< y i)).card < (Finset.univ.filter (fun i=>0< x i)).card:=by
  classical
  obtain ⟨w,b,less,l,u,v,f⟩:=simplex P Q x xp n p q
  let s:=Finset.univ.filter (fun i=>0< w i)
  have ns : s.Nonempty:=by
    by_contra ne
    have z : ∀ i,w i=0:=by
      intro i
      exact le_antisymm (le_of_not_gt (fun g=> ne ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,g⟩⟩)) (b i)
    simp [z] at l
  obtain ⟨i,hi,least⟩:=s.exists_min_image (fun j=> x j/w j) ns
  have pos:=(Finset.mem_filter.mp hi).2
  let a:=x i/w i
  have ap : 0< a:=div_pos (less i pos) pos
  let y:=fun i=> x i-a*w i
  have low (j) : 0≤ y j:=by
    apply sub_nonneg.mpr
    rcases (b j).eq_or_lt with z|gt
    · rw [←z,mul_zero];exact xp j
    · exact (le_div_iff₀ gt).mp (least j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,gt⟩))
  have moment (R : ι → ℚ) (rx : ∑ i,R i*x i=0) (rw' : ∑ i,R i*w i=0) : (∑ i,R i*y i)=0:=by
    simp only [y,mul_sub,mul_left_comm (R _) a,Finset.sum_sub_distrib,←Finset.mul_sum,rx,rw',mul_zero,sub_zero]
  refine ⟨w,y,a,ap,b,low,fun j=> by dsimp [y];ring,l,u,v,f,moment P p u,moment Q q v,?_⟩
  apply Finset.card_lt_card
  constructor
  · intro j hj
    obtain ⟨hj,g⟩:=Finset.mem_filter.mp hj
    dsimp [y] at g
    exact Finset.mem_filter.mpr ⟨hj,by linarith [mul_nonneg ap.le (b j)]⟩
  · intro sub
    have yi:=(Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨Finset.mem_univ i,less i pos⟩))).2
    simp [y,a,div_mul_cancel₀ _ pos.ne'] at yi
end SquareConcentration

namespace SquareConcentration
open scoped BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
variable {ι : Type*} [Fintype ι]

private def good (m k : ℕ) (P Q : ι → ℚ) (b : ι → ℕ) : Prop :=
  (∑ i,b i)≤ k ∧ k≤(∑ i,b i)+4 ∧
  (Finset.univ.filter (fun i=>0< b i)).card≤4 ∧
  |∑ i,P i*b i|≤4*(m:ℚ) ∧ |∑ i,Q i*b i|≤4*(m:ℚ)

private theorem quota (m k : ℕ) (P Q w : ι → ℚ) (box : ∀ i,|P i|≤ m ∧ |Q i|≤ m)
    (wp : ∀ i,0≤ w i) (one : (∑ i,w i)=1)
    (p : (∑ i,P i*w i)=0) (q : (∑ i,Q i*w i)=0)
    (few : (Finset.univ.filter (fun i=>0< w i)).card≤4) :
    ∃ b : ι → ℕ, good m k P Q b ∧ ∀ i,(b i:ℚ)≤ k*w i:=by
  classical
  let b:=fun i=>⌊(k:ℚ)*w i⌋₊
  let e:=fun i=>(k:ℚ)*w i-b i
  let s:=Finset.univ.filter (fun i=>0< w i)
  have le (i) : (b i:ℚ)≤ k*w i:=Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) (wp i))
  have lb (i) : 0≤ e i:=sub_nonneg.mpr (le i)
  have ub (i) : e i≤1:=by
    have u : (k:ℚ)*w i < (b i:ℚ)+1:=Nat.lt_floor_add_one _
    dsimp [e];linarith
  have weight : (∑ i,e i)=(k:ℚ)-∑ i,(b i:ℚ):=by
    simp only [e,Finset.sum_sub_distrib,←Finset.mul_sum,one,mul_one]
  have small : (∑ i,e i)≤4:=by
    have out (i) (_ : i∈Finset.univ) (hi : i∉s) : e i=0:=by
      have z : w i=0:=le_antisymm (le_of_not_gt (fun h=> hi
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))) (wp i)
      simp [e,b,z]
    rw [←Finset.sum_subset (Finset.subset_univ s) out]
    apply (Finset.sum_le_sum (fun i _=> ub i)).trans
    simpa using (show (s.card:ℚ)≤4 by exact_mod_cast few)
  have err (R : ι → ℚ) (h : ∀ i,|R i|≤ m) (z : (∑ i,R i*w i)=0) :
      |∑ i,R i*b i|≤4*(m:ℚ):=by
    have id : ∑ i,R i*e i= -(∑ i,R i*b i):=by
      simp only [e,mul_sub,mul_left_comm (R _) (k:ℚ),Finset.sum_sub_distrib,
        ←Finset.mul_sum,z,mul_zero,zero_sub]
    rw [←abs_neg,←id]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ i,e i*(m:ℚ):=Finset.sum_le_sum (by
        intro i _
        rw [abs_mul,abs_of_nonneg (lb i),mul_comm]
        exact mul_le_mul_of_nonneg_left (h i) (lb i))
      _ ≤ _:=by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right small (Nat.cast_nonneg m)
  refine ⟨b,⟨?_,?_,?_,err P (fun i=>(box i).1) p,err Q (fun i=>(box i).2) q⟩,le⟩
  · have nn : 0≤∑ i,e i:=Finset.sum_nonneg (fun i _=> lb i)
    rw [weight] at nn;exact_mod_cast sub_nonneg.mp nn
  · rw [weight] at small
    exact_mod_cast (by linarith : (k:ℚ)≤(∑ i,(b i:ℚ))+4)
  · refine (Finset.card_le_card ?_).trans few
    intro i hi
    have pos : (0:ℚ)< b i:=by exact_mod_cast (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos_of_mul_pos_right (pos.trans_le (le i)) (Nat.cast_nonneg k)⟩

private theorem plan (m k : ℕ) (kp : 0< k) (P Q : ι → ℚ) (box : ∀ i,|P i|≤ m ∧ |Q i|≤ m)
    (x : ι → ℚ) (xp : ∀ i,0≤ x i) (p : ∑ i,P i*x i=0) (q : ∑ i,Q i*x i=0) :
    ∃ B : Multiset (ι → ℕ), (∀ b∈B,good m k P Q b) ∧ (∀ i, (B.sum i:ℚ) ≤ x i) ∧
      (∑ i,x i) ≤ (B.card:ℚ)*k + (Finset.univ.filter (fun i=>0< x i)).card*(k:ℚ) := by
  classical
  suffices ∀ N : ℕ,∀ u : ι → ℚ,(∀ i,0≤ u i) → (∑ i,P i*u i)=0 → (∑ i,Q i*u i)=0 →
      (Finset.univ.filter (fun i=>0< u i)).card≤ N →
      ∃ B : Multiset (ι → ℕ), (∀ b∈B,good m k P Q b) ∧ (∀ i,(B.sum i:ℚ)≤ u i) ∧
        (∑ i,u i) ≤ (B.card:ℚ)*k + (N:ℚ)*k from this _ x xp p q le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro u up pu qu size
    by_cases n : ∃ i,0< u i
    · obtain ⟨w,y,a,ap,wp,yp,link,one,pw,qw,few,py,qy,lt⟩:=peel P Q u up n pu qu
      let L:=(Finset.univ.filter (fun i=>0< y i)).card
      have ls : L< N:=lt.trans_le size
      obtain ⟨B,bg,by',len⟩:=ih L ls y yp py qy le_rfl
      obtain ⟨b,g,le⟩:=quota m k P Q w box wp one pw qw few
      let r:=⌊a/k⌋₊
      have kq : 0<(k:ℚ):=by exact_mod_cast kp
      have small : (r:ℚ)*k ≤ a:=(le_div_iff₀ kq).mp (Nat.floor_le (div_nonneg ap.le kq.le))
      have big : a < ((r:ℚ)+1)*k:=(div_lt_iff₀ kq).mp (Nat.lt_floor_add_one _)
      refine ⟨B+Multiset.replicate r b,?_,?_,?_⟩
      · intro v hv
        rcases Multiset.mem_add.mp hv with left|right
        · exact bg v left
        · have h:=(Multiset.mem_replicate.mp right).2
          exact h.symm ▸ g
      · intro i
        rw [Multiset.sum_add,Multiset.sum_replicate,Pi.add_apply,Pi.smul_apply,nsmul_eq_mul,link]
        push_cast
        apply add_le_add (by' i)
        calc
          _ ≤ (r:ℚ)*(k*w i):=mul_le_mul_of_nonneg_left (le i) (Nat.cast_nonneg _)
          _ ≤ _:=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right small (wp i)
      · have id : (∑ i,u i)=(∑ i,y i)+a:=by
          simp only [link,Finset.sum_add_distrib,←Finset.mul_sum,one,mul_one]
        have nn : (L:ℚ)+1 ≤ N:=by exact_mod_cast ls
        rw [id,Multiset.card_add,Multiset.card_replicate,Nat.cast_add]
        linarith only [len,big,mul_le_mul_of_nonneg_right nn kq.le]
    · push Not at n
      have z (i) : u i=0:=le_antisymm (n i) (up i)
      refine ⟨0,by simp,by simp [z],?_⟩
      simp [z];positivity
end SquareConcentration

open Multiset
open scoped BigOperators
namespace SquareConcentration
variable {ι : Type*}
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

private theorem part {α : Type*} (S : Multiset α) (k : ℕ) (h : k≤ S.card) :
    ∃ U≤ S,U.card=k := by
  induction S using Multiset.induction_on generalizing k with
  | empty => exact ⟨0,le_rfl,by simp at h; simp [h]⟩
  | @cons a S ih =>
    cases k with
    | zero => exact ⟨0,Multiset.zero_le _,rfl⟩
    | succ n =>
      rw [card_cons] at h
      obtain ⟨U,le,l⟩:=ih n (by omega)
      exact ⟨a ::ₘ U,Multiset.cons_le_cons _ le,by rw [card_cons,l]⟩

private theorem take {α : Type*} [DecidableEq α] (S : Multiset α) (k : ℕ) (h : k≤ S.card) :
    ∃ U≤ S,U.card=k ∧ (k≤ S.toFinset.card → U.toFinset.card=k) := by
  classical
  by_cases big : k≤ S.toFinset.card
  · obtain ⟨u,sub,e⟩:=Finset.exists_subset_card_eq big
    have le : u.val≤ S:=by
      apply (Multiset.le_iff_subset u.nodup).mpr
      intro a ha
      exact Multiset.mem_toFinset.mp (sub ha)
    exact ⟨u.val,le,e,by simpa using (fun _ : k≤ S.toFinset.card=> e)⟩
  · obtain ⟨U,le,e⟩:=part S k h
    exact ⟨U,le,e,fun h=> False.elim (big h)⟩

private theorem allocate {α : Type*} [DecidableEq α] (k : ℕ)
    (S : ι → Multiset α) (B : Multiset (ι → ℕ))
    (need : ∀ i,B.sum i ≤ (S i).card) (cap : ∀ b∈B,∀ i,b i ≤ k) :
    ∃ U : Multiset (ι → Multiset α), U.sum ≤ S ∧ U.card=B.card ∧
      (∀ u∈U,(fun i=>(u i).card)∈B) ∧ (∀ i,(U.sum i).card=B.sum i) ∧
      ∀ i,∀ N : ℕ,(∀ p,(S i).count p≤ N) →
        B.sum i ≤ ((U.map (fun u=>(u i).toFinset.card)).sum) + k*N := by
  classical
  induction B using Multiset.induction_on generalizing S with
  | empty =>
    refine ⟨0,?_,rfl,by simp,?_,?_⟩
    · intro i;exact Multiset.zero_le _
    · intro i;rfl
    · intros;simp
  | @cons b B ih =>
    have bound (i) : b i+B.sum i≤(S i).card:=by simpa using need i
    choose u us len nodup using (fun i=> take (S i) (b i) ((Nat.le_add_right ..).trans (bound i)))
    let R:=fun i=> S i-u i
    have eq (i) : u i+R i=S i:=add_tsub_cancel_of_le (us i)
    have size (i) : b i+(R i).card=(S i).card:=by rw [←len,←card_add,eq]
    have next (i) : B.sum i≤(R i).card:=by have:=size i;have:=bound i;omega
    obtain ⟨U,le,card,mem,total,cheap⟩:=ih R next (fun v hv=> cap v (mem_cons_of_mem hv))
    refine ⟨u ::ₘ U,?_,by rw [card_cons,card_cons,card],?_,?_,?_⟩
    · intro i
      rw [sum_cons,Pi.add_apply]
      exact (add_le_add le_rfl (le i)).trans_eq (eq i)
    · intro v hv
      rcases mem_cons.mp hv with e|h
      · subst v
        exact mem_cons.mpr (Or.inl (funext len))
      · exact mem_cons_of_mem (mem v h)
    · intro i;rw [sum_cons,sum_cons,Pi.add_apply,Pi.add_apply,card_add,len,total]
    · intro i N low
      rw [sum_cons,Pi.add_apply,map_cons,sum_cons]
      by_cases many : b i≤(S i).toFinset.card
      · rw [nodup i many,add_assoc]
        exact Nat.add_le_add_left (cheap i N (fun p=>
          (Multiset.count_le_of_le p (show R i≤ S i from tsub_le_self)).trans (low p))) _
      · have few : (S i).toFinset.card≤ k:=le_trans (Nat.le_of_lt (lt_of_not_ge many)) (cap b (mem_cons_self ..) i)
        have sm : (S i).card≤ k*N:=by
          rw [←Multiset.toFinset_sum_count_eq (S i)]
          apply (Finset.sum_le_sum (fun p _=> low p)).trans
          rw [Finset.sum_const,smul_eq_mul];exact Nat.mul_le_mul_right N few
        exact ((bound i).trans sm).trans (Nat.le_add_left ..)
end SquareConcentration

open scoped BigOperators
namespace SquareConcentration
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000

private theorem half_indices {ι : Type*} [Fintype ι] (m : ℕ) (P Q : ι → ℤ)
    (box : ∀ i,|P i|≤ m ∧ |Q i|≤ m) :
    ∃ s : Finset ι, |2*(∑ i∈s,P i)-∑ i,P i|≤6*(m:ℤ) ∧ |2*(∑ i∈s,Q i)-∑ i,Q i|≤6*(m:ℤ):=by
  classical
  obtain ⟨x,b,_,p,q,f⟩:=round Finset.univ (fun i=>(P i:ℚ)) (fun i=>(Q i:ℚ))
    (fun _=>1/2) (by intro i hi;norm_num)
  let s:=Finset.univ.filter (fun i=> x i=1)
  let t:=Finset.univ.filter (fun i=>0< x i ∧ x i<1)
  have coord (R : ι → ℤ) (h : ∀ i,|R i|≤ m)
      (e : (∑ i,(R i:ℚ)*x i)=∑ i,(R i:ℚ)*(1/2)) :
      |2*(∑ i∈s,R i)-∑ i,R i|≤6*(m:ℤ):=by
    have dis : Disjoint t s:=by
      apply Finset.disjoint_left.mpr
      intro i hi gi
      exact (Finset.mem_filter.mp hi).2.2.ne (Finset.mem_filter.mp gi).2
    have cut : (∑ i∈t,(R i:ℚ)*x i)+(∑ i∈s,(R i:ℚ)*x i)=(∑ i,(R i:ℚ)*x i):=by
      rw [←Finset.sum_union dis]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i hi no
      have z : x i=0:=by
        by_contra ne
        rcases (b i hi).2.lt_or_eq with lt|eq
        · exact no (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,lt_of_le_of_ne (b i hi).1 (Ne.symm ne),lt⟩))
        · exact no (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,eq⟩))
      rw [z,mul_zero]
    have one : (∑ i∈s,(R i:ℚ)*x i)=∑ i∈s,(R i:ℚ):=Finset.sum_congr rfl (by
      intro i hi;rw [(Finset.mem_filter.mp hi).2,mul_one])
    have ub : |∑ i∈t,(R i:ℚ)*x i|≤3*(m:ℚ):=by
      apply (Finset.abs_sum_le_sum_abs ..).trans
      have bound (i) : |(R i:ℚ)*x i|≤ m:=by
        obtain ⟨n,l⟩:=b i (Finset.mem_univ _)
        rw [abs_mul,abs_of_nonneg n]
        exact (mul_le_of_le_one_right (abs_nonneg _) l).trans (by exact_mod_cast h i)
      apply (Finset.sum_le_sum (fun i _=> bound i)).trans
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast f) (Nat.cast_nonneg _)
    rw [one,e,←Finset.sum_mul] at cut
    have hu : |2*(∑ i∈s,(R i:ℚ))-∑ i,(R i:ℚ)|≤6*(m:ℚ):= by
      rw [abs_le];constructor <;> linarith only [cut,abs_le.mp ub]
    exact_mod_cast hu
  exact ⟨s,coord P (fun i=>(box i).1) p,coord Q (fun i=>(box i).2) q⟩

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

private theorem half (m : ℕ) (S : Multiset (ℤ×ℤ)) (box : ∀ p∈S,|p.1|≤ m ∧ |p.2|≤ m) :
    ∃ U≤ S, |2*U.sum.1-S.sum.1|≤6*(m:ℤ) ∧ |2*U.sum.2-S.sum.2|≤6*(m:ℤ):=by
  classical
  obtain ⟨n,f,eq⟩:=enumeration S
  have mem (i) : f i∈S:=by
    rw [←eq];exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩
  obtain ⟨s,hp,hq⟩:=half_indices m (fun i=>(f i).1) (fun i=>(f i).2) (fun i=> box _ (mem i))
  have fst (t : Finset (Fin n)) : (t.val.map f).sum.1=∑ i∈t,(f i).1:=by
    change (AddMonoidHom.fst ℤ ℤ) _ = _
    rw [map_multiset_sum,Multiset.map_map];rfl
  have snd (t : Finset (Fin n)) : (t.val.map f).sum.2=∑ i∈t,(f i).2:=by
    change (AddMonoidHom.snd ℤ ℤ) _ = _
    rw [map_multiset_sum,Multiset.map_map];rfl
  have sub : s.val.map f≤ S:=(Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ s))).trans_eq eq
  refine ⟨_,sub,?_,?_⟩
  · rw [←show S.sum.1=∑ i,(f i).1 by simpa [eq] using fst Finset.univ] at hp
    simpa only [fst] using hp
  · rw [←show S.sum.2=∑ i,(f i).2 by simpa [eq] using snd Finset.univ] at hq
    simpa only [snd] using hq
end SquareConcentration

open scoped BigOperators
namespace SquareConcentration
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

private theorem close_sum {ι : Type*} (s : Finset ι) (u : ι → ℤ) (a : ℚ) (m k : ℕ)
    (bp : 0< k) (l : s.card≤ k) (h : ∀ p∈s, |(u p:ℚ)-a|≤(m:ℚ)/k) :
    |((∑ i∈s,u i:ℤ):ℚ)-(s.card:ℚ)*a| ≤ (m:ℚ) := by
  rw [Int.cast_sum,←nsmul_eq_mul,←Finset.sum_const,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  have kp : 0<(k:ℚ):=by exact_mod_cast bp
  calc
    _ ≤ (k:ℚ)*((m:ℚ)/k):=mul_le_mul_of_nonneg_right (by exact_mod_cast l) (by positivity)
    _ = _:=mul_div_cancel₀ _ kp.ne'

private theorem close_half {ι : Type*} (s t : Finset ι) (u : ι → ℤ) (a : ℚ) (m k : ℕ)
    (bp : 0< k) (l : s.card≤ k) (h : ∀ p∈s, |(u p:ℚ)-a|≤(m:ℚ)/k) (low : |a|≤ m)
    (sub : t⊆s) (len : t.card=s.card/2) :
    |2*(∑ i∈t,u i)-∑ i∈s,u i| ≤ 4*(m:ℤ):=by
  have a1:=abs_le.mp (close_sum s u a m k bp l h)
  have a2:=abs_le.mp (close_sum t u a m k bp ((Finset.card_le_card sub).trans l) (fun i hi=> h i (sub hi)))
  have e : (s.card:ℚ)=2*t.card ∨ (s.card:ℚ)=2*t.card+1:=by
    exact_mod_cast (show s.card=2*t.card ∨ s.card=2*t.card+1 by omega)
  suffices |2*(∑ i∈t,u i:ℤ) - ((∑ i∈s,u i:ℤ):ℚ)| ≤ 4*(m:ℚ) by exact_mod_cast this
  rcases e with e|e <;> rw [e] at a1 <;> rw [abs_le] <;> constructor <;> linarith [abs_le.mp low]

private def code (m : ℕ) : (ℤ×ℤ) →+ ℤ where
  toFun p:=(2*(m:ℤ)+1)*p.1+p.2
  map_zero':=by simp
  map_add':=by intro p q;dsimp;ring

private theorem code_inject (m : ℕ) (s : Finset (ℤ×ℤ)) (box : ∀ p∈s,|p.2|≤ m) :
    Set.InjOn (code m) s:=by
  intro p hp q hq eq
  change (2*(m:ℤ)+1)*p.1+p.2=(2*(m:ℤ)+1)*q.1+q.2 at eq
  have pp:=abs_le.mp (box p hp)
  have qq:=abs_le.mp (box q hq)
  have f : p.1=q.1:=by
    rcases lt_trichotomy p.1 q.1 with lt|same|gt
    · exfalso; nlinarith [show p.1+1≤ q.1 by omega]
    · exact same
    · exfalso; nlinarith [show q.1+1≤ p.1 by omega]
  rw [f] at eq
  exact Prod.ext f (by omega)

private theorem local_sets (k m : ℕ) (kp : 0< k) (B : Multiset (ℤ×ℤ))
    (box : ∀ p∈B,|p.1|≤ m ∧ |p.2|≤ m)
    (small : |B.sum.1|≤5*(m:ℤ) ∧ |B.sum.2|≤5*(m:ℤ))
    (s : Finset (ℤ×ℤ)) (sub : s.val≤ B) (size : s.card≤ k) (a b : ℚ)
    (pa : |a|≤ m) (pb : |b|≤ m) (cell : ∀ p∈s, |(p.1:ℚ)-a|≤(m:ℚ)/k ∧ |(p.2:ℚ)-b|≤(m:ℚ)/k) :
    ∃ T : Finset (ℤ×ℤ),s.card^2 ≤ 4*T.card+1 ∧
      ∀ p∈T, |p.1|≤8*(m:ℤ) ∧ |p.2|≤8*(m:ℤ) ∧ ∃ U≤ B,U≠0 ∧ U.sum=p := by
  classical
  by_cases tiny : s.card<2
  · exact ⟨∅,by simp;nlinarith [show s.card≤1 by omega],by simp⟩
  have sep:=code_inject m s (fun p h=>(box p (Multiset.mem_of_le sub h)).2)
  let d:=s.card/2
  have len:=choices _ s sep d (Nat.div_le_self _ _)
  let C:=B-s.val
  have e : s.val+C=B:=add_tsub_cancel_of_le sub
  have incl : C≤ B:=tsub_le_self
  obtain ⟨V,vle,vp,vq⟩:=half m C (fun p h=> box p (Multiset.mem_of_le incl h))
  let T:=(s.powersetCard d).image (fun t=>∑ p∈t,p)
  refine ⟨T.image (fun p=> p+V.sum),?_,?_⟩
  · rw [Finset.card_image_of_injective _ (fun _ _ e=> add_right_cancel e)]
    change d*(s.card-d)+1 ≤ T.card at len
    have z : s.card=2*d ∨ s.card=2*d+1:=by dsimp [d];omega
    rcases z with z|z
    · rw [show s.card-d=d by omega] at len
      rw [z];nlinarith
    · rw [show s.card-d=d+1 by omega] at len
      rw [z];nlinarith
  intro p hp
  obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hp
  obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hw
  obtain ⟨ts,tc⟩:=Finset.mem_powersetCard.mp ht
  have tp:=close_half s t Prod.fst a m k kp size (fun p h=>(cell p h).1) pa ts tc
  have tq:=close_half s t Prod.snd b m k kp size (fun p h=>(cell p h).2) pb ts tc
  have qx (u : Finset (ℤ×ℤ)) : u.val.sum=(∑ p∈u,p):=by simp
  rw [←e,Multiset.sum_add,qx,Prod.fst_add,Prod.snd_add,Prod.fst_sum,Prod.snd_sum] at small
  rw [Prod.fst_add,Prod.snd_add,Prod.fst_sum,Prod.snd_sum]
  refine ⟨by rw [abs_le];constructor <;>linarith only [abs_le.mp tp,abs_le.mp vp,abs_le.mp small.1,Int.natCast_nonneg m],by rw [abs_le];constructor <;>linarith only [abs_le.mp tq,abs_le.mp vq,abs_le.mp small.2,Int.natCast_nonneg m],t.val+V,(add_le_add (Finset.val_le_iff.mpr ts) vle).trans_eq e,?_,by rw [Multiset.sum_add,qx]⟩
  intro z
  have:=congrArg Multiset.card z
  rw [Multiset.card_add,Multiset.card_zero] at this
  change t.card+V.card=0 at this
  dsimp [d] at tc
  omega
end SquareConcentration

open scoped BigOperators
namespace SquareConcentration
variable {ι : Type*} [Fintype ι]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

private def pack (u : ι → Multiset (ℤ×ℤ)) := ∑ i,u i

private theorem pack_sum (u : ι → Multiset (ℤ×ℤ)) :
    (pack u).sum = ∑ i,(u i).sum := by
  change Multiset.sumAddMonoidHom (∑ i,u i) = _
  rw [map_sum]
  rfl

private theorem pack_le (u : ι → Multiset (ℤ×ℤ)) (i : ι) : u i≤ pack u :=
  Finset.single_le_sum (fun j _=> Multiset.zero_le (u j)) (Finset.mem_univ i)

private theorem pack_all {k m : ℕ} (u : ι → Multiset (ℤ×ℤ)) (P Q : ι → ℚ)
    (bp : 0< k) (g : good m k P Q (fun i=>(u i).card))
    (cell : ∀ i,∀ p∈u i,|(p.1:ℚ)-P i|≤(m:ℚ)/k ∧ |(p.2:ℚ)-Q i|≤(m:ℚ)/k) :
    |(pack u).sum.1|≤5*(m:ℤ) ∧ |(pack u).sum.2|≤5*(m:ℤ):=by
  obtain ⟨size,_,_,pp,qq⟩:=g
  have coord (R : ι → ℚ) (c : (ℤ×ℤ) →+ ℤ)
      (b : ∀ i,∀ p∈u i, |(c p:ℚ)-R i|≤(m:ℚ)/k)
      (h : |∑ i,R i*(u i).card|≤4*(m:ℚ)) : |c (pack u).sum|≤5*(m:ℤ):=by
    have total : |((c (pack u).sum):ℚ)-∑ i,R i*(u i).card|≤ m:=by
      rw [pack_sum,map_sum,Int.cast_sum,←Finset.sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs ..).trans
      have local_error (i) : |(c (u i).sum:ℚ)-R i*(u i).card| ≤ (u i).card*((m:ℚ)/k):=by
        have bound (V : Multiset (ℤ×ℤ)) (le : V≤ u i) :
            |(c V.sum:ℚ)-R i*V.card| ≤ V.card*((m:ℚ)/k):=by
          induction V using Multiset.induction_on with
          | empty => simp
          | @cons p V ih =>
            have hp:=b i p (Multiset.mem_of_le le (Multiset.mem_cons_self ..))
            have hV:=ih ((Multiset.le_cons_self ..).trans le)
            rw [Multiset.sum_cons,_root_.map_add,Multiset.card_cons]
            push_cast
            rw [abs_le];constructor <;> linarith [abs_le.mp hp,abs_le.mp hV]
        exact bound _ le_rfl
      apply (Finset.sum_le_sum (fun i _=> local_error i)).trans
      rw [←Finset.sum_mul,←Nat.cast_sum]
      have kp : (0:ℚ)< k:=by exact_mod_cast bp
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast size : ((∑ i,(u i).card:ℕ):ℚ)≤ k)
        (by positivity : 0≤(m:ℚ)/k)).trans_eq (mul_div_cancel₀ _ kp.ne')
    have hh : |(c (pack u).sum:ℚ)|≤5*(m:ℚ):=by
      rw [abs_le];constructor <;> linarith [abs_le.mp total,abs_le.mp h]
    exact_mod_cast hh
  exact ⟨coord P (AddMonoidHom.fst ℤ ℤ) (fun i p h=>(cell i p h).1) pp,
    coord Q (AddMonoidHom.snd ℤ ℤ) (fun i p h=>(cell i p h).2) qq⟩

private def score (u : ι → Multiset (ℤ×ℤ)) := ∑ i,(u i).toFinset.card

private theorem pack_payload [Nonempty ι] {k m : ℕ} (u : ι → Multiset (ℤ×ℤ)) (P Q : ι → ℚ)
    (bp : 0< k) (g : good m k P Q (fun i=>(u i).card))
    (mean : ∀ i,|P i|≤ m ∧ |Q i|≤ m)
    (box : ∀ p∈pack u,|p.1|≤ m ∧ |p.2|≤ m)
    (cell : ∀ i,∀ p∈u i,|(p.1:ℚ)-P i|≤(m:ℚ)/k ∧ |(p.2:ℚ)-Q i|≤(m:ℚ)/k) :
    ∃ T : Finset (ℤ×ℤ),(score u)^2 ≤ 64*T.card+16 ∧
      ∀ p∈T, |p.1|≤8*(m:ℤ) ∧ |p.2|≤8*(m:ℤ) ∧ ∃ U≤ pack u,U≠0 ∧ U.sum=p := by
  classical
  obtain ⟨i,_,max⟩:=Finset.exists_max_image Finset.univ (fun j=>(u j).toFinset.card) Finset.univ_nonempty
  have ub : score u≤4*(u i).toFinset.card:=by
    let s:=Finset.univ.filter (fun j=>0<(u j).card)
    have sz : s.card≤4:=g.2.2.1
    have eq : (∑ j∈s,(u j).toFinset.card)=score u:=by
      apply Finset.sum_subset (Finset.subset_univ s)
      intro j hj hn
      have z : u j=0:=Multiset.card_eq_zero.mp (Nat.eq_zero_of_not_pos
        (fun p=> hn (Finset.mem_filter.mpr ⟨hj,p⟩)))
      simp [z]
    rw [←eq]
    apply (Finset.sum_le_sum (fun j _=> max j (Finset.mem_univ _))).trans
    rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ sz
  have le : (u i).toFinset.val ≤ u i:=Multiset.dedup_le _
  have len : (u i).toFinset.card≤ k:= (Multiset.card_le_card le).trans
    ((Finset.single_le_sum (f:=fun j=>(u j).card) (fun _ _=> Nat.zero_le _) (Finset.mem_univ i)).trans g.1)
  obtain ⟨T,t,bound⟩:=local_sets k m bp (pack u) box (pack_all u P Q bp g cell)
    (u i).toFinset (le.trans (pack_le ..)) len (P i) (Q i) (mean i).1 (mean i).2
    (fun p h=> cell i p (Multiset.mem_toFinset.mp h))
  exact ⟨T,by nlinarith only [t,Nat.pow_le_pow_left ub 2],bound⟩
end SquareConcentration

open scoped BigOperators
namespace SquareConcentration
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
variable {ι : Type*} [Fintype ι]

private theorem pieces {α : Type*} [AddCommMonoid α] {n : ℕ} (f : Fin n → α) :
    ∑ i,f i = (Finset.univ.val.map f).sum := rfl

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

private theorem combine [Nonempty ι] {k m : ℕ} (U : Multiset (ι → Multiset (ℤ×ℤ)))
    (P Q : ι → ℚ) (mp : 0< m) (bp : 0< k)
    (g : ∀ u∈U,good m k P Q (fun i=>(u i).card))
    (mean : ∀ i,|P i|≤ m ∧ |Q i|≤ m)
    (cell : ∀ u∈U,∀ i,∀ p∈u i,|(p.1:ℚ)-P i|≤(m:ℚ)/k ∧ |(p.2:ℚ)-Q i|≤(m:ℚ)/k)
    (S : Multiset (ℤ×ℤ)) (atom : multiset_is_minimal_zero_sum S)
    (box : ∀ p∈S,|p.1|≤ m ∧ |p.2|≤ m)
    (us : pack U.sum ≤ S) :
    ((U.map score).sum)^2 ≤ U.card * (484416*m^2+16*U.card):=by
  classical
  obtain ⟨n,f,id⟩:=enumeration U
  have mem (i) : f i∈U:=by rw [←id];exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩
  have join : ∑ i, pack (f i) = pack U.sum:=by
    unfold pack
    rw [Finset.sum_comm,←id,←pieces]
    simp [Finset.sum_apply]
  have local_box (i) (p) (hp : p∈pack (f i)) : |p.1|≤ m ∧ |p.2|≤ m:=by
    have sub : pack (f i)≤ pack U.sum:=by
      rw [←join]
      exact Finset.single_le_sum (fun j _=> Multiset.zero_le (pack (f j))) (Finset.mem_univ _)
    exact box p (Multiset.mem_of_le (sub.trans us) hp)
  choose T many allow using (fun i=> pack_payload (f i) P Q bp (g _ (mem i)) mean (local_box i) (cell _ (mem i)))
  let R:=S-pack U.sum
  obtain ⟨l,c,e⟩:=enumeration R
  let B:Fin n ⊕ Fin l → Multiset (ℤ×ℤ):=Sum.elim (fun i=> pack (f i)) (fun j=>{c j})
  let V:Fin n ⊕ Fin l → Finset (ℤ×ℤ):=Sum.elim T (fun _=>∅)
  have all : (∑ i,B i)=S:=by
    rw [Fintype.sum_sum_type]
    change (∑ i,pack (f i))+(∑ j,({c j} : Multiset (ℤ×ℤ)))=S
    rw [join,show (∑ j,({c j} : Multiset (ℤ×ℤ)))=R from ?_]
    · exact add_tsub_cancel_of_le us
    · rw [singles,e]
  have bound (i) : |(B i).sum.1|≤((5*m:ℕ):ℤ) ∧ |(B i).sum.2|≤((5*m:ℕ):ℤ):=by
    cases i with
    | inl i => simpa [B] using pack_all (f i) P Q bp (g _ (mem i)) (cell _ (mem i))
    | inr j =>
      have r : c j∈R:=by rw [←e];exact Multiset.mem_map.mpr ⟨j,by simp,rfl⟩
      have h:=box _ (Multiset.mem_of_le (show R≤ S from tsub_le_self) r)
      simp [B];omega
  have card:=planar_atom_small_sums_on_disjoint_blocks (5*m) (8*m) B (by rwa [all]) bound V (by
    intro i p hp
    cases i with
    | inl i => simpa [B] using allow i p hp
    | inr j => simp [V] at hp)
  rw [Fintype.sum_sum_type] at card
  simp [V] at card
  have small : (∑ i,(T i).card) ≤ 7569*m^2:=card.trans (by nlinarith)
  have cost : (∑ i,(score (f i))^2)≤484416*m^2+16*n:=by
    have h:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> many i)
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
    linarith only [h,small]
  rw [←id,Multiset.card_map,Multiset.map_map]
  change (∑ i,score (f i))^2 ≤ (Finset.univ : Finset (Fin n)).card * (484416*m^2+16*(Finset.univ : Finset (Fin n)).card)
  rw [Finset.card_univ,Fintype.card_fin]
  have cs:=Finset.sum_mul_sq_le_sq_mul_sq (s:=Finset.univ) (fun i : Fin n=> (1:ℕ)) (fun i=> score (f i))
  simp at cs
  exact cs.trans (Nat.mul_le_mul_left _ cost)
end SquareConcentration

open scoped BigOperators
namespace SquareConcentration
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
variable {ι : Type*} [Fintype ι]

private def bucket (k m : ℕ) (p : ℤ) : Fin (2*k+1) :=
  ⟨min (2*k) ⌊((p:ℚ)+m)*k/m⌋₊,by omega⟩

private theorem bucket_spec (k m : ℕ) (p : ℤ) (mp : 0< m) (kp : 0< k) (h : |p|≤ m) :
    (bucket k m p).val*((m:ℚ)/k) ≤ p+(m:ℚ) ∧
    (p:ℚ)+m < ((bucket k m p).val+1:ℚ)*((m:ℚ)/k):=by
  have mm : 0<(m:ℚ):=by exact_mod_cast mp
  have kk : 0<(k:ℚ):=by exact_mod_cast kp
  have b : |(p:ℚ)|≤ m:=by exact_mod_cast h
  obtain ⟨n,u⟩:=abs_le.mp b
  have x : 0≤((p:ℚ)+m)*k/m:=div_nonneg (mul_nonneg (by linarith) kk.le) mm.le
  have y : ((p:ℚ)+m)*k/m≤2*k:=by
    apply (div_le_iff₀ mm).mpr
    linarith [mul_le_mul_of_nonneg_right u kk.le]
  have le : ⌊((p:ℚ)+m)*k/m⌋₊≤2*k:=by exact_mod_cast (Nat.floor_le x).trans y
  simp only [bucket,min_eq_right le]
  rw [←mul_div_assoc,div_le_iff₀ kk,←mul_div_assoc,lt_div_iff₀ kk]
  exact ⟨(le_div_iff₀ mm).mp (Nat.floor_le x),(div_lt_iff₀ mm).mp (Nat.lt_floor_add_one _)⟩

private theorem narrow (k m : ℕ) (p q : ℤ) (mp : 0< m) (kp : 0< k)
    (hp : |p|≤ m) (hq : |q|≤ m) (eq : bucket k m p=bucket k m q) :
    |(p:ℚ)-q| ≤ (m:ℚ)/k:=by
  have a:=bucket_spec k m p mp kp hp
  have b:=bucket_spec k m q mp kp hq
  rw [eq] at a
  rw [abs_le];constructor <;> linarith

private def mean (S : Multiset (ℤ×ℤ)) (f : (ℤ×ℤ) →+ ℤ) : ℚ := (f S.sum:ℚ)/S.card

private theorem average {α : Type*} [AddCommMonoid α] (S : Multiset α) (f : α →+ ℤ) (a b : ℚ)
    (box : ∀ p∈S,a ≤ (f p:ℚ) ∧ (f p:ℚ)≤ b) :
    a*S.card ≤ (f S.sum:ℚ) ∧ (f S.sum:ℚ) ≤ b*S.card:=by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons p S ih =>
    have hp:=box p (Multiset.mem_cons_self ..)
    have hs:=ih (fun q h=> box q (Multiset.mem_cons_of_mem h))
    rw [Multiset.card_cons,Multiset.sum_cons,_root_.map_add]
    push_cast
    constructor <;> linarith

private theorem mean_exact (S : Multiset (ℤ×ℤ)) (f : (ℤ×ℤ) →+ ℤ) :
    mean S f*S.card=(f S.sum:ℚ):=by
  by_cases z : S=0
  · simp [z,mean]
  · exact div_mul_cancel₀ _ (by exact_mod_cast ((Multiset.card_pos.mpr z).ne'))

private theorem average_bound (S : Multiset (ℤ×ℤ)) (f : (ℤ×ℤ) →+ ℤ) (m : ℕ)
    (box : ∀ p∈S, |f p|≤ m) : |mean S f|≤ m:=by
  by_cases z : S=0
  · simp [z,mean]
  have pos : (0:ℚ)< S.card:=by exact_mod_cast Multiset.card_pos.mpr z
  have lim:=average S f (-(m:ℚ)) (m:ℚ) (fun p h=> abs_le.mp (by exact_mod_cast box p h))
  exact abs_le.mpr ⟨(le_div_iff₀ pos).mpr lim.1,(div_le_iff₀ pos).mpr lim.2⟩

private theorem average_width (S : Multiset (ℤ×ℤ)) (f : (ℤ×ℤ) →+ ℤ) (r : ℚ)
    (p : ℤ×ℤ) (hp : p∈S) (near : ∀ q∈S, |(f p:ℚ)-f q|≤ r) :
    |(f p:ℚ)-mean S f|≤ r:=by
  have pos : (0:ℚ)< S.card:=by exact_mod_cast Multiset.card_pos_iff_exists_mem.mpr ⟨p,hp⟩
  obtain ⟨lb,ub⟩:=average S f ((f p:ℚ)-r) ((f p:ℚ)+r) (by
    intro q h;obtain ⟨l,u⟩:=abs_le.mp (near q h)
    constructor <;> linarith)
  have a : (f p:ℚ)-r≤ mean S f:=(le_div_iff₀ pos).mpr lb
  have b : mean S f≤(f p:ℚ)+r:=(div_le_iff₀ pos).mpr ub
  rw [abs_le];constructor <;> linarith only [a,b]

private theorem split_by [DecidableEq ι] {α : Type*} (S : Multiset α) (f : α → ι) :
    ∑ i,S.filter (fun p=> f p=i)=S:=by
  classical
  induction S using Multiset.induction_on with
  | empty=> simp
  | @cons p S ih =>
    have eq (i) : (p ::ₘ S).filter (fun q=> f q=i) =
        (if f p=i then ({p} : Multiset α) else 0) + S.filter (fun q=> f q=i):=by
      by_cases g : f p=i <;> simp [g]
    simp only [eq,Finset.sum_add_distrib,ih]
    simp
end SquareConcentration

open scoped BigOperators
namespace SquareConcentration
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {ι : Type*} [Fintype ι]

private theorem sum_score (U : Multiset (ι → Multiset (ℤ×ℤ))) :
    (∑ i,(U.map (fun u=>(u i).toFinset.card)).sum) = (U.map score).sum :=by
  induction U using Multiset.induction_on with
  | empty => simp
  | cons u U ih => simp only [Multiset.map_cons,Multiset.sum_cons,Finset.sum_add_distrib,ih];rfl

private theorem quota_sum (U : Multiset (ι → ℕ)) (k : ℕ)
    (g : ∀ u∈U,k≤(∑ i,u i)+4) :
    k*U.card ≤ (∑ i,U.sum i)+4*U.card:=by
  induction U using Multiset.induction_on with
  | empty => simp
  | @cons u U ih =>
    have bound:=g u (Multiset.mem_cons_self ..)
    have estimate:=ih (fun v hv=> g _ (Multiset.mem_cons_of_mem hv))
    simp only [Multiset.sum_cons,Pi.add_apply,Finset.sum_add_distrib,Multiset.card_cons]
    nlinarith

private theorem loss (s : Finset ι) (x y t : ι → ℕ) (c : ℕ)
    (le : ∀ i,y i≤ x i) (error : ∀ i∈s,y i≤ t i+c) :
    (∑ i∈s,x i)+(∑ i,y i) ≤ (∑ i,x i)+(∑ i,t i)+Fintype.card ι*c:=by
  classical
  have A:=Finset.sum_le_sum (s:=s) error
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at A
  have B:=Finset.sum_le_sum (s:=Finset.univ\s) (fun i _=> le i)
  have D:=Finset.sum_sdiff (f:=x) (Finset.subset_univ s)
  have E:=Finset.sum_sdiff (f:=y) (Finset.subset_univ s)
  have F:=Nat.mul_le_mul_right c (Finset.card_le_univ s)
  have G : (∑ i∈s,t i)≤∑ i,t i:=Finset.sum_le_sum_of_subset (Finset.subset_univ s)
  omega

private theorem estimate [Nonempty ι] (m k N : ℕ) (mp : 0< m) (kp : 8≤ k)
    (S : ι → Multiset (ℤ×ℤ)) (P Q : ι → ℚ) (s : Finset ι)
    (atom : multiset_is_minimal_zero_sum (pack S))
    (box : ∀ p∈pack S,|p.1|≤ m ∧ |p.2|≤ m)
    (low : ∀ i∈s,∀ p,(S i).count p ≤ N)
    (bound : ∀ i, |P i|≤ m ∧ |Q i|≤ m)
    (balance : (∑ i,P i*(S i).card)=0 ∧ (∑ i,Q i*(S i).card)=0)
    (cell : ∀ i,∀ p∈S i,|(p.1:ℚ)-P i|≤(m:ℚ)/k ∧ |(p.2:ℚ)-Q i|≤(m:ℚ)/k) :
    ∃ r b : ℕ, k*b≤578*m^2 ∧ r^2≤500000*b*m^2 ∧
      (∑ i∈s,(S i).card) ≤ r+4*b+Fintype.card ι*k*(1+N) :=by
  classical
  have pos : 0< k:=by omega
  obtain ⟨B,bg,need,w⟩:=plan m k pos P Q bound (fun i=>(S i).card)
    (fun i=> Nat.cast_nonneg _) balance.1 balance.2
  have le (i) : B.sum i≤(S i).card:=by exact_mod_cast need i
  obtain ⟨U,us,uc,um,ut,ub⟩:=allocate k S B le (by
    intro b hb i
    exact (Finset.single_le_sum (f:=b) (fun _ _=> Nat.zero_le _) (Finset.mem_univ i)).trans (bg b hb).1)
  have quota:=quota_sum B k (fun u hu=>(bg u hu).2.1)
  have small : (∑ i,(S i).card)≤289*m^2:=by
    have h:=atoms_bound m mp (pack S) atom box
    simpa only [pack,Multiset.card_sum] using h
  have pay : k*B.card ≤ 578*m^2 :=by
    have f:=(Finset.sum_le_sum (s:=Finset.univ) (fun i _=> le i)).trans small
    nlinarith [Nat.mul_le_mul_right B.card kp]
  have len : B.card≤578*m^2:=(Nat.le_mul_of_pos_left B.card pos).trans pay
  have sums:=combine U P Q mp pos (fun u hu=> bg _ (um u hu)) bound (by
    intro u hu i p hp
    have sub : u≤ U.sum:=by
      obtain ⟨T,e⟩:=Multiset.exists_cons_of_mem hu
      rw [e,Multiset.sum_cons];exact le_add_of_nonneg_right (by intro i;exact Multiset.zero_le _)
    exact cell i p (Multiset.mem_of_le ((sub.trans us) i) hp))
    (pack S) atom box (Finset.sum_le_sum (fun i _=> us i))
  rw [uc] at sums
  refine ⟨(U.map score).sum,B.card,pay,sums.trans ?_,?_⟩
  · rw [mul_comm 500000, mul_assoc]; exact Nat.mul_le_mul_left B.card (by linarith)
  · have inequality:=loss s (fun i=>(S i).card) B.sum
      (fun i=>(U.map (fun u=>(u i).toFinset.card)).sum) (k*N) le (fun i hi=> ub i N (low i hi))
    rw [sum_score] at inequality
    have first : (∑ i,(S i).card) ≤ B.card*k + Fintype.card ι*k:=by
      have z:=w.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_univ _)) (Nat.cast_nonneg _)))
      exact_mod_cast z
    linarith only [first,quota,inequality]
end SquareConcentration

open scoped BigOperators
namespace SquareConcentration
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

private theorem groups {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (m k N : ℕ) (mp : 0< m) (kp : 8≤ k)
    (S : Multiset (ℤ×ℤ)) (f : ℤ×ℤ → ι) (s : Finset ι)
    (atom : multiset_is_minimal_zero_sum S)
    (box : ∀ p∈S,|p.1|≤ m ∧ |p.2|≤ m)
    (low : ∀ p∈S,f p∈s → S.count p≤ N)
    (narrow' : ∀ p∈S,∀ q∈S,f p=f q → |(p.1:ℚ)-q.1|≤(m:ℚ)/k ∧ |(p.2:ℚ)-q.2|≤(m:ℚ)/k) :
    ∃ r b : ℕ, k*b≤578*m^2 ∧ r^2≤500000*b*m^2 ∧
      (S.filter (fun p=> f p∈s)).card ≤ r+4*b+Fintype.card ι*k*(1+N) :=by
  classical
  let A:=fun i=> S.filter (fun p=> f p=i)
  have all : pack A=S:=split_by S f
  have inc (i) : A i≤ S:=Multiset.filter_le _ _
  let P:=fun i=> mean (A i) (AddMonoidHom.fst ℤ ℤ)
  let Q:=fun i=> mean (A i) (AddMonoidHom.snd ℤ ℤ)
  have total : ∑ i,(A i).sum=0:=by rw [←pack_sum,all,atom.2.1]
  have mass (c : (ℤ×ℤ) →+ ℤ) : ∑ i,mean (A i) c*(A i).card=0:=by
    simp_rw [mean_exact]
    rw [←Int.cast_sum,←map_sum,total,_root_.map_zero,Int.cast_zero]
  have lb (i) (hi : i∈s) (p) : (A i).count p ≤ N:=by
    by_cases mem : p∈A i
    · obtain ⟨ps,fi⟩:=Multiset.mem_filter.mp mem
      exact (Multiset.count_le_of_le p (inc i)).trans (low p ps (fi.symm ▸ hi))
    · rw [Multiset.count_eq_zero.mpr mem];omega
  have bound (i) : |P i|≤ m ∧ |Q i|≤ m:=
    ⟨average_bound _ _ m (fun p h=>(box _ (Multiset.mem_of_le (inc i) h)).1),
     average_bound _ _ m (fun p h=>(box _ (Multiset.mem_of_le (inc i) h)).2)⟩
  have close (i) (p) (h : p∈A i) :
      |(p.1:ℚ)-P i|≤(m:ℚ)/k ∧ |(p.2:ℚ)-Q i|≤(m:ℚ)/k:=by
    obtain ⟨ps,fpi⟩:=Multiset.mem_filter.mp h
    have a (q) (g : q∈A i):=narrow' p ps q (Multiset.mem_filter.mp g).1
      (fpi.trans (Multiset.mem_filter.mp g).2.symm)
    exact ⟨average_width (A i) (AddMonoidHom.fst ℤ ℤ) _ p h (fun q g=>(a q g).1),
      average_width (A i) (AddMonoidHom.snd ℤ ℤ) _ p h (fun q g=>(a q g).2)⟩
  have eq : (S.filter (fun p=> f p∈s)).card=∑ i∈s,(A i).card:=by
    calc
      _=(∑ i,(S.filter (fun p=> f p∈s)).filter (fun p=> f p=i)).card:=by rw [split_by]
      _=_:=by
        rw [Multiset.card_sum]
        let R:=fun i=>(S.filter (fun p=> f p∈s)).filter (fun p=> f p=i)
        have hit (i) (hi : i∈s) : R i=A i:=by
          simp only [R,A,Multiset.filter_filter]
          apply Multiset.filter_congr
          intro p _
          by_cases h : f p=i <;>simp [h,hi]
        have miss (i) (_ : i∈Finset.univ) (hi : i∉s) : (R i).card=0:=by
          apply Multiset.card_eq_zero.mpr
          apply Multiset.filter_eq_nil.mpr
          intro p hp e
          exact hi (e ▸ (Multiset.mem_filter.mp hp).2)
        rw [← Finset.sum_subset (Finset.subset_univ s) miss]
        exact Finset.sum_congr rfl (fun i hi=> congrArg Multiset.card (hit i hi))
  rw [eq]
  exact estimate m k N mp kp A P Q s (by rwa [all]) (by rwa [all]) lb bound
    ⟨mass _,mass _⟩ close

private theorem rare (m k N : ℕ) (mp : 0< m) (kp : 8≤ k)
    (S : Multiset (ℤ×ℤ)) (atom : multiset_is_minimal_zero_sum S)
    (box : ∀ p∈S,|p.1|≤ m ∧ |p.2|≤ m) :
    ∃ r b : ℕ, k*b≤578*m^2 ∧ r^2≤500000*b*m^2 ∧
      (S.filter (fun p=> S.count p≤ N)).card ≤ r+4*b+((2*k+1)*(2*k+1)*2)*k*(1+N) :=by
  classical
  let ι:=Fin (2*k+1) × Fin (2*k+1) × Bool
  let f : ℤ×ℤ → ι:=fun p=>(bucket k m p.1,bucket k m p.2,decide (S.count p≤ N))
  let s:=Finset.univ.filter (fun i : ι=> i.2.2=true)
  have eq (p) : f p∈s ↔ S.count p≤ N:=by simp [s,f]
  have cells (p) (hp : p∈S) (q) (hq : q∈S) (e : f p=f q) :
      |(p.1:ℚ)-q.1|≤(m:ℚ)/k ∧ |(p.2:ℚ)-q.2|≤(m:ℚ)/k:=
    ⟨narrow k m _ _ mp (by omega) (box p hp).1 (box q hq).1 (congrArg Prod.fst e),
      narrow k m _ _ mp (by omega) (box p hp).2 (box q hq).2 (congrArg (fun i : ι=> i.2.1) e)⟩
  have I : Fintype.card ι=(2*k+1)*(2*k+1)*2:=by simp [ι,mul_assoc]
  have E : S.filter (fun p=> f p∈s)=S.filter (fun p=> S.count p≤ N):=by
    apply Multiset.filter_congr
    intro p _;exact eq p
  have G:=groups m k N mp kp S f s atom box (fun p _=>(eq p).mp) cells
  rwa [I,E] at G
end SquareConcentration

open scoped BigOperators
namespace SquareConcentration
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

private theorem pay_rare (ε : ℚ) (ep : 0<ε) (k : ℕ)
    (k0 : 0< k) (k1 : 10000 ≤ k*ε) (k2 : 5000000000 ≤ k*ε^2)
    (m r b N C : ℕ) (len : k*b ≤ 578*m^2) (cost : r^2≤500000*b*m^2)
    (room : 4*(C:ℚ)≤ε*m^2) (tiny : 4*(C:ℚ)*N≤ε*m^2) :
    ((r+4*b+C*(1+N):ℕ):ℚ)≤ε*m^2:=by
  have len' : (k:ℚ)*b ≤ 578*(m:ℚ)^2:=by exact_mod_cast len
  have cost' : (r:ℚ)^2 ≤ 500000*b*(m:ℚ)^2:=by exact_mod_cast cost
  have kp : 0<(k:ℚ):=by exact_mod_cast k0
  have bnd : 16*(b:ℚ)≤ε*m^2:=by
    apply le_of_mul_le_mul_left _ kp
    linarith only [len',mul_le_mul_of_nonneg_right k1 (sq_nonneg (m:ℚ)),sq_nonneg (m:ℚ)]
  have r2 : (4*(r:ℚ))^2≤ (ε*m^2)^2:=by
    apply le_of_mul_le_mul_left _ kp
    have L:=mul_le_mul_of_nonneg_right len' (sq_nonneg (m:ℚ))
    have H:=mul_le_mul_of_nonneg_left cost' kp.le
    have E:=mul_le_mul_of_nonneg_right k2 (sq_nonneg ((m:ℚ)^2))
    linarith only [L,H,E,sq_nonneg ((m:ℚ)^2)]
  have rb : 4*(r:ℚ)≤ε*m^2:=le_of_sq_le_sq r2 (by positivity)
  push_cast;linarith only [room,tiny,bnd,rb]
end SquareConcentration
open SquareConcentration

theorem square_atom_low_multiplicity_tail_is_uniformly_small
    (ε : ℚ) (ep : 0 < ε) :
    ∃ (ρ : ℚ) (N : ℕ), 0 < ρ ∧ ∀ m ≥ N, ∀ S : Multiset (ℤ × ℤ),
      multiset_is_minimal_zero_sum S → (∀ p ∈ S, p ∈ int_box_two m) →
      ((S.filter (fun p => (S.count p : ℚ) < ρ * (m : ℚ)^2)).card : ℚ) ≤ ε * (m : ℚ)^2 := by
  classical
  obtain ⟨a,ha⟩:=exists_nat_gt (10000/ε)
  obtain ⟨b,hb⟩:=exists_nat_gt (5000000000/ε^2)
  let k:=a+b+8
  have kp : 8≤ k:=by dsimp [k];omega
  have k1 : 10000 ≤ k*ε:=(div_le_iff₀ ep).mp (ha.le.trans (by exact_mod_cast (show a≤ k by dsimp [k];omega)))
  have k2 : 5000000000 ≤ k*ε^2:=(div_le_iff₀ (by positivity : 0<ε^2)).mp
    (hb.le.trans (by exact_mod_cast (show b≤ k by dsimp [k];omega)))
  let C:=(2*k+1)*(2*k+1)*2*k
  have cp : 0< C:=by
    have : 0< k:=by omega
    dsimp [C];positivity
  let ρ:=ε/(4*C)
  have cq : 0<(C:ℚ):=by exact_mod_cast cp
  have rp : 0<ρ:=by dsimp [ρ];positivity
  obtain ⟨t,ht⟩:=exists_nat_gt (4*(C:ℚ)/ε)
  refine ⟨ρ,t+1,rp,?_⟩
  intro m hm S atom box
  have mp : 0< m:=by omega
  let N:=⌊ρ*(m:ℚ)^2⌋₊
  obtain ⟨r,y,c,w,l⟩:=rare m k N mp kp S atom (fun p h=> by
    simpa only [int_box_two,Finset.mem_product,Finset.mem_Icc,abs_le] using box p h)
  have lower (p) (_ : p∈S) (small : (S.count p:ℚ)<ρ*(m:ℚ)^2) :
      S.count p≤ N:=Nat.le_floor small.le
  have sub : S.filter (fun p=>(S.count p:ℚ)<ρ*(m:ℚ)^2)≤ S.filter (fun p=> S.count p≤ N):=
    Multiset.le_filter.mpr ⟨Multiset.filter_le _ _,fun p h=>
      lower p (Multiset.mem_filter.mp h).1 (Multiset.mem_filter.mp h).2⟩
  have bnd : 4*(C:ℚ)≤ε*m^2:=by
    rw [mul_comm ε]
    apply (div_le_iff₀ ep).mp
    exact ht.le.trans (by exact_mod_cast (by nlinarith : t≤ m^2))
  have tiny : 4*(C:ℚ)*N ≤ ε*m^2:=by
    apply (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0≤ρ*(m:ℚ)^2))
      (by positivity : 0≤4*(C:ℚ))).trans_eq
    rw [←mul_assoc,show 4*(C:ℚ)*ρ=ε from mul_div_cancel₀ _ (by positivity)]
  have est:=pay_rare ε ep k (by omega) k1 k2 m r y N C c w bnd tiny
  exact (Nat.cast_le.mpr ((Multiset.card_le_card sub).trans l)).trans est
