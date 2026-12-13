import AFTD.Prelude
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G
import AFTD.Kb.GameTheoryEconomics.Strict

/-!
# planar_atom_small_sums_on_disjoint_blocks

Topic: elementary_number_theory   Node: 0b3e4d809567

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1. A bounded rearrangement of the usual kind is applied to blocks with many different choices of small subsums.

Let a nonempty minimal zero-sum multiset of integer pairs be partitioned into any finite indexed family of blocks. Suppose each block sum has both coordinates bounded in magnitude by b. In each block choose a finite set of distinct sums of nonempty submultisets, each sum having both coordinates bounded in magnitude by r. Here b and r are natural numbers. The sum of the cardinalities of all these sets is at most (2(7b+r)+1)².
-/

open scoped BigOperators
namespace SquareBlocks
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
end SquareBlocks

open scoped BigOperators
namespace SquareBlocks
variable {ι : Type*}
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

private def mass (s : Finset ι) (P Q : ι → ℚ) :=
  ∃ x : ι → ℚ,(∀ i∈s,0< x i ∧ x i≤1) ∧ (s.card:ℚ)≤(∑ i∈s,x i)+3 ∧
    (∑ i∈s,P i*x i)=0 ∧ (∑ i∈s,Q i*x i)=0

private theorem shrink [DecidableEq ι] (s : Finset ι) (P Q : ι → ℚ)
    (h : mass s P Q) (ne : s.Nonempty) :
    ∃ t ⊂ s, s.card ≤ t.card+4 ∧ mass t P Q := by
  classical
  by_cases few : s.card≤4
  · refine ⟨∅,Finset.empty_ssubset.mpr ne,by simpa using few,fun _=>0,by simp,by simp,by simp,by simp⟩
  obtain ⟨x,b,l,hp,hq⟩:=h
  have four : 4 < (s.card:ℚ):=by exact_mod_cast lt_of_not_ge few
  let a := ((s.card:ℚ)-4)/(∑ i∈s,x i)
  have xp : 0 < ∑ i∈s,x i:=by linarith
  have ap : 0≤ a:=div_nonneg (by linarith) xp.le
  have al : a≤1:= (div_le_iff₀ xp).mpr (by linarith)
  obtain ⟨y,by',ly,py,qy,frac⟩:=round s P Q (fun i=> a*x i) (fun i hi=>
    ⟨mul_nonneg ap (b i hi).1.le,mul_le_one₀ al (b i hi).1.le (b i hi).2⟩)
  rw [←Finset.mul_sum,show a*(∑ i∈s,x i)=(s.card:ℚ)-4 from div_mul_cancel₀ _ xp.ne'] at ly
  let t:=s.filter (fun i=>0< y i)
  have sub : t⊆s:=Finset.filter_subset ..
  have out (i) (hi : i∈s) (hn : i∉t) : y i=0:=
    le_antisymm (le_of_not_gt (fun p=> hn (Finset.mem_filter.mpr ⟨hi,p⟩))) (by' i hi).1
  have all : (∑ i∈t,y i)=(s.card:ℚ)-4 := (Finset.sum_subset sub out).trans ly
  have le : (∑ i∈t,y i) ≤ (t.card:ℚ):=by
    simpa using Finset.sum_le_sum (s:=t) (fun i hi=>(by' i (sub hi)).2)
  have diff : (t.card:ℚ) ≤ (∑ i∈t,y i)+3 := by
    let D:=s.filter (fun i=>0< y i ∧ y i<1)
    have ds : D⊆t:=fun i hi=> by
      obtain ⟨hi,lt,_⟩:=Finset.mem_filter.mp hi;exact Finset.mem_filter.mpr ⟨hi,lt⟩
    have eq : (∑ i∈D,(1-y i))=∑ i∈t,(1-y i) := by
      apply Finset.sum_subset ds
      intro i hi hn
      obtain ⟨hi,lt⟩:=Finset.mem_filter.mp hi
      have c : ¬y i<1:=fun z=> hn (Finset.mem_filter.mpr ⟨hi,lt,z⟩)
      linarith [(by' i hi).2]
    have de : (∑ i∈D,(1-y i)) ≤ (D.card:ℚ):=by
      simpa using Finset.sum_le_sum (s:=D) (g:=fun _=> (1:ℚ))
        (fun i hi=> sub_le_self 1 (by' i (sub (ds hi))).1)
    have dc : (D.card:ℚ)≤3:=by exact_mod_cast frac
    rw [eq,Finset.sum_sub_distrib] at de
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at de
    linarith
  have strict : t.card< s.card:=by exact_mod_cast (show (t.card:ℚ) < s.card by linarith)
  have close : s.card≤ t.card+4:=by exact_mod_cast (show (s.card:ℚ)≤(t.card:ℚ)+4 by linarith)
  have moments (R : ι → ℚ) (h : (∑ i∈s,R i*x i)=0)
      (id : (∑ i∈s,R i*y i)=∑ i∈s,R i*(a*x i)) : (∑ i∈t,R i*y i)=0:=by
    rw [Finset.sum_subset sub (fun i hi hn=> show R i*y i=0 by rw [out i hi hn,mul_zero]),id]
    simp_rw [mul_left_comm (R _) a]
    rw [←Finset.mul_sum,h,mul_zero]
  exact ⟨t,⟨sub,fun h=>(Finset.card_le_card h).not_gt strict⟩,close,y,
    fun i hi=>⟨(Finset.mem_filter.mp hi).2,(by' i (sub hi)).2⟩,diff,moments P hp py,moments Q hq qy⟩

private theorem short_sum {b : ℚ} (bp : 0≤ b) (s : Finset ι) (P Q : ι → ℚ)
    (box : ∀ i,|P i|≤ b ∧ |Q i|≤ b) (full : mass s P Q)
    (t : Finset ι) (ts : t⊆s) (near : s.card≤ t.card+4) :
    |∑ i∈t,P i|≤7*b ∧ |∑ i∈t,Q i|≤7*b:=by
  classical
  obtain ⟨x,h,l,p,q⟩:=full
  have coord (R : ι → ℚ) (e : (∑ i∈s,R i*x i)=0) (bd : ∀ i,|R i|≤ b) :
      |∑ i∈t,R i|≤7*b:=by
    have all : |∑ i∈s,R i|≤3*b:=by
      have eq : (∑ i∈s,R i)=∑ i∈s,(1-x i)*R i:=by
        simp_rw [sub_mul,one_mul,mul_comm (x _) (R _)]
        rw [Finset.sum_sub_distrib,e,sub_zero]
      rw [eq]
      apply (Finset.abs_sum_le_sum_abs ..).trans
      calc
        _≤∑ i∈s,(1-x i)*b:=Finset.sum_le_sum (by
          intro i hi
          have nn:=sub_nonneg.mpr (h i hi).2
          rw [abs_mul,abs_of_nonneg nn];exact mul_le_mul_of_nonneg_left (bd i) nn)
        _≤3*b:=by
          rw [←Finset.sum_mul,Finset.sum_sub_distrib]
          simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
          exact mul_le_mul_of_nonneg_right (by linarith) bp
    have rest : |∑ i∈s\t,R i|≤4*b:=by
      have card : (↑(s\t).card:ℚ) ≤ 4 := by
        exact_mod_cast (by rw [Finset.card_sdiff_of_subset ts];omega : (s\t).card ≤ 4)
      apply (Finset.abs_sum_le_sum_abs ..).trans
      apply (Finset.sum_le_sum (fun i _=> bd i)).trans
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right card bp
    rw [←Finset.sum_sdiff ts] at all
    have tri:=abs_sub ((∑ i∈s\t,R i)+∑ i∈t,R i) (∑ i∈s\t,R i)
    rw [add_sub_cancel_left] at tri
    linarith only [tri,all,rest]
  exact ⟨coord P p (fun i=>(box i).1),coord Q q (fun i=>(box i).2)⟩

private theorem bounded_induction [Fintype ι] [DecidableEq ι] {b : ℚ} (bp : 0≤ b)
    (P Q : ι → ℚ) (box : ∀ i,|P i|≤ b ∧ |Q i|≤ b)
    (p : ∑ i,P i=0) (q : ∑ i,Q i=0)
    (C : Finset ι → Prop) (empty : C ∅)
    (grow : ∀ s : Finset ι,∀ i∉s, |∑ j∈s,P j|≤7*b → |∑ j∈s,Q j|≤7*b → C s → C (insert i s)) :
    C Finset.univ := by
  classical
  suffices ∀ s : Finset ι,mass s P Q → C s from this _ ⟨fun _=>1,by simp,by simp,by simpa using p,by simpa using q⟩
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro full
    by_cases ne : s.Nonempty
    · obtain ⟨t,sub,near,ht⟩:=shrink s P Q full ne
      have small:=ih t sub ht
      suffices ∀ u : Finset ι,u⊆s → C (u∪t) from by simpa [Finset.union_eq_left.mpr sub.1] using this s (Finset.Subset.refl _)
      intro u
      induction u using Finset.induction_on with
      | empty => simpa using small
      | @insert i u iu prev =>
        intro inc
        have us : u⊆s:=(Finset.subset_insert _ _).trans inc
        rw [Finset.insert_union]
        by_cases mem : i∈u∪t
        · rw [Finset.insert_eq_of_mem mem]; exact prev us
        have req:=short_sum bp s P Q box full (u∪t) (Finset.union_subset us sub.1)
          (by have:=Finset.card_le_card (Finset.subset_union_right (s₁:=u) (s₂:=t));omega)
        exact grow _ i mem req.1 req.2 (prev us)
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne];exact empty
end SquareBlocks

open scoped BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
namespace SquareBlocks
variable {ι : Type*} [Fintype ι]

private theorem distinct (S U V : Multiset (ℤ×ℤ))
    (atom : multiset_is_minimal_zero_sum S) (une : U≠0)
    (le : U< V) (sub : V≤ S) : U.sum≠V.sum:=by
  intro eq
  obtain ⟨D,d⟩:=Multiset.le_iff_exists_add.mp le.le
  have hd : D≠0:=by intro hn;rw [hn,add_zero] at d;exact le.ne d.symm
  have dz : D.sum=0:=by rw [d,Multiset.sum_add] at eq;exact add_left_cancel (eq.symm.trans (add_zero _).symm)
  have lt : D< V:=by rw [d];exact lt_add_of_pos_left _ (lt_of_le_of_ne (Multiset.zero_le _) une.symm)
  exact (lt.trans_le sub).ne (atom.2.2 _ (lt.le.trans sub) hd dz)

private theorem scalar_sums (B : ι → Multiset (ℤ×ℤ)) (S : Finset ι) :
    (∑ i∈S,((B i).sum.1:ℚ))=((∑ i∈S,B i).sum.1:ℚ) ∧
    (∑ i∈S,((B i).sum.2:ℚ))=((∑ i∈S,B i).sum.2:ℚ):=by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi,Multiset.sum_add,Prod.fst_add,Prod.snd_add,Int.cast_add,ih.1,ih.2,and_self]

private theorem box_count (b : ℕ) (T : Finset (ℤ×ℤ))
    (box : ∀ p∈T,|p.1|≤ b ∧ |p.2|≤ b) : T.card≤(2*b+1)^2:=by
  let I:=Finset.Icc (-(b:ℤ)) (b:ℤ)
  have sub : T⊆ I ×ˢ I:=by
    intro p hp;simpa [I,abs_le] using box p hp
  have len : I.card=2*b+1:=by rw [show I=Finset.Icc (-(b:ℤ)) b from rfl,Int.card_Icc];omega
  apply (Finset.card_le_card sub).trans
  rw [Finset.card_product,len,pow_two]
end SquareBlocks
open SquareBlocks

theorem planar_atom_small_sums_on_disjoint_blocks
    {ι : Type*} [Fintype ι] (b r : ℕ) (B : ι → Multiset (ℤ×ℤ))
    (atom : multiset_is_minimal_zero_sum (∑ i,B i))
    (box : ∀ i,|(B i).sum.1|≤ b ∧ |(B i).sum.2|≤ b)
    (T : ι → Finset (ℤ×ℤ))
    (cover : ∀ i,∀ p∈T i, |p.1|≤ r ∧ |p.2|≤ r ∧ ∃ U≤ B i,U≠0 ∧ U.sum=p) :
    (∑ i,(T i).card) ≤ (2*(7*b+r)+1)^2 := by
  classical
  let P:=fun i=>((B i).sum.1:ℚ)
  let Q:=fun i=>((B i).sum.2:ℚ)
  have h : ∀ i,|P i|≤ b ∧ |Q i|≤ b:=by
    intro i;dsimp [P,Q];exact_mod_cast box i
  have p : ∑ i,P i=0:=by rw [show (∑ i,P i)=_ from (scalar_sums B Finset.univ).1,atom.2.1];simp
  have q : ∑ i,Q i=0:=by rw [show (∑ i,Q i)=_ from (scalar_sums B Finset.univ).2,atom.2.1];simp
  let S:=fun s : Finset ι => ∑ i∈s,B i
  let C:=fun s : Finset ι=>∃ V : Finset (ℤ×ℤ),(∑ i∈s,(T i).card)=V.card ∧
    ∀ z∈V,|z.1|≤ ((7*b+r:ℕ):ℤ) ∧ |z.2|≤ ((7*b+r:ℕ):ℤ) ∧ ∃ U≤ S s,U≠0 ∧ U.sum=z
  have work : C Finset.univ:=by
    apply bounded_induction (Nat.cast_nonneg b) P Q h p q C
    · exact ⟨∅,by simp,by simp⟩
    intro s i ne xp xq
    rintro ⟨V,len,ok⟩
    have eq : S (insert i s)=S s+B i:=by simp [S,Finset.sum_insert ne,add_comm]
    have sub : S (insert i s)≤∑ j,B j:=by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intros;exact Multiset.zero_le _
    let a:=(S s).sum
    have ax : |a.1|≤7*(b:ℤ):=by
      have e : (∑ i∈s,P i)=(a.1:ℚ):=(scalar_sums B s).1
      rw [e] at xp;exact_mod_cast xp
    have ay : |a.2|≤7*(b:ℤ):=by
      have e : (∑ i∈s,Q i)=(a.2:ℚ):=(scalar_sums B s).2
      rw [e] at xq;exact_mod_cast xq
    let W:=(T i).image (fun v=> a+v)
    have nw (z) (hz : z∈W) :
        |z.1|≤ ((7*b+r:ℕ):ℤ) ∧ |z.2|≤ ((7*b+r:ℕ):ℤ) ∧
        ∃ U≤ S (insert i s),S s< U ∧ U.sum=z:=by
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hz
      obtain ⟨vx,vy,U,le,hn,he⟩:=cover i v hv
      refine ⟨(abs_add_le a.1 v.1).trans (by omega),(abs_add_le a.2 v.2).trans (by omega),S s+U,?_,?_,?_⟩
      · rw [eq];exact add_le_add le_rfl le
      · exact lt_add_of_pos_right _ (lt_of_le_of_ne (Multiset.zero_le _) hn.symm)
      · rw [Multiset.sum_add,he]
    have dis : Disjoint W V:=by
      apply Finset.disjoint_left.mpr
      intro z hz hv
      obtain ⟨_,_,U,us,un,u⟩:=ok z hv
      obtain ⟨_,_,R,rs,lt,e⟩:=nw z hz
      exact distinct _ U R atom un (us.trans_lt lt) (rs.trans sub) (u.trans e.symm)
    refine ⟨W∪V,?_,?_⟩
    · rw [Finset.sum_insert ne,len,Finset.card_union_of_disjoint dis,
        show W.card=(T i).card from Finset.card_image_of_injective _ (fun _ _ e=> add_left_cancel e)]
    intro z hz
    rcases Finset.mem_union.mp hz with w|v
    · obtain ⟨x,y,R,rs,lt,e⟩:=nw z w
      exact ⟨x,y,R,rs,(lt_of_le_of_lt (Multiset.zero_le _) lt).ne',e⟩
    · obtain ⟨x,y,U,us,un,u⟩:=ok z v
      rw [eq]
      exact ⟨x,y,U,us.trans (Multiset.le_add_right ..),un,u⟩
  obtain ⟨V,len,ok⟩:=work
  rw [len];exact box_count _ V (fun z hz=>⟨(ok z hz).1,(ok z hz).2.1⟩)
