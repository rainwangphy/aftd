import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreIidPolynomialObservability
import AFTD.Kb.Tcs.TreeTwoPointHullCard
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.FixedCoreHullRecordCoupling
import AFTD.Kb.Tcs.Monomial
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# fixed_core_nested_percolation_component_joint_law

Topic: graphs   Node: 7d9577bdf9c8

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

Equality of original core records determines the entire joint mass histogram of the early and later open components of a sampled attachment root, for arbitrary integer multiplicities of the three vertex colors and even with vacant sites.
-/

open Finset
namespace CorePercolation
variable {V : Type*} [Fintype V] [DecidableEq V]

def early (h : V → Fin 3) := univ.filter (fun v => h v=0)
def late (h : V → Fin 3) := univ.filter (fun v => h v≠2)
def colorWeight (a b c : ℕ) (j : Fin 3) : ℕ := if j=0 then a else if j=1 then b else c
def massColor (a b c : ℕ) (h : V → Fin 3) := ∏ v,colorWeight a b c (h v)
def shells (v a b c i j : ℕ) := a^i*(a+b)^(j-i)*(a+b+c)^(v-j)

theorem shell_sum (S T : Finset V) (sub : S⊆T) (a b c : ℕ) :
    (∑ h : V → Fin 3,if S⊆early h ∧ T⊆late h then massColor a b c h else 0)=
    shells (Fintype.card V) a b c S.card T.card := by
  classical
  let ok (v : V) (j : Fin 3):=(v∈S → j=0) ∧ (v∈T → j≠2)
  let val (v : V) (j : Fin 3):=if ok v j then colorWeight a b c j else 0
  have allowed (h : V → Fin 3) : S⊆early h ∧ T⊆late h ↔ ∀ v,ok v (h v) := by
    simp [ok,early,late,Finset.subset_iff,forall_and]
  have exp (h : V → Fin 3) : (if S⊆early h ∧ T⊆late h then massColor a b c h else 0)=∏ v,val v (h v) := by
    by_cases yes : ∀ v,ok v (h v)
    · simp only [if_pos ((allowed h).mpr yes),massColor,val,yes,if_true]
    · rw [if_neg (mt (allowed h).mp yes)]
      obtain ⟨v,hv⟩ := Classical.not_forall.mp yes
      exact (prod_eq_zero (mem_univ v) (show val v (h v)=0 from if_neg hv)).symm
  rw [sum_congr rfl (fun h _ => exp h),←Fintype.prod_sum]
  have local_ (v) : (∑ j,val v j)=(if v∈S then a else if v∈T then a+b else a+b+c) := by
    by_cases vs : v∈S
    · simp [val,ok,vs,sub vs,Fin.sum_univ_succ,colorWeight]
    · by_cases vt : v∈T <;> simp [val,ok,vs,vt,Fin.sum_univ_succ,colorWeight,add_assoc]
  simp_rw [local_]
  rw [prod_ite,prod_ite]
  have h0 : univ.filter (fun v : V => v∈S)=S := by ext; simp
  have h1 : (univ.filter (fun v : V => v∉S)).filter (fun v => v∈T)=T\S := by ext; simp [and_comm]
  have h2 : (univ.filter (fun v : V => v∉S)).filter (fun v => v∉T)=Tᶜ := by
    ext v; simp only [mem_filter,mem_univ,true_and,mem_compl]; exact and_iff_right_of_imp (mt (@sub v))
  simp [shells,h0,h1,h2,card_sdiff_of_subset sub,card_compl,mul_assoc]

end CorePercolation

open Finset Polynomial
namespace FiniteMomentCells
private theorem extend_one {I J : Type*} [Fintype I] [Fintype J] (a : I → ℚ) (b : J → ℚ)
    (f : I → ℚ) (g : J → ℚ)
    (h : ∀ k : ℕ,∑ i,a i*(f i)^k=∑ j,b j*(g j)^k) (P : ℚ[X]) :
    ∑ i,a i*P.eval (f i)=∑ j,b j*P.eval (g j) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simp only [eval_add,mul_add,sum_add_distrib,hp,hq]
  | monomial k c =>
    simp only [eval_monomial]
    have h' := congrArg (fun w : ℚ => c*w) (h k)
    simpa only [mul_sum,mul_left_comm] using h'

private theorem atom (S : Finset ℕ) (k : ℕ) : ∃ P : ℚ[X],∀ x∈S,P.eval (x : ℚ)=if x=k then 1 else 0 := by
  classical
  by_cases mem : k∈S
  · refine ⟨Lagrange.basis S (fun y : ℕ => (y : ℚ)) k,?_⟩
    intro x hx
    by_cases eq : x=k
    · subst x; rw [if_pos rfl,Lagrange.eval_basis_self _ mem]
      exact fun _ _ _ _ co => Nat.cast_injective co
    · rw [if_neg eq]; exact Lagrange.eval_basis_of_ne (Ne.symm eq) hx
  · exact ⟨0,fun x hx => by simp [show x≠k from fun e => mem (e ▸ hx)]⟩

private theorem harvest {K : Type*} [Fintype K] (w x y : K → ℕ) (c d : ℕ) :
      (∑ i,(w i : ℚ)*(if y i=d then (1:ℚ) else 0)*(if x i=c then 1 else 0))=
      ((∑ i,if x i=c ∧ y i=d then w i else 0 : ℕ) : ℚ) := by
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    by_cases xp : x i=c <;> by_cases yp : y i=d <;> simp [xp,yp]

theorem separate {I J : Type*} [Fintype I] [Fintype J] (a : I → ℕ) (b : J → ℕ)
    (f h : I → ℕ) (g u : J → ℕ)
    (mom : ∀ k l : ℕ,∑ i,a i * (f i)^k * (h i)^l=∑ j,b j * (g j)^k * (u j)^l)
    (c d : ℕ) :
    (∑ i,if f i=c ∧ h i=d then a i else 0)=(∑ j,if g j=c ∧ u j=d then b j else 0) := by
  classical
  have mo (k l : ℕ) :
      ∑ i,(a i : ℚ)*(f i : ℚ)^k*(h i : ℚ)^l=∑ j,(b j : ℚ)*(g j : ℚ)^k*(u j : ℚ)^l := by
    exact_mod_cast mom k l
  obtain ⟨P,hP⟩ := atom ((univ.image f)∪(univ.image g)) c
  obtain ⟨Q,hQ⟩ := atom ((univ.image h)∪(univ.image u)) d
  have e (k) := extend_one (fun i => (a i : ℚ)*(f i : ℚ)^k) (fun j => (b j : ℚ)*(g j : ℚ)^k)
    (fun i => (h i : ℚ)) (fun j => (u j : ℚ)) (mo k) Q
  have ee := extend_one (fun i => (a i : ℚ)*Q.eval (h i : ℚ)) (fun j => (b j : ℚ)*Q.eval (u j : ℚ))
    (fun i => (f i : ℚ)) (fun j => (g j : ℚ)) (fun k => by simpa only [mul_right_comm] using e k) P
  have fp (i) := hP (f i) (mem_union_left _ (mem_image_of_mem f (mem_univ i)))
  have gp (j) := hP (g j) (mem_union_right _ (mem_image_of_mem g (mem_univ j)))
  have hq (i) := hQ (h i) (mem_union_left _ (mem_image_of_mem h (mem_univ i)))
  have uq (j) := hQ (u j) (mem_union_right _ (mem_image_of_mem u (mem_univ j)))
  simp only [fp,gp,hq,uq] at ee
  rw [harvest a f h c d,harvest b g u c d] at ee
  exact_mod_cast ee
end FiniteMomentCells

open SimpleGraph Finset
namespace CorePercolation
variable {v m : ℕ}
private theorem rooted_hull {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (ht : G.IsTree) (S : Finset V) (r : V) (hr : r ∈ S) :
    tree_metric_hull G S = S.biUnion (coreMetricInterval G r) := by
  classical
  let T := S.biUnion (coreMetricInterval G r)
  have hsub : S ⊆ T := fun x hx => mem_biUnion.mpr ⟨x,hx,(core_interval_mem ..).mpr (by simp)⟩
  have hconn : (G.induce (T : Set V)).Connected := by
    apply G.induce_connected_of_patches r (hsub hr)
    intro y hy
    obtain ⟨z,hz,hzy⟩ := mem_biUnion.mp hy
    obtain ⟨p,hp⟩ := ht.connected.exists_isPath r z
    refine ⟨{w | w ∈ p.support},fun w hw =>
      mem_biUnion.mpr ⟨z,hz,(core_interval_mem ..).mpr ((tree_metric_path_support ht hp).mp hw)⟩,
      p.start_mem_support, (tree_metric_path_support ht hp).mpr ((core_interval_mem ..).mp hzy),?_⟩
    exact p.connected_induce_support _ _
  apply Finset.Subset.antisymm (tree_metric_hull_le_connected ht hconn hsub)
  intro y hy
  obtain ⟨z,hz,hzy⟩ := mem_biUnion.mp hy
  exact tree_metric_hull_mem.mpr ⟨r,hr,z,hz,(core_interval_mem ..).mp hzy⟩


noncomputable def component {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : V)
    (K : Finset V) : Finset V := univ.filter (fun x => coreMetricInterval G r x⊆K)
noncomputable def contents (G : SimpleGraph (Fin v)) (a : Fin m → Fin v) (r : Fin v) (K : Finset (Fin v)) :=
  (univ.filter (fun i : Fin m => a i∈component G r K)).card

private theorem hull_cond {n : ℕ} (G : SimpleGraph (Fin v)) (ht : G.IsTree)
    (g : Fin (n+1) → Fin v) (u : ℕ) (pos : 0<u) (K : Finset (Fin v)) :
    coreDrawHull G g u⊆K ↔ ∀ i : Fin (n+1),i.val<u → g i∈component G (g 0) K := by
  have root : g 0∈coreDrawPrefix g u := (coreDrawPrefix_mem ..).mpr ⟨0,pos,rfl⟩
  rw [coreDrawHull,rooted_hull G ht _ (g 0) root,biUnion_subset_iff_forall_subset]
  constructor
  · intro h i hi
    exact mem_filter.mpr ⟨mem_univ _,h (g i) ((coreDrawPrefix_mem ..).mpr ⟨i,hi,rfl⟩)⟩
  · intro h x hx
    obtain ⟨i,hi,rfl⟩ := (coreDrawPrefix_mem ..).mp hx
    exact (mem_filter.mp (h i hi)).2

private theorem count_choices {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] (P : I → L → Prop)
    [DecidableRel P] (dec : ∀ z : I → L,Decidable (∀ i,P i (z i))) :
    (∑ z : I → L,@ite ℕ (∀ i,P i (z i)) (dec z) 1 0)=∏ i,(univ.filter (P i)).card := by
  classical
  simp_rw [card_filter,Fintype.prod_sum]
  apply sum_congr rfl
  intro z _
  by_cases h : ∀ i,P i (z i)
  · simp [h]
  · obtain ⟨i,hi⟩ := Classical.not_forall.mp h
    rw [if_neg h]
    exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

private theorem one_mask (G : SimpleGraph (Fin v)) (ht : G.IsTree) (a : Fin m → Fin v)
    (k l : ℕ) (E D : Finset (Fin v)) (sub : E⊆D) :
    (∑ z : Fin (k+l+1) → Fin m,if coreDrawHull G (fun i => a (z i)) (k+1)⊆E ∧
      coreDrawHull G (fun i => a (z i)) (k+l+1)⊆D then 1 else 0)=
    ∑ r : Fin m,if a r∈E then contents G a (a r) E^k * contents G a (a r) D^l else 0 := by
  classical
  let good (z : Fin (k+l+1) → Fin m) := coreDrawHull G (fun i => a (z i)) (k+1)⊆E ∧
      coreDrawHull G (fun i => a (z i)) (k+l+1)⊆D
  let J (r : Fin m) (i : Fin (k+l)) (x : Fin m) := if i.val<k then a x∈component G (a r) E
       else a x∈component G (a r) D
  have self (r : Fin m) (H : Finset (Fin v)) : a r∈component G (a r) H ↔ a r∈H := by
    simp only [component,mem_filter,mem_univ,true_and]
    have eq : coreMetricInterval G (a r) (a r)={a r} := by
      ext y; rw [core_interval_mem,mem_singleton,dist_self]
      exact ⟨fun h => (ht.connected.dist_eq_zero_iff.mp (by omega : G.dist (a r) y=0)).symm,fun h => by subst y; simp⟩
    rw [eq,singleton_subset_iff]
  have mono (r : Fin m) : component G (a r) E⊆component G (a r) D := by
    intro y hy; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.trans sub⟩
  have cond (r : Fin m) (z : Fin (k+l) → Fin m) :
      good (Fin.cons r z) ↔ a r∈E ∧ ∀ i,J r i (z i) := by
    simp only [good,hull_cond G ht _ _ (by omega : 0<k+1),
      hull_cond G ht _ _ (by omega : 0<k+l+1),Fin.cons_zero]
    constructor
    · rintro ⟨e,d⟩
      refine ⟨(self r E).mp (by simpa using e 0 (by simp)),fun i => ?_⟩
      by_cases small : i.val<k
      · simpa [J,small] using e i.succ (by simp; omega)
      · simpa [J,small] using d i.succ i.succ.isLt
    · rintro ⟨root,h⟩
      constructor
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · intro _; exact (self r E).mpr root
        · intro hlt
          have small : j.val<k := by simpa using hlt
          simpa [J,small] using h j
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · intro _; exact (self r D).mpr (sub root)
        · intro _
          by_cases small : j.val<k
          · apply mono r
            simpa [J,small] using h j
          · simpa [J,small] using h j
  let test (z : Fin (k+l+1) → Fin m) : ℕ:=if good z then 1 else 0
  have eq := Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+l+1) => Fin m)) test
  change (∑ z,test z)=_
  rw [←eq,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro r _
  change (∑ z,if good (Fin.cons r z) then 1 else 0)=_
  by_cases root : a r∈E
  · simp only [cond,root,true_and,if_true]
    calc _ = ∏ i : Fin (k+l),(univ.filter (J r i)).card := count_choices (J r) (fun z => Nat.decidableForallFin _)
         _ = _ := by
           rw [Fin.prod_univ_add]
           simp [J,Fin.castAdd,Fin.natAdd,contents]
  · simp [cond,root]

theorem moments {k l : ℕ} (G : SimpleGraph (Fin v)) (ht : G.IsTree) (a b : Fin m → Fin v)
    (law : ∀ w,fixed_core_record_count G a w=fixed_core_record_count G b w) (p s z : ℕ) :
   (∑ h : Fin v → Fin 3,massColor p s z h*
       (∑ r : Fin m,if a r∈early h then contents G a (a r) (early h)^k*contents G a (a r) (late h)^l else 0))=
    ∑ h : Fin v → Fin 3,massColor p s z h*
       (∑ r : Fin m,if b r∈early h then contents G b (b r) (early h)^k*contents G b (b r) (late h)^l else 0) := by
  classical
  let i : Fin ((k+l+1)+1):=⟨k+1,by omega⟩
  let j : Fin ((k+l+1)+1):=⟨k+l+1,by omega⟩
  let test (f : Fin ((k+l+1)+1) → ℕ) := shells v p s z (f i) (f j)
  have expand (c : Fin m → Fin v) :
      (∑ h : Fin v → Fin 3,massColor p s z h*
       (∑ r : Fin m,if c r∈early h then contents G c (c r) (early h)^k*contents G c (c r) (late h)^l else 0))=
      ∑ x : Fin (k+l+1) → Fin m,test (iidCoreSignature G (fun i => c (x i))) := by
    have sub (h : Fin v → Fin 3) : early h⊆late h := by
      intro y hy; exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp hy).2]; decide⟩
    simp_rw [←one_mask G ht c k l _ _ (sub _),mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    let g:=fun i => c (x i)
    have incl : coreDrawHull G g (k+1)⊆coreDrawHull G g (k+l+1) := by
      intro y hy; obtain ⟨a,ha,b,hb,h⟩ := tree_metric_hull_mem.mp hy
      have prefSub : coreDrawPrefix g (k+1)⊆coreDrawPrefix g (k+l+1) := by
        intro t hh; obtain ⟨j,hj,rfl⟩ := (coreDrawPrefix_mem ..).mp hh
        exact (coreDrawPrefix_mem ..).mpr ⟨j,by omega,rfl⟩
      exact tree_metric_hull_mem.mpr ⟨a,prefSub ha,b,prefSub hb,h⟩
    simpa [test,i,j,iidCoreSignature,g,mul_ite] using shell_sum _ _ incl p s z
  exact (expand a).trans ((fixed_core_iid_hull_test_sum G ht a b law test).trans (expand b).symm)

end CorePercolation

open Finset SimpleGraph
namespace CorePercolation
end CorePercolation

open Finset SimpleGraph CorePercolation in
theorem fixed_core_nested_percolation_component_joint_law {v m : ℕ} (G : SimpleGraph (Fin v)) (ht : G.IsTree) (a b : Fin m → Fin v)
    (law : ∀ w,fixed_core_record_count G a w=fixed_core_record_count G b w) (p s z c d : ℕ) :
    (∑ h : Fin v → Fin 3, massColor p s z h * (∑ r : Fin m,if a r∈early h ∧
        contents G a (a r) (early h)=c ∧ contents G a (a r) (late h)=d then 1 else 0))=
     ∑ h : Fin v → Fin 3, massColor p s z h * (∑ r : Fin m,if b r∈early h ∧
        contents G b (b r) (early h)=c ∧ contents G b (b r) (late h)=d then 1 else 0) := by
  classical
  let I := (Fin v → Fin 3) × Fin m
  let wt (w : Fin m → Fin v) (i : I) := if w i.2∈early i.1 then massColor p s z i.1 else 0
  let f (w : Fin m → Fin v) (i : I) := contents G w (w i.2) (early i.1)
  let g (w : Fin m → Fin v) (i : I) := contents G w (w i.2) (late i.1)
  have exp (w : Fin m → Fin v) (k l : ℕ) :
      (∑ i : I,wt w i*(f w i)^k*(g w i)^l)=∑ h : Fin v → Fin 3,massColor p s z h*
        (∑ r : Fin m,if w r∈early h then contents G w (w r) (early h)^k*contents G w (w r) (late h)^l else 0) := by
    rw [Fintype.sum_prod_type]; simp_rw [mul_sum]
    apply sum_congr rfl; intro h _
    apply sum_congr rfl; intro r _
    by_cases mem : w r∈early h <;> simp [wt,f,g,mem,mul_assoc]
  have cells := FiniteMomentCells.separate (wt a) (wt b) (f a) (g a) (f b) (g b)
    (fun k l => (exp a k l).trans ((moments (k:=k) (l:=l) G ht a b law p s z).trans (exp b k l).symm)) c d
  have tr (w : Fin m → Fin v) :
      (∑ i : I,if f w i=c ∧ g w i=d then wt w i else 0)=
      ∑ h : Fin v → Fin 3,massColor p s z h*(∑ r : Fin m,if w r∈early h ∧
        contents G w (w r) (early h)=c ∧ contents G w (w r) (late h)=d then 1 else 0) := by
    rw [Fintype.sum_prod_type]; simp_rw [mul_sum]
    apply sum_congr rfl; intro h _
    apply sum_congr rfl; intro r _
    by_cases mem : w r∈early h <;> by_cases eq : contents G w (w r) (early h)=c ∧ contents G w (w r) (late h)=d <;>
      simp [wt,f,g,mem,eq]
  exact (tr a).symm.trans (cells.trans (tr b))
