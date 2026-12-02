import AFTD.Prelude
import AFTD.Kb.Tcs.CyclicSparseProgressBlockSelection
import AFTD.Kb.Tcs.SupertokenCycleAnonymousEndpointCountsLift
import AFTD.Kb.Tcs.SupertokenCycleOddBoundaryShiftToSparseClasses
import AFTD.Kb.Tcs.SupertokenCycleClockwiseCompletionWithParkedLabels
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.Wt

/-!
# supertoken_cycle_sparse_direction_excess_walk

Topic: graphs   Node: 2f4948141010

Provenance: original. Related work: Independent routing argument for the odd-cycle diameter question, Conjecture 4.5 of arXiv:2611.06275 (OP-1169).

Let n≥2 and k>0, with site capacity s, k+1=ns, 0≤M<n and 0<L<s. Let A be a set of labels of size less than nL. Each label i has progress r_i≤M and remaining length d_i=M−r_i. For capacity-s endpoints x,y on the n-cycle assume that x has s labels at each site except u, where it has s−1, and at most L labels of A occupy any given site at either endpoint. Set z_i=x_i for i in A and z_i=−x_i otherwise, with arithmetic modulo n and representatives from 0 to n−1. For i,j both in A or both outside A, whenever x_i differs from x_j require r_j≤r_i+rep(z_j−z_i). The prescribed destinations are y_i=x_i+d_i for i in A and y_i=x_i−d_i otherwise. Suppose there is a natural number B for which the sum of d_i outside A is at least B plus the sum inside A, and for every i in A with r_i<M one has rep(x_i−u)+d_i−1≤B. Then there is a labelled supertoken walk from x to y of length exactly the sum of the d_i over all labels.
-/

open SimpleGraph Finset Fin.CommRing TokenCycleBalanced
namespace SparseCycleSchedule
variable {n k s : ℕ} [NeZero n]
abbrev dest (A : Finset (Fin k)) (x : Fin k→Fin n) (i : Fin k) :=
  if i∈A then x i+1 else x i-1
abbrev Hole (x : C n k s) (u : Fin n) := ∀ v, pop univ x.val v+(if v=u then 1 else 0)=s

inductive Trace (A : Finset (Fin k)) : C n k s → C n k s → ℕ → ℕ → Prop
  | nil (x) : Trace A x x 0 0
  | step {x y z : C n k s} {a b : ℕ} (i : Fin k)
      (e : y.val=Function.update x.val i (dest A x.val i)) (tail : Trace A y z a b) :
      Trace A x z ((if i∈A then 1 else 0)+a) ((if i∈A then 0 else 1)+b)

theorem append {A : Finset (Fin k)} {x y z : C n k s} {a b c d : ℕ}
    (p : Trace A x y a b) (q : Trace A y z c d) : Trace A x z (a+c) (b+d) := by
  induction p with
  | nil => simpa using q
  | step i e tail ih =>
    simpa only [Nat.add_assoc] using Trace.step i e (ih q)

theorem upd (x : Fin k→Fin n) (i : Fin k) (w v : Fin n) :
    pop univ (Function.update x i w) v+(if x i=v then 1 else 0)=
      pop univ x v+(if w=v then 1 else 0) := by
  classical
  simp only [pop,card_filter]
  rw [← insert_erase (mem_univ i) (s := (univ : Finset (Fin k)))]
  simp only [sum_insert, notMem_erase, not_false_eq_true, Function.update_self]
  have he : ∀ j ∈ (univ : Finset (Fin k)).erase i,
      (if Function.update x i w j = v then 1 else 0 : ℕ) = (if x j = v then 1 else 0) := by
    intro j hj; rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [sum_congr rfl he]
  omega

theorem into_hole (A : Finset (Fin k)) (x : C n k s) (u : Fin n) (hole : Hole x u)
    (i : Fin k) (tgt : dest A x.val i=u) :
    ∃ y : C n k s, y.val=Function.update x.val i u ∧ Hole y (x.val i) ∧
      Trace A x y (if i∈A then 1 else 0) (if i∈A then 0 else 1) := by
  classical
  let Y := Function.update x.val i u
  have hy (v) : pop univ Y v+(if v=x.val i then 1 else 0)=s := by
    have step := upd x.val i u v
    have was := hole v
    change pop univ (Function.update x.val i u) v+_=_
    by_cases eq : x.val i=v <;> by_cases w : u=v <;> simp_all only [eq_comm,if_pos,if_neg] <;> omega
  let y : C n k s := ⟨Y,fun v => by have := hy v; change pop univ Y v ≤ s; omega⟩
  refine ⟨y,rfl,hy,?_⟩
  simpa using Trace.step i (show y.val=Function.update x.val i (dest A x.val i) by rw [tgt]) (Trace.nil y)

theorem move_hole (hn : 2 ≤ n) (A : Finset (Fin k)) (x : C n k s) (u : Fin n)
    (hole : Hole x u) (sparse : ∀ v, pop A x.val v<s) (d : ℕ) :
    ∃ y : C n k s, Trace A x y 0 d ∧ Hole y (u+(d:Fin n)) ∧ ∀ i∈A, y.val i=x.val i := by
  classical
  induction d with
  | zero => exact ⟨x,Trace.nil x,by simpa using hole,by simp⟩
  | succ d ih =>
    obtain ⟨w,tr,hw,still⟩ := ih
    let v := u+(d:Fin n)+1
    have ne : v≠u+(d:Fin n) := by
      intro eq
      have e : (1:Fin n)=0 := by dsimp [v] at eq; linear_combination eq
      have := congrArg Fin.val e; rw [TokenCycleFIFO.oneVal hn,Fin.val_zero] at this; omega
    have cap := hw v
    rw [if_neg ne,Nat.add_zero] at cap
    have same : pop A w.val v=pop A x.val v := by
      apply congrArg Finset.card; ext i; by_cases ia : i∈A <;> simp [ia,still]
    have split := splitPop univ A (subset_univ _) w.val v
    have av := sparse v
    have live : 0<pop (univ \ A) w.val v := by omega
    obtain ⟨i,hi⟩ := card_pos.mp live
    obtain ⟨ib,iv⟩ := mem_filter.mp hi
    have ni := (mem_sdiff.mp ib).2
    obtain ⟨z,zval,hz,tt⟩ := into_hole A w _ hw i (by simp [dest,ni,iv,v])
    refine ⟨z,by simpa [ni] using append tr tt,?_,?_⟩
    · simpa [iv,v,Nat.cast_succ,add_assoc] using hz
    · intro j ja; rw [zval,Function.update_of_ne (show j≠i by intro eq; exact ni (eq ▸ ja)),still j ja]

theorem list_trace {A : Finset (Fin k)} {x y : C n k s} {a b : ℕ} (hk : 0<k)
    (p : Trace A x y a b) :
    ∃ (c : ℕ→ C n k s) (i : ℕ→Fin k), c 0=x ∧ c (a+b)=y ∧
      (∀ t,t<a+b → (c (t+1)).val=Function.update (c t).val (i t) (dest A (c t).val (i t))) ∧
      (∑ t ∈ range (a+b), if i t∈A then 1 else 0)=a ∧
      (∑ t ∈ range (a+b), if i t∈A then 0 else 1)=b := by
  classical
  induction p with
  | nil x => exact ⟨fun _ => x,fun _ => ⟨0,hk⟩,rfl,rfl,by simp,by simp,by simp⟩
  | @step x y z a b i h tail ih =>
    obtain ⟨c,f,c0,cl,step,sa,sb⟩ := ih
    let c' : ℕ→C n k s := fun t => Nat.casesOn t x c
    let f' : ℕ→Fin k := fun t => Nat.casesOn t i f
    have len : (if i∈A then 1 else 0)+a+((if i∈A then 0 else 1)+b)=(a+b)+1 := by split <;> omega
    refine ⟨c',f',rfl,?_,?_,?_,?_⟩
    · rw [len]; exact cl
    · rw [len]; intro t lt; cases t with
      | zero => simpa [c',f',c0] using h
      | succ t => exact step t (by omega)
    · rw [len,sum_range_succ']; change (∑ t ∈ range (a+b), if f t∈A then 1 else 0)+(if i∈A then 1 else 0)=_
      rw [sa,add_comm]
    · rw [len,sum_range_succ']; change (∑ t ∈ range (a+b), if f t∈A then 0 else 1)+(if i∈A then 0 else 1)=_
      rw [sb,add_comm]
end SparseCycleSchedule

open SimpleGraph Finset Fin.CommRing TokenCycleBalanced
open SparseCycleSchedule
namespace SparseBlockWalk
variable {n k s : ℕ} [NeZero n]

theorem push {A : Finset (Fin k)} (u : Fin n) (b : ℕ) (bn : b≤n)
    (x : C n k s) (hole : Hole x (u+(b:Fin n))) (F : Finset (Fin k)) (sub : F⊆A)
    (count : ∀ v, pop F x.val v=if (v-u).val<b then 1 else 0) :
    ∃ y : C n k s, Trace A x y b 0 ∧ Hole y u ∧ y.val=mv F (·+1) x.val := by
  classical
  induction b generalizing x F with
  | zero =>
    have ef : F=∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro i hi
      have eq := count (x.val i)
      have z : 0<pop F x.val (x.val i) := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
      rw [if_neg (Nat.not_lt_zero _)] at eq; omega
    exact ⟨x,Trace.nil x,by simpa using hole,by funext j; simp [ef,mv]⟩
  | succ b ih =>
    let v := u+(b:Fin n)
    have bv : b<n := by omega
    have vpos : (v-u).val=b := by simp [v,Fin.val_natCast,Nat.mod_eq_of_lt bv]
    have one : pop F x.val v=1 := by simp [count,vpos]
    obtain ⟨i,hi⟩ := card_pos.mp (show 0<pop F x.val v by omega)
    obtain ⟨fi,iv⟩ := mem_filter.mp hi
    have ia := sub fi
    obtain ⟨w,we,wh,tr⟩ := into_hole A x _ hole i (by simp [dest,ia,iv,v,Nat.cast_succ,add_assoc])
    have wt : w.val=Function.update x.val i (x.val i+1) := by rw [we,iv]; simp [v,Nat.cast_succ,add_assoc]
    have wc (t) : pop (F.erase i) w.val t=pop (F.erase i) x.val t := by
      apply congrArg Finset.card; ext j; by_cases eq : j=i
      · subst j; simp
      · simp [wt,Function.update_of_ne eq]
    have count' (t) : pop (F.erase i) w.val t=if (t-u).val<b then 1 else 0 := by
      have z := BoundaryIntervalShift.erase_count F x.val i fi t
      rw [count,iv] at z
      have iff_ : v=t ↔ (t-u).val=b := by
        constructor
        · rintro rfl; exact vpos
        · intro eq
          have e := congrArg (fun a : ℕ => (a:Fin n)) eq
          have dif : t-u=(b:Fin n) := by simpa using e
          dsimp [v]; rw [sub_eq_iff_eq_add.mp dif]; abel
      rw [wc]; simp only [iff_] at z
      split_ifs at z ⊢ <;> omega
    obtain ⟨y,ty,hy,yp⟩ := ih (by omega) w (by simpa [iv,v] using wh) (F.erase i) ((erase_subset _ _).trans sub) count'
    refine ⟨y,by simpa [ia,add_comm] using append tr ty,hy,?_⟩
    funext j; rw [yp]; by_cases eq : j=i
    · subst j; simp [mv,wt,fi]
    · simp [mv,wt,eq,Function.update_of_ne eq]

end SparseBlockWalk

open SimpleGraph Finset Fin.CommRing TokenCycleBalanced SparseCycleSchedule
namespace SparseBlockRouting
variable {n k s : ℕ} [NeZero n]
abbrev ord (A : Finset (Fin k)) (x : Fin k→Fin n) (r : Fin k→ℕ) :=
  ∀ i∈A, ∀ j∈A, x i≠x j → r j≤r i+(x j-x i).val
abbrev rem (A : Finset (Fin k)) (M : ℕ) (r : Fin k→ℕ) := ∑ i ∈ A, (M-r i)

theorem perform (hn : 2 ≤ n) (A : Finset (Fin k)) (u : Fin n)
    (h c b : ℕ) (hc : h≤c) (bn : b≤n) (F : Finset (Fin k)) (sub : F⊆A)
    (x : C n k s) (hole : Hole x (u+(h:Fin n))) (sparse : ∀ v,pop A x.val v<s)
    (count : ∀ v, pop F x.val v=if (v-(u+(c:Fin n))).val<b then 1 else 0) :
    ∃ y : C n k s, Trace A x y b (c+b-h) ∧ Hole y (u+(c:Fin n)) ∧
      ∀ i∈A,y.val i=mv F (·+1) x.val i := by
  classical
  obtain ⟨w,p,wh,ws⟩ := move_hole hn A x (u+(h:Fin n)) hole sparse (c+b-h)
  have eqH : u+(h:Fin n)+((c+b-h:ℕ):Fin n)=(u+(c:Fin n))+(b:Fin n) := by
    rw [Nat.cast_sub (by omega),Nat.cast_add]; abel
  rw [eqH] at wh
  have count' (v) : pop F w.val v=if (v-(u+(c:Fin n))).val<b then 1 else 0 := by
    rw [←count]; apply congrArg Finset.card; ext i; by_cases fi : i∈F
    · simp [fi,ws i (sub fi)]
    · simp [fi]
  obtain ⟨y,q,yh,yy⟩ := SparseBlockWalk.push (u+(c:Fin n)) b bn w wh F sub count'
  refine ⟨y,by simpa using append p q,yh,?_⟩
  intro i ia; rw [yy]; simp [mv,ws i ia]

theorem order_batch (hn : 2 ≤ n) {m : ℕ} (hm : m < n)
    (A F : Finset (Fin k)) (x : Fin k→Fin n) (r : Fin k→ℕ)
    (age : ∀ i∈A, r i ≤ m) (ordered : ord A x r)
    (first : ∀ i∈F, ∀ j∈A, j∉F → x j=x i → r i ≤ r j) :
    ord A (mv F (·+1) x) (fun i => r i+if i∈F then 1 else 0) := by
  intro i ia j ja ne
  by_cases im : i∈F <;> by_cases jm : j∈F
  · simp only [mv,im,jm,if_pos,add_sub_add_right_eq_sub] at ne ⊢
    have h := ordered i ia j ja (by aesop)
    omega
  · simp only [mv,im,jm,if_true,if_false,add_zero] at ne ⊢
    by_cases co : x j=x i
    · rw [co]; have := TokenCycleFIFO.wrapVal hn (x i); have := age j ja; omega
    · have := TokenCycleFIFO.minusVal co
      have := ordered i ia j ja (Ne.symm co)
      omega
  · simp only [mv,im,jm,if_true,if_false,add_zero] at ne ⊢
    by_cases co : x i=x j
    · rw [co,add_sub_cancel_left,TokenCycleFIFO.oneVal hn]
      have := first j jm i ia im co
      omega
    · have ev := TokenCycleFIFO.minusVal (u := x i) (v := x j+1) ne.symm
      rw [show (x j+1)-(x i+1)=x j-x i by abel] at ev
      have := ordered i ia j ja co
      omega
  · simpa [mv,im,jm] using ordered i ia j ja (by simpa [mv,im,jm] using ne)

theorem prefix_route (M L : ℕ) (hn : 2 ≤ n) (mn : M<n) (hL : 0<L) (ls : L<s)
    (A : Finset (Fin k)) (gap : A.card<n*L) (u : Fin n) (target : Fin k→Fin n)
    (capY : ∀ v,pop A target v ≤ L) (origin : Fin k→ℕ) (r₀ : Fin k→ℕ) (B : ℕ)
    (budget : ∀ i∈A,r₀ i<M → origin i+(M-r₀ i)-1≤B)
    (x : C n k s) (h : ℕ) (hB : h≤B) (hole : Hole x (u+(h:Fin n)))
    (r : Fin k→ℕ) (age : ∀ i∈A,r i≤M) (grown : ∀ i∈A,r₀ i≤r i)
    (location : ∀ i∈A,x.val i=u+((origin i+(r i-r₀ i):ℕ):Fin n))
    (inFront : ∀ i∈A,r i<M → h≤origin i+(r i-r₀ i))
    (ordered : ord A x.val r) (go : ∀ i∈A,target i=x.val i+((M-r i:ℕ):Fin n))
    (capX : ∀ v, pop A x.val v≤L) :
    ∃ (y : C n k s) (d j : ℕ), Trace A x y (rem A M r) d ∧ d+h=rem A M r+j ∧
      j≤B ∧ Hole y (u+(j:Fin n)) ∧ ∀ i∈A,y.val i=target i := by
  classical
  by_cases done_ : ∀ i∈A, r i=M
  · have no : rem A M r=0 := by apply sum_eq_zero; intro i hi; simp [done_ i hi]
    refine ⟨x,0,h,by simpa [no] using Trace.nil (A:=A) x,by simp [no],hB,hole,?_⟩
    intro i ia; simpa [done_ i ia] using (go i ia).symm
  let active := A.filter fun i => r i<M
  have nonempty : active.Nonempty := by
    by_contra! empty
    apply done_; intro i ia
    have le := age i ia
    by_contra! eq
    exact (Finset.notMem_empty i) (empty ▸ (show i∈active from mem_filter.mpr ⟨ia,by omega⟩))
  let lift (i : Fin k) := origin i+(r i-r₀ i)
  obtain ⟨i,live,first⟩ := exists_min_image active lift nonempty
  obtain ⟨ia,ir⟩ := mem_filter.mp live
  let c := lift i
  have hc : h≤c := inFront i ia ir
  have hu : x.val i=u+(c:Fin n) := location i ia
  have cB : c≤B := by
    have ri := grown i ia
    have := budget i ia (by omega)
    dsimp [c,lift]; omega
  obtain ⟨b,F,bpos,bn,sub,sz,count,liveF,prior,safe⟩ := cyclic_sparse_progress_block_selection M L hn hL A
    x.val target r age ordered go capX capY gap (u+(c:Fin n)) ⟨i,ia,hu,ir⟩
  obtain ⟨w,tr,wh,wm⟩ := perform hn A u h c b hc bn F sub x hole (fun v => lt_of_le_of_lt (capX v) ls) count
  let r' (i) := r i+(if i∈F then 1 else 0)
  have grow (j) : r j≤r' j := by dsimp [r']; omega
  have age' (j) (ja : j∈A) : r' j≤M := by
    by_cases jf : j∈F
    · have := liveF j jf; simp [r',jf]; omega
    · simpa [r',jf] using age j ja
  have loc' (j) (ja : j∈A) : w.val j=u+((origin j+(r' j-r₀ j):ℕ):Fin n) := by
    rw [wm j ja]; by_cases jf : j∈F
    · have plus : origin j+(r' j-r₀ j)=origin j+(r j-r₀ j)+1 := by
        have := grown j ja; simp [r',jf]; omega
      simp [mv,jf,location j ja,plus,Nat.cast_add,add_assoc]
    · simpa [mv,jf,r'] using location j ja
  have ord' : ord A w.val r' := by
    intro j ja t ta ne
    have q := order_batch hn mn A F x.val r age ordered prior
    rw [wm j ja,wm t ta] at ne ⊢
    exact q j ja t ta ne
  have go' (j) (ja : j∈A) : target j=w.val j+((M-r' j:ℕ):Fin n) := by
    rw [wm j ja,go j ja]
    by_cases jf : j∈F
    · have a := liveF j jf
      have eq : M-r j=(M-r' j)+1 := by simp [r',jf]; omega
      rw [eq,Nat.cast_add,Nat.cast_one]; simp [mv,jf]; abel
    · simp [mv,r',jf]
  have cap' (v) : pop A w.val v≤L := by
    have eq : pop A w.val v=pop A (mv F (·+1) x.val) v := by
      apply congrArg Finset.card; ext j; by_cases ja : j∈A <;> simp [ja,wm]
    rw [eq]; exact safe v
  have remEq : rem A M r=rem A M r'+b := by
    have each (j) (ja : j∈A) : M-r j=(M-r' j)+(if j∈F then 1 else 0) := by
      by_cases jf : j∈F
      · have := liveF j jf; simp [r',jf]; omega
      · simp [r',jf]
    change ∑ j∈A, (M-r j)=_
    rw [sum_congr rfl each,sum_add_distrib]
    have total : (∑ j∈A, if j∈F then 1 else 0 : ℕ)=F.card := by
      simp [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr sub]
    rw [total,sz]
  obtain ⟨y,d,j,tail,hcost,jB,hy,finish⟩ := prefix_route M L hn mn hL ls A gap u target capY origin r₀ B budget w c cB wh r'
    age' (fun j ja => (grown j ja).trans (grow j)) loc' (by
      intro j ja live
      have prev : r j<M := (grow j).trans_lt live
      have low := first j (mem_filter.mpr ⟨ja,prev⟩)
      dsimp only [c,lift] at low ⊢; have := grow j; omega) ord' go' cap'
  refine ⟨y,(c+b-h)+d,j,?_,by omega,jB,hy,finish⟩
  have both := append tr tail
  rw [remEq,Nat.add_comm (rem A M r') b]; exact both
termination_by rem A M r
decreasing_by exact (show rem A M r' < rem A M r by omega)
end SparseBlockRouting

open SimpleGraph Finset Fin.CommRing TokenCycleBalanced
namespace SparseCycleVacancy
variable {n k s : ℕ} [NeZero n]
theorem mass (z : C n k s) (v : Fin n) (hv : ∀ w,pop univ z.val w+(if w=v then 1 else 0)=s) :
    (∑ i, z.val i)+v = ∑ w : Fin n, (s:Fin n)*w := by
  classical
  have fiber : (∑ i, z.val i)=∑ w, (pop univ z.val w : Fin n)*w := by
    rw [←Finset.sum_fiberwise univ z.val (fun i => z.val i)]
    apply sum_congr rfl
    intro w _
    calc
      _ = ∑ _i ∈ univ.filter (fun i => z.val i=w), w := by
        apply sum_congr rfl; intro i hi; exact (mem_filter.mp hi).2
      _ = _ := by simp [pop,nsmul_eq_mul]
  have one : v=∑ w : Fin n, (if w=v then (1:Fin n) else 0)*w := by simp
  rw [fiber,one,←sum_add_distrib]
  apply sum_congr rfl; intro w _
  rw [←add_mul]
  have eq := congrArg (fun a : ℕ => (a:Fin n)) (hv w)
  by_cases hit : w=v <;> simpa [hit] using congrArg (·*w) eq

end SparseCycleVacancy

open SimpleGraph Finset Fin.CommRing TokenCycleBalanced SparseCycleSchedule SparseCycleVacancy
namespace SparseCycleTerminal
variable {n k s : ℕ} [NeZero n]
theorem mass_trace {A : Finset (Fin k)} {x z : C n k s} {a b : ℕ} (p : Trace A x z a b) :
    (∑ i,z.val i)=(∑ i,x.val i)+(a:Fin n)-(b:Fin n) := by
  induction p with
  | nil => simp
  | @step x y z a b i eq tail ih =>
    have sumUpd : (∑ j, y.val j)=(∑ j∈univ.erase i,x.val j)+dest A x.val i := by
      rw [←sum_erase_add univ _ (mem_univ i)]
      congr 1
      · apply sum_congr rfl; intro j hj; rw [eq,Function.update_of_ne (ne_of_mem_erase hj)]
      · simp [eq]
    have old := sum_erase_add univ x.val (mem_univ i)
    rw [ih,sumUpd,←old]
    by_cases ia : i∈A <;> simp [dest,ia] <;> abel

theorem mass_goal (A : Finset (Fin k)) (x y : Fin k→Fin n) (L : Fin k→ℕ)
    (pos : ∀ i∈A, y i=x i+(L i:Fin n)) (neg : ∀ i∉A, y i=x i-(L i:Fin n)) :
    (∑ i,y i)=(∑ i,x i)+((∑ i∈A, L i : ℕ):Fin n)-((∑ i∈univ \ A,L i:ℕ):Fin n) := by
  classical
  have each (i : Fin k) : y i=x i+((if i∈A then L i else 0 : ℕ):Fin n)-((if i∉A then L i else 0 : ℕ):Fin n) := by
    by_cases ia : i∈A <;> simp [ia,pos,neg]
  rw [sum_congr rfl (fun i _ => each i),sum_sub_distrib,sum_add_distrib]
  push_cast
  congr 1
  · congr 1; rw [←sum_filter]; simp
  · rw [←sum_filter]; congr 1; ext i; simp

theorem vacancy (x : C n k s) (vac : k+1=n*s) :
    ∃ u, Hole x u := by
  classical
  have sum : (∑ v, pop univ x.val v)=k := by simp [TokenCycleLayers.sumPop]
  have low : ∃ h, pop univ x.val h<s := by
    by_contra! none
    have bad : n*s ≤ k := calc
      n*s = ∑ _ : Fin n, s := by simp
      _ ≤ ∑ v, pop univ x.val v := sum_le_sum (fun v _ => none v)
      _ = k := sum
    omega
  obtain ⟨h,low⟩ := low
  let f (v : Fin n) := pop univ x.val v+(if v=h then 1 else 0)
  have ub : ∀ v∈univ,f v ≤ s := by
    intro v _; by_cases hit : v=h
    · subst v; simp [f]; omega
    · simpa [f,hit] using x.property v
  have sum' : (∑ v, f v)=∑ _ : Fin n, s := by simp [f,sum_add_distrib,sum]; omega
  exact ⟨h,fun v => (sum_eq_sum_iff_of_le ub).mp sum' v (mem_univ v)⟩

theorem lift {A : Finset (Fin k)} (hn : 2 ≤ n) (hk : 0<k) (vac : k+1=n*s)
    (M : ℕ) (mn : M<n) (r : Fin k→ℕ) (age : ∀ i,r i≤M)
    (x y z : C n k s) (ord : ∀ i j, (i∈A ↔ j∈A) → x.val i≠x.val j →
      r j ≤ r i+((if i∈A then x.val j else -x.val j)-(if i∈A then x.val i else -x.val i)).val)
    (pos : ∀ i∈A, y.val i=x.val i+((M-r i:ℕ):Fin n))
    (neg : ∀ i∉A, y.val i=x.val i-((M-r i:ℕ):Fin n))
    (p : Trace A x z (∑ i∈A, (M-r i)) (∑ i∈univ \ A, (M-r i)))
    (finish : ∀ v,pop A z.val v=pop A y.val v) :
    ∃ w : (supertoken_graph (cycleGraph n) k s).Walk x y,w.length=∑ i,(M-r i) := by
  classical
  obtain ⟨hu,hy⟩ := vacancy y vac
  obtain ⟨hv,hz⟩ := vacancy z vac
  have weights := mass_trace p
  have goalMass := mass_goal A x.val y.val (fun i => M-r i) pos neg
  rw [←goalMass] at weights
  have yht := mass y hu hy
  have zht := mass z hv hz
  rw [weights,←yht] at zht
  have same : hv=hu := add_left_cancel zht
  have bfin (v) : pop (univ \ A) z.val v=pop (univ \ A) y.val v := by
    have h1 := hy v; have h2 := hz v
    rw [same] at h2
    have t1 := splitPop univ A (subset_univ _) z.val v
    have t2 := splitPop univ A (subset_univ _) y.val v
    rw [finish] at t1; omega
  obtain ⟨c,a,c0,cl,mv,ca,cb⟩ := list_trace hk p
  let d (i : Fin k) : Bool := decide (i∈A)
  let N := (∑ i∈A,(M-r i))+(∑ i∈univ \ A,(M-r i))
  have size : N=∑ i,(M-r i) := by dsimp only [N]; rw [add_comm,sum_sdiff (subset_univ A)]
  obtain ⟨w,len⟩ := supertoken_cycle_anonymous_endpoint_counts_lift n k s M N hn mn d r x y c a c0 age
    (by intro t ht; simpa [d,dest] using mv t ht)
    (by intro i j eq ne; simpa [d] using ord i j (by simpa [d] using eq) ne)
    (by
      intro i; by_cases ia : i∈A
      · simp [d,ia,pos i ia]
      · simp [d,ia,neg i ia]; abel)
    (by
      intro b v; change c N=z at cl; rw [cl]
      cases b
      · have e (f : Fin k→Fin n) : univ.filter (fun i => d i=false ∧ f i=v)=(univ \ A).filter (fun i => f i=v) := by ext i; simp [d]
        rw [e,e]; exact bfin v
      · have e (f : Fin k→Fin n) : univ.filter (fun i => d i=true ∧ f i=v)=A.filter (fun i => f i=v) := by ext i; simp [d]
        rw [e,e]; exact finish v)
    (by
      intro b; cases b
      · have diff : univ \ A=univ.filter (fun i => i∉A) := by ext i; simp
        simpa [N,d,diff,sum_filter,ite_not] using cb
      · simpa [N,d,sum_filter] using ca)
  exact ⟨w,len.trans size⟩
end SparseCycleTerminal
open SimpleGraph Finset Fin.CommRing TokenCycleBalanced SparseCycleSchedule

theorem supertoken_cycle_sparse_direction_excess_walk (n k s M L : ℕ) [NeZero n]
    (hn : 2 ≤ n) (hk : 0<k) (vac : k+1=n*s) (mn : M<n) (hL : 0<L) (ls : L<s)
    (A : Finset (Fin k)) (gap : A.card<n*L) (r : Fin k→ℕ) (age : ∀ i,r i≤M)
    (x y : TokenCycleBalanced.C n k s) (u : Fin n)
    (hole : ∀ v, TokenCycleBalanced.pop univ x.val v+(if v=u then 1 else 0)=s)
    (capX : ∀ v,TokenCycleBalanced.pop A x.val v≤L) (capY : ∀ v,TokenCycleBalanced.pop A y.val v≤L)
    (ord : ∀ i j, (i∈A ↔ j∈A) → x.val i≠x.val j →
      r j ≤ r i+((if i∈A then x.val j else -x.val j)-(if i∈A then x.val i else -x.val i)).val)
    (pos : ∀ i∈A, y.val i=x.val i+((M-r i:ℕ):Fin n))
    (neg : ∀ i∉A, y.val i=x.val i-((M-r i:ℕ):Fin n))
    (excess : ∃ B : ℕ, (∑ i∈A,(M-r i))+B ≤ ∑ i∈univ \ A,(M-r i) ∧
      ∀ i∈A,r i<M → (x.val i-u).val+(M-r i)-1≤B) :
    ∃ w : (supertoken_graph (cycleGraph n) k s).Walk x y,w.length=∑ i,(M-r i) := by
  classical
  obtain ⟨B,ex,bound⟩ := excess
  let a := ∑ i∈A,(M-r i)
  let b := ∑ i∈univ \ A,(M-r i)
  change a+B≤b at ex
  obtain ⟨w,d,j,t,co,jB,wh,finished⟩ := SparseBlockRouting.prefix_route M L hn mn hL ls A gap u y.val capY
    (fun i => (x.val i-u).val) r B bound x 0 (by omega) (by simpa using hole) r (fun i _ => age i)
    (by simp) (by intro i _; simp) (by simp) (by
      intro i ia j ja ne; simpa [ia] using ord i j (by simp [ia,ja]) ne) pos capX
  change d+0=a+j at co
  obtain ⟨z,tail,_,still⟩ := move_hole hn A w _ wh (fun v => by
    have eq : pop A w.val v=pop A y.val v := by
      apply congrArg Finset.card; ext i; by_cases ia : i∈A <;> simp [ia,finished]
    rw [eq]; exact (capY v).trans_lt ls) (b-d)
  have total := append t tail
  change Trace A x z (a+0) (d+(b-d)) at total
  rw [Nat.add_zero,show d+(b-d)=b by omega] at total
  apply SparseCycleTerminal.lift hn hk vac M mn r age x y z ord pos neg total
  intro v; apply congrArg Finset.card; ext i; by_cases ia : i∈A <;> simp [ia,still,finished]
