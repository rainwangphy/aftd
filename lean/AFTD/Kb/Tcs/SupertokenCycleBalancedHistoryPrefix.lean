import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting
import AFTD.Kb.Tcs.SupertokenCycleClockwiseCompletionWithParkedLabels
import AFTD.Kb.Tcs.SupertokenGraphSimultaneousCyclicUnitShift

/-!
# supertoken_cycle_balanced_history_prefix

Topic: graphs   Node: cdce6436cdb6

Provenance: helper lemma. Odd-offset collision-profile step for Conjecture 4.5 in arXiv:2611.06275.

A prefix of balanced cyclic routing can be run with separate budgets for safe positive sweeps and outstanding negative steps. It preserves the rotating stream profiles and records that any positive label advancing in every round encountered positive demand in every round.
-/

open SimpleGraph Finset Fin.CommRing TokenCycleBalanced
namespace In1404History
variable {n k s : ℕ} [NeZero n]
private abbrev order (A : Finset (Fin k)) (x : Fin k→Fin n) (r : Fin k→ℕ) :=
  ∀ i∈A, ∀ j∈A, x i ≠ x j → r j ≤ r i+(x j-x i).val
private theorem outside (A F : Finset (Fin k)) (dis : Disjoint A F) (f : Fin n→Fin n)
    (x : Fin k→Fin n) (v : Fin n) : pop A (mv F f x) v=pop A x v := by
  apply congrArg Finset.card
  ext i
  by_cases hi : i∈A
  · simp [hi,mv,disjoint_left.mp dis hi]
  · simp [hi]
private theorem room (hk : k < n*s) (x : C n k s) :
    ∃ v, pop univ x.val v < s := by
  classical
  have ct : ∑ v, pop univ x.val v=k := by
    simp only [pop,card_filter]
    rw [sum_comm]; simp
  by_contra! e
  have h := sum_le_sum (s := (univ : Finset (Fin n))) (fun v _ => e v)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,ct] at h
  norm_cast at h
  omega
private theorem order_batch (hn : 2 ≤ n) {m : ℕ} (hm : m < n)
    (A F : Finset (Fin k)) (x : Fin k→Fin n) (r : Fin k→ℕ)
    (age : ∀ i∈A, r i ≤ m) (ord : order A x r)
    (first : ∀ i∈F, ∀ j∈A, j∉F → x j=x i → r i ≤ r j) :
    order A (mv F (·+1) x) (fun i => r i+if i∈F then 1 else 0) := by
  intro i ia j ja ne
  by_cases im : i∈F <;> by_cases jm : j∈F
  · simp only [mv,im,jm,if_pos,add_sub_add_right_eq_sub] at ne ⊢
    have h := ord i ia j ja (by aesop)
    omega
  · simp only [mv,im,jm,if_true,if_false,add_zero] at ne ⊢
    by_cases co : x j=x i
    · rw [co]; have := TokenCycleFIFO.wrapVal hn (x i); have := age j ja; omega
    · have := TokenCycleFIFO.minusVal co
      have := ord i ia j ja (Ne.symm co)
      omega
  · simp only [mv,im,jm,if_true,if_false,add_zero] at ne ⊢
    by_cases co : x i=x j
    · rw [co,add_sub_cancel_left,TokenCycleFIFO.oneVal hn]
      have := first j jm i ia im co
      omega
    · have ev := TokenCycleFIFO.minusVal (u := x i) (v := x j+1) ne.symm
      rw [show (x j+1)-(x i+1)=x j-x i by abel] at ev
      have := ord i ia j ja co
      omega
  · simpa [mv,im,jm] using ord i ia j ja (by simpa [mv,im,jm] using ne)

private abbrev rem (A : Finset (Fin k)) (m : ℕ) (r : Fin k→ℕ) := ∑ i ∈ A, (m-r i)

private theorem route (hn : 2 ≤ n) (hk : k < n*s) {m : ℕ} (hm : m < n)
    (y : C n k s) (A : Finset (Fin k)) (L : ℕ) (b : ℕ)
    (x : C n k s) (r : Fin k→ℕ) (age : ∀ i∈A, r i+b ≤ m)
    (ord : order A x.val r)
    (pos : ∀ i∈A, y.val i=x.val i+((m-r i:ℕ):Fin n))
    (neg : ∀ i∉A, y.val i=x.val i-(b:Fin n))
    (bal : ∀ v, pop A x.val v ≤ L ∧ L ≤ pop A x.val v + pop A x.val (v+1))
    (cross : ∀ v, pop A x.val (v+1)+pop (univ \ A) x.val v ≤ s)
    (pk : ∀ v, pop (univ \ A) x.val v < s) :
    ∃ p : (supertoken_graph (cycleGraph n) k s).Walk x y,
       p.length=b*(univ \ A).card+rem A m r := by
  classical
  induction b generalizing x r with
  | zero =>
    obtain ⟨p,hp⟩ := supertoken_cycle_clockwise_completion_with_parked_labels n k s m hn hm x y A r
      (by simpa using age) ord pos (fun i ia => by simpa using (neg i ia).symm)
      (fun v => by
        have e : (univ.filter (fun i => i∉A ∧ x.val i=v))=((univ \ A).filter (fun i => x.val i=v)) := by
          ext i; simp
        rw [e]; exact pk v) (room hk x)
    exact ⟨p,by simpa [rem] using hp⟩
  | succ b ih =>
    let B := univ \ A
    let P := pop A x.val
    let Q := pop B x.val
    let need (v : Fin n) := L-P (v+1)
    obtain ⟨F,sub,cnt,low⟩ := select A x.val r need (fun v => by
      have := (bal v).2
      change L-pop A x.val (v+1) ≤ pop A x.val v
      omega)
    let xs := mv F (·+1) x.val
    have hsP (v : Fin n) : pop A xs v=P (v+1) := by
      have h := shifted A F sub (·+1) (·-1) (fun u w => eq_sub_iff_add_eq.symm) x.val v
      rw [cnt,cnt] at h
      simp only [need,sub_add_cancel] at h
      have b0 : P v ≤ L := (bal v).1
      have b1 : P (v+1) ≤ L := (bal (v+1)).1
      change pop A xs v+(L-P (v+1))=P v+(L-P v) at h
      omega
    have dis : Disjoint B F := disjoint_left.mpr fun _ ib h => (mem_sdiff.mp ib).2 (sub h)
    have hsQ (v : Fin n) : pop B xs v=Q v := outside _ _ dis _ _ _
    let z : C n k s := ⟨xs,fun v => by
      have e := splitPop univ A (subset_univ _) xs v
      change pop A xs v+pop B xs v=pop univ xs v at e
      rw [hsP,hsQ] at e
      exact e.symm.le.trans (cross v)⟩
    let xt := mv B (·-1) xs
    have htP (v : Fin n) : pop A xt v=P (v+1) := by
      exact (outside A B (disjoint_left.mpr fun _ ia ib => (mem_sdiff.mp ib).2 ia) _ _ v).trans (hsP v)
    have htQ (v : Fin n) : pop B xt v=Q (v+1) := by
      have e := shifted B B (Subset.rfl) (·-1) (·+1) (fun u w => sub_eq_iff_eq_add) xs v
      simp only [hsQ] at e
      change pop B xt v+Q v=Q v+Q (v+1) at e
      omega
    let t : C n k s := ⟨xt,fun v => by
      have e := splitPop univ A (subset_univ _) xt v
      have f := splitPop univ A (subset_univ _) x.val (v+1)
      change pop A xt v+pop B xt v=pop univ xt v at e
      change P (v+1)+Q (v+1)=_ at f
      rw [htP,htQ,f] at e
      exact e.symm.le.trans (x.property (v+1))⟩
    obtain ⟨w1,l1⟩ := stepP hn hk x z F rfl
    obtain ⟨w2,l2⟩ := stepM hn hk z t B rfl
    let r' (i : Fin k) := r i+if i∈F then 1 else 0
    have tp (i : Fin k) (ia : i∈A) : t.val i=xs i := by simp [t,xt,mv,B,ia]
    have tn (i : Fin k) (na : i∉A) : t.val i=x.val i-1 := by
      have nf : i∉F := fun h => na (sub h)
      simp [t,xt,xs,mv,B,na,nf]
    have order' : order A t.val r' := by
      intro i ia j ja ne
      rw [tp i ia,tp j ja] at ne ⊢
      exact order_batch hn hm A F x.val r (fun u ua => by have := age u ua; omega) ord low i ia j ja ne
    obtain ⟨w3,l3⟩ := ih t r' (by
      intro i hi; have := age i hi; simp only [r']; split <;> omega) order' (by
      intro i ia
      rw [pos i ia,tp i ia]
      by_cases h : i∈F
      · have := age i ia
        have d : m-r i=(m-(r i+1))+1 := by omega
        simp [xs,mv,r',h,d,Nat.cast_succ,add_comm,add_left_comm,add_assoc]
      · simp [xs,mv,r',h]) (by
      intro i ni
      rw [neg i ni,tn i ni,Nat.cast_succ]
      abel) (fun v => by simpa only [show t.val=xt from rfl,htP] using bal (v+1))
      (fun v => by change pop A xt (v+1)+pop B xt v ≤ s; rw [htP,htQ]; exact cross (v+1))
      (fun v => by change pop B xt v < s; rw [htQ]; exact pk (v+1))
    have pluslen : rem A m r=rem A m r'+F.card := by
      have e (i : Fin k) (ia : i∈A) : m-r i=(m-r' i)+(if i∈F then 1 else 0) := by
        have := age i ia
        by_cases h : i∈F <;> simp [r',h] <;> omega
      unfold rem
      rw [sum_congr rfl e,sum_add_distrib]
      simp [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr sub]
    refine ⟨w1.append (w2.append w3),?_⟩
    rw [Walk.length_append,Walk.length_append,l1,l2,l3,pluslen,Nat.succ_mul]
    change F.card+(B.card+(b*B.card+rem A m r'))=b*B.card+B.card+(rem A m r'+F.card)
    omega


structure PrefixResult (y : C n k s) (A : Finset (Fin k)) (L b D t : ℕ)
    (x : C n k s) (r : Fin k→ℕ) (S : Finset (Fin k)) (m : ℕ) where
  z : C n k s
  r' : Fin k→ℕ
  path : (supertoken_graph (cycleGraph n) k s).Walk x z
  age : ∀ i∈A, r' i+(b-t) ≤ m
  ord : order A z.val r'
  pos : ∀ i∈A, y.val i=z.val i+((m-r' i:ℕ):Fin n)
  neg : ∀ i∉A, y.val i=z.val i-((D-t:ℕ):Fin n)
  bal : ∀ v, pop A z.val v ≤ L ∧ L ≤ pop A z.val v+pop A z.val (v+1)
  cross : ∀ v, pop A z.val (v+1)+pop (univ \ A) z.val v ≤ s
  pk : ∀ v, pop (univ \ A) z.val v < s
  shiftP : ∀ v, pop A z.val v=pop A x.val (v+(t:Fin n))
  shiftQ : ∀ v, pop (univ \ A) z.val v=pop (univ \ A) x.val (v+(t:Fin n))
  markedPos : ∀ i∈S, z.val i=x.val i+(t:Fin n)
  markedAge : ∀ i∈S, r' i=r i+t
  upper : ∀ i∈A, r' i ≤ r i+t
  fullPos : ∀ i∈A, r' i=r i+t → z.val i=x.val i+(t:Fin n)
  needs : ∀ i∈A, r' i=r i+t → ∀ j<t,
    0 < L-pop A x.val (x.val i+((2*j+1:ℕ):Fin n))
  cost : path.length+(D-t)*(univ \ A).card+rem A m r'=D*(univ \ A).card+rem A m r

end In1404History
open In1404History
variable {n k s : ℕ} [NeZero n]

set_option maxHeartbeats 1000000

theorem supertoken_cycle_balanced_history_prefix (hn : 2 ≤ n) (hk : k < n*s) {m : ℕ} (hm : m < n)
    (y : C n k s) (A : Finset (Fin k)) (L : ℕ) (t : ℕ)
    (S : Finset (Fin k)) (track : S⊆A) (b D : ℕ) (enough : t ≤ b) (negEnough : b ≤ D)
    (x : C n k s) (r : Fin k→ℕ) (age : ∀ i∈A, r i+b ≤ m)
    (ord : ∀ i∈A, ∀ j∈A, x.val i ≠ x.val j → r j ≤ r i+(x.val j-x.val i).val)
    (pos : ∀ i∈A, y.val i=x.val i+((m-r i:ℕ):Fin n))
    (neg : ∀ i∉A, y.val i=x.val i-(D:Fin n))
    (bal : ∀ v, pop A x.val v ≤ L ∧ L ≤ pop A x.val v+pop A x.val (v+1))
    (cross : ∀ v, pop A x.val (v+1)+pop (univ \ A) x.val v ≤ s)
    (pk : ∀ v, pop (univ \ A) x.val v < s)
    (moving : ∀ i∈S, ∀ j<t,
      pop A x.val (x.val i+((2*j:ℕ):Fin n))=1 ∧
      L-pop A x.val (x.val i+((2*j+1:ℕ):Fin n))=1) :
    Nonempty (PrefixResult y A L b D t x r S m) := by
  classical
  induction t generalizing b D x r with
  | zero =>
    refine ⟨⟨x,r,Walk.nil,?_,ord,pos,?_,bal,cross,pk,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
    · simpa using age
    · simpa using neg
    · intro v; simp
    · intro v; simp
    · intro i hi; simp
    · intro i hi; simp
    · intro i hi; simp
    · intro i hi h; simp
    · intro i hi h j hj; omega
    · simp
  | succ t ih =>
    cases b with
    | zero => omega
    | succ b =>
      cases D with
      | zero => omega
      | succ D =>
        let B := univ \ A
        let P := pop A x.val
        let Q := pop B x.val
        let need (v : Fin n) := L-P (v+1)
        obtain ⟨F,sub,cnt,low⟩ := select A x.val r need (fun v => by
          have := (bal v).2
          change L-pop A x.val (v+1) ≤ pop A x.val v
          omega)
        let xs := mv F (·+1) x.val
        have hsP (v : Fin n) : pop A xs v=P (v+1) := by
          have h := shifted A F sub (·+1) (·-1) (fun u w => eq_sub_iff_add_eq.symm) x.val v
          rw [cnt,cnt] at h
          simp only [need,sub_add_cancel] at h
          have b0 : P v ≤ L := (bal v).1
          have b1 : P (v+1) ≤ L := (bal (v+1)).1
          change pop A xs v+(L-P (v+1))=P v+(L-P v) at h
          omega
        have dis : Disjoint B F := disjoint_left.mpr fun _ ib h => (mem_sdiff.mp ib).2 (sub h)
        have hsQ (v : Fin n) : pop B xs v=Q v := In1404History.outside _ _ dis _ _ _
        let z : C n k s := ⟨xs,fun v => by
          have e := splitPop univ A (subset_univ _) xs v
          change pop A xs v+pop B xs v=pop univ xs v at e
          rw [hsP,hsQ] at e
          exact e.symm.le.trans (cross v)⟩
        let xt := mv B (·-1) xs
        have htP (v : Fin n) : pop A xt v=P (v+1) := by
          exact (In1404History.outside A B (disjoint_left.mpr fun _ ia ib => (mem_sdiff.mp ib).2 ia) _ _ v).trans (hsP v)
        have htQ (v : Fin n) : pop B xt v=Q (v+1) := by
          have e := shifted B B (Subset.rfl) (·-1) (·+1) (fun u w => sub_eq_iff_eq_add) xs v
          simp only [hsQ] at e
          change pop B xt v+Q v=Q v+Q (v+1) at e
          omega
        let mid : C n k s := ⟨xt,fun v => by
          have e := splitPop univ A (subset_univ _) xt v
          have f := splitPop univ A (subset_univ _) x.val (v+1)
          change pop A xt v+pop B xt v=pop univ xt v at e
          change P (v+1)+Q (v+1)=_ at f
          rw [htP,htQ,f] at e
          exact e.symm.le.trans (x.property (v+1))⟩
        obtain ⟨w1,l1⟩ := stepP hn hk x z F rfl
        obtain ⟨w2,l2⟩ := stepM hn hk z mid B rfl
        let r' (i : Fin k) := r i+if i∈F then 1 else 0
        have tp (i : Fin k) (ia : i∈A) : mid.val i=xs i := by simp [mid,xt,mv,B,ia]
        have tn (i : Fin k) (na : i∉A) : mid.val i=x.val i-1 := by
          have nf : i∉F := fun h => na (sub h)
          simp [mid,xt,xs,mv,B,na,nf]
        have order' : In1404History.order A mid.val r' := by
          intro i ia j ja ne
          rw [tp i ia,tp j ja] at ne ⊢
          exact In1404History.order_batch hn hm A F x.val r (fun u ua => by have := age u ua; omega) ord low i ia j ja ne

        have stepMarked (i : Fin k) (hi : i∈S) : i∈F := by
          have start := moving i hi 0 (by omega)
          simp only [Nat.mul_zero,Nat.cast_zero,add_zero,zero_add,Nat.cast_one] at start
          have count := cnt (x.val i)
          change (F.filter fun j => x.val j=x.val i).card = L-pop A x.val (x.val i+1) at count
          rw [start.2] at count
          obtain ⟨j,hj⟩ := Finset.card_pos.mp (by omega : 0 < (F.filter fun j => x.val j=x.val i).card)
          have ja : j ∈ A.filter (fun q => x.val q=x.val i) :=
            Finset.mem_filter.mpr ⟨sub (Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2⟩
          have ia : i ∈ A.filter (fun q => x.val q=x.val i) := Finset.mem_filter.mpr ⟨track hi,rfl⟩
          obtain ⟨u,hu⟩ := Finset.card_eq_one.mp start.1
          rw [hu] at ja ia
          have je : j=i := (Finset.mem_singleton.mp ja).trans (Finset.mem_singleton.mp ia).symm
          simpa [je] using (Finset.mem_filter.mp hj).1
        have markedNext (i : Fin k) (hi : i∈S) : mid.val i=x.val i+1 := by
          rw [tp i (track hi)]
          simp [xs,mv,stepMarked i hi]
        have ageNext : ∀ i∈A, r' i+b ≤ m := by
          intro i hi; have z := age i hi; simp only [r']; split <;> omega
        have posNext : ∀ i∈A, y.val i=mid.val i+((m-r' i:ℕ):Fin n) := by
          intro i ia
          rw [pos i ia,tp i ia]
          by_cases h : i∈F
          · have := age i ia
            have d : m-r i=(m-(r i+1))+1 := by omega
            simp [xs,mv,r',h,d,Nat.cast_succ,add_comm,add_left_comm,add_assoc]
          · simp [xs,mv,r',h]
        have negNext : ∀ i∉A, y.val i=mid.val i-(D:Fin n) := by
          intro i ni
          rw [neg i ni,tn i ni,Nat.cast_succ]
          abel
        have balNext : ∀ v, pop A mid.val v ≤ L ∧ L ≤ pop A mid.val v+pop A mid.val (v+1) :=
          fun v => by simpa only [show mid.val=xt from rfl,htP] using bal (v+1)
        have crossNext : ∀ v, pop A mid.val (v+1)+pop (univ \ A) mid.val v ≤ s :=
          fun v => by change pop A xt (v+1)+pop B xt v ≤ s; rw [htP,htQ]; exact cross (v+1)
        have pkNext : ∀ v, pop (univ \ A) mid.val v < s :=
          fun v => by change pop B xt v < s; rw [htQ]; exact pk (v+1)
        have movingNext (i : Fin k) (hi : i∈S) (j : ℕ) (hj : j<t) :
            pop A mid.val (mid.val i+((2*j:ℕ):Fin n))=1 ∧
            L-pop A mid.val (mid.val i+((2*j+1:ℕ):Fin n))=1 := by
          have old := moving i hi (j+1) (by omega)
          change pop A xt _ = 1 ∧ L-pop A xt _=1
          rw [htP,htP,markedNext i hi]
          dsimp only [P]
          convert old using 1 <;> push_cast <;> congr 2 <;> ring
        obtain ⟨res⟩ := ih b D (by omega) (by omega) mid r' ageNext order' posNext negNext
          balNext crossNext pkNext movingNext
        have pluslen : In1404History.rem A m r=In1404History.rem A m r'+F.card := by
          have e (i : Fin k) (ia : i∈A) : m-r i=(m-r' i)+(if i∈F then 1 else 0) := by
            have := age i ia
            by_cases h : i∈F <;> simp [r',h] <;> omega
          unfold In1404History.rem
          rw [sum_congr rfl e,sum_add_distrib]
          simp [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr sub]
        refine ⟨⟨res.z,res.r',w1.append (w2.append res.path),?_,res.ord,res.pos,?_,res.bal,res.cross,res.pk,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
        · simpa using res.age
        · simpa using res.neg
        · intro v
          rw [res.shiftP]
          change pop A xt _ = _
          rw [htP]
          congr 1
          push_cast
          abel
        · intro v
          rw [res.shiftQ]
          change pop B xt _ = _
          rw [htQ]
          congr 1
          push_cast
          abel
        · intro i hi
          rw [res.markedPos i hi,markedNext i hi]
          push_cast
          abel
        · intro i hi
          rw [res.markedAge i hi]
          simp [r',stepMarked i hi]
          omega
        · intro i ia
          have h := res.upper i ia
          dsimp only [r'] at h
          split_ifs at h <;> omega
        · intro i ia full
          have h := res.upper i ia
          have selected : i∈F := by
            by_contra nf
            simp [r',nf] at h
            omega
          have full' : res.r' i=r' i+t := by simp [r',selected] at full ⊢; omega
          rw [res.fullPos i ia full',tp i ia]
          simp [xs,mv,selected]
          push_cast
          abel
        · intro i ia full j hj
          have h := res.upper i ia
          have selected : i∈F := by
            by_contra nf
            simp [r',nf] at h
            omega
          have full' : res.r' i=r' i+t := by simp [r',selected] at full ⊢; omega
          cases j with
          | zero =>
            have nonempty : 0 < pop F x.val (x.val i) := by
              exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨selected,rfl⟩⟩
            have c := cnt (x.val i)
            dsimp only [need,P] at c
            simp only [Nat.mul_zero,Nat.zero_add,Nat.cast_one] at ⊢
            omega
          | succ j =>
            have later := res.needs i ia full' j (by omega)
            have mi : mid.val i=x.val i+1 := by rw [tp i ia]; simp [xs,mv,selected]
            change 0 < L-pop A x.val (x.val i+((2*(j+1)+1:ℕ):Fin n))
            change 0 < L-pop A xt (mid.val i+((2*j+1:ℕ):Fin n)) at later
            rw [htP,mi] at later
            dsimp only [P] at later
            convert later using 1 <;> push_cast <;> congr 2 <;> ring
        · have cost := res.cost
          rw [Walk.length_append,Walk.length_append,l1,l2]
          rw [pluslen]
          have subeq : Nat.succ D-Nat.succ t=D-t := by omega
          dsimp only [B]
          simp only [subeq,Nat.succ_mul] at *
          omega
