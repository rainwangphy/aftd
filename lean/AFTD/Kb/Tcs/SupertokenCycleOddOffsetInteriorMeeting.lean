import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting
import AFTD.Kb.Tcs.CyclicRotatingThreeSiteGapForcesWait
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.SupertokenCycleClockwiseCompletionWithParkedLabels
import AFTD.Kb.Tcs.C

/-!
# supertoken_cycle_odd_offset_interior_meeting

Topic: graphs   Node: 6848d788319b

Provenance: helper lemma. Collision-profile routing step for Conjecture 4.5 of arXiv:2611.06275.

For the stated capacity-two antipodal interval profiles, if both the hole offset and its reflected counterpart are odd and the opposite block leaves at least three sites outside it, the two marked clockwise labels can be made to meet on a walk of length exactly km.
-/

open SimpleGraph Finset Fin.CommRing TokenCycleBalanced
namespace In1404HistoryStrong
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
  lower : ∀ i∈A, r i ≤ r' i
  fixed : ∀ i∈A, r' i=r i → z.val i=x.val i
  upper : ∀ i∈A, r' i ≤ r i+t
  fullPos : ∀ i∈A, r' i=r i+t → z.val i=x.val i+(t:Fin n)
  needs : ∀ i∈A, r' i=r i+t → ∀ j<t,
    0 < L-pop A x.val (x.val i+((2*j+1:ℕ):Fin n))
  cost : path.length+(D-t)*(univ \ A).card+rem A m r'=D*(univ \ A).card+rem A m r

set_option maxHeartbeats 1000000 in
theorem balanced_prefix (hn : 2 ≤ n) (hk : k < n*s) {m : ℕ} (hm : m < n)
    (y : C n k s) (A : Finset (Fin k)) (L : ℕ) (t : ℕ)
    (S : Finset (Fin k)) (track : S⊆A) (b D : ℕ) (enough : t ≤ b) (negEnough : b ≤ D)
    (x : C n k s) (r : Fin k→ℕ) (age : ∀ i∈A, r i+b ≤ m)
    (ord : order A x.val r)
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
    refine ⟨⟨x,r,Walk.nil,?_,ord,pos,?_,bal,cross,pk,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
    · simpa using age
    · simpa using neg
    · intro v; simp
    · intro v; simp
    · intro i hi; simp
    · intro i hi; simp
    · intro i hi; simp
    · intro i hi eq; rfl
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
        have order' : order A mid.val r' := by
          intro i ia j ja ne
          rw [tp i ia,tp j ja] at ne ⊢
          exact order_batch hn hm A F x.val r (fun u ua => by have := age u ua; omega) ord low i ia j ja ne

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
        have pluslen : rem A m r=rem A m r'+F.card := by
          have e (i : Fin k) (ia : i∈A) : m-r i=(m-r' i)+(if i∈F then 1 else 0) := by
            have := age i ia
            by_cases h : i∈F <;> simp [r',h] <;> omega
          unfold rem
          rw [sum_congr rfl e,sum_add_distrib]
          simp [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr sub]
        refine ⟨⟨res.z,res.r',w1.append (w2.append res.path),?_,res.ord,res.pos,?_,res.bal,res.cross,res.pk,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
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
          have h := res.lower i ia
          dsimp only [r'] at h
          split_ifs at h <;> omega
        · intro i ia eq
          have h := res.lower i ia
          have nf : i∉F := by
            intro fi
            simp [r',fi] at h
            omega
          have eq' : res.r' i=r' i := by simpa [r',nf] using eq
          rw [res.fixed i ia eq',tp i ia]
          simp [xs,mv,nf]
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


theorem rotate_one_per_site (hn : 2 ≤ n) (hk : k < n*s) {m : ℕ} (hm : 1 ≤ m) (mn : m < n)
    (x : C n k s) (A : Finset (Fin k)) (full : ∀ v, 1 ≤ pop A x.val v) :
    ∃ (F : Finset (Fin k)) (z : C n k s)
      (p : (supertoken_graph (cycleGraph n) k s).Walk x z),
      F ⊆ A ∧ (∀ v, pop F x.val v=1) ∧ z.val=mv F (·+1) x.val ∧
      (∀ v, pop A z.val v=pop A x.val v ∧ pop (univ \ A) z.val v=pop (univ \ A) x.val v) ∧
      order A z.val (fun i => if i∈F then 1 else 0) ∧ p.length=n := by
  classical
  obtain ⟨F,sub,cnt,low⟩ := select A x.val (fun _ => 0) (fun _ => 1) full
  let xs := mv F (·+1) x.val
  have ps (v : Fin n) : pop A xs v=pop A x.val v := by
    have h := shifted A F sub (·+1) (·-1) (fun u w => eq_sub_iff_add_eq.symm) x.val v
    rw [cnt,cnt] at h
    change pop A xs v+1=pop A x.val v+1 at h
    omega
  let B := univ \ A
  have dis : Disjoint B F := disjoint_left.mpr fun _ ib h => (mem_sdiff.mp ib).2 (sub h)
  have qs (v : Fin n) : pop B xs v=pop B x.val v := outside _ _ dis _ _ _
  let z : C n k s := ⟨xs,fun v => by
    have a := splitPop univ A (subset_univ A) xs v
    have b := splitPop univ A (subset_univ A) x.val v
    change pop A xs v+pop B xs v=pop univ xs v at a
    change pop A x.val v+pop B x.val v=pop univ x.val v at b
    rw [ps,qs,b] at a
    exact a.symm.le.trans (x.property v)⟩
  obtain ⟨p,hp⟩ := stepP hn hk x z F rfl
  have card : F.card=n := by
    calc
      F.card = ∑ v, pop F x.val v := (TokenCycleLayers.sumPop F x.val).symm
      _ = ∑ _ : Fin n, (1:ℕ) := Finset.sum_congr rfl (fun v _ => cnt v)
      _ = n := by simp
  have ord : order A z.val (fun i => if i∈F then 1 else 0) := by
    have r := order_batch hn mn A F x.val (fun _ => 0)
      (by intro i hi; omega) (by intro i hi j hj ne; simp) low
    simpa [z,xs] using r
  refine ⟨F,z,p,sub,cnt,rfl,?_,ord,?_⟩
  · intro v; exact ⟨ps v,qs v⟩
  · simpa [card] using hp

theorem compose_prefix {m : ℕ} (y : C n k s) (A : Finset (Fin k)) (L b D t₁ t₂ : ℕ)
    (x : C n k s) (r : Fin k→ℕ) (S₁ S₂ : Finset (Fin k))
    (r₁ : PrefixResult y A L b D t₁ x r S₁ m)
    (r₂ : PrefixResult y A L (b-t₁) (D-t₁) t₂ r₁.z r₁.r' S₂ m)
    (enough : t₁+t₂ ≤ b) :
    ∃ R : PrefixResult y A L b D (t₁+t₂) x r ∅ m,
      R.z=r₂.z ∧ R.r'=r₂.r' := by
  classical
  have fullParts (i : Fin k) (ia : i∈A) (full : r₂.r' i=r i+(t₁+t₂)) :
      r₁.r' i=r i+t₁ ∧ r₂.r' i=r₁.r' i+t₂ := by
    have a := r₁.upper i ia
    have b := r₂.upper i ia
    omega
  refine ⟨⟨r₂.z,r₂.r',r₁.path.append r₂.path,?_,r₂.ord,r₂.pos,?_,r₂.bal,r₂.cross,r₂.pk,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
  · simpa [Nat.sub_sub] using r₂.age
  · simpa [Nat.sub_sub] using r₂.neg
  · intro v
    rw [r₂.shiftP,r₁.shiftP]
    congr 1
    push_cast
    abel
  · intro v
    rw [r₂.shiftQ,r₁.shiftQ]
    congr 1
    push_cast
    abel
  · simp
  · simp
  · intro i ia
    exact (r₁.lower i ia).trans (r₂.lower i ia)
  · intro i ia eq
    have a := r₁.lower i ia
    have b := r₂.lower i ia
    have h₁ : r₁.r' i=r i := by omega
    have h₂ : r₂.r' i=r₁.r' i := by omega
    exact (r₂.fixed i ia h₂).trans (r₁.fixed i ia h₁)
  · intro i ia
    have a := r₁.upper i ia
    have b := r₂.upper i ia
    omega
  · intro i ia full
    obtain ⟨h₁,h₂⟩ := fullParts i ia full
    rw [r₂.fullPos i ia h₂,r₁.fullPos i ia h₁]
    push_cast
    abel
  · intro i ia full j hj
    obtain ⟨h₁,h₂⟩ := fullParts i ia full
    by_cases first : j<t₁
    · exact r₁.needs i ia h₁ j first
    · let q := j-t₁
      have jeq : j=t₁+q := by dsimp [q]; omega
      have qt : q<t₂ := by omega
      have later := r₂.needs i ia h₂ q qt
      rw [r₁.shiftP,r₁.fullPos i ia h₁] at later
      rw [jeq]
      convert later using 1 <;> push_cast <;> congr 2 <;> ring
  · have c₁ := r₁.cost
    have c₂ := r₂.cost
    rw [Walk.length_append]
    simp only [Nat.sub_sub] at *
    omega

theorem one_round_marked_meeting {m : ℕ} (y : C n k s) (A : Finset (Fin k)) (L b D : ℕ)
    (x : C n k s) (r : Fin k→ℕ) (e f : Fin k) (ea : e∈A)
    (adj : x.val e=x.val f+1)
    (noDemand : L-pop A x.val (x.val e+1)=0)
    (R : PrefixResult y A L b D 1 x r {f} m) : R.z.val e=R.z.val f := by
  classical
  have fmove : R.z.val f=x.val f+1 := by
    simpa using R.markedPos f (by simp)
  have low := R.lower e ea
  have high := R.upper e ea
  have notFull : R.r' e≠r e+1 := by
    intro eq
    have h := R.needs e ea eq 0 (by decide)
    simp only [Nat.mul_zero,Nat.zero_add,Nat.cast_one] at h
    rw [noDemand] at h
    omega
  have unchanged : R.r' e=r e := by omega
  have efixed := R.fixed e ea unchanged
  exact efixed.trans (adj.trans fmove.symm)

theorem final_sweep_when_safe (hn : 2 ≤ n) (hk : k < n*s) {m : ℕ} (hm : m < n)
    (y : C n k s) (A : Finset (Fin k)) (L : ℕ)
    (x : C n k s) (r : Fin k→ℕ) (age : ∀ i∈A, r i ≤ m)
    (ord : order A x.val r)
    (pos : ∀ i∈A, y.val i=x.val i+((m-r i:ℕ):Fin n))
    (neg : ∀ i∉A, y.val i=x.val i-1)
    (bal : ∀ v, pop A x.val v ≤ L ∧ L ≤ pop A x.val v + pop A x.val (v+1))
    (cross : ∀ v, pop A x.val (v+1)+pop (univ \ A) x.val v ≤ s)
    (pk : ∀ v, pop (univ \ A) x.val v < s)
    (safe : ∀ F : Finset (Fin k), F⊆A →
      (∀ v, pop F x.val v=L-pop A x.val (v+1)) → ∀ i∈F, r i < m) :
    ∃ p : (supertoken_graph (cycleGraph n) k s).Walk x y,
      p.length=(univ \ A).card+rem A m r := by
  classical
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
  obtain ⟨w3,l3⟩ := route hn hk hm y A L 0 t r' (by
    intro i hi
    by_cases h : i∈F
    · have hsafe := safe F sub cnt i h
      simp [r',h]; omega
    · simpa [r',h] using age i hi) order' (by
    intro i ia
    rw [pos i ia,tp i ia]
    by_cases h : i∈F
    · have := safe F sub cnt i h
      have d : m-r i=(m-(r i+1))+1 := by omega
      simp [xs,mv,r',h,d,Nat.cast_succ,add_comm,add_left_comm,add_assoc]
    · simp [xs,mv,r',h]) (by
    intro i ni
    rw [neg i ni,tn i ni]
    simp) (fun v => by simpa only [show t.val=xt from rfl,htP] using bal (v+1))
    (fun v => by change pop A xt (v+1)+pop B xt v ≤ s; rw [htP,htQ]; exact cross (v+1))
    (fun v => by change pop B xt v < s; rw [htQ]; exact pk (v+1))
  have pluslen : rem A m r=rem A m r'+F.card := by
    have e (i : Fin k) (ia : i∈A) : m-r i=(m-r' i)+(if i∈F then 1 else 0) := by
      by_cases h : i∈F
      · have := safe F sub cnt i h
        simp [r',h]; omega
      · simp [r',h]
    unfold rem
    rw [sum_congr rfl e,sum_add_distrib]
    simp [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr sub]
  refine ⟨w1.append (w2.append w3),?_⟩
  rw [Walk.length_append,Walk.length_append,l1,l2,l3,pluslen]
  simp only [zero_mul,zero_add]
  dsimp only [B]
  omega
end In1404HistoryStrong

open Finset Fin.CommRing
namespace In1404OddProfile

theorem odd_profile_tracks (m l h t : ℕ) (hm : 2 ≤ m)
    (hl : h < l) (bound : l+4 ≤ 2*m+1) (odd : h=2*t+1)
    (P : Fin (2*m+1)→ℕ)
    (profile : ∀ v, P v=if ((h:Fin (2*m+1))-v).val ≤ l then 1 else 2) :
    (∀ j, j < t → P ((2*j:ℕ):Fin (2*m+1))=1 ∧
      P ((2*j+1:ℕ):Fin (2*m+1))=1 ∧ P ((2*j+2:ℕ):Fin (2*m+1))=1) ∧
    P ((2*t:ℕ):Fin (2*m+1))=1 ∧ P ((2*t+1:ℕ):Fin (2*m+1))=1 ∧
    P ((2*t+2:ℕ):Fin (2*m+1))=2 ∧
    P ((h+1:ℕ):Fin (2*m+1))=2 ∧ P ((h+2:ℕ):Fin (2*m+1))=2 ∧
    P ((h+3:ℕ):Fin (2*m+1))=2 := by
  have diff (a : ℕ) (ha : a ≤ h) :
      ((h:Fin (2*m+1))-(a:Fin (2*m+1))).val=h-a := by
    have e : (h:Fin (2*m+1))-(a:Fin (2*m+1))=((h-a:ℕ):Fin (2*m+1)) := by
      rw [Nat.cast_sub ha]
    rw [e,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have above (d : ℕ) (lo : 1 ≤ d) (hi : d ≤ 3) :
      ((h:Fin (2*m+1))-((h+d:ℕ):Fin (2*m+1))).val=2*m+1-d := by
    have e : (h:Fin (2*m+1))-((h+d:ℕ):Fin (2*m+1))=-(d:Fin (2*m+1)) := by
      push_cast; abel
    rw [e,Fin.val_neg]
    have nonzero : (d:Fin (2*m+1))≠0 := by
      intro eq
      have z := congrArg Fin.val eq
      simp only [Fin.val_natCast,Fin.val_zero,Nat.mod_eq_of_lt (by omega : d < 2*m+1)] at z
      omega
    rw [if_neg nonzero,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have high (d : ℕ) (lo : 1 ≤ d) (hi : d ≤ 3) : P ((h+d:ℕ):Fin (2*m+1))=2 := by
    rw [profile,above d lo hi]
    simp only [if_neg (by omega : ¬ 2*m+1-d ≤ l)]
  constructor
  · intro j hj
    rw [profile,profile,profile,diff _ (by omega),diff _ (by omega),diff _ (by omega)]
    have h0 : h-2*j ≤ l := le_trans (Nat.sub_le _ _) (Nat.le_of_lt hl)
    have h1 : h-(2*j+1) ≤ l := le_trans (Nat.sub_le _ _) (Nat.le_of_lt hl)
    have h2 : h-(2*j+2) ≤ l := le_trans (Nat.sub_le _ _) (Nat.le_of_lt hl)
    simp only [if_pos h0,if_pos h1,if_pos h2, and_self]
  · have p0 : P ((2*t:ℕ):Fin (2*m+1))=1 := by
      rw [profile,diff _ (by omega)]
      simp only [if_pos (by omega : h-2*t ≤ l)]
    have p1 : P ((2*t+1:ℕ):Fin (2*m+1))=1 := by
      rw [profile,diff _ (by omega)]
      simp only [if_pos (by omega : h-(2*t+1) ≤ l)]
    have p2 : P ((2*t+2:ℕ):Fin (2*m+1))=2 := by
      convert high 1 (by omega) (by omega) using 1 <;> congr 2 <;> omega
    exact ⟨p0,p1,p2,high 1 (by omega) (by omega),high 2 (by omega) (by omega),high 3 (by omega) (by omega)⟩
end In1404OddProfile

open SimpleGraph Finset Fin.CommRing TokenCycleBalanced In1404HistoryStrong

theorem odd_profile_checkpoint (m k l h t b D : ℕ) (hm : 2 ≤ m)
    (hl : h < l) (bound : l+4 ≤ 2*m+1) (odd : h=2*t+1)
    (tb : t+1 ≤ b) (bD : b ≤ D) (bm : b ≤ m)
    (x y : {g : Fin k→Fin (2*m+1) // ∀ v, (univ.filter fun i => g i=v).card ≤ 2})
    (vac : k < (2*m+1)*2) (A : Finset (Fin k)) (e f : Fin k) (ea : e∈A) (fa : f∈A)
    (e1 : x.val e=1) (f0 : x.val f=0)
    (r : Fin k→ℕ) (age : ∀ i∈A, r i+b ≤ m)
    (ord : ∀ i∈A, ∀ j∈A, x.val i ≠ x.val j → r j ≤ r i+(x.val j-x.val i).val)
    (pos : ∀ i∈A, y.val i=x.val i+((m-r i:ℕ):Fin (2*m+1)))
    (neg : ∀ i∉A, y.val i=x.val i-(D:Fin (2*m+1)))
    (bal : ∀ v, pop A x.val v ≤ 2 ∧ 2 ≤ pop A x.val v+pop A x.val (v+1))
    (cross : ∀ v, pop A x.val (v+1)+pop (univ \ A) x.val v ≤ 2)
    (pk : ∀ v, pop (univ \ A) x.val v < 2)
    (profile : ∀ v, pop A x.val v=if ((h:Fin (2*m+1))-v).val ≤ l then 1 else 2) :
    ∃ (R₁ : In1404HistoryStrong.PrefixResult y A 2 b D t x r {e,f} m)
      (R₂ : In1404HistoryStrong.PrefixResult y A 2 (b-t) (D-t) 1 R₁.z R₁.r' {f} m),
      R₂.z.val e=R₂.z.val f := by
  classical
  let P := pop A x.val
  have arithmetic := In1404OddProfile.odd_profile_tracks m l h t hm hl bound odd P profile
  have track : ({e,f}:Finset (Fin k))⊆A := by
    intro i hi; simp only [mem_insert,mem_singleton] at hi; rcases hi with rfl|rfl <;> assumption
  have moving (i : Fin k) (hi : i∈({e,f}:Finset (Fin k))) (j : ℕ) (hj : j<t) :
      P (x.val i+((2*j:ℕ):Fin (2*m+1)))=1 ∧
      2-P (x.val i+((2*j+1:ℕ):Fin (2*m+1)))=1 := by
    have v := arithmetic.1 j hj
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · rw [e1]
      constructor
      · convert v.2.1 using 1 <;> push_cast <;> congr 1 <;> ring
      · have eq : (1:Fin (2*m+1))+((2*j+1:ℕ):Fin (2*m+1))=((2*j+2:ℕ):Fin (2*m+1)) := by push_cast; ring
        rw [eq,v.2.2]
    · rw [f0]
      constructor
      · simpa using v.1
      · have q := v.2.1
        push_cast at q
        push_cast
        simp only [zero_add]
        rw [q]
  obtain ⟨R₁⟩ := In1404HistoryStrong.balanced_prefix (by omega) vac (m:=m) (by omega)
    y A 2 t {e,f} track b D (by omega) bD x r age ord pos neg bal cross pk moving
  have em : e∈({e,f}:Finset (Fin k)) := by simp
  have fm : f∈({e,f}:Finset (Fin k)) := by simp
  have adj : R₁.z.val e=R₁.z.val f+1 := by
    rw [R₁.markedPos e em,R₁.markedPos f fm,e1,f0]
    abel
  have oneF : pop A R₁.z.val (R₁.z.val f)=1 := by
    rw [R₁.shiftP,R₁.markedPos f fm,f0]
    change P (0+(t:Fin (2*m+1))+(t:Fin (2*m+1)))=1
    convert arithmetic.2.1 using 1 <;> push_cast <;> congr 1 <;> ring
  have oneE : pop A R₁.z.val (R₁.z.val e)=1 := by
    rw [R₁.shiftP,R₁.markedPos e em,e1]
    change P (1+(t:Fin (2*m+1))+(t:Fin (2*m+1)))=1
    convert arithmetic.2.2.1 using 1 <;> push_cast <;> congr 1 <;> ring
  have twoE : pop A R₁.z.val (R₁.z.val e+1)=2 := by
    rw [R₁.shiftP,R₁.markedPos e em,e1]
    change P (1+(t:Fin (2*m+1))+1+(t:Fin (2*m+1)))=2
    convert arithmetic.2.2.2.1 using 1 <;> push_cast <;> congr 1 <;> ring
  have moveF (i : Fin k) (hi : i∈({f}:Finset (Fin k))) (j : ℕ) (hj : j<1) :
      pop A R₁.z.val (R₁.z.val i+((2*j:ℕ):Fin (2*m+1)))=1 ∧
      2-pop A R₁.z.val (R₁.z.val i+((2*j+1:ℕ):Fin (2*m+1)))=1 := by
    have ie : i=f := mem_singleton.mp hi
    subst i
    have j0 : j=0 := by omega
    subst j
    simp only [Nat.mul_zero,Nat.cast_zero,add_zero,zero_add,Nat.cast_one]
    rw [oneF,←adj,oneE]
    decide
  obtain ⟨R₂⟩ := In1404HistoryStrong.balanced_prefix (by omega) vac (m:=m) (by omega)
    y A 2 1 {f} (by simpa using fa) (b-t) (D-t) (by omega) (by omega)
    R₁.z R₁.r' R₁.age R₁.ord R₁.pos R₁.neg R₁.bal R₁.cross R₁.pk moveF
  have noDemand : 2-pop A R₁.z.val (R₁.z.val e+1)=0 := by rw [twoE]
  exact ⟨R₁,R₂,In1404HistoryStrong.one_round_marked_meeting y A 2 (b-t) (D-t)
    R₁.z R₁.r' e f ea adj noDemand R₂⟩

open Finset Fin.CommRing

theorem cyclic_three_full_sites_force_nonselection (m L : ℕ) (hm : 1 ≤ m)
    (P : Fin (2*m+1)→ℕ) (a u : Fin (2*m+1))
    (h0 : L ≤ P (a+1)) (h1 : L ≤ P (a+2)) (h2 : L ≤ P (a+3)) :
    ¬ (∀ j, j < m → 0 < L-P (u+((2*j+1:ℕ):Fin (2*m+1)))) := by
  intro needs
  let x : ℕ→Fin (2*m+1) := fun t => u+(t:Fin (2*m+1))
  let advance : ℕ→Bool := fun _ => true
  have move : ∀ t, t < m → advance t=true → x (t+1)=x t+1 := by
    intro t _ _
    simp [x,Nat.cast_succ,add_assoc]
  have gap : ∀ t, t < m → advance t=true →
      x t+(t:Fin (2*m+1))≠a ∧ x t+(t:Fin (2*m+1))≠a+1 ∧
      x t+(t:Fin (2*m+1))≠a+2 := by
    intro t ht _
    have pos := needs t ht
    have eqw : (x t+(t:Fin (2*m+1)))+1=u+((2*t+1:ℕ):Fin (2*m+1)) := by
      simp only [x]
      push_cast
      ring
    refine ⟨?_,?_,?_⟩
    · intro e
      have h : P ((x t+(t:Fin (2*m+1)))+1)=P (a+1) := congrArg P (congrArg (·+1) e)
      rw [eqw] at h
      omega
    · intro e
      have h : P ((x t+(t:Fin (2*m+1)))+1)=P (a+2) := by rw [e]; congr 1 <;> ring
      rw [eqw] at h
      omega
    · intro e
      have h : P ((x t+(t:Fin (2*m+1)))+1)=P (a+3) := by rw [e]; congr 1 <;> ring
      rw [eqw] at h
      omega
  obtain ⟨j,hj,bad⟩ := cyclic_rotating_three_site_gap_forces_wait m hm a x advance move gap
  simp [advance] at bad

theorem cyclic_three_site_history_final_safe (m L : ℕ) (hm : 1 ≤ m)
    (P : Fin (2*m+1)→ℕ) (a u : Fin (2*m+1))
    (h0 : L ≤ P (a+1)) (h1 : L ≤ P (a+2)) (h2 : L ≤ P (a+3))
    (start finish : ℕ) (startSmall : start ≤ 1) (finishBound : finish ≤ m)
    (upper : finish ≤ start+(m-1))
    (prior : finish=start+(m-1) → ∀ j, j < m-1 →
      0 < L-P (u+((2*j+1:ℕ):Fin (2*m+1))))
    (last : finish=m → 0 < L-P (u+((2*(m-1)+1:ℕ):Fin (2*m+1)))) :
    finish < m := by
  by_contra! bad
  have fin : finish=m := by omega
  have begin : start=1 := by omega
  have full : finish=start+(m-1) := by omega
  apply cyclic_three_full_sites_force_nonselection m L hm P a u h0 h1 h2
  intro j hj
  by_cases before : j < m-1
  · exact prior full j before
  · have eq : j=m-1 := by omega
    subst j
    exact last fin

open SimpleGraph Finset Fin.CommRing TokenCycleBalanced In1404HistoryStrong

theorem in1404_last_selected_safe (m k L : ℕ) (hm : 2 ≤ m)
    (x y : {g : Fin k→Fin (2*m+1) // ∀ v, (univ.filter fun i => g i=v).card ≤ 2})
    (A : Finset (Fin k)) (r : Fin k→ℕ) (a : Fin (2*m+1))
    (initialSmall : ∀ i∈A, r i ≤ 1)
    (h0 : L ≤ pop A x.val (a+1)) (h1 : L ≤ pop A x.val (a+2))
    (h2 : L ≤ pop A x.val (a+3))
    (R : In1404HistoryStrong.PrefixResult y A L (m-1) m (m-1) x r ∅ m)
    (F : Finset (Fin k)) (sub : F⊆A)
    (counts : ∀ v, pop F R.z.val v=L-pop A R.z.val (v+1)) :
    ∀ i∈F, R.r' i < m := by
  intro i hi
  have ia : i∈A := sub hi
  have age := R.age i ia
  have finishBound : R.r' i ≤ m := by simpa using age
  have upper := R.upper i ia
  have prior := R.needs i ia
  have last (fin : R.r' i=m) :
      0 < L-pop A x.val (x.val i+((2*(m-1)+1:ℕ):Fin (2*m+1))) := by
    have full : R.r' i=r i+(m-1) := by have small := initialSmall i ia; omega
    have positive : 0 < pop F R.z.val (R.z.val i) :=
      Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
    have eq := counts (R.z.val i)
    rw [eq] at positive
    rw [R.shiftP,R.fullPos i ia full] at positive
    convert positive using 1 <;> push_cast <;> congr 2 <;> ring
  exact cyclic_three_site_history_final_safe m L (by omega) (pop A x.val) a (x.val i)
    h0 h1 h2 (r i) (R.r' i) (initialSmall i ia) finishBound upper prior last

theorem in1404_last_selected_safe_general (m k L T : ℕ) (hm : 2 ≤ m) (hT : T=m-1)
    (x y : {g : Fin k→Fin (2*m+1) // ∀ v, (univ.filter fun i => g i=v).card ≤ 2})
    (A : Finset (Fin k)) (r : Fin k→ℕ) (a : Fin (2*m+1))
    (initialSmall : ∀ i∈A, r i ≤ 1)
    (h0 : L ≤ pop A x.val (a+1)) (h1 : L ≤ pop A x.val (a+2))
    (h2 : L ≤ pop A x.val (a+3))
    (R : In1404HistoryStrong.PrefixResult y A L (m-1) m T x r ∅ m)
    (F : Finset (Fin k)) (sub : F⊆A)
    (counts : ∀ v, pop F R.z.val v=L-pop A R.z.val (v+1)) :
    ∀ i∈F, R.r' i < m := by
  subst T
  exact in1404_last_selected_safe m k L hm x y A r a initialSmall h0 h1 h2 R F sub counts

set_option maxHeartbeats 1000000 in
theorem in1404_odd_interior_meeting_constructive (m k l h : ℕ) (hm : 2 ≤ m)
    (hl : h < l) (bound : l+2 ≤ 2*m+1) (odd_h : h % 2 = 1) (gap : l+4 ≤ 2*m+1)
    (x y : {g : Fin k→Fin (2*m+1) // ∀ v, (univ.filter fun i => g i=v).card ≤ 2})
    (vac : k+1=(2*m+1)*2)
    (A : Finset (Fin k)) (e f : Fin k) (ea : e∈A) (fa : f∈A)
    (e0 : x.val e=0) (f0 : x.val f= -1)
    (pos : ∀ i∈A, y.val i=x.val i+(m:Fin (2*m+1)))
    (neg : ∀ i∉A, y.val i=x.val i-(m:Fin (2*m+1)))
    (profile : ∀ v, (A.filter fun i => x.val i=v).card=
      if ((h:Fin (2*m+1))-v).val ≤ l then 1 else 2) :
    ∃ (z : {g : Fin k→Fin (2*m+1) // ∀ v, (univ.filter fun i => g i=v).card ≤ 2})
      (p : (supertoken_graph (cycleGraph (2*m+1)) k 2).Walk x z)
      (q : (supertoken_graph (cycleGraph (2*m+1)) k 2).Walk z y),
      z.val e=z.val f ∧ p.length+q.length=k*m := by
  classical
  let P := TokenCycleBalanced.pop A x.val
  let B := univ \ A
  let S : Finset (Fin k) := {e,f}
  have track : S⊆A := by intro i hi; simp only [S,mem_insert,mem_singleton] at hi; rcases hi with rfl|rfl <;> assumption
  have pbound (v : Fin (2*m+1)) : 1 ≤ P v ∧ P v ≤ 2 := by
    change 1 ≤ (A.filter fun i => x.val i=v).card ∧ (A.filter fun i => x.val i=v).card ≤ 2
    rw [profile v]
    split <;> omega
  have bal : ∀ v, P v ≤ 2 ∧ 2 ≤ P v+P (v+1) := by
    intro v; have a := pbound v; have b := pbound (v+1); omega
  have pk : ∀ v, TokenCycleBalanced.pop B x.val v < 2 := by
    intro v
    have eq := TokenCycleBalanced.splitPop univ A (subset_univ A) x.val v
    have cap := x.property v
    have low := (pbound v).1
    change P v+TokenCycleBalanced.pop B x.val v=TokenCycleBalanced.pop univ x.val v at eq
    change TokenCycleBalanced.pop univ x.val v ≤ 2 at cap
    omega
  have cross : ∀ v, P (v+1)+TokenCycleBalanced.pop B x.val v ≤ 2 := by
    intro v
    obtain ⟨a,b⟩ := TokenCycleBalanced.counts_at_goal x y A pos neg v
    have eq := TokenCycleBalanced.splitPop univ A (subset_univ A) y.val (v+(m:Fin (2*m+1))+1)
    have cap := y.property (v+(m:Fin (2*m+1))+1)
    rw [a,b] at eq
    change P (v+1)+TokenCycleBalanced.pop B x.val v=TokenCycleBalanced.pop univ y.val _ at eq
    change TokenCycleBalanced.pop univ y.val _ ≤ 2 at cap
    omega
  let n := 2*m+1
  have t_ex : ∃ t, h=2*t+1 := ⟨h/2,by omega⟩
  obtain ⟨t,ht⟩ := t_ex
  have tb : t+1 ≤ m-1 := by omega
  have one0 : P 0=1 := by
    change (A.filter fun i => x.val i=0).card=1
    rw [profile]
    have e : ((h:Fin (2*m+1))-0).val=h := by
      simp [Fin.val_natCast,Nat.mod_eq_of_lt (by omega : h < 2*m+1)]
    rw [e]
    simp [show h ≤ l by omega]
  have onePrev : P (-1)=1 := by
    change (A.filter fun i => x.val i= -1).card=1
    rw [profile]
    have e : (h:Fin (2*m+1))-(-1)=((h+1:ℕ):Fin (2*m+1)) := by
      push_cast; abel
    rw [e,Fin.val_natCast,Nat.mod_eq_of_lt (by omega : h+1 < 2*m+1)]
    simp [show h+1 ≤ l by omega]
  obtain ⟨F,z,p,sub,cnt,zeq,counts,ord,plen⟩ :=
    In1404HistoryStrong.rotate_one_per_site (by omega) (by omega) (m:=m) (by omega) (by omega)
      x A (fun v => (pbound v).1)
  have selected (i : Fin k) (ia : i∈A) (one : P (x.val i)=1) : i∈F := by
    have count : (F.filter fun j => x.val j=x.val i).card=1 := cnt (x.val i)
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (by omega : 0 < (F.filter fun j => x.val j=x.val i).card)
    have ja : j∈A := sub (Finset.mem_filter.mp hj).1
    have ji : j∈A.filter (fun q => x.val q=x.val i) := Finset.mem_filter.mpr ⟨ja,(Finset.mem_filter.mp hj).2⟩
    have ii : i∈A.filter (fun q => x.val q=x.val i) := Finset.mem_filter.mpr ⟨ia,rfl⟩
    obtain ⟨u,hu⟩ := Finset.card_eq_one.mp one
    rw [hu] at ji ii
    have eq : j=i := (Finset.mem_singleton.mp ji).trans (Finset.mem_singleton.mp ii).symm
    simpa [eq] using (Finset.mem_filter.mp hj).1
  have es : e∈F := selected e ea (by rw [e0]; exact one0)
  have fs : f∈F := selected f fa (by rw [f0]; exact onePrev)
  let r : Fin k→ℕ := fun i => if i∈F then 1 else 0
  have small : ∀ i∈A, r i ≤ 1 := by intro i hi; dsimp [r]; split <;> omega
  have age : ∀ i∈A, r i+(m-1) ≤ m := by intro i hi; have := small i hi; omega
  have e1 : z.val e=1 := by rw [zeq]; simp [TokenCycleBalanced.mv,es,e0]
  have f0' : z.val f=0 := by rw [zeq]; simp [TokenCycleBalanced.mv,fs,f0]
  have pos' : ∀ i∈A, y.val i=z.val i+((m-r i:ℕ):Fin (2*m+1)) := by
    intro i ia
    rw [pos i ia,zeq]
    by_cases fi : i∈F
    · have ar : m-1+1=m := by omega
      simp only [TokenCycleBalanced.mv,fi,if_true,r]
      have eq : (((m-1:ℕ):Fin (2*m+1)))+1=(m:Fin (2*m+1)) := by
        calc
          (((m-1:ℕ):Fin (2*m+1)))+1 = ((m-1+1:ℕ):Fin (2*m+1)) := by push_cast; ring
          _ = (m:Fin (2*m+1)) := congrArg (fun a : ℕ => (a:Fin (2*m+1))) ar
      rw [←eq]
      abel
    · simp [TokenCycleBalanced.mv,fi,r]
  have neg' : ∀ i∉A, y.val i=z.val i-(m:Fin (2*m+1)) := by
    intro i ni
    have nf : i∉F := fun q => ni (sub q)
    rw [neg i ni,zeq]
    simp [TokenCycleBalanced.mv,nf]
  have profile' : ∀ v, pop A z.val v=if ((h:Fin (2*m+1))-v).val ≤ l then 1 else 2 := by
    intro v; rw [(counts v).1]; exact profile v
  have bal' : ∀ v, pop A z.val v ≤ 2 ∧ 2 ≤ pop A z.val v+pop A z.val (v+1) := by
    intro v; rw [(counts v).1,(counts (v+1)).1]; exact bal v
  have cross' : ∀ v, pop A z.val (v+1)+pop B z.val v ≤ 2 := by
    intro v; rw [(counts (v+1)).1,(counts v).2]; exact cross v
  have pk' : ∀ v, pop B z.val v < 2 := by intro v; rw [(counts v).2]; exact pk v
  obtain ⟨R₁,R₂,meet⟩ := odd_profile_checkpoint m k l h t (m-1) m hm hl gap ht
    tb (by omega) (by omega) z y (by omega) A e f ea fa e1 f0' r age ord pos' neg' bal' cross' pk' profile'
  obtain ⟨R₁₂,z₁₂,r₁₂⟩ := In1404HistoryStrong.compose_prefix y A 2 (m-1) m t 1 z r {e,f} {f}
    R₁ R₂ (by omega)
  have meet₁₂ : R₁₂.z.val e=R₁₂.z.val f := by rw [z₁₂]; exact meet
  let u := (m-1)-(t+1)
  have tu : t+1+u=m-1 := by dsimp [u]; omega
  obtain ⟨R₃⟩ := In1404HistoryStrong.balanced_prefix (by omega) (by omega) (m:=m) (by omega)
    y A 2 u ∅ (by simp) ((m-1)-(t+1)) (m-(t+1)) (by dsimp [u]; exact le_rfl) (by omega)
    R₁₂.z R₁₂.r' R₁₂.age R₁₂.ord R₁₂.pos R₁₂.neg R₁₂.bal R₁₂.cross R₁₂.pk (by simp)
  obtain ⟨R,rz,rr⟩ := In1404HistoryStrong.compose_prefix y A 2 (m-1) m (t+1) u z r ∅ ∅
    R₁₂ R₃ (by omega)
  have arith := In1404OddProfile.odd_profile_tracks m l h t hm hl gap ht (pop A z.val) profile'
  have h0 : 2 ≤ pop A z.val ((h:Fin (2*m+1))+1) := by
    have hp := arith.2.2.2.2.1
    push_cast at hp
    omega
  have h1 : 2 ≤ pop A z.val ((h:Fin (2*m+1))+2) := by
    have hp := arith.2.2.2.2.2.1
    push_cast at hp
    omega
  have h2 : 2 ≤ pop A z.val ((h:Fin (2*m+1))+3) := by
    have hp := arith.2.2.2.2.2.2
    push_cast at hp
    omega
  have safe : ∀ F' : Finset (Fin k), F'⊆A →
      (∀ v, pop F' R₃.z.val v=2-pop A R₃.z.val (v+1)) → ∀ i∈F', R₃.r' i < m := by
    intro F' sub' counts' i hi
    have subcounts : ∀ v, pop F' R.z.val v=2-pop A R.z.val (v+1) := by
      rw [rz]; exact counts'
    have result := in1404_last_selected_safe_general m k 2 (t+1+u) hm tu z y A r
      (h:Fin (2*m+1)) small h0 h1 h2 R F' sub' subcounts i hi
    simpa only [rr] using result
  have age₃ : ∀ i∈A, R₃.r' i ≤ m := by
    intro i ia
    have h := R₃.age i ia
    have zero : ((m-1)-(t+1))-u=0 := by dsimp [u]; omega
    simpa [zero] using h
  have neg₃ : ∀ i∉A, y.val i=R₃.z.val i-1 := by
    intro i ni
    have h := R₃.neg i ni
    have one : (m-(t+1))-u=1 := by dsimp [u]; omega
    simpa [one] using h
  obtain ⟨q,qcost⟩ := In1404HistoryStrong.final_sweep_when_safe (by omega) (by omega) (m:=m)
    (by omega) y A 2 R₃.z R₃.r' age₃ R₃.ord R₃.pos neg₃ R₃.bal R₃.cross R₃.pk safe
  refine ⟨R₁₂.z,p.append R₁₂.path,R₃.path.append q,meet₁₂,?_⟩
  have cardF : F.card=2*m+1 := by
    calc
      F.card = ∑ v, pop F x.val v := (TokenCycleLayers.sumPop F x.val).symm
      _ = ∑ _ : Fin (2*m+1), (1:ℕ) := Finset.sum_congr rfl (fun v _ => cnt v)
      _ = 2*m+1 := by simp
  have sumr : (∑ i∈A, r i)=F.card := by
    simp [r,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr sub]
  have remr : In1404HistoryStrong.rem A m r+F.card=m*A.card := by
    unfold In1404HistoryStrong.rem
    rw [←sumr,←sum_add_distrib]
    have each (i : Fin k) (ia : i∈A) : (m-r i)+r i=m := by have := small i ia; omega
    rw [sum_congr rfl each]
    simp [Nat.mul_comm]
  have sizes := card_sdiff_add_card_eq_card (subset_univ A)
  simp only [card_univ,Fintype.card_fin] at sizes
  have mult := congrArg (fun z : ℕ => z*m) sizes
  simp only [Nat.add_mul] at mult
  have c₁₂ := R₁₂.cost
  have c₃ := R₃.cost
  have d₁ : m-(t+1)-u=1 := by dsimp [u]; omega
  rw [d₁] at c₃
  simp only [one_mul] at c₃
  rw [Walk.length_append,Walk.length_append,plen,qcost]
  rw [cardF] at remr
  nlinarith

theorem supertoken_cycle_odd_offset_interior_meeting (m k l h : ℕ) (hm : 2 ≤ m)
    (hl : h < l) (bound : l+2 ≤ 2*m+1) (odd_h : h % 2 = 1) (odd_rev : (l-1-h) % 2 = 1) (gap : l+4 ≤ 2*m+1)
    (x y : {g : Fin k→Fin (2*m+1) // ∀ v, (univ.filter fun i => g i=v).card ≤ 2})
    (vac : k+1=(2*m+1)*2)
    (A : Finset (Fin k)) (e f : Fin k) (ea : e∈A) (fa : f∈A)
    (e0 : x.val e=0) (f0 : x.val f= -1)
    (pos : ∀ i∈A, y.val i=x.val i+(m:Fin (2*m+1)))
    (neg : ∀ i∉A, y.val i=x.val i-(m:Fin (2*m+1)))
    (profile : ∀ v, (A.filter fun i => x.val i=v).card=
      if ((h:Fin (2*m+1))-v).val ≤ l then 1 else 2) :
    ∃ (z : {g : Fin k→Fin (2*m+1) // ∀ v, (univ.filter fun i => g i=v).card ≤ 2})
      (p : (supertoken_graph (cycleGraph (2*m+1)) k 2).Walk x z)
      (q : (supertoken_graph (cycleGraph (2*m+1)) k 2).Walk z y),
      z.val e=z.val f ∧ p.length+q.length=k*m := by
  exact in1404_odd_interior_meeting_constructive m k l h hm hl bound odd_h gap x y vac A e f ea fa e0 f0 pos neg profile
