import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting
import AFTD.Kb.Tcs.SupertokenCycleClockwiseCompletionWithParkedLabels
import AFTD.Kb.Tcs.SupertokenGraphSimultaneousCyclicUnitShift
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# supertoken_cycle_even_offset_meeting

Topic: graphs   Node: 3d9a457a8357

Provenance: helper lemma. Even-offset collision-profile step for Conjecture 4.5 in arXiv:2611.06275.

For a capacity-two odd cycle with one vacancy and the stated clockwise interval profile, if the normalized hole offset is even then the two specified adjacent clockwise labels meet on a walk of length exactly km between the antipodal endpoints.
-/

open SimpleGraph Finset Fin.CommRing TokenCycleBalanced
namespace In1404Prefix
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


structure PrefixResult (y : C n k s) (A : Finset (Fin k)) (L b t : ℕ)
    (x : C n k s) (r : Fin k→ℕ) (S : Finset (Fin k)) (m : ℕ) where
  z : C n k s
  r' : Fin k→ℕ
  path : (supertoken_graph (cycleGraph n) k s).Walk x z
  age : ∀ i∈A, r' i+(b-t) ≤ m
  ord : order A z.val r'
  pos : ∀ i∈A, y.val i=z.val i+((m-r' i:ℕ):Fin n)
  neg : ∀ i∉A, y.val i=z.val i-((b-t:ℕ):Fin n)
  bal : ∀ v, pop A z.val v ≤ L ∧ L ≤ pop A z.val v+pop A z.val (v+1)
  cross : ∀ v, pop A z.val (v+1)+pop (univ \ A) z.val v ≤ s
  pk : ∀ v, pop (univ \ A) z.val v < s
  shiftP : ∀ v, pop A z.val v=pop A x.val (v+(t:Fin n))
  shiftQ : ∀ v, pop (univ \ A) z.val v=pop (univ \ A) x.val (v+(t:Fin n))
  markedPos : ∀ i∈S, z.val i=x.val i+(t:Fin n)
  markedAge : ∀ i∈S, r' i=r i+t
  cost : path.length+(b-t)*(univ \ A).card+rem A m r'=b*(univ \ A).card+rem A m r

set_option maxHeartbeats 1000000 in
theorem balanced_prefix (hn : 2 ≤ n) (hk : k < n*s) {m : ℕ} (hm : m < n)
    (y : C n k s) (A : Finset (Fin k)) (L : ℕ) (t : ℕ)
    (S : Finset (Fin k)) (track : S⊆A) (b : ℕ) (enough : t ≤ b)
    (x : C n k s) (r : Fin k→ℕ) (age : ∀ i∈A, r i+b ≤ m)
    (ord : order A x.val r)
    (pos : ∀ i∈A, y.val i=x.val i+((m-r i:ℕ):Fin n))
    (neg : ∀ i∉A, y.val i=x.val i-(b:Fin n))
    (bal : ∀ v, pop A x.val v ≤ L ∧ L ≤ pop A x.val v+pop A x.val (v+1))
    (cross : ∀ v, pop A x.val (v+1)+pop (univ \ A) x.val v ≤ s)
    (pk : ∀ v, pop (univ \ A) x.val v < s)
    (moving : ∀ i∈S, ∀ j<t,
      pop A x.val (x.val i+((2*j:ℕ):Fin n))=1 ∧
      L-pop A x.val (x.val i+((2*j+1:ℕ):Fin n))=1) :
    Nonempty (PrefixResult y A L b t x r S m) := by
  classical
  induction t generalizing b x r with
  | zero =>
    refine ⟨⟨x,r,Walk.nil,?_,ord,pos,?_,bal,cross,pk,?_,?_,?_,?_,?_⟩⟩
    · simpa using age
    · simpa using neg
    · intro v; simp
    · intro v; simp
    · intro i hi; simp
    · intro i hi; simp
    · simp
  | succ t ih =>
    cases b with
    | zero => omega
    | succ b =>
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
      have negNext : ∀ i∉A, y.val i=mid.val i-(b:Fin n) := by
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
      obtain ⟨res⟩ := ih b (by omega) mid r' ageNext order' posNext negNext
        balNext crossNext pkNext movingNext
      have pluslen : rem A m r=rem A m r'+F.card := by
        have e (i : Fin k) (ia : i∈A) : m-r i=(m-r' i)+(if i∈F then 1 else 0) := by
          have := age i ia
          by_cases h : i∈F <;> simp [r',h] <;> omega
        unfold rem
        rw [sum_congr rfl e,sum_add_distrib]
        simp [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr sub]
      refine ⟨⟨res.z,res.r',w1.append (w2.append res.path),?_,res.ord,res.pos,?_,res.bal,res.cross,res.pk,?_,?_,?_,?_,?_⟩⟩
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
      · have cost := res.cost
        rw [Walk.length_append,Walk.length_append,l1,l2]
        rw [pluslen]
        have subeq : Nat.succ b-Nat.succ t=b-t := by omega
        dsimp only [B]
        simp only [subeq,Nat.succ_mul] at *
        omega

theorem next_phase_meeting (hn : 2 ≤ n) (hk : k < n*s) {m : ℕ} (hm : m < n)
    (y : C n k s) (A : Finset (Fin k)) (L b : ℕ)
    (x : C n k s) (r : Fin k→ℕ) (age : ∀ i∈A, r i+(b+1) ≤ m)
    (ord : order A x.val r)
    (pos : ∀ i∈A, y.val i=x.val i+((m-r i:ℕ):Fin n))
    (neg : ∀ i∉A, y.val i=x.val i-((b+1:ℕ):Fin n))
    (bal : ∀ v, pop A x.val v ≤ L ∧ L ≤ pop A x.val v + pop A x.val (v+1))
    (cross : ∀ v, pop A x.val (v+1)+pop (univ \ A) x.val v ≤ s)
    (pk : ∀ v, pop (univ \ A) x.val v < s)
    (e f : Fin k) (fa : f∈A) (adj : x.val e=x.val f+1)
    (uniqueF : ∀ j∈A, x.val j=x.val f → j=f)
    (needF : L-pop A x.val (x.val f+1)=1)
    (needE : L-pop A x.val (x.val e+1)=0) :
    ∃ (z : C n k s) (p : (supertoken_graph (cycleGraph n) k s).Walk x z)
      (q : (supertoken_graph (cycleGraph n) k s).Walk z y),
      z.val e=z.val f ∧ p.length+q.length=(b+1)*(univ \ A).card+rem A m r := by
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
  obtain ⟨w3,l3⟩ := route hn hk hm y A L b t r' (by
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
  have fChosen : f ∈ F := by
    have count := cnt (x.val f)
    change (F.filter fun i => x.val i=x.val f).card = L-pop A x.val (x.val f+1) at count
    rw [needF] at count
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (by omega : 0 < (F.filter fun i => x.val i=x.val f).card)
    have ja : j∈A := sub (Finset.mem_filter.mp hj).1
    have eq : j=f := uniqueF j ja (Finset.mem_filter.mp hj).2
    simpa [eq] using (Finset.mem_filter.mp hj).1
  have eNotChosen : e ∉ F := by
    intro ef
    have count := cnt (x.val e)
    change (F.filter fun i => x.val i=x.val e).card = L-pop A x.val (x.val e+1) at count
    rw [needE] at count
    have pos : 0 < (F.filter fun i => x.val i=x.val e).card :=
      Finset.card_pos.mpr ⟨e,Finset.mem_filter.mpr ⟨ef,rfl⟩⟩
    omega
  have met : z.val e=z.val f := by
    change xs e=xs f
    simp [xs,mv,eNotChosen,fChosen,adj]
  refine ⟨z,w1,w2.append w3,met,?_⟩
  rw [l1,Walk.length_append,l2,l3,pluslen,Nat.succ_mul]
  change F.card+(B.card+(b*B.card+rem A m r'))=b*B.card+B.card+(rem A m r'+F.card)
  omega
end In1404Prefix

open Finset Fin.CommRing
namespace In1404Profile

theorem even_profile_tracks (m l h t : ℕ) (hm : 2 ≤ m)
    (hl : h < l) (bound : l+2 ≤ 2*m+1) (even : h=2*t)
    (P : Fin (2*m+1)→ℕ)
    (profile : ∀ v, P v=if ((h:Fin (2*m+1))-v).val ≤ l then 1 else 2) :
    (∀ j<t,
      P ((2*j:ℕ):Fin (2*m+1))=1 ∧ P ((2*j+1:ℕ):Fin (2*m+1))=1 ∧
      P (-1+((2*j:ℕ):Fin (2*m+1)))=1 ∧ P (-1+((2*j+1:ℕ):Fin (2*m+1)))=1) ∧
    P (-1+((2*t:ℕ):Fin (2*m+1)))=1 ∧
    P ((2*t:ℕ):Fin (2*m+1))=1 ∧ P ((2*t+1:ℕ):Fin (2*m+1))=2 := by
  have diff (a : ℕ) (ha : a ≤ h) :
      ((h:Fin (2*m+1))-(a:Fin (2*m+1))).val=h-a := by
    have e : (h:Fin (2*m+1))-(a:Fin (2*m+1))=((h-a:ℕ):Fin (2*m+1)) := by
      rw [Nat.cast_sub ha]
    rw [e,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have diffPrev (a : ℕ) (ha : a ≤ h+1) :
      ((h:Fin (2*m+1))-(-1+(a:Fin (2*m+1)))).val=h+1-a := by
    have e : (h:Fin (2*m+1))-(-1+(a:Fin (2*m+1)))=((h+1-a:ℕ):Fin (2*m+1)) := by
      rw [Nat.cast_sub ha]
      push_cast
      abel
    rw [e,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro j hj
    have a : 2*j ≤ h := by omega
    have b : 2*j+1 ≤ h := by omega
    rw [profile,profile,profile,profile,diff _ a,diff _ b,diffPrev _ (by omega),diffPrev _ (by omega)]
    simp [if_pos (by omega : h-2*j ≤ l),if_pos (by omega : h-(2*j+1) ≤ l),
      if_pos (by omega : h+1-2*j ≤ l),if_pos (by omega : h+1-(2*j+1) ≤ l)] <;> omega
  · have near : ((h:Fin (2*m+1))-((2*t+1:ℕ):Fin (2*m+1))).val=2*m := by
      have e : (h:Fin (2*m+1))-((2*t+1:ℕ):Fin (2*m+1)) = -1 := by
        rw [even]
        push_cast
        abel
      rw [e,Fin.val_neg]
      have one : (1:Fin (2*m+1)) ≠ 0 := by
        intro eq
        have z := congrArg Fin.val eq
        simp [Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < 2*m+1)] at z
      rw [if_neg one]
      simp [Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < 2*m+1)]
    rw [profile,profile,profile,diffPrev _ (by omega),diff _ (by omega),near]
    simp [if_pos (by omega : h+1-2*t ≤ l),if_pos (by omega : h-2*t ≤ l),
      if_neg (by omega : ¬ 2*m ≤ l)] <;> omega
end In1404Profile

open SimpleGraph Finset Fin.CommRing

theorem supertoken_cycle_even_offset_meeting (m k l h t : ℕ) (hm : 2 ≤ m)
    (hl : h < l) (bound : l+2 ≤ 2*m+1) (even : h=2*t)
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
  have tm : t < m := by omega
  have arithmetic := In1404Profile.even_profile_tracks m l h t hm hl bound even P profile
  have moving (i : Fin k) (hi : i∈S) (j : ℕ) (hj : j<t) :
      P (x.val i+((2*j:ℕ):Fin (2*m+1)))=1 ∧
      2-P (x.val i+((2*j+1:ℕ):Fin (2*m+1)))=1 := by
    have a := arithmetic.1 j hj
    simp only [S,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · rw [e0]; simp only [zero_add]; omega
    · rw [f0]; omega
  obtain ⟨res⟩ := In1404Prefix.balanced_prefix (by omega) (by omega) (m:=m) (by omega)
    y A 2 t S track m (by omega) x (fun _ => 0) (by simp) (by
      intro i hi j hj ne; simp) (by simpa using pos) (by simpa using neg) bal cross pk moving
  have em : e∈S := by simp [S]
  have fm : f∈S := by simp [S]
  have adjacent : res.z.val e=res.z.val f+1 := by
    rw [res.markedPos e em,res.markedPos f fm,e0,f0]
    abel
  have oneF : TokenCycleBalanced.pop A res.z.val (res.z.val f)=1 := by
    rw [res.shiftP,res.markedPos f fm,f0]
    change P (-1+(t:Fin (2*m+1))+(t:Fin (2*m+1)))=1
    convert arithmetic.2.1 using 1 <;> push_cast <;> congr 1 <;> ring
  have oneE : TokenCycleBalanced.pop A res.z.val (res.z.val e)=1 := by
    rw [res.shiftP,res.markedPos e em,e0]
    change P (0+(t:Fin (2*m+1))+(t:Fin (2*m+1)))=1
    convert arithmetic.2.2.1 using 1 <;> push_cast <;> congr 1 <;> ring
  have twoE : TokenCycleBalanced.pop A res.z.val (res.z.val e+1)=2 := by
    rw [res.shiftP,res.markedPos e em,e0]
    change P (0+(t:Fin (2*m+1))+1+(t:Fin (2*m+1)))=2
    convert arithmetic.2.2.2 using 1 <;> push_cast <;> congr 1 <;> ring
  have uniqueF (j : Fin k) (ja : j∈A) (same : res.z.val j=res.z.val f) : j=f := by
    have hj : j∈A.filter (fun i => res.z.val i=res.z.val f) := mem_filter.mpr ⟨ja,same⟩
    have hf : f∈A.filter (fun i => res.z.val i=res.z.val f) := mem_filter.mpr ⟨fa,rfl⟩
    obtain ⟨u,hu⟩ := Finset.card_eq_one.mp oneF
    rw [hu] at hj hf
    exact (mem_singleton.mp hj).trans (mem_singleton.mp hf).symm
  let b := m-(t+1)
  have b1 : b+1=m-t := by dsimp [b]; omega
  have needF : 2-TokenCycleBalanced.pop A res.z.val (res.z.val f+1)=1 := by rw [←adjacent,oneE]
  have needE : 2-TokenCycleBalanced.pop A res.z.val (res.z.val e+1)=0 := by rw [twoE]
  have age : ∀ i∈A, res.r' i+(b+1) ≤ m := by rw [b1]; exact res.age
  have neg' : ∀ i∉A, y.val i=res.z.val i-((b+1:ℕ):Fin (2*m+1)) := by rw [b1]; exact res.neg
  obtain ⟨w,p,q,met,cost⟩ := In1404Prefix.next_phase_meeting (by omega) (by omega) (m:=m) (by omega)
    y A 2 b res.z res.r' age res.ord res.pos neg' res.bal res.cross res.pk e f fa adjacent uniqueF needF needE
  refine ⟨w,res.path.append p,q,met,?_⟩
  have hcost := res.cost
  have sets := card_sdiff_add_card_eq_card (subset_univ A)
  simp only [card_univ,Fintype.card_fin] at sets
  have mult := congrArg (fun z : ℕ => z*m) sets
  simp only [Nat.add_mul] at mult
  have rem0 : In1404Prefix.rem A m (fun _ => 0)=m*A.card := by
    simp [In1404Prefix.rem,Nat.mul_comm]
  rw [rem0] at hcost
  rw [Walk.length_append]
  rw [b1] at cost
  nlinarith
