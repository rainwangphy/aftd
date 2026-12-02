import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenCycleClockwiseCompletionWithParkedLabels
import AFTD.Kb.Tcs.SupertokenGraphSimultaneousCyclicUnitShift
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# supertoken_cycle_balanced_antipodal_routing

Topic: graphs   Node: f45fd7bd202a

Provenance: helper lemma. Independent routing argument for odd-cycle Conjecture 4.5 in arXiv:2611.06275 (OP-1169).

On an odd cycle with spare capacity, let every label move to a farthest site and let P(v) be the number oriented clockwise at v. If P(v) ≤ L ≤ P(v)+P(v+1) throughout the cycle and counterclockwise labels fill no site completely, there is a walk of length km.
-/

open SimpleGraph Finset Fin.CommRing
namespace TokenCycleBalanced
variable {n k s : ℕ} [NeZero n]
abbrev C (n k s : ℕ) := {x : Fin k → Fin n // ∀ v, (univ.filter fun i => x i=v).card ≤ s}
abbrev pop (A : Finset (Fin k)) (x : Fin k→Fin n) (v : Fin n) :=
  (A.filter fun i => x i=v).card
abbrev mv (F : Finset (Fin k)) (f : Fin n→Fin n) (x : Fin k→Fin n) (i : Fin k) :=
  if i ∈ F then f (x i) else x i
private abbrev order (A : Finset (Fin k)) (x : Fin k→Fin n) (r : Fin k→ℕ) :=
  ∀ i∈A, ∀ j∈A, x i ≠ x j → r j ≤ r i+(x j-x i).val
theorem splitPop (A F : Finset (Fin k)) (h : F⊆A) (x : Fin k→Fin n) (v : Fin n) :
    pop F x v+pop (A \ F) x v=pop A x v := by
  classical
  rw [←card_union_of_disjoint (show Disjoint (F.filter fun i => x i=v)
      ((A \ F).filter fun i => x i=v) from disjoint_left.mpr fun i hi hj =>
        (mem_sdiff.mp (mem_filter.mp hj).1).2 (mem_filter.mp hi).1)]
  apply congrArg Finset.card
  ext i
  simp only [mem_union,mem_filter,mem_sdiff]
  have sub := @h i
  tauto
private theorem outside (A F : Finset (Fin k)) (dis : Disjoint A F) (f : Fin n→Fin n)
    (x : Fin k→Fin n) (v : Fin n) : pop A (mv F f x) v=pop A x v := by
  apply congrArg Finset.card
  ext i
  by_cases hi : i∈A
  · simp [hi,mv,disjoint_left.mp dis hi]
  · simp [hi]
theorem shifted (A F : Finset (Fin k)) (sub : F⊆A) (f g : Fin n→Fin n)
    (inv : ∀ u v, f u=v ↔ u=g v) (x : Fin k→Fin n) (v : Fin n) :
    pop A (mv F f x) v + pop F x v = pop A x v + pop F x (g v) := by
  have all : pop F (mv F f x) v=pop F x (g v) := by
    apply congrArg Finset.card
    ext i
    by_cases hi : i∈F <;> simp [hi,mv,inv]
  have first := splitPop A F sub (mv F f x) v
  have second := splitPop A F sub x v
  have dis : Disjoint (A \ F) F := disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  rw [outside _ _ dis,all] at first
  omega

private theorem chooseSmall {I : Type*} [DecidableEq I] (S : Finset I) (r : I→ℕ)
    (t : ℕ) (ht : t ≤ S.card) : ∃ T : Finset I, T⊆S ∧ T.card=t ∧
      ∀ i∈T, ∀ j∈S, j∉T → r i ≤ r j := by
  classical
  induction t generalizing S with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ t ih =>
    obtain ⟨i,hi,low⟩ := exists_min_image S r (card_pos.mp (by omega))
    obtain ⟨T,sub,card,small⟩ := ih (S.erase i) (by rw [card_erase_of_mem hi]; omega)
    have ni : i∉T := fun h => (ne_of_mem_erase (sub h)) rfl
    refine ⟨insert i T,insert_subset hi (sub.trans (erase_subset _ _)),by simp [ni,card],?_⟩
    intro a ha j hj nj
    have ji : j≠i := fun h => nj (mem_insert.mpr (Or.inl h))
    rcases mem_insert.mp ha with rfl|ht
    · exact low j hj
    · exact small a ht j (mem_erase.mpr ⟨ji,hj⟩) (fun h => nj (mem_insert_of_mem h))
theorem select (A : Finset (Fin k)) (x : Fin k→Fin n) (r : Fin k→ℕ)
    (a : Fin n→ℕ) (cap : ∀ v, a v ≤ pop A x v) :
    ∃ F : Finset (Fin k), F ⊆ A ∧ (∀ v, pop F x v=a v) ∧
      ∀ i∈F, ∀ j∈A, j∉F → x j=x i → r i ≤ r j := by
  classical
  choose T sub sz small using fun v => chooseSmall (A.filter fun i => x i=v) r (a v) (cap v)
  let F := univ.biUnion T
  have inside {i : Fin k} (hi : i∈F) : i∈T (x i) := by
    obtain ⟨v,_,iv⟩ := mem_biUnion.mp hi
    rwa [(mem_filter.mp (sub v iv)).2]
  have put (v : Fin n) {i : Fin k} (h : i∈T v) : i∈F := mem_biUnion.mpr ⟨v,mem_univ _,h⟩
  refine ⟨F,fun i hi => (mem_filter.mp (sub _ (inside hi))).1,?_,?_⟩
  · intro v
    have eq : F.filter (fun i => x i=v)=T v := by
      ext i
      constructor
      · intro h
        obtain ⟨iF,iv⟩ := mem_filter.mp h
        simpa only [←iv] using inside iF
      · intro h; exact mem_filter.mpr ⟨put v h,(mem_filter.mp (sub v h)).2⟩
    simpa only [pop,eq] using sz v
  · intro i hi j ja nf same
    exact small _ i (inside hi) j (mem_filter.mpr ⟨ja,same⟩) (fun h => nf (put _ h))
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
theorem cycPlus (P : Fin n→Prop) (h : ∀ v, P v→P (v+1)) (ex : ∃ v,P v) (w : Fin n) : P w := by
  obtain ⟨v,hv⟩ := ex
  have run (t : ℕ) : P (v+(t:Fin n)) := by
    induction t with
    | zero => simpa using hv
    | succ t ih => simpa [Nat.cast_succ,add_assoc] using h _ ih
  simpa using run (w-v).val
private theorem cycMinus (P : Fin n→Prop) (h : ∀ v, P v→P (v-1)) (ex : ∃ v,P v) (w : Fin n) : P w := by
  obtain ⟨v,hv⟩ := ex
  have run (t : ℕ) : P (v-(t:Fin n)) := by
    induction t with
    | zero => simpa using hv
    | succ t ih => simpa [Nat.cast_succ,sub_sub] using h _ ih
  simpa using run (v-w).val
private theorem nextAdj (hn : 2 ≤ n) (v : Fin n) : (cycleGraph n).Adj v (v+1) := by
  rw [cycleGraph_adj']
  exact Or.inr (by simp [Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n)])
theorem stepP (hn : 2 ≤ n) (hk : k < n*s) (x z : C n k s) (F : Finset (Fin k))
    (h : z.val=mv F (·+1) x.val) :
    ∃ p : (supertoken_graph (cycleGraph n) k s).Walk x z, p.length=F.card := by
  exact supertoken_graph_simultaneous_cyclic_unit_shift (cycleGraph n) (·+1) (nextAdj hn) cycPlus x z F
    (fun i => congrFun h i) (room hk x)
theorem stepM (hn : 2 ≤ n) (hk : k < n*s) (x z : C n k s) (F : Finset (Fin k))
    (h : z.val=mv F (·-1) x.val) :
    ∃ p : (supertoken_graph (cycleGraph n) k s).Walk x z, p.length=F.card := by
  exact supertoken_graph_simultaneous_cyclic_unit_shift (cycleGraph n) (·-1)
    (fun v => by simpa using (nextAdj hn (v-1)).symm) cycMinus x z F (fun i => congrFun h i) (room hk x)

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

end TokenCycleBalanced
open SimpleGraph Finset Fin.CommRing
namespace TokenCycleBalanced
variable {m k s : ℕ}
theorem oddshift (m : ℕ) : -(m : Fin (2*m+1))=(m : Fin (2*m+1))+1 := by
  have e : (m:Fin (2*m+1))+m+1=0 := by
    have h := Fin.natCast_self (2*m+1)
    push_cast at h
    linear_combination h
  linear_combination -e
theorem counts_at_goal (x y : C (2*m+1) k s) (A : Finset (Fin k))
    (pos : ∀ i∈A, y.val i=x.val i+(m:Fin (2*m+1)))
    (neg : ∀ i∉A, y.val i=x.val i-(m:Fin (2*m+1))) (v : Fin (2*m+1)) :
    pop A y.val (v+(m:Fin (2*m+1))+1)=pop A x.val (v+1) ∧
      pop (univ \ A) y.val (v+(m:Fin (2*m+1))+1)=pop (univ \ A) x.val v := by
  constructor
  · apply congrArg Finset.card
    ext i
    by_cases ia : i∈A
    · have h := pos i ia
      simp only [mem_filter,ia,true_and,h,show v+(m:Fin (2*m+1))+1=v+1+m by abel,add_left_inj]
    · simp [ia]
  · apply congrArg Finset.card
    ext i
    by_cases ia : i∈A
    · simp [ia]
    · have h := neg i ia
      simp [ia,h,sub_eq_add_neg,oddshift,add_assoc]
theorem balanced (hm : 1 ≤ m) (hk : k < (2*m+1)*s) (x y : C (2*m+1) k s)
    (A : Finset (Fin k)) (L : ℕ)
    (pos : ∀ i∈A, y.val i=x.val i+(m:Fin (2*m+1)))
    (neg : ∀ i∉A, y.val i=x.val i-(m:Fin (2*m+1)))
    (bal : ∀ v, pop A x.val v ≤ L ∧ L ≤ pop A x.val v+pop A x.val (v+1))
    (pk : ∀ v, pop (univ \ A) x.val v < s) :
    ∃ p : (supertoken_graph (cycleGraph (2*m+1)) k s).Walk x y, p.length=k*m := by
  have mix (v : Fin (2*m+1)) : pop A x.val (v+1)+pop (univ \ A) x.val v ≤ s := by
    obtain ⟨a,b⟩ := counts_at_goal x y A pos neg v
    rw [←a,←b,splitPop univ A (subset_univ _)]
    exact y.property _
  obtain ⟨p,hp⟩ := route (by omega) hk (m := m) (by omega) y A L m x (fun _ => 0)
    (by simp) (by intro i hi j hj ne; simp) (by simpa using pos) neg bal mix pk
  refine ⟨p,?_⟩
  have h := card_sdiff_add_card_eq_card (subset_univ A)
  simp only [card_univ,Fintype.card_fin] at h
  simp only [rem,Nat.sub_zero,sum_const,nsmul_eq_mul] at hp
  nlinarith
end TokenCycleBalanced
namespace TokenCycleLayers
variable {n k : ℕ} [NeZero n]
theorem sumPop (I : Finset (Fin k)) (x : Fin k→Fin n) :
    ∑ v,TokenCycleBalanced.pop I x v=I.card := by
  classical
  simp only [TokenCycleBalanced.pop,card_filter]
  rw [sum_comm]; simp
theorem transport (I : Finset (Fin k)) (x y : Fin k→Fin n) (a : Fin n)
    (h : ∀ i∈I, y i=x i+a) (v : Fin n) :
    TokenCycleBalanced.pop I y v=TokenCycleBalanced.pop I x (v-a) := by
  classical
  apply congrArg Finset.card; ext i
  by_cases hi : i∈I
  · simp [hi,h i hi,eq_sub_iff_add_eq]
  · simp [hi]
end TokenCycleLayers

theorem supertoken_cycle_balanced_antipodal_routing (m k s L : ℕ) (hm : 1 ≤ m) (hk : k < (2*m+1)*s)
    (x y : {g : Fin k → Fin (2*m+1) // ∀ v, (Finset.univ.filter fun i => g i=v).card ≤ s})
    (A : Finset (Fin k))
    (pos : ∀ i∈A, y.val i=x.val i+Fin.ofNat (2*m+1) m)
    (neg : ∀ i∉A, y.val i=x.val i-Fin.ofNat (2*m+1) m)
    (balance : ∀ v, (A.filter fun i => x.val i=v).card ≤ L ∧
      L ≤ (A.filter fun i => x.val i=v).card+(A.filter fun i => x.val i=v+1).card)
    (parked : ∀ v, ((Finset.univ \ A).filter fun i => x.val i=v).card < s) :
    ∃ p : (supertoken_graph (SimpleGraph.cycleGraph (2*m+1)) k s).Walk x y, p.length=k*m := by
  exact TokenCycleBalanced.balanced hm hk x y A L pos neg balance parked
