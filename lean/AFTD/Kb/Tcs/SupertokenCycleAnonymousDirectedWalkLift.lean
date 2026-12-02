import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.SupertokenCycleClockwiseCompletionWithParkedLabels
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G

/-!
# supertoken_cycle_anonymous_directed_walk_lift

Topic: graphs   Node: fb0ebd8cfbfa

Provenance: helper lemma. Structural step for the bounded-capacity odd-cycle diameter conjecture, arXiv:2611.06275, Conjecture 4.5 (OP-1169).

A legal schedule of clockwise and counterclockwise moves can be reassigned to the prescribed token labels if its directed edge counts agree with their remaining routes and labels in each direction satisfy the stated cyclic ordering condition. The resulting walk has exactly the original schedule length.
-/

open SimpleGraph Finset Fin.CommRing
namespace CycleTrafficLift
variable {n k s M : ℕ} [NeZero n]
private abbrev C (n k s : ℕ) := {f : Fin k → Fin n // ∀ v,(univ.filter fun i => f i=v).card ≤ s}
private abbrev heading (d : Bool) (v : Fin n) := if d then v else -v
private abbrev step (d : Bool) (v : Fin n) := if d then v+1 else v-1
private theorem norm_step (d : Bool) (v : Fin n) : heading d (step d v)=heading d v+1 := by
  cases d <;> simp [heading,step] <;> abel
private theorem norm_inj (d : Bool) : Function.Injective (heading (n:=n) d) := by cases d <;> simp [heading,Function.Injective]
private abbrev upd (x : Fin k→Fin n) (sg : Fin k→Bool) (i : Fin k) :=
  Function.update x i (step (sg i) (x i))
private abbrev pop (sg : Fin k→Bool) (x : Fin k→Fin n) (d : Bool) (v : Fin n) :=
  ∑ j, if sg j=d ∧ x j=v then 1 else 0
private abbrev edge (M : ℕ) (sg : Fin k→Bool) (x : Fin k→Fin n) (r : Fin k→ℕ) (d : Bool) (v : Fin n) :=
  ∑ j, if sg j=d ∧ (heading d v-heading d (x j)).val < M-r j then 1 else 0
private abbrev order (sg : Fin k→Bool) (x : Fin k→Fin n) (r : Fin k→ℕ) :=
  ∀ i j, sg i=sg j → x i≠x j → r j ≤ r i+(heading (sg i) (x j)-heading (sg i) (x i)).val
private theorem sum_swap (a b : Fin k→ℕ) (i : Fin k) (same : ∀ j, j≠i → a j=b j) :
    (∑j,a j)+b i=(∑j,b j)+a i := by
  have e : (∑ j ∈ univ.erase i,a j)=∑ j ∈ univ.erase i,b j :=
    sum_congr rfl fun j hj => same j (ne_of_mem_erase hj)
  rw [←sum_erase_add _ a (mem_univ i),←sum_erase_add _ b (mem_univ i),e]
  omega
private theorem pop_step (sg : Fin k→Bool) (x : Fin k→Fin n) (i : Fin k) (d : Bool) (v : Fin n) :
    pop sg (upd x sg i) d v + (if sg i=d ∧ x i=v then 1 else 0) =
    pop sg x d v + (if sg i=d ∧ step (sg i) (x i)=v then 1 else 0) := by
  let F (z : Fin k→Fin n) (j : Fin k) := if sg j=d ∧ z j=v then 1 else 0
  have e := sum_swap (F (upd x sg i)) (F x) i (fun j h => by simp [F,upd,Function.update_of_ne h])
  simpa only [F,upd,Function.update_self] using e
private theorem pop_eq_load (sg : Fin k→Bool) (x : Fin k→Fin n) (v : Fin n) :
    pop sg x true v + pop sg x false v = (univ.filter fun j => x j=v).card := by
  unfold pop
  rw [←sum_add_distrib,card_filter]
  apply sum_congr rfl
  intro j _
  cases e : sg j <;> by_cases h : x j=v <;> simp [e,h]
private theorem cut_update (hn : 2 ≤ n) (hm : M < n) (sg : Fin k→Bool) (x : Fin k→Fin n)
    (r : Fin k→ℕ) (i : Fin k) (remn : r i < M) (d : Bool) (v : Fin n) :
    edge M sg (upd x sg i) (Function.update r i (r i+1)) d v +
      (if sg i=d ∧ x i=v then 1 else 0) = edge M sg x r d v := by
  let F (z : Fin k→Fin n) (a : Fin k→ℕ) (j : Fin k) :=
    if sg j=d ∧ (heading d v-heading d (z j)).val < M-a j then 1 else 0
  have e := sum_swap (F (upd x sg i) (Function.update r i (r i+1))) (F x r) i
    (fun j h => by simp [F,upd,Function.update_of_ne h])
  change _ + _ = _ at e
  simp only [F,upd,Function.update_self] at e
  unfold edge
  dsimp only [upd]
  by_cases same : sg i=d
  · subst d
    rw [norm_step] at e
    by_cases pos : x i=v
    · subst v
      have h := TokenCycleFIFO.wrapVal hn (heading (sg i) (x i))
      have cut : ¬(heading (sg i) (x i)-(heading (sg i) (x i)+1)).val < M-(r i+1) := by omega
      simp only [true_and,and_self,sub_self,Fin.val_zero,Nat.sub_pos_iff_lt.mpr remn,if_true,cut,if_false] at e ⊢
      omega
    · have ne : heading (sg i) v ≠ heading (sg i) (x i) := fun h => pos ((norm_inj _ h).symm)
      have h := TokenCycleFIFO.minusVal ne
      have iff : ((heading (sg i) v-(heading (sg i) (x i)+1)).val < M-(r i+1)) ↔
          (heading (sg i) v-heading (sg i) (x i)).val < M-r i := by omega
      simp only [true_and,pos,and_false,if_false,add_zero,iff] at e ⊢
      omega
  · simp only [same,false_and,if_false,add_zero] at e ⊢
    exact e
private theorem select (M : ℕ) (sg : Fin k→Bool) (x : Fin k→Fin n) (r : Fin k→ℕ) (d : Bool)
    (v : Fin n) (ord : order sg x r) (atSite : 0 < pop sg x d v) (demand : 0 < edge M sg x r d v) :
    ∃ i, sg i=d ∧ x i=v ∧ r i < M ∧ ∀ j, sg j=d → x j=v → r i ≤ r j := by
  classical
  let S := univ.filter fun j => sg j=d ∧ x j=v
  have live : S.Nonempty := by
    have eq : S.card=pop sg x d v := by simp only [S,card_filter,pop]
    exact card_pos.mp (by omega)
  obtain ⟨i,hi,least⟩ := exists_min_image S r live
  obtain ⟨di,xi⟩ := (mem_filter.mp hi).2
  have ha : ∃ j, sg j=d ∧ (heading d v-heading d (x j)).val < M-r j := by
    by_contra! no
    have e : edge M sg x r d v=0 := by
      apply sum_eq_zero
      intro j _
      by_cases h : sg j=d
      · simp [h,not_lt.mpr (no j h)]
      · simp [h]
    omega
  obtain ⟨j,dj,hj⟩ := ha
  have after_ : ∀ t, sg t=d → x t=v → r i ≤ r t := fun t hd hx => least t (mem_filter.mpr ⟨mem_univ _,hd,hx⟩)
  refine ⟨i,di,xi,?_,after_⟩
  by_cases h : x j=v
  · have := after_ j dj h
    omega
  · have ne : x j≠x i := by rwa [xi]
    have t := ord j i (dj.trans di.symm) ne
    rw [dj,xi] at t
    omega
private theorem ordered_update (hn : 2 ≤ n) (hm : M < n) (A : Finset (Fin k))
    (x : Fin k → Fin n) (r : Fin k → ℕ) (i : Fin k) (hi : i ∈ A)
    (bound : ∀ j ∈ A, r j ≤ M) (ord : (fun (x : Fin k→Fin n) (r : Fin k→ℕ) => ∀ i∈A, ∀ j∈A, x i ≠ x j → r j ≤ r i + (x j-x i).val) x r)
    (first : ∀ j ∈ A, x j = x i → r i ≤ r j) :
    (fun (x : Fin k→Fin n) (r : Fin k→ℕ) => ∀ i∈A, ∀ j∈A, x i ≠ x j → r j ≤ r i + (x j-x i).val) (Function.update x i (x i+1)) (Function.update r i (r i+1)) := by
  intro a ha b hb ne
  by_cases eq : a = i
  · subst a
    have eb : b ≠ i := fun h => ne (h ▸ rfl)
    simp only [Function.update_self,Function.update_of_ne eb] at ne ⊢
    by_cases co : x b = x i
    · rw [co]
      have := TokenCycleFIFO.wrapVal hn (x i)
      have := bound b hb
      omega
    · have := TokenCycleFIFO.minusVal co
      have := ord i hi b hb (Ne.symm co)
      omega
  · simp only [Function.update_of_ne eq] at ne ⊢
    by_cases eb : b = i
    · subst b
      simp only [Function.update_self] at ne ⊢
      by_cases co : x a = x i
      · rw [co,add_sub_cancel_left,TokenCycleFIFO.oneVal hn]
        have := first a ha co
        omega
      · have h : (x i - x a).val + 1 = ((x i + 1) - x a).val := by
          have e := TokenCycleFIFO.minusVal (u := x a) (v := x i+1) ne.symm
          rwa [show (x i+1)-(x a+1)=x i-x a by abel] at e
        have := ord a ha i hi co
        omega
    · simp only [Function.update_of_ne eb] at ne ⊢
      exact ord a ha b hb ne


private theorem invariant (hn : 2 ≤ n) (hm : M < n) (sg : Fin k→Bool) (x : Fin k→Fin n) (r : Fin k→ℕ)
    (i : Fin k) (age : ∀ j,r j ≤ M) (ord : order sg x r)
    (least : ∀ j, sg j=sg i → x j=x i → r i ≤ r j) :
    order sg (upd x sg i) (Function.update r i (r i+1)) := by
  classical
  intro a b same ne
  by_cases ca : sg a=sg i
  · let S := univ.filter fun t => sg t=sg i
    let f (t : Fin k) := heading (sg i) (x t)
    have e : (fun t => heading (sg i) (upd x sg i t)) = Function.update f i (f i+1) := by
      funext t
      by_cases ht : t=i
      · subst t; simp [upd,f,norm_step]
      · simp [upd,f,Function.update_of_ne ht]
    have ordered := ordered_update hn hm S f r i (by simp [S]) (fun j _ => age j) (by
      intro a ha b hb neq
      have da := (mem_filter.mp ha).2
      have db := (mem_filter.mp hb).2
      have t := ord a b (da.trans db.symm) (fun h => neq (by simp [f,h]))
      simpa only [f,da] using t) (fun j hj h => least j (mem_filter.mp hj).2 (norm_inj _ h))
    have db := same.symm.trans ca
    have hne : heading (sg i) (upd x sg i a) ≠ heading (sg i) (upd x sg i b) :=
      fun h => ne (norm_inj _ h)
    have he (t : Fin k) := congrFun e t
    rw [he a,he b] at hne
    have t := ordered a (mem_filter.mpr ⟨mem_univ _,ca⟩) b (mem_filter.mpr ⟨mem_univ _,db⟩) hne
    rw [←he b,←he a] at t
    simpa only [ca] using t
  · have ai : a≠i := fun h => ca (h ▸ rfl)
    have bi : b≠i := fun h => ca (by simpa [h] using same)
    simp only [upd,Function.update_of_ne ai,Function.update_of_ne bi] at ne ⊢
    exact ord a b same ne
private abbrev traffic (sg : Fin k→Bool) (c : ℕ→C n k s) (a : ℕ→Fin k) (N : ℕ) (d : Bool) (v : Fin n) :=
  ∑ t ∈ range N, if sg (a t)=d ∧ (c t).val (a t)=v then 1 else 0
private theorem step_adj (hn : 2 ≤ n) (d : Bool) (v : Fin n) : (cycleGraph n).Adj v (step d v) := by
  have plus (w : Fin n) : (cycleGraph n).Adj w (w+1) := by
    rw [cycleGraph_adj']
    exact Or.inr (by simpa only [add_sub_cancel_left] using TokenCycleFIFO.oneVal hn)
  cases d
  · simpa [step] using (plus (v-1)).symm
  · exact plus v
private theorem go (hn : 2 ≤ n) (hm : M < n) (sg : Fin k→Bool) (y : C n k s)
    (N : ℕ) (c : ℕ→C n k s) (a : ℕ→Fin k) (x : C n k s) (r : Fin k→ℕ)
    (same : ∀ d v, pop sg x.val d v=pop sg (c 0).val d v)
    (move : ∀ t, t < N → (c (t+1)).val=upd (c t).val sg (a t))
    (quotas : ∀ d v,traffic sg c a N d v=edge M sg x.val r d v)
    (age : ∀ i,r i ≤ M) (ord : order sg x.val r)
    (goal : ∀ i,heading (sg i) (y.val i)=heading (sg i) (x.val i)+((M-r i:ℕ):Fin n)) :
    ∃ p : (supertoken_graph (cycleGraph n) k s).Walk x y, p.length=N := by
  classical
  induction N generalizing x r c a with
  | zero =>
    have done (i : Fin k) : M-r i=0 := by
      by_contra h
      have pos : 0 < M-r i := Nat.pos_of_ne_zero h
      have e := quotas (sg i) (x.val i)
      simp only [traffic,range_zero,sum_empty] at e
      let F (j : Fin k) := if sg j=sg i ∧ (heading (sg i) (x.val i)-heading (sg i) (x.val j)).val < M-r j then 1 else 0
      have one : F i=1 := by simp [F,pos]
      have le := single_le_sum (f:=F) (fun j _ => Nat.zero_le _) (mem_univ i)
      change 0 = ∑ j,F j at e
      omega
    have eq : x=y := Subtype.ext (funext fun i => norm_inj (sg i) (by simpa [done] using (goal i).symm))
    subst y
    exact ⟨.nil,rfl⟩
  | succ N ih =>
    let d := sg (a 0)
    let v := (c 0).val (a 0)
    let c1 (t : ℕ) := c (t+1)
    let a1 (t : ℕ) := a (t+1)
    have split (b : Bool) (w : Fin n) : traffic sg c a (N+1) b w =
        traffic sg c1 a1 N b w + (if d=b ∧ v=w then 1 else 0) := by
      unfold traffic
      rw [sum_range_succ']
    have avail : 0 < pop sg x.val d v := by
      rw [same]
      let F (j : Fin k) := if sg j=d ∧ (c 0).val j=v then 1 else 0
      have h : F (a 0)=1 := by simp [F,d,v]
      have le := single_le_sum (f:=F) (fun _ _ => Nat.zero_le _) (mem_univ (a 0))
      change 0 < ∑j,F j
      omega
    have demand : 0 < edge M sg x.val r d v := by
      rw [←quotas,split]
      simp
    obtain ⟨i,di,vi,ri,least⟩ := select M sg x.val r d v ord avail demand
    have h0 := move 0 (by omega)
    have pop1 (b : Bool) (w : Fin n) : pop sg (upd x.val sg i) b w=pop sg (c1 0).val b w := by
      have e := pop_step sg x.val i b w
      have f := pop_step sg (c 0).val (a 0) b w
      rw [same,di,vi] at e
      change pop sg (upd x.val sg i) b w=pop sg (c 1).val b w
      rw [show 0+1=1 by decide] at h0
      rw [h0]
      change pop sg (upd (c 0).val sg (a 0)) b w + (if d=b ∧ v=w then 1 else 0) =
        pop sg (c 0).val b w + (if d=b ∧ step d v=w then 1 else 0) at f
      omega
    let z : C n k s := ⟨upd x.val sg i,by
      intro w
      rw [←pop_eq_load sg, pop1, pop1, pop_eq_load]
      exact (c1 0).property w⟩
    let f := Function.update r i (r i+1)
    obtain ⟨p,hp⟩ := ih c1 a1 z f pop1
      (fun t ht => move (t+1) (by omega)) (by
        intro b w
        have e := cut_update hn hm sg x.val r i ri b w
        rw [di,vi] at e
        have g := quotas b w
        rw [split] at g
        change traffic sg c1 a1 N b w=edge M sg (upd x.val sg i) (Function.update r i (r i+1)) b w
        omega) (by
        intro j
        by_cases h : j=i
        · subst j; simpa only [f,Function.update_self] using (show r i+1 ≤ M by omega)
        · simpa only [f,Function.update_of_ne h] using age j)
      (invariant hn hm sg x.val r i age ord (fun j a b => least j (a.trans di) (b.trans vi))) (by
        intro j
        by_cases h : j=i
        · subst j
          have h : M-r i=(M-(r i+1))+1 := by omega
          rw [goal i,h]
          simp [z,upd,f,norm_step,Nat.cast_succ,add_assoc,add_comm,add_left_comm]
        · simpa [z,upd,f,Function.update_of_ne h] using goal j)
    have ad : (supertoken_graph (cycleGraph n) k s).Adj x z :=
      ⟨i,by simpa [z,upd] using step_adj hn (sg i) (x.val i),fun j ne => by simp [z,upd,Function.update_of_ne ne]⟩
    exact ⟨.cons ad p,by simp [hp]⟩
end CycleTrafficLift

theorem supertoken_cycle_anonymous_directed_walk_lift (n k s M N : ℕ) [NeZero n]
    (hn : 2 ≤ n) (hm : M < n) (sg : Fin k→Bool) (r : Fin k→ℕ)
    (x y : {f : Fin k→Fin n // ∀ v,(Finset.univ.filter fun i => f i=v).card ≤ s})
    (c : ℕ→{f : Fin k→Fin n // ∀ v,(Finset.univ.filter fun i => f i=v).card ≤ s})
    (a : ℕ→Fin k) (start : c 0=x) (age : ∀ i,r i ≤ M)
    (move : ∀ t, t < N → (c (t+1)).val=Function.update (c t).val (a t)
      (if sg (a t) then (c t).val (a t)+1 else (c t).val (a t)-1))
    (ord : ∀ i j, sg i=sg j → x.val i≠x.val j →
      r j ≤ r i+((if sg i then x.val j else -x.val j)-(if sg i then x.val i else -x.val i)).val)
    (goal : ∀ i, (if sg i then y.val i else -y.val i) =
      (if sg i then x.val i else -x.val i)+((M-r i:ℕ):Fin n))
    (quotas : ∀ (d : Bool) (v : Fin n),
      (∑ t ∈ Finset.range N, if sg (a t)=d ∧ (c t).val (a t)=v then 1 else 0) =
      ∑ j, if sg j=d ∧ ((if d then v else -v)-(if d then x.val j else -x.val j)).val < M-r j then 1 else 0) :
    ∃ p : (supertoken_graph (SimpleGraph.cycleGraph n) k s).Walk x y, p.length=N := by
  exact CycleTrafficLift.go hn hm sg y N c a x r (fun d v => by rw [start]) move quotas age ord goal
