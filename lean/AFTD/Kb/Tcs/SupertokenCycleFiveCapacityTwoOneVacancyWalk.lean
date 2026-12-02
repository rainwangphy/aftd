import AFTD.Prelude
import AFTD.Kb.Tcs.FiveCycleOneVacancyColouredRoutingRule
import AFTD.Kb.Tcs.SupertokenCycleFixedDirectionCounterexample
import AFTD.Kb.Tcs.SupertokenCycleTwoEndedEscapeCounterexample
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.V

/-!
# supertoken_cycle_five_capacity_two_one_vacancy_walk

Topic: graphs   Node: b7dd01ca4f0c

Provenance: formalization of a published result. Source: arXiv:2611.06275, Table 1 (the entry n=5, s=2, k=9). Independent verified certificate of its upper bound.

In the five-cycle graph with nine distinguishable tokens and capacity two at each site, every two valid configurations x and y are joined by a walk of at most eighteen single-token moves.
-/

open SimpleGraph Finset Fin.CommRing
namespace FiveCycleFrames
abbrev Sites := Fin 5
abbrev Tiles := Option (Fin 9)
abbrev Slots := Fin 5 × Bool
abbrev Frame := Slots ≃ Tiles
abbrev Config := SupertokenBarriers.C 5 9 2

def actual (root : Sites) (F : Frame) : Config :=
  ⟨fun i => root+(F.symm (some i)).1,fun v => by
    change (univ.filter fun i : Fin 9 => root+(F.symm (some i)).1=v).card ≤ 2
    have bound := card_le_card_of_injOn (s:=univ.filter fun i : Fin 9 => root+(F.symm (some i)).1=v)
      (t:=(univ:Finset Bool)) (f:=fun i => (F.symm (some i)).2) (fun _ _ => mem_univ _) (by
        intro i hi j hj eq
        have h := ((mem_filter.mp hi).2).trans ((mem_filter.mp hj).2.symm)
        exact Option.some.inj (F.symm.injective (Prod.ext (add_left_cancel h) eq)))
    simpa using bound⟩

theorem vacancy (x : Config) : ∃ h, ∀ v, SupertokenBarriers.load x.val v+(if v=h then 1 else 0)=2 := by
  classical
  have sum : (∑ v, SupertokenBarriers.load x.val v)=9 := TokenCycleLayers.sumPop univ x.val |>.trans (by simp)
  have low : ∃ h, SupertokenBarriers.load x.val h<2 := by
    by_contra! no
    have bad : (∑ _ : Fin 5,(2:ℕ)) ≤ ∑ v,SupertokenBarriers.load x.val v := sum_le_sum (fun v _ => no v)
    rw [sum] at bad; norm_num at bad
  obtain ⟨h,lo⟩ := low
  let f (v : Fin 5) := SupertokenBarriers.load x.val v+(if v=h then 1 else 0)
  have ub : ∀ v∈univ, f v ≤ 2 := by
    intro v _; by_cases hit : v=h
    · subst v; simp [f]; omega
    · simpa [f,hit] using x.property v
  have total : (∑ v,f v)=∑ _ : Fin 5,(2:ℕ) := by simp [f,sum_add_distrib,sum]
  exact ⟨h,fun v => (sum_eq_sum_iff_of_le ub).mp total v (mem_univ v)⟩

theorem frame (root : Sites) (x : Config) (h : Sites)
    (hx : ∀ v,SupertokenBarriers.load x.val v+(if v=h then 1 else 0)=2) :
    ∃ F : Frame,actual root F=x ∧ root+(F.symm none).1=h := by
  classical
  let site (p : Slots) := root+p.1
  let atTile (t : Tiles) := t.elim h x.val
  have rows (v : Sites) : Fintype.card {p : Slots // site p=v}=2 := by
    let eqv : {p : Slots // site p=v} ≃ Bool :=
      { toFun := fun p => p.val.2
        invFun := fun b => ⟨(v-root,b),by simp [site]⟩
        left_inv := fun ⟨⟨w,b⟩,hp⟩ => by
          apply Subtype.ext; apply Prod.ext
          · change root+w=v at hp; change v-root=w; linear_combination -hp
          · rfl
        right_inv := fun _ => rfl }
    simpa using Fintype.card_congr eqv
  have cols (v : Sites) : Fintype.card {t : Tiles // atTile t=v}=2 := by
    rw [Fintype.card_of_subtype (univ.filter (fun t => atTile t=v)) (by simp)]
    simp only [card_filter,Fintype.sum_option]
    have old := hx v
    simp only [SupertokenBarriers.load,card_filter] at old
    by_cases eq : h=v <;> simpa [atTile,eq,eq_comm,add_comm] using old
  let e (v : Sites) : {p : Slots // site p=v} ≃ {t : Tiles // atTile t=v} :=
    Fintype.equivOfCardEq ((rows v).trans (cols v).symm)
  let F : Frame := Equiv.ofFiberEquiv e
  have tag (t : Tiles) : site (F.symm t)=atTile t := by
    have z := Equiv.ofFiberEquiv_map e (F.symm t)
    change atTile (F (F.symm t))=site (F.symm t) at z
    simpa using z.symm
  exact ⟨F,Subtype.ext (funext (fun i => tag (some i))),tag none⟩

end FiveCycleFrames
open SimpleGraph Finset Fin.CommRing FiveCyclePileTable FiveCycleFrames
namespace FiveCycleFrames

def mark (E : Frame) : Tiles → ℕ
  | none => 5
  | some i => (E.symm (some i)).1.val

def boardAt (E F : Frame) (u : Sites) : Pile :=
  sortPair (mark E (F (u,false))) (mark E (F (u,true)))
theorem sorted (E F : Frame) (u : Sites) : (boardAt E F u).1 ≤ (boardAt E F u).2 :=
  (min_le_left _ _).trans (le_max_left _ _)

theorem swapPair (P : Bool→ℕ) (t : Bool) : sortPair (P false) (P true)=sortPair (P t) (P (!t)) := by
  cases t <;> simp [sortPair,min_comm,max_comm]

theorem arranged (P : Bool→ℕ) : ∃ t : Bool, P t=(sortPair (P false) (P true)).1 ∧
    P (!t)=(sortPair (P false) (P true)).2 := by
  by_cases le : P false ≤ P true
  · exact ⟨false,by simp [sortPair,min_eq_left le],by simp [sortPair,max_eq_right le]⟩
  · exact ⟨true,by simp [sortPair,min_eq_right (by omega : P true ≤ P false)],
      by simp [sortPair,max_eq_left (by omega : P true ≤ P false)]⟩

theorem mark_blank (E : Frame) (t : Tiles) : mark E t=5 ↔ t=none := by
  cases t with
  | none => simp [mark]
  | some i => have := (E.symm (some i)).1.isLt; simp [mark]; omega

theorem goal_board (E : Frame) (root : (E.symm none).1=0) : boardAt E E=goal := by
  funext v
  have val (t : Bool) (ne : E (v,t)≠none) : mark E (E (v,t))=v.val := by
    cases eq : E (v,t) with
    | none => contradiction
    | some i => change (E.symm (some i)).1.val=_; rw [←eq,Equiv.symm_apply_apply]
  by_cases zero : v=0
  · subst v
    by_cases z : E (0,false)=none
    · have ne : E (0,true)≠none := fun h => by have := E.injective (h.trans z.symm); simp at this
      rw [boardAt,val true ne,z]; rfl
    · have other : E (0,true)=none := by
        by_contra n
        have e := E.apply_symm_apply none
        rcases h : E.symm none with ⟨w,t⟩
        have wz : w=0 := by simpa [h] using root
        subst w; rw [h] at e; cases t <;> contradiction
      rw [boardAt,val false z,other]; rfl
  · have ne (t : Bool) : E (v,t)≠none := by
      intro eq
      have f := congrArg (fun p : Slots => p.1) (E.apply_eq_iff_eq_symm_apply.mp eq)
      exact zero (f.trans root)
    rw [boardAt,val _ (ne _),val _ (ne _)]; fin_cases v <;> simp_all [goal,sortPair]

theorem count_sort (a b t : ℕ) :
    [(sortPair a b).1,(sortPair a b).2].count t=(if a=t then 1 else 0)+(if b=t then 1 else 0) := by
  by_cases le : a ≤ b
  · rw [show sortPair a b=(a,b) by simp [sortPair,min_eq_left le,max_eq_right le]]
    by_cases aa : a=t <;> by_cases bb : b=t <;> simp [aa,bb,List.count_cons]
  · have ge := Nat.le_of_not_ge le
    rw [show sortPair a b=(b,a) by simp [sortPair,min_eq_right ge,max_eq_left ge]]
    by_cases aa : a=t <;> by_cases bb : b=t <;> simp [aa,bb,List.count_cons]

theorem count_board (E F : Frame) (t : ℕ) :
    (flat (cols (boardAt E F))).count t=∑ s : Slots, if mark E (F s)=t then 1 else 0 := by
  simp only [flat,cols,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  repeat rw [List.count_append]
  simp only [boardAt,count_sort]
  rw [Fintype.sum_prod_type]
  have five (f : Fin 5→ℕ) : ∑ i,f i=f 0+(f 1+f 2+f 3+f 4) := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_four]; rfl
  rw [five]; simp only [Fintype.sum_bool]; omega

theorem perm_board (E F : Frame) (root : (E.symm none).1=0) : (flat (cols (boardAt E F))).Perm bag := by
  have eq : (flat (cols (boardAt E F))).Perm (flat (cols (boardAt E E))) := by
    rw [List.perm_iff_count]; intro t
    rw [count_board,count_board]
    exact (F.sum_comp (fun s : Tiles => (if mark E s=t then 1 else 0 : ℕ))).trans
      (E.sum_comp (fun s : Tiles => (if mark E s=t then 1 else 0 : ℕ))).symm
  rw [goal_board E root] at eq
  exact eq.trans (by decide : (flat (cols goal)).Perm bag)

theorem goal_actual (root : Sites) (E F : Frame) (eq : boardAt E F=goal) : actual root F=actual root E := by
  apply Subtype.ext; funext i
  suffices z : (F.symm (some i)).1=(E.symm (some i)).1 by exact congrArg (root+·) z
  rcases pos : F.symm (some i) with ⟨v,b⟩
  have tile : F (v,b)=some i := by rw [←pos,Equiv.apply_symm_apply]
  have e := congrFun eq v
  rw [boardAt,swapPair (fun t => mark E (F (v,t))) b] at e
  change sortPair (mark E (F (v,b))) _=goal v at e
  rw [tile] at e
  have either : (E.symm (some i)).1.val=(goal v).1 ∨ (E.symm (some i)).1.val=(goal v).2 := by
    rw [←e]; dsimp only [sortPair,mark]; omega
  change v=(E.symm (some i)).1
  have good : ∀ (v t : Sites),t.val=(goal v).1 ∨ t.val=(goal v).2 → v=t := by decide
  exact good _ _ either

end FiveCycleFrames
open SimpleGraph Finset Fin.CommRing FiveCyclePileTable FiveCycleFrames
namespace FiveCycleFrames
theorem step (r : Sites) (E F : Frame)
    (blank : ((boardAt E F) (hole (boardAt E F))).2=5)
    (leave : ((boardAt E F) (hole (boardAt E F))).1<5)
    (taken : take (boardAt E F)<5) (stays : stay (boardAt E F)<5) :
    ∃ F' : Frame, (supertoken_graph (cycleGraph 5) 9 2).Adj (actual r F) (actual r F') ∧
      boardAt E F'=next (boardAt E F) := by
  classical
  let b := boardAt E F
  change take b<5 at taken
  change stay b<5 at stays
  let u := hole b
  let v := donor b
  have geom : v=u+1 ∨ v=u-1 := by unfold v donor; split <;> simp [u]
  have vu : v≠u := by
    have h : ∀ t : Fin 5, t+1≠t ∧ t-1≠t := by decide
    rcases geom with eq|eq <;> rw [eq]
    · exact (h u).1
    · exact (h u).2
  obtain ⟨a,alo,ahi⟩ := arranged (fun t => mark E (F (u,t)))
  change mark E (F (u,a))=(b u).1 at alo
  change mark E (F (u,!a))=(b u).2 at ahi
  obtain ⟨c,clo,chi⟩ := arranged (fun t => mark E (F (v,t)))
  change mark E (F (v,c))=(b v).1 at clo
  change mark E (F (v,!c))=(b v).2 at chi
  let j := if action b%2=0 then c else !c
  have jt : mark E (F (v,j))=take b ∧ mark E (F (v,!j))=stay b := by
    by_cases e : action b%2=0 <;> simp [j,take,stay,e,clo,chi,v]
  let U : Slots := (u,!a)
  let V : Slots := (v,j)
  let F' := (Equiv.swap U V).trans F
  have bf : F U=none := (mark_blank E _).mp (ahi.trans blank)
  have nf : F V≠none := by
    intro eq; have z := jt.1; change mark E (F V)=take b at z; rw [eq] at z; change 5=take b at z; omega
  obtain ⟨i,ii⟩ := Option.ne_none_iff_exists'.mp nf
  have si : F.symm (some i)=V := by rw [←ii,Equiv.symm_apply_apply]
  have ti : F'.symm (some i)=U := by simp [F',si]
  have ad : (cycleGraph 5).Adj (r+v) (r+u) := by
    apply (SupertokenBarriers.step_cases (by decide : 2 ≤ 5) _ _).mpr
    rcases geom with eq|eq
    · right; rw [eq]; abel
    · left; rw [eq]; abel
  refine ⟨F',⟨i,by change (cycleGraph 5).Adj (r+(F.symm (some i)).1) (r+(F'.symm (some i)).1); simpa [si,ti] using ad,?_⟩,?_⟩
  · intro t ne
    have nu : F.symm (some t)≠U := by intro h; have z := congrArg F h; simp [bf] at z
    have nv : F.symm (some t)≠V := by intro h; have z := congrArg F h; simp [ii] at z; exact ne z
    change r+(F.symm (some t)).1=r+(F'.symm (some t)).1
    simp [F',Equiv.swap_apply_of_ne_of_ne nu nv]
  · funext w; change boardAt E F' w=next b w
    by_cases wu : w=u
    · subst w
      have fixed : Equiv.swap U V (u,a)=(u,a) := by
        apply Equiv.swap_apply_of_ne_of_ne <;> simp [U,V,vu.symm]
      rw [boardAt,swapPair (fun t => mark E (F' (u,t))) a]
      change sortPair (mark E (F (Equiv.swap U V (u,a)))) (mark E (F (Equiv.swap U V U)))=_
      rw [fixed,Equiv.swap_apply_left,alo]
      change sortPair _ (mark E (F (v,j)))=_
      rw [jt.1]; simp [next,u,v,Function.update_of_ne vu.symm]
    by_cases wv : w=v
    · subst w
      have fixed : Equiv.swap U V (v,!j)=(v,!j) := by apply Equiv.swap_apply_of_ne_of_ne <;> simp [U,V,vu]
      rw [boardAt,swapPair (fun t => mark E (F' (v,t))) (!j)]
      simp only [Bool.not_not]
      change sortPair (mark E (F (Equiv.swap U V (v,!j)))) (mark E (F (Equiv.swap U V V)))=_
      rw [fixed,Equiv.swap_apply_right,bf]
      rw [jt.2]
      simp [next,v,mark,sortPair,Nat.min_eq_left (by omega : stay b ≤ 5),Nat.max_eq_right (by omega : stay b ≤ 5)]
    have fixed (t : Bool) : Equiv.swap U V (w,t)=(w,t) := by apply Equiv.swap_apply_of_ne_of_ne <;> simp [U,V,wu,wv]
    change sortPair (mark E (F (Equiv.swap U V (w,false)))) (mark E (F (Equiv.swap U V (w,true))))=_
    rw [fixed,fixed]
    have nw1 : w≠hole b := wu; have nw2 : w≠donor b := wv
    simp [next,Function.update_of_ne nw1,Function.update_of_ne nw2,b,boardAt]

theorem descend (r : Sites) (E F : Frame) (zero : (E.symm none).1=0)
    (verified : ∀ b : Board,(∀ v,(b v).1 ≤ (b v).2) → (flat (cols b)).Perm bag → rule b=true) :
    ∃ p : (supertoken_graph (cycleGraph 5) 9 2).Walk (actual r F) (actual r E),p.length ≤ score (boardAt E F) := by
  classical
  let b := boardAt E F
  have ok := verified b (sorted E F) (perm_board E F zero)
  by_cases z : score b=0
  · have goalb : b=goal := by simpa [rule,z] using ok
    exact ⟨(Walk.nil : (supertoken_graph (cycleGraph 5) 9 2).Walk (actual r F) _).copy rfl (goal_actual r E F goalb),by simp⟩
  · have valid : (b (hole b)).2=5 ∧ (b (hole b)).1<5 ∧ take b<5 ∧ stay b<5 ∧ score (next b)<score b := by
      have pair := Bool.and_eq_true_iff.mp ok
      simpa [z] using pair.2
    obtain ⟨F',ad,ff⟩ := step r E F valid.1 valid.2.1 valid.2.2.1 valid.2.2.2.1
    have less : score (boardAt E F')<score (boardAt E F) := by rw [ff]; exact valid.2.2.2.2
    obtain ⟨p,hp⟩ := descend r E F' zero verified
    exact ⟨Walk.cons ad p,by simp only [Walk.length_cons]; omega⟩
termination_by score (boardAt E F)

end FiveCycleFrames
open SimpleGraph Finset Fin.CommRing FiveCyclePileTable FiveCycleFrames

theorem supertoken_cycle_five_capacity_two_one_vacancy_walk (x y : SupertokenBarriers.C 5 9 2) :
    ∃ p : (supertoken_graph (cycleGraph 5) 9 2).Walk x y,p.length ≤ 18 := by
  obtain ⟨r,hy⟩ := FiveCycleFrames.vacancy y
  obtain ⟨h,hx⟩ := FiveCycleFrames.vacancy x
  obtain ⟨E,ee,ez⟩ := frame r y r hy
  obtain ⟨F,ff,_⟩ := frame r x h hx
  have zero : (E.symm none).1=0 := by simpa using ez
  obtain ⟨p,len⟩ := descend r E F zero five_cycle_one_vacancy_coloured_routing_rule
  have ok := five_cycle_one_vacancy_coloured_routing_rule (boardAt E F) (sorted E F) (perm_board E F zero)
  have bound : score (boardAt E F) ≤ 18 := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  exact ⟨p.copy ff ee,by simpa using len.trans bound⟩
