import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting
import AFTD.Kb.Tcs.FiniteTwoMissingUnitCapacityCounts
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# supertoken_cycle_odd_boundary_shift_to_sparse_classes

Topic: graphs   Node: d481fe58ea25

Provenance: helper lemma. The maximal-block routing step for Conjecture 4.5 of arXiv:2611.06275.

In the maximal-block odd-offset case, one directed shift of an interval changes the swapped-endpoint problem into two sparse directional classes with progress zero or one, and accounts for exactly the prescribed total move budget.
-/

open Finset SimpleGraph Fin.CommRing TokenCycleBalanced
namespace BoundaryIntervalShift

variable {n k : ℕ}

theorem ins (A : Finset (Fin k)) (x : Fin k → Fin n) (i : Fin k) (hi : i∉A) (v : Fin n) :
    pop (insert i A) x v = pop A x v + (if x i=v then 1 else 0) := by
  classical
  by_cases hit : x i=v <;> simp [pop,filter_insert,hit,hi]

theorem erase_count (A : Finset (Fin k)) (x : Fin k → Fin n) (i : Fin k) (hi : i∈A) (v : Fin n) :
    pop (A.erase i) x v + (if x i=v then 1 else 0) = pop A x v := by
  rw [←ins _ _ _ (notMem_erase _ _),insert_erase hi]

theorem injOfPop (A : Finset (Fin k)) (x : Fin k → Fin n) (h : ∀ v, pop A x v ≤ 1) :
    ∀ i∈A, ∀ j∈A, x i=x j → i=j := by
  intro i hi j hj eq
  apply card_le_one.mp (h (x j))
  · exact mem_filter.mpr ⟨hi,eq⟩
  · exact mem_filter.mpr ⟨hj,rfl⟩

theorem edge (m l h : ℕ) (hm : 2 ≤ m) (hl : h<l) (boundary : l+2=2*m+1)
    (v : Fin (2*m+1)) :
    ((h:Fin (2*m+1))-v).val ≤ l ↔ v ≠ ((h+1:ℕ):Fin (2*m+1)) := by
  have hv := v.isLt
  have h0 : h < 2*m+1 := by omega
  have h1 : h+1 < 2*m+1 := by omega
  rw [←Fin.val_ne_iff,Fin.val_natCast, Nat.mod_eq_of_lt h1]
  have hvh : (h : Fin (2*m+1)).val=h := Nat.mod_eq_of_lt h0
  by_cases le : v ≤ (h:Fin (2*m+1))
  · rw [Fin.sub_val_of_le le,hvh]; change v.val ≤ _ at le; rw [hvh] at le; omega
  · have lt := lt_of_not_ge le
    rw [Fin.coe_sub_iff_lt.mpr lt,hvh]; change _ < v.val at lt; rw [hvh] at lt; omega

theorem populations (m k l h : ℕ) (hm : 2 ≤ m) (hl : h<l) (boundary : l+2=2*m+1)
    (x y : C (2*m+1) k 2) (A : Finset (Fin k))
    (vac : k+1=(2*m+1)*2)
    (pos : ∀ i∈A, y.val i=x.val i+(m:Fin (2*m+1)))
    (neg : ∀ i∉A, y.val i=x.val i-(m:Fin (2*m+1)))
    (profile : ∀ v, pop A x.val v=if ((h:Fin (2*m+1))-v).val ≤ l then 1 else 2) :
    let u := ((h+1:ℕ):Fin (2*m+1))
    let H := (h:Fin (2*m+1))
    (∀ v, pop A x.val v=1+(if v=u then 1 else 0)) ∧
    (∀ v, pop (univ \ A) x.val v=if v=H ∨ v=u then 0 else 1) := by
  classical
  dsimp only
  let H : Fin (2*m+1) := h
  let u : Fin (2*m+1) := ((h+1:ℕ):Fin (2*m+1))
  have Hval : H.val=h := Nat.mod_eq_of_lt (by omega)
  have uval : u.val=h+1 := Nat.mod_eq_of_lt (by omega)
  have ne : H≠u := fun eq => by have a := congrArg Fin.val eq; omega
  have ap (v) : pop A x.val v=1+(if v=u then 1 else 0) := by
    simp only [profile,edge m l h hm hl boundary]
    by_cases eq : v=u <;> simp_all [u]
  refine ⟨ap,?_⟩
  have ac : A.card = (2*m+1)+1 := by
    rw [←TokenCycleLayers.sumPop A x.val]
    simp only [ap,sum_add_distrib]
    simp
  have total := card_sdiff_add_card_eq_card (subset_univ A)
  simp only [card_univ,Fintype.card_fin] at total
  have atU := splitPop univ A (subset_univ _) x.val u
  have atY := splitPop univ A (subset_univ _) y.val (H+(m:Fin (2*m+1))+1)
  have ⟨aa,bb⟩ := counts_at_goal x y A pos neg H
  have next : H+1=u := by simp [H,u]
  rw [aa,bb,next] at atY
  have xu := x.property u
  have yu := y.property (H+(m:Fin (2*m+1))+1)
  change pop univ x.val u≤2 at xu
  change pop univ y.val _≤2 at yu
  have two : pop A x.val u=2 := by simp [ap]
  apply finite_two_missing_unit_capacity_counts H u ne _ (by omega) (by omega)
  · intro v
    have a := ap v
    have b := splitPop univ A (subset_univ _) x.val v
    have cap : pop univ x.val v ≤ 2 := x.property v
    omega
  · rw [TokenCycleLayers.sumPop,Fintype.card_fin]; omega


theorem budget (m : ℕ) (hm : 1 ≤ m) (F : Finset (Fin k)) (e g : Fin k)
    (ge : g≠e) (gF : g∈F) (eF : e∉F) :
    F.card + (∑ i : Fin k, (m-(if i=e ∨ (i∈F ∧ i≠g) then 1 else 0))) = k*m := by
  classical
  let S := insert e (F.erase g)
  have es : e ∉ F.erase g := fun eh => eF (mem_of_mem_erase eh)
  have sc : S.card=F.card := by
    simp only [S,card_insert_of_notMem es,card_erase_of_mem gF]
    have := card_pos.mpr ⟨g,gF⟩; omega
  let r (i : Fin k) := if i=e ∨ (i∈F ∧ i≠g) then 1 else 0
  have eq (i : Fin k) : r i=(if i∈S then 1 else 0 : ℕ) := by
    simp [r,S,and_comm]
  have sr : ∑ i, r i=F.card := by
    simp only [eq]; simpa [sum_boole] using sc
  change F.card + ∑ i, (m-r i)=_
  rw [←sr,←sum_add_distrib]
  calc
    _ = ∑ _i : Fin k, m := by
      apply sum_congr rfl; intro i _; dsimp [r]; split <;> omega
    _ = _ := by simp

theorem forced (D F : Finset (Fin k)) (x : Fin k → Fin n) (f g : Fin k)
    (distinct : x f ≠ x g)
    (priority : ∀ i∈F, ∀ j∈D, j∉F → x j=x i →
      (if i=f ∨ i=g then 0 else 1 : ℕ) ≤ (if j=f ∨ j=g then 0 else 1))
    (j : Fin k) (dj : j∈D) (mark : j=f ∨ j=g) (one : 0<pop F x (x j)) : j∈F := by
  by_contra nj
  obtain ⟨i,hi⟩ := card_pos.mp one
  obtain ⟨if',site⟩ := mem_filter.mp hi
  have a := priority i if' j dj nj site.symm
  rw [if_pos mark] at a
  by_cases b : i=f ∨ i=g
  · rcases b with rfl|rfl <;> rcases mark with rfl|rfl <;> first | contradiction | exact distinct site | exact distinct site.symm
  · simp [b] at a

end BoundaryIntervalShift

open BoundaryIntervalShift

theorem supertoken_cycle_odd_boundary_shift_to_sparse_classes (m k l h : ℕ) (hm : 2 ≤ m)
    (hl : h < l) (bound : l+2 ≤ 2*m+1) (odd_h : h % 2 = 1) (boundary : l+2 = 2*m+1)
    (x y z : {g : Fin k→Fin (2*m+1) // ∀ v, (univ.filter fun i => g i=v).card ≤ 2})
    (vac : k+1=(2*m+1)*2)
    (A : Finset (Fin k)) (e f : Fin k) (ea : e∈A) (fa : f∈A)
    (e0 : x.val e=0) (f0 : x.val f= -1)
    (pos : ∀ i∈A, y.val i=x.val i+(m:Fin (2*m+1)))
    (neg : ∀ i∉A, y.val i=x.val i-(m:Fin (2*m+1)))
    (swapped : ∀ i, z.val i=y.val (Equiv.swap e f i))
    (profile : ∀ v, (A.filter fun i => x.val i=v).card=
      if ((h:Fin (2*m+1))-v).val ≤ l then 1 else 2) :
    ∃ (g : Fin k) (F : Finset (Fin k))
      (w : {g : Fin k→Fin (2*m+1) // ∀ v, (univ.filter fun i => g i=v).card ≤ 2})
      (p : (supertoken_graph (cycleGraph (2*m+1)) k 2).Walk x w),
      g∈A ∧ g≠e ∧ g≠f ∧ x.val g=((h+1:ℕ):Fin (2*m+1)) ∧
      g∈F ∧ f∈F ∧
      let C := A \ {f,g}
      let r : Fin k→ℕ := fun i => if i=e ∨ (i∈F ∧ i≠g) then 1 else 0
      (∀ i∈C, z.val i=w.val i+((m-r i:ℕ):Fin (2*m+1))) ∧
      (∀ i∉C, z.val i=w.val i-((m-r i:ℕ):Fin (2*m+1))) ∧
      (∀ i∈C, ∀ j∈C, w.val i=w.val j → i=j) ∧
      (∀ i∉C, ∀ j∉C, w.val i=w.val j → i=j) ∧
      (∀ i∈C, ∀ j∈C, z.val i=z.val j → i=j) ∧
      (∃ v, (univ.filter fun i => w.val i=v).card < 2) ∧
      p.length+(∑ i, (m-r i))=k*m := by
  classical
  let H : Fin (2*m+1) := h
  let u : Fin (2*m+1) := ((h+1:ℕ):Fin (2*m+1))
  let T : Fin (2*m+1) := -1
  have Hval : H.val=h := Nat.mod_eq_of_lt (by omega)
  have uval : u.val=h+1 := Nat.mod_eq_of_lt (by omega)
  have Tlast : T=Fin.last (2*m) := by
    apply add_right_cancel (b := (1:Fin (2*m+1)))
    simp [T]
  have Tval : T.val=2*m := by rw [Tlast,Fin.val_last]
  have Hu : H≠u := fun eq => by have a := congrArg Fin.val eq; omega
  have Tu : T≠u := fun eq => by have a := congrArg Fin.val eq; omega
  have TH : T≠H := fun eq => by have a := congrArg Fin.val eq; omega
  have u0 : u≠0 := fun eq => by have a := congrArg Fin.val eq; simp only [Fin.val_zero] at a; omega
  have T0 : T≠0 := fun eq => by have a := congrArg Fin.val eq; simp only [Fin.val_zero] at a; omega
  obtain ⟨ap,bp⟩ := populations m k l h hm hl boundary x y A vac pos neg profile
  change ∀ v, pop A x.val v=1+(if v=u then 1 else 0) at ap
  change ∀ v, pop (univ \ A) x.val v=if v=H ∨ v=u then 0 else 1 at bp
  have hasU : 0 < pop A x.val u := by simp [ap]
  obtain ⟨g,hg⟩ := card_pos.mp hasU
  obtain ⟨ga,gu⟩ := mem_filter.mp hg
  have fe : f≠e := fun eq => T0 (f0.symm.trans ((congrArg x.val eq).trans e0))
  have ge : g≠e := fun eq => u0 (by rw [←gu,eq,e0])
  have gf : g≠f := fun eq => Tu (f0.symm.trans ((congrArg x.val eq.symm).trans gu))
  let C₀ := A.erase g
  let C₁ := C₀.erase f
  let D := univ \ C₁
  have fC : f∈C₀ := mem_erase.mpr ⟨gf.symm,fa⟩
  have eC : e∈C₁ := mem_erase.mpr ⟨fe.symm,mem_erase.mpr ⟨ge.symm,ea⟩⟩
  have clean (v) : pop C₀ x.val v=1 := by
    have a := erase_count A x.val g ga v
    rw [gu,ap v] at a
    change pop (A.erase g) x.val v=1
    by_cases hv : v=u <;> simp_all only [eq_comm (a:=u) (b:=v),if_pos,if_neg] <;> omega
  have cp (v) : pop C₁ x.val v=(if v=T then 0 else 1) := by
    have a := erase_count C₀ x.val f fC v
    rw [clean,show x.val f=T from f0] at a
    change pop (C₀.erase f) x.val v=_
    by_cases hv : v=T
    · subst v; simp at a ⊢; omega
    · simp [Ne.symm hv,hv] at a ⊢; omega
  have dp (v) : pop D x.val v=(if v=H then 0 else 1)+(if v=T then 1 else 0) := by
    have a := splitPop univ A (subset_univ _) x.val v
    have c := splitPop univ C₁ (subset_univ _) x.val v
    change _ + pop D x.val v = _ at c
    rw [ap,bp] at a
    rw [cp] at c
    split_ifs at a c ⊢ <;> grind
  let a (v : Fin (2*m+1)) : ℕ := if h<v.val then 1 else 0
  have avail (v) : a v ≤ pop D x.val v := by
    rw [dp]; dsimp [a]; split_ifs <;> first | subst v; omega | omega
  let priority (i : Fin k) : ℕ := if i=f ∨ i=g then 0 else 1
  obtain ⟨F,sub,count,firstMark⟩ := select D x.val priority a avail
  have fD : f∈D := by simp [D,C₁]
  have gD : g∈D := by simp [D,C₁,C₀]
  have fgpos : x.val f ≠ x.val g := by rw [f0,gu]; exact Tu
  have fF : f∈F := forced D F x.val f g fgpos firstMark f fD (.inl rfl) (by
    rw [count,f0]; change 0 < (if h<T.val then 1 else 0 : ℕ); rw [if_pos (by omega)]; decide)
  have gF : g∈F := forced D F x.val f g fgpos firstMark g gD (.inr rfl) (by
    rw [count,gu]; simp [a,uval])
  have cF (i) (hi : i∈C₁) : i∉F := fun hF => (mem_sdiff.mp (sub hF)).2 hi
  let W := mv F (·-1) x.val
  have wc (v) : pop C₁ W v=pop C₁ x.val v := by
    apply congrArg Finset.card; ext i; by_cases ci : i∈C₁ <;> simp [W,mv,ci,cF i]
  have wd (v) : pop D W v=1 := by
    have a0 := shifted D F sub (·-1) (·+1) (fun p q => sub_eq_iff_eq_add) x.val v
    change pop D W v+_= _ at a0
    rw [count,count,dp] at a0
    have vv := v.isLt
    have sameH : v=H ↔ v.val=h := by rw [←Fin.val_inj,Hval]
    have sameT : v=T ↔ v=Fin.last (2*m) := by rw [Tlast]
    dsimp only [a] at a0
    simp only [Fin.val_add_one,←sameT,sameH] at a0
    by_cases last : v=T
    · subst v; simp [Tval,show h<2*m by omega,show 2*m≠h by omega] at a0
      omega
    · simp only [last,if_false] at a0
      split_ifs at a0 <;> omega
  have totalW (v) : pop univ W v=pop C₁ x.val v+1 := by
    rw [←splitPop univ C₁ (subset_univ _)]; change _=_
    rw [wc,show pop (univ \ C₁) W v=1 from wd v]
  let w : C (2*m+1) k 2 := ⟨W,fun v => by change pop univ W v ≤ 2; rw [totalW,cp]; split <;> decide⟩
  obtain ⟨p,plen⟩ := stepM (by omega) (by omega) x w F rfl
  have convention : A \ {f,g}=C₁ := by ext i; simp [C₁,C₀]; tauto
  refine ⟨g,F,w,p,ga,ge,gf,gu,gF,fF,?_⟩
  dsimp only
  rw [convention]
  have wm (i) : w.val i=if i∈F then x.val i-1 else x.val i := rfl
  have cinfo {i} (ci : i∈C₁) : i≠f ∧ i≠g ∧ i∈A := by simpa [C₁,C₀] using ci
  have mcast : ((m-1:ℕ):Fin (2*m+1))=(m:Fin (2*m+1))-1 := by rw [Nat.cast_sub (by omega)]; simp
  have opposite := oddshift m
  have noC (i) (hi : i∉C₁) (hf : i≠f) (hg : i≠g) : i∉A := fun ia =>
    hi (mem_erase.mpr ⟨hf,mem_erase.mpr ⟨hg,ia⟩⟩)
  have swapZ (i) (ci : i∈C₁) : z.val i=x.val (Equiv.swap e f i)+(m:Fin (2*m+1)) := by
    rw [swapped,pos]; by_cases ie : i=e
    · subst i; simpa using fa
    · rw [Equiv.swap_apply_of_ne_of_ne ie (cinfo ci).1]; exact (cinfo ci).2.2
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro i ci
    rw [swapZ i ci,wm,if_neg (cF i ci)]
    by_cases ie : i=e
    · subst i; simp [cF _ ci,e0,f0,mcast]; abel
    · simp [Equiv.swap_apply_of_ne_of_ne ie (cinfo ci).1,ie,cF i ci]
  · intro i ni
    have ie : i≠e := fun eq => ni (eq ▸ eC)
    by_cases fi : i=f
    · subst i
      simp [swapped,wm,fF,gf.symm,fe,pos e ea,e0,f0,mcast]
      linear_combination -opposite
    by_cases gi : i=g
    · subst i
      simp [swapped,Equiv.swap_apply_of_ne_of_ne ge gf,pos g ga,ge,gF,wm]
      linear_combination -opposite
    rw [swapped,Equiv.swap_apply_of_ne_of_ne ie fi,neg i (noC i ni fi gi),wm]
    by_cases hit : i∈F <;> simp [hit,ie,gi,mcast] <;> abel
  · exact injOfPop C₁ W (fun v => by rw [wc,cp]; split <;> decide)
  · intro i ni j nj eq
    exact injOfPop D W (fun v => by simp [wd]) i (mem_sdiff.mpr ⟨mem_univ _,ni⟩)
      j (mem_sdiff.mpr ⟨mem_univ _,nj⟩) eq
  · intro i ci j cj eq
    rw [swapZ i ci,swapZ j cj,add_left_inj] at eq
    have swmem (b) (cb : b∈C₁) : Equiv.swap e f b∈C₀ := by
      by_cases be : b=e
      · subst b; simpa using fC
      · rw [Equiv.swap_apply_of_ne_of_ne be (cinfo cb).1]
        exact mem_of_mem_erase cb
    exact (Equiv.swap e f).injective (injOfPop C₀ x.val (fun v => by simp [clean]) _ (swmem i ci) _ (swmem j cj) eq)
  · refine ⟨T,?_⟩; change pop univ W T<2; simp [totalW,cp]
  · rw [plen]; exact budget m (by omega) F e g ge gF (cF e eC)
