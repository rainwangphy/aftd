import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1BothDeletionSidesRequired
import AFTD.Kb.GameTheoryEconomics.Ef1ItemExtensionCriterion
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ef1_two_fixed_sides_sharp

Topic: fair_division   Node: 4e7849300712

Provenance: original. Related work: OP-4560, Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf . Related theorem ef1_both_deletion_sides_required concerns a monotone binary exception and identical remaining agents. Here the reassignment bound is unconditional on the valuation profile given a feasible allocation. Its sharpness uses identical valuations for everyone. Experiments 90088 and 90091.

The following two assertions both hold. Say EfSwitch.One v X A when, for an observer with valuation v holding X, either for every slot j a shortening of X is worth at least v(A j), or for every j some shortening of A j is worth at most v(X). A shortening keeps the bundle or removes one item. Thus the observer can fix the deletion side across all comparisons. First, for every n ≥ 2, every finite number m of items, every profile v of n arbitrary real set functions and every complete allocation A satisfying EF1, there is a permutation p of the n slots such that giving A(p i) to each agent i weakly improves every agent's own value, preserves EF1 against every slot, and there are distinct i and j satisfying EfSwitch.One for their own valuation and new bundle against the list A of all slots. Second, for every n ≥ 4 there exists a real set function v on the bundles of n+1 items such that when all n agents value bundles by v a complete EF1 allocation exists, and for every complete EF1 allocation A with this common valuation no three distinct agents satisfy EfSwitch.One. That is, if i, j, k all satisfy it for the bundles A i, A j, A k respectively against A then i=j or j=k or i=k. Here the complete assignments are EfRestore.Parts satisfying EfRestore.Full, assigning each item exactly once with empty slots allowed. The EF1 comparisons are EfVacant.Test for every ordered pair, permitting at most one deletion in total from the two bundles, including the option of no deletion. EfRestore.Fair means existence of such an allocation.
-/

namespace EfSwitch
open Finset EfVacant EfRestore
variable {n m : ℕ}

def One (v : Bag m → ℝ) (X : Bag m) (A : Parts n m) : Prop :=
  (∀ j, ∃ Z, Short Z X ∧ v (A j) ≤ v Z) ∨ (∀ j, ∃ Z, Short Z (A j) ∧ v Z ≤ v X)

lemma bestOff (v : Bag m → ℝ) (A : Parts n m) (i b t : Fin n)
    (ib : i ≠ b) (full : Full A) (ok : Test v (A i) (A b))
    (bad : ¬ One v (A i) A)
    (best : ∀ j, j ≠ b → v (A j) ≤ v (A t)) :
    v (A i) < v (A t) ∧ ∀ j, ∃ Z, Short Z (A j) ∧ v Z ≤ v (A t) := by
  have h := (test_iff (EfRestore.apart full ib)).mp ok
  have rise : v (A i) < v (A t) := by
    by_contra! le
    apply bad
    rcases h with r | s
    · refine .inr (fun j => ?_)
      by_cases e : j = b
      · exact e.symm ▸ r
      exact ⟨_,.inl rfl,(best j e).trans le⟩
    · refine .inl (fun j => ?_)
      by_cases e : j = b
      · exact e.symm ▸ s
      exact ⟨_,.inl rfl,(best j e).trans le⟩
  refine ⟨rise,fun j => ?_⟩
  by_cases e : j = b
  · subst j
    rcases h with ⟨Z,hZ,hv⟩ | ⟨Z,hZ,hv⟩
    · exact ⟨Z,hZ,hv.trans rise.le⟩
    refine ⟨_,.inl rfl,?_⟩
    by_contra! lt
    apply bad
    refine .inl (fun j => ⟨Z,hZ,?_⟩)
    by_cases e : j = b
    · exact e.symm ▸ hv
    exact (best j e).trans (lt.le.trans hv)
  exact ⟨_,.inl rfl,best j e⟩

lemma cycleOn (T : Finset (Fin n)) (f : Fin n → Fin n) (ne : T.Nonempty)
    (step : ∀ i ∈ T, f i ∈ T) :
    ∃ S ⊆ T, S.Nonempty ∧ S.image f = S := by
  classical
  let E := T.powerset.filter fun S => S.Nonempty ∧ ∀ i ∈ S, f i ∈ S
  have ht : T ∈ E := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,ne,step⟩
  obtain ⟨S,hs,lo⟩ := E.exists_min_image Finset.card ⟨T,ht⟩
  obtain ⟨st,sn,cl⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp st
  have fs : S.image f ⊆ S := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact cl x hx
  have mem : S.image f ∈ E := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (fs.trans sub),sn.image f,?_⟩
    exact fun i hi => mem_image_of_mem f (fs hi)
  exact ⟨S,sub,sn,eq_of_subset_of_card_le fs (lo _ mem)⟩

lemma two {n m : ℕ} (hn : 2 ≤ n) (v : Values n m) (A : Parts n m)
    (full : Full A) (ok : ∀ i j, Test (v i) (A i) (A j)) :
    ∃ p : Equiv.Perm (Fin n), (∀ i, v i (A i) ≤ v i (A (p i))) ∧
    (∀ i j, Test (v i) (A (p i)) (A (p j))) ∧
    ∃ i j, i ≠ j ∧ One (v i) (A (p i)) A ∧ One (v j) (A (p j)) A := by
  classical
  by_cases pair : ∃ i j, i ≠ j ∧ One (v i) (A i) A ∧ One (v j) (A j) A
  · exact ⟨Equiv.refl _,fun _ => le_rfl,ok,pair⟩
  have exc : ∃ b, ∀ i, i ≠ b → ¬ One (v i) (A i) A := by
    by_cases ex : ∃ b, One (v b) (A b) A
    · obtain ⟨b,hb⟩ := ex
      exact ⟨b,fun i ib hi => pair ⟨i,b,ib,hi,hb⟩⟩
    exact ⟨⟨0,by omega⟩,fun i _ hi => ex ⟨i,hi⟩⟩
  obtain ⟨b,bad⟩ := exc
  let T := (univ : Finset (Fin n)).erase b
  have mem (i) : i ∈ T ↔ i ≠ b := by simp [T]
  have ne : T.Nonempty := by
    apply card_pos.mp
    unfold T
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  choose f step best using fun i => T.exists_max_image (fun j => v i (A j)) ne
  have improve (i) (hi : i ∈ T) :=
    bestOff (v i) A i b (f i) ((mem i).mp hi) full (ok i b) (bad i ((mem i).mp hi))
      (fun j hj => best i j ((mem j).mpr hj))
  obtain ⟨S,sub,sn,fs⟩ := cycleOn T f ne (fun i _ => step i)
  let g (i : Fin n) := if i ∈ S then f i else i
  have sur : Function.Surjective g := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨j,hj,e⟩ := mem_image.mp (show i ∈ S.image f by rwa [fs])
      exact ⟨j,by simp [g,hj,e]⟩
    exact ⟨i,by simp [g,hi]⟩
  let p : Equiv.Perm (Fin n) := Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr sur,sur⟩
  have pin (i) (hi : i ∈ S) : p i = f i := if_pos hi
  have pout (i) (hi : i ∉ S) : p i = i := if_neg hi
  have uni (i) (hi : i ∈ S) : One (v i) (A (p i)) A := by
    rw [pin i hi]
    exact .inr (improve i (sub hi)).2
  refine ⟨p,?_,?_,?_⟩
  · intro i
    by_cases hi : i ∈ S
    · rw [pin i hi]
      exact (improve i (sub hi)).1.le
    rw [pout i hi]
  · intro i j
    by_cases hi : i ∈ S
    · by_cases h : p i = p j
      · rw [h]
        exact .inl le_rfl
      apply (test_iff (EfRestore.apart full h)).mpr
      rw [pin i hi]
      exact .inl ((improve i (sub hi)).2 (p j))
    rw [pout i hi]
    exact ok i (p j)
  · obtain ⟨i,hi⟩ := sn
    have fi : f i ∈ S := fs ▸ mem_image_of_mem f hi
    refine ⟨i,f i,?_,uni i hi,uni _ fi⟩
    intro he
    have lt := (improve i (sub hi)).1
    rw [← he] at lt
    exact (lt_irrefl _ lt)

end EfSwitch

namespace EfTight
open Finset EfVacant EfRestore
variable {n : ℕ}

def rate (X : Bag (n+1)) : ℕ :=
  if X.card = 0 then n+4
  else if Fin.last n ∈ X then
    if X.card = 1 then n+2 else n+5
  else if n ≤ X.card then n+5
  else if X.card = 1 then (∑ i ∈ X, i.val)
  else if X.card = 2 then n+1 else n+3

noncomputable def u (X : Bag (n+1)) : ℝ := (rate X : ℝ)

variable {X Y : Bag (n+1)} {A : Parts n (n+1)} {p : Fin n}
lemma sizes (d : Short Y X) : Y.card ≤ X.card ∧ X.card ≤ Y.card + 1 := EfSides.sizes d

lemma single (hn : 4 ≤ n) (h : X.card = 1) (a : Fin.last n ∉ X) :
    rate X ≤ n := by
  obtain ⟨i,rfl⟩ := card_eq_one.mp h
  simp [rate,a,show ¬n ≤ 1 by omega]
  exact Nat.le_of_lt_succ i.isLt

lemma topp (hn : 4 ≤ n) (X : Bag (n+1)) :
    rate X ≤ n+5 ∧ (X.card ≤ 1 → rate X ≤ n+4) := by
  by_cases g : X.card = 1
  · by_cases q : Fin.last n ∈ X
    · unfold rate; split_ifs <;> omega
    have := single hn g q
    omega
  unfold rate
  split_ifs <;> omega

lemma large (hn : 4 ≤ n) (h : 2 ≤ X.card) (d : Short Y X)
    (b : Fin.last n ∈ X ∨ n ≤ X.card) : rate X = n+5 ∧
    (3 ≤ X.card → n+1 ≤ rate Y) ∧
    (n ≤ X.card → n+2 ≤ rate Y) ∧
    (n+1 ≤ X.card → rate Y = n+5) := by
  have s := sizes d
  constructor
  · unfold rate; split_ifs <;> first | omega | tauto
  unfold rate
  split_ifs <;> omega

lemma compare (ok : Test u X Y) (sep : Disjoint X Y) :
    (∃ Z, Short Z X ∧ rate Y ≤ rate Z) ∨ (∃ Z, Short Z Y ∧ rate Z ≤ rate X) := by
  simpa only [u, Nat.cast_le] using ((test_iff sep).mp ok).symm

lemma pairSum (f : Full A) {i j : Fin n} (e : i ≠ j) :
    (A i).card + (A j).card ≤ n+1 := by
  rw [← card_union_of_disjoint (EfRestore.apart f e)]
  simpa using card_le_univ (A i ∪ A j)

lemma other (f : Full A) (hp : Fin.last n ∈ A p) {i} (ne : i ≠ p) :
    Fin.last n ∉ A i := fun h => ne ((f _).unique h hp)

lemma positive (hn : 4 ≤ n) (f : Full A) (hp : Fin.last n ∈ A p)
    (ok : ∀ i j, Test u (A i) (A j)) (e : Fin n) : 1 ≤ (A e).card := by
  have sp := card_pos.mpr (show (A p).Nonempty from ⟨_,hp⟩)
  by_contra! h
  have empty : (A e).card = 0 := by omega
  have ep : e ≠ p := fun he => by subst e; omega
  have one (i) (ne : i ≠ p) : (A i).card ≤ 1 := by
    by_contra! two
    have qi := other f hp ne
    have et : i ≠ e := fun v => by subst i; omega
    by_cases a : n ≤ (A i).card
    · have p1 : (A p).card = 1 := by have := pairSum f ne; omega
      have pr : rate (A p) = n+2 := by simp [rate,p1,hp]
      rcases compare (ok p i) (EfRestore.apart f (Ne.symm ne)) with ⟨Z,d,t⟩|⟨Z,d,t⟩
      · have l := (large hn two (.inl rfl) (Or.inr a)).1
        have := (topp hn Z).2 (by have := sizes d; omega)
        omega
      have l := sizes d
      have qz : Fin.last n ∉ Z := fun h => qi (EfRestore.subset d h)
      have : n+3 ≤ rate Z := by unfold rate; split_ifs <;> omega
      omega
    have er : rate (A e) = n+4 := by simp [rate,empty]
    have low (Z) (d : Short Z (A i)) : rate Z < n+4 := by
      have z := sizes d
      have qz : Fin.last n ∉ Z := fun h => qi (EfRestore.subset d h)
      by_cases s : Z.card = 1
      · have := single hn s qz; omega
      unfold rate; split_ifs <;> omega
    rcases compare (ok i e) (EfRestore.apart f et) with ⟨Z,d,t⟩|⟨Z,d,t⟩
    · exact (low Z d).not_ge (er ▸ t)
    have : Z.card = 0 := by have := sizes d; omega
    have l := low _ (.inl rfl)
    rw [rate,this,if_pos rfl] at t
    omega
  have three : 3 ≤ (A p).card := by
    by_contra! bad
    have b (i) : (A i).card + (if i=e then 1 else 0) ≤ 1 + (if i=p then 1 else 0) := by
      by_cases ip : i = p
      · subst i; simp [Ne.symm ep]; omega
      have := one i ip
      by_cases ie : i=e
      · subst i; simp [empty]
      simp only [ie,ip,if_false]; omega
    have T := sum_le_sum (s := univ) (fun i _ => b i)
    simp [sum_add_distrib,EfSides.total f] at T
  have zero (i) (ne : i ≠ p) : (A i).card = 0 := by
    by_contra! nz
    have r := single hn (show (A i).card = 1 by have := one i ne; omega) (other f hp ne)
    rcases compare (ok i p) (EfRestore.apart f ne) with ⟨Z,d,t⟩|⟨Z,d,t⟩
    · have := (topp hn Z).2 (by have := sizes d; have := one i ne; omega)
      have l := (large hn (by omega : 2 ≤ (A p).card) (.inl rfl) (Or.inl hp)).1
      omega
    have l := (large hn (by omega : 2 ≤ (A p).card) d (Or.inl hp)).2.1 three
    omega
  have all : n+1 ≤ (A p).card := by
    have b (i) : (A i).card = if i=p then (A p).card else 0 := by
      split <;> rename_i h
      · rw [h]
      exact zero i h
    have T := sum_congr (show (univ : Finset (Fin n)) = univ from rfl) (fun i _ => b i)
    simp [EfSides.total f] at T
    omega
  rcases compare (ok e p) (EfRestore.apart f ep) with ⟨Z,d,t⟩|⟨Z,d,t⟩
  · have := (topp hn Z).2 (by have := sizes d; omega)
    have l := (large hn (by omega : 2 ≤ (A p).card) (.inl rfl) (Or.inl hp)).1
    omega
  have l := (large hn (by omega : 2 ≤ (A p).card) d (Or.inl hp)).2.2.2 all
  have := (topp hn (A e)).2 (by omega)
  omega

lemma shape (hn : 4 ≤ n) (f : Full A) (hp : Fin.last n ∈ A p)
    (ok : ∀ i j, Test u (A i) (A j)) :
    (A p).card = 2 ∧ ∀ i, i ≠ p → (A i).card = 1 := by
  have pos := positive hn f hp ok
  have bound (i) : (A i).card ≤ 2 := by
    by_contra! big
    have b (j) : 1 + (if j=i then 2 else 0) ≤ (A j).card := by
      by_cases e : j = i
      · subst j; simp; omega
      simp only [if_neg e, add_zero]; exact pos j
    have T := sum_le_sum (s := univ) (fun j _ => b j)
    simp [sum_add_distrib,EfSides.total f] at T
  have two : (A p).card = 2 := by
    by_contra! g
    have p1 : (A p).card = 1 := by have := bound p; have := pos p; omega
    have b (i) : (A i).card ≤ 1 := by
      by_cases ip : i=p
      · rw [ip,p1]
      by_contra! big
      have si : (A i).card = 2 := by have := bound i; omega
      have q := other f hp ip
      have vi : rate (A i) = n+1 := by simp [rate,q,si,show ¬n ≤ 2 by omega]
      have vp : rate (A p) = n+2 := by simp [rate,hp,p1]
      rcases compare (ok i p) (EfRestore.apart f ip) with ⟨Z,d,t⟩|⟨Z,d,t⟩
      · rcases d with rfl|⟨x,hx,rfl⟩
        · omega
        have v := single hn (show ((A i).erase x).card = 1 by
          rw [card_erase_of_mem hx,si]) (fun hw => q (mem_of_mem_erase hw))
        omega
      rcases d with rfl|⟨x,hx,rfl⟩
      · omega
      have : ((A p).erase x).card = 0 := by rw [card_erase_of_mem hx,p1]
      rw [rate,this,if_pos rfl] at t
      omega
    have T := sum_le_sum (s := univ) (fun j _ => b j)
    simp [EfSides.total f] at T
  refine ⟨two,?_⟩
  intro i ne
  by_contra! no
  have b (j) : 1 + (if j=i then 1 else 0) + (if j=p then 1 else 0) ≤ (A j).card := by
    by_cases ji : j = i
    · subst j; simp [ne]; have := pos i; omega
    by_cases jp : j=p
    · subst j; simp [ji,two]
    simp only [if_neg ji,if_neg jp,add_zero]; exact pos j
  have T := sum_le_sum (s := univ) (fun j _ => b j)
  simp [sum_add_distrib,EfSides.total f] at T

lemma fixed (hn : 4 ≤ n) (f : Full A) (hp : Fin.last n ∈ A p)
    (ok : ∀ i j, Test u (A i) (A j)) {i j : Fin n} (ip : i ≠ p) (jp : j ≠ p)
    (oi : EfSwitch.One u (A i) A) (oj : EfSwitch.One u (A j) A) : i = j := by
  obtain ⟨sp,ds⟩ := shape hn f hp ok
  have vp : rate (A p) = n+5 := by simp [rate,sp,hp]
  have le (k l : Fin n) (kp : k ≠ p) (lp : l ≠ p) (w : EfSwitch.One u (A k) A) :
      rate (A l) ≤ rate (A k) := by
    rcases w with w|w
    · obtain ⟨Z,d,t⟩ := w p
      simp only [u,Nat.cast_le] at t
      have := (topp hn Z).2 (by have := sizes d; have := ds k kp; omega)
      omega
    obtain ⟨Z,d,t⟩ := w l
    simp only [u,Nat.cast_le] at t
    rcases d with rfl|⟨x,hx,rfl⟩
    · exact t
    have s := single hn (ds l lp) (other f hp lp)
    have : ((A l).erase x).card = 0 := by rw [card_erase_of_mem hx,ds l lp]
    rw [rate,this,if_pos rfl] at t
    omega
  have e := le_antisymm (le i j ip jp oi) (le j i jp ip oj)
  obtain ⟨x,sx⟩ := card_eq_one.mp (ds i ip)
  obtain ⟨y,sy⟩ := card_eq_one.mp (ds j jp)
  have a := other f hp ip
  have b := other f hp jp
  simp only [rate,a,b,ds i ip,ds j jp,show ¬n ≤ 1 by omega,if_false,if_true,one_ne_zero] at e
  simp [sx,sy] at e
  have xy : y = x := Fin.ext e
  subst y
  exact (f x).unique (by simp [sx]) (by simp [sy])

lemma existsFair (hn : 4 ≤ n) : Fair (fun _ : Fin n => @u n) := by
  let a : Fin n := ⟨0,by omega⟩
  let A : Parts n (n+1) := fun i =>
    if i = a then {Fin.last n, a.castSucc} else {i.castSucc}
  have last (i : Fin n) : Fin.last n ∈ A i ↔ i = a := by
    by_cases e : i=a
    · simp [A,e]
    simp [A,e, ne_of_gt (Fin.castSucc_lt_last i)]
  have cast (i j : Fin n) : i.castSucc ∈ A j ↔ j=i := by
    by_cases e : j=a
    · simp [A,e,Fin.castSucc_ne_last,eq_comm]
    simp [A,e,eq_comm]
  have f : Full A := by
    intro x
    refine Fin.lastCases ?_ (fun i => ?_) x
    · exact ⟨a,(last a).mpr rfl,fun j hj => (last j).mp hj⟩
    exact ⟨i,(cast i i).mpr rfl,fun j hj => (cast i j).mp hj⟩
  have va : rate (A a) = n+5 := by
    have c : (A a).card = 2 := by
      simp [A,ne_of_gt (Fin.castSucc_lt_last a)]
    simp [rate,c,(last a).mpr rfl]
  have vi (i) (e : i ≠ a) : rate (A i) = i.val := by
    have z : Fin.last n ∉ A i := fun t => e ((last i).mp t)
    have c : (A i).card = 1 := by simp [A,e]
    simp [rate,c,z,show ¬n ≤ 1 by omega]
    simp [A,e]
  refine ⟨A,f,?_⟩
  intro i j
  by_cases e : i=a
  · subst i; left
    simp only [u,Nat.cast_le,va]
    exact (topp hn _).1
  by_cases h : j=a
  · subst j
    rw [test_iff (EfRestore.apart f e)]
    left
    refine ⟨_,.inr ⟨_,(last a).mpr rfl,rfl⟩,?_⟩
    have rem : (A a).erase (Fin.last n) = {a.castSucc} := by
      simp [A,ne_of_gt (Fin.castSucc_lt_last a)]
    simp only [u,Nat.cast_le,vi i e,rem]
    simp [rate,show ¬n ≤ 1 by omega,show n ≠ 0 by omega,a]
  by_cases eij : i=j
  · subst i; exact .inl le_rfl
  rw [test_iff (EfRestore.apart f eij)]
  right
  refine ⟨_,.inr ⟨_,(cast i i).mpr rfl,rfl⟩,?_⟩
  simp only [u,Nat.cast_le,vi j h]
  have empty : (A i).erase i.castSucc = ∅ := by simp [A,e]
  rw [empty,rate,card_empty,if_pos rfl]
  omega
end EfTight

open EfVacant EfRestore in
theorem ef1_two_fixed_sides_sharp :
    (∀ n m : ℕ, 2 ≤ n → ∀ (v : Values n m) (A : Parts n m), Full A →
      (∀ i j, Test (v i) (A i) (A j)) →
      ∃ p : Equiv.Perm (Fin n), (∀ i, v i (A i) ≤ v i (A (p i))) ∧
        (∀ i j, Test (v i) (A (p i)) (A (p j))) ∧
        ∃ i j, i ≠ j ∧ EfSwitch.One (v i) (A (p i)) A ∧ EfSwitch.One (v j) (A (p j)) A) ∧
    (∀ n : ℕ, 4 ≤ n → ∃ v : Bag (n+1) → ℝ, Fair (fun _ : Fin n => v) ∧
      ∀ A : Parts n (n+1), Full A → (∀ i j, Test v (A i) (A j)) →
      ∀ i j k, EfSwitch.One v (A i) A → EfSwitch.One v (A j) A →
        EfSwitch.One v (A k) A → i = j ∨ j = k ∨ i = k) := by
  refine ⟨fun _ _ hn v A f ok => EfSwitch.two hn v A f ok,?_⟩
  intro n hn
  refine ⟨EfTight.u,EfTight.existsFair hn,?_⟩
  intro A f ok i j k hi hj hk
  obtain ⟨p,hp,_⟩ := f (Fin.last n)
  by_contra! bad
  obtain ⟨ne,ne',ne''⟩ := bad
  by_cases ip : i = p
  · subst i
    exact ne' (EfTight.fixed hn f hp ok (Ne.symm ne) (Ne.symm ne'') hj hk)
  by_cases jp : j = p
  · subst j
    exact ne'' (EfTight.fixed hn f hp ok ip (Ne.symm ne') hi hk)
  exact ne (EfTight.fixed hn f hp ok ip jp hi hj)
