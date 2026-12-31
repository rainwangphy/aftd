import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxPriorityDoubleInsertion
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.EfxPartialReplacementBarrier
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.EfxRainbowForcedOrder

/-!
# efx_priority_closed_walk

Topic: fair_division   Node: ad0fb660a0bf

Provenance: helper lemma. OP-7, IN-3640. Partial EFX via a fixed priority bundle. Compare arXiv:2102.10654, Sections 4 and 5.

At a priority optimum there is no positive-length closed simple walk with disjoint offers drawn from earlier and current seats and spares, whose steps give the next agent a safe gain directly or by passing through the priority agent off the walk.
-/

-- The slot at r holds the current donor seat. Keep unspent goods free and future donors untouched.
-- A second visit to v would yield two disjoint vacancies, both better for v.
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500
namespace EfxPriorityPool
open Finset EfxReach EfxRainbow
variable {n m : ℕ} (u : Fin n → Fin m → ℝ) (X : Table n m) (v : Fin n)

def hold (r : Fin n) (Q : Fin n → Prop) (D : Bag m) (flag : Prop) : Prop :=
  ∃ Y : Table n m, is_partial_allocation Y ∧ D ⊆ Y r ∪ spare Y ∧
    (∀ i, i ≠ r → Y i = X i ∨ gets u X i (Y i)) ∧
    (∀ i, Q i → Y i = X i) ∧ (flag → gets u X v (Y v))

def via (D : Bag m) (j : Fin n) : Prop :=
  ∃ A ⊆ D, gets u X v A ∧ ∃ C ⊆ X v ∪ D, Disjoint A C ∧ gets u X j C

def action (D : Bag m) (j : Fin n) : Prop :=
  (∃ T ⊆ D, gets u X j T) ∨ via u X v D j

def edge (i : Fin n) (g : Fin m) (j : Fin n) : Prop :=
  action u X v (insert g (X i)) j

lemma init (hx : pass u X) (r) {Q : Fin n → Prop} {D} (sub : D ⊆ X r ∪ spare X) :
    hold u X v r Q D False := ⟨X,hx.1,sub,fun _ _ => Or.inl rfl,
      fun _ _ => rfl,False.elim⟩

lemma distribute {Y : Table n m} (hd : is_partial_allocation Y) {r A L}
    (_has : A ⊆ Y r ∪ spare Y) (hl : L ⊆ Y r ∪ spare Y) (dis : Disjoint A L) :
    L ⊆ spare (Function.update Y r A) := by
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
  by_cases ir : i = r
  · subst i;rw [Function.update_self];exact fun h => disjoint_left.mp dis h hx
  rw [Function.update_of_ne ir]
  rcases mem_union.mp (hl hx) with h|h
  · exact fun bad => disjoint_left.mp (hd i r ir) bad h
  exact (mem_filter.mp h).2 i

lemma shoot (B : Best u X v) {r Q D flag} (h : hold u X v r Q D flag)
    {j} (free : j ≠ r → Q j) {A L} (sub : A ⊆ D) (gain : gets u X j A)
    (hl : L ⊆ D) (dis : Disjoint A L) {P : Fin n → Prop}
    (untouched : ∀ i, P i → Q i ∧ i ≠ r ∧ i ≠ j) :
    j ≠ r ∧ hold u X v r P (X j ∪ L) ((flag ∧ v ≠ r) ∨ j = v) := by
  obtain ⟨Y,hd,hs,rest,fixed,inc⟩ := h
  let Z := Function.update Y r A
  have eq : Z r = A := Function.update_self _ _ _
  have same (i) (ir : i ≠ r) : Z i = Y i := Function.update_of_ne ir _ _
  have dz : is_partial_allocation Z := separate r Y hd (sub.trans hs)
  have nz : L ⊆ spare Z := distribute hd (sub.trans hs) (hl.trans hs) dis
  have ok (i) (ir : i ≠ r) : Z i = X i ∨ gets u X i (Z i) := by
    rw [same i ir];exact rest i ir
  have jr : j ≠ r := by
    rintro rfl
    have step (i) : Z i = X i ∨ gets u X i (Z i) := by
      by_cases ij : i = j
      · subst i;rw [eq];exact Or.inr gain
      exact ok i ij
    exact nope u X v B Z dz step j (by rw [eq];exact gain.2)
  let p := Equiv.swap j r
  have pj : p j = r := Equiv.swap_apply_left _ _
  have pr : p r = j := Equiv.swap_apply_right _ _
  have pi (i) (ij : i ≠ j) (ir : i ≠ r) : p i = i := Equiv.swap_apply_of_ne_of_ne ij ir
  refine ⟨jr,fun i => Z (p i),fun i t it => dz _ _ (p.injective.ne it),?_,?_,?_,?_⟩
  · apply union_subset
    · change X j ⊆ Z (p r) ∪ _
      rw [pr,same _ jr,fixed j (free jr)];exact subset_union_left
    intro x hx
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun i => (mem_filter.mp (nz hx)).2 (p i)⟩)
  · intro i ir
    change Z (p i) = X i ∨ gets u X i (Z (p i))
    by_cases ij : i = j
    · subst i;rw [pj,eq];exact Or.inr gain
    rw [pi i ij ir];exact ok i ir
  · intro i hi
    obtain ⟨qi,ir,ij⟩ := untouched i hi
    change Z (p i) = X i
    rw [pi i ij ir,same _ ir,fixed _ qi]
  intro hv
  change gets u X v (Z (p v))
  by_cases jv : j = v
  · rw [← jv,pj,eq];exact gain
  obtain ⟨flag',vr⟩ := hv.resolve_right jv
  rw [pi v (Ne.symm jv) vr,same _ vr]
  exact inc flag'

lemma block (B : Best u X v) {r Q D flag} (h : hold u X v r Q D flag)
    (rv : r ≠ v) {A} (sub : A ⊆ D) (gain : gets u X v A) :
    ¬ flag ∧ hold u X v r (fun i => Q i ∧ i ≠ r ∧ i ≠ v)
      (X v ∪ (D \ A)) True := by
  have fixed : hold u X v r (fun i => Q i ∨ i = v) D flag := by
    obtain ⟨Y,hd,hs,rest,old,inc⟩ := h
    refine ⟨Y,hd,hs,rest,fun i hi => ?_,inc⟩
    rcases hi with hi|rfl
    · exact old i hi
    rcases rest i rv.symm with eq|g
    · exact eq
    let Z := Function.update Y r A
    have dz : is_partial_allocation Z := separate r Y hd (sub.trans hs)
    have zr : Z r = A := Function.update_self _ _ _
    have eq (j) (ne : j ≠ r) : Z j = Y j := Function.update_of_ne ne _ _
    exact (efx_priority_double_insertion u X i B Z dz r rv (by rw [eq _ rv.symm];exact g)
      (by rw [zr];exact gain) (fun j jr _ => by rw [eq _ jr];exact rest _ jr)).elim
  have off : ¬ flag := by
    intro hf
    obtain ⟨Y,_,_,_,old,inc⟩ := fixed
    have gh := (inc hf).2
    rw [old _ (Or.inr rfl)] at gh
    exact (lt_irrefl _ gh)
  have st := (shoot u X v B fixed (j:=v) (fun _ => Or.inr rfl) sub gain
    (show D \ A ⊆ D from sdiff_subset) (by exact disjoint_sdiff_self_right)
    (P:=fun i => Q i ∧ i ≠ r ∧ i ≠ v)
    (fun i hi => ⟨Or.inl hi.1,hi.2⟩)).2
  simpa using And.intro off st

def run (p : ℕ → Fin n) (l : ℕ) (D : ℕ → Bag m) (i : ℕ) (mark : Prop) : Prop :=
  ((∃ T ⊆ D i, gets u X (p (i+1)) T) ∧ ¬mark) ∨
  ((∀ j, j < l → p j ≠ v) ∧ via u X v (D i) (p (i+1)))

lemma jump (B : Best u X v) {r Q D flag} (h : hold u X v r Q D flag)
    {j} (free : j ≠ r → Q j) {A L} (sub : A ⊆ D) (hl : L ⊆ D) (dis : Disjoint A L)
    {P : Fin n → Prop} (keep : ∀ i, P i → Q i ∧ i ≠ r ∧ i ≠ j)
    {mark : Prop} (on : flag → v ≠ r)
    (go : ((∃ T ⊆ A, gets u X j T) ∧ ¬mark) ∨
       (v ≠ r ∧ v ≠ j ∧ ¬P v ∧ via u X v A j)) :
    ¬(flag ∧ mark) ∧ j ≠ r ∧ hold u X v r P (X j ∪ L) (flag ∨ mark) := by
  rcases go with ⟨⟨T,ts,gain⟩,neg⟩|⟨vr,vj,np,M,ms,mg,T,ts,mt,tg⟩
  · obtain ⟨jr,ext⟩ := shoot u X v B h free (ts.trans sub) gain hl
      (Disjoint.mono_left ts dis) keep
    obtain ⟨Y,hd,subs,ok,fix,paid⟩ := ext
    exact ⟨fun h => neg h.2,jr,Y,hd,subs,ok,fix,fun co =>
      paid (Or.inl ⟨co.resolve_right neg,on (co.resolve_right neg)⟩)⟩
  obtain ⟨nf,st⟩ := block u X v B h vr.symm (ms.trans sub) mg
  have le : T ⊆ X v ∪ (D \ M) := by
    intro x hx
    rcases mem_union.mp (ts hx) with a|a
    · exact mem_union_left _ a
    exact mem_union_right _ (mem_sdiff.mpr ⟨sub a,fun bad => disjoint_left.mp mt bad hx⟩)
  have subL : L ⊆ X v ∪ (D \ M) := fun x hx => mem_union_right _
    (mem_sdiff.mpr ⟨hl hx,fun bad => disjoint_left.mp dis (ms bad) hx⟩)
  have ds : Disjoint T L := by
    apply disjoint_left.mpr
    intro x hx hh
    rcases mem_union.mp (ts hx) with xv|ax
    · obtain ⟨Y,hd,s,rest,_,_⟩ := h
      rcases rest v vr with ev|win
      · rw [← ev] at xv
        rcases mem_union.mp (s (hl hh)) with hr|hr
        · exact disjoint_left.mp (hd _ _ vr) xv hr
        exact (mem_filter.mp hr).2 v xv
      let Z := Function.update Y r M
      have dz : is_partial_allocation Z := separate r Y hd (ms.trans (sub.trans s))
      exact efx_priority_double_insertion u X v B Z dz r vr.symm (by simp only [Z,Function.update_of_ne vr];exact win)
        (by simp only [Z,Function.update_self];exact mg)
        (fun j jr _ => by simp only [Z,Function.update_of_ne jr];exact rest _ jr)
    exact disjoint_left.mp dis ax hh
  obtain ⟨jr,Y,hd,subs,ok,fix,paid⟩ := shoot u X v B st (j:=j)
    (fun jr => ⟨free jr,jr,vj.symm⟩) le tg subL ds
    (P:=P) (fun i hi => by
      obtain ⟨qi,ir,ij⟩ := keep i hi
      exact ⟨⟨qi,ir,fun eq => np (eq ▸ hi)⟩,ir,ij⟩)
  exact ⟨fun h => nf h.1,jr,Y,hd,subs,ok,fix,fun _ => paid (Or.inl ⟨trivial,vr⟩)⟩

end EfxPriorityPool
-- Stock at step i consists of unused goods from the prefix and the original spares.
-- Each step consumes a disjoint part of this stock.
set_option maxHeartbeats 2300000
set_option maxRecDepth 3500
namespace EfxPriorityPool
open Finset EfxReach EfxRainbow
variable {n m : ℕ} (u : Fin n → Fin m → ℝ) (X : Table n m) (v : Fin n)

def fromBefore (p : ℕ → Fin n) (i : ℕ) : Bag m :=
  spare X ∪ (range (i+1)).biUnion (fun t => X (p t))
def stock (p : ℕ → Fin n) (D : ℕ → Bag m) (i : ℕ) : Bag m :=
  (fromBefore X p i) \ (range i).biUnion D
def separateAt (D : ℕ → Bag m) (l : ℕ) : Prop :=
  ∀ i, i < l → ∀ j, j < l → i ≠ j → Disjoint (D i) (D j)

lemma stock_has {p : ℕ → Fin n} {D : ℕ → Bag m} {l}
    (sub : ∀ i, i < l → D i ⊆ fromBefore X p i)
    (dis : separateAt D l) (i) (hi : i < l) : D i ⊆ stock X p D i := by
  intro g hg
  apply mem_sdiff.mpr
  refine ⟨sub i hi hg,?_⟩
  intro bad
  obtain ⟨j,hj,hm⟩ := mem_biUnion.mp bad
  have jlt := mem_range.mp hj
  exact disjoint_left.mp (dis i hi j (by omega) (by omega)) hg hm

lemma next_stock (p : ℕ → Fin n) (D : ℕ → Bag m) (i : ℕ) :
    stock X p D (i+1) ⊆ X (p (i+1)) ∪ (stock X p D i \ D i) := by
  intro g hg
  obtain ⟨sub,no⟩ := mem_sdiff.mp hg
  by_cases h : g ∈ X (p (i+1))
  · exact mem_union_left _ h
  apply mem_union_right _
  have ng : g ∉ D i := fun hh => no (mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),hh⟩)
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨?_,?_⟩,ng⟩
  · rcases mem_union.mp sub with h'|h'
    · exact mem_union_left _ h'
    obtain ⟨t,ht,gt⟩ := mem_biUnion.mp h'
    have hh := mem_range.mp ht
    have ne : t ≠ i+1 := by rintro rfl;exact h gt
    exact mem_union_right _ (mem_biUnion.mpr ⟨t,mem_range.mpr (by omega),gt⟩)
  intro bad
  obtain ⟨j,hj,hm⟩ := mem_biUnion.mp bad
  exact no (mem_biUnion.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hj)),hm⟩)

def future (p : ℕ → Fin n) (l i : ℕ) (b : Fin n) := ∃ j, i < j ∧ j < l ∧ p j = b

lemma drive (B : Best u X v) {l} {p : ℕ → Fin n} {V}
    (sp : seqOn V p l) (spos : 0 < l) {D : ℕ → Bag m}
    {steps : ℕ} (sub : ∀ i, i < steps → D i ⊆ fromBefore X p i)
    (dis : separateAt D steps)
    (mark : ℕ → Prop)
    (go : ∀ i, i < steps → run u X v p l D i (mark i))
    (i) (hi : i ≤ steps)
    (avoid : ∀ j, j < i → p (j+1) = p 0 ∨ j+1 < l) :
    hold u X v (p 0) (future p l i) (stock X p D i) (∃ j < i, mark j) ∧
    (∀ j, j < i → p (j+1) ≠ p 0) ∧
    (∀ j, j < i → ∀ k, k < j → mark j → ¬ mark k) ∧
    ((∃ j < i, mark j) → v ≠ p 0) := by
  induction i with
  | zero =>
    have hs : stock X p D 0 ⊆ X (p 0) ∪ spare X := by
      simp [stock,fromBefore,union_comm]
    simp only [not_lt_zero,false_and,exists_false,IsEmpty.forall_iff,implies_true,
      and_true]
    exact init u X v B.hx _ hs
  | succ i ih =>
    obtain ⟨old,diff,one,on⟩ := ih (by omega) (fun j hj => avoid j (by omega))
    have hli : i < steps := hi
    have has : 0 < l := by
      rcases avoid i (by omega) with h|h
      · exact spos
      omega
    have free (ne : p (i+1) ≠ p 0) : future p l i (p (i+1)) :=
      ⟨i+1,by omega,(avoid i (by omega)).resolve_left ne,rfl⟩
    have keep (j) (hj : future p l (i+1) j) :
        future p l i j ∧ j ≠ p 0 ∧ j ≠ p (i+1) := by
      obtain ⟨t,ht,tl,rfl⟩ := hj
      exact ⟨⟨t,by omega,tl,rfl⟩,fun eq => by have := sp.2 t tl 0 (by omega) eq;omega,
        fun eq => by have := sp.2 t tl (i+1) (by omega) eq;omega⟩
    have cap := stock_has X sub dis i hli
    obtain ⟨no,ne,Y,hd,hs,rest,fix,f⟩ := jump u X v B old free cap
      (show stock X p D i \ D i ⊆ stock X p D i from sdiff_subset)
      (by exact disjoint_sdiff_self_right) keep (mark:=mark i) on (by
        rcases go i hli with direct|⟨ex,via⟩
        · exact Or.inl direct
        have vn := (ex 0 (by omega)).symm
        refine Or.inr ⟨vn,?_,?_,via⟩
        · rcases avoid i (by omega) with eq|lt
          · rw [eq];exact vn
          exact (ex _ lt).symm
        rintro ⟨t,_,tl,eq⟩;exact ex t tl eq)
    have seen : (∃ j < i+1, mark j) ↔ (∃ j < i, mark j) ∨ mark i := by
      constructor
      · rintro ⟨j,jl,hj⟩
        rcases (show j < i ∨ j = i by omega) with h|rfl
        · exact Or.inl ⟨j,h,hj⟩
        exact Or.inr hj
      rintro (⟨j,hj,h⟩|h)
      · exact ⟨j,by omega,h⟩
      exact ⟨i,by omega,h⟩
    refine ⟨⟨Y,hd,(next_stock X p D i).trans hs,rest,fix,fun t => f (seen.mp t)⟩,?_,?_,?_⟩
    · intro j hj
      rcases (show j < i ∨ j = i by omega) with h|rfl
      · exact diff j h
      exact ne
    · intro j hj k hk mj mk
      rcases (show j < i ∨ j = i by omega) with h|rfl
      · exact one j h k hk mj mk
      exact no ⟨⟨k,hk,mk⟩,mj⟩
    intro use
    rcases seen.mp use with ex|h
    · exact on ex
    rcases go i hli with t|t
    · exact (t.2 h).elim
    exact (t.1 0 (by omega)).symm

end EfxPriorityPool
open Finset EfxReach EfxRainbow EfxPriorityPool
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

theorem efx_priority_closed_walk {n m : ℕ} (u : Fin n → Fin m → ℝ) (X : Table n m) (v : Fin n)
    (B : Best u X v) {l} (pos : 0 < l) {p : ℕ → Fin n} {V}
    (sp : seqOn V p l) (endp : p l = p 0) {D : ℕ → Bag m}
    (sub : ∀ i, i < l → D i ⊆ fromBefore X p i)
    (dis : separateAt D l) (go : ∀ i, i < l → run u X v p l D i False) : False := by
  have avoid (j) (hj : j < l) : p (j+1) = p 0 ∨ j+1 < l := by
    by_cases h : j+1 = l
    · exact Or.inl (by rw [h,endp])
    exact Or.inr (by omega)
  have ne := (drive u X v B sp pos sub dis (fun _ => False) go l le_rfl avoid).2.1 (l-1) (by omega)
  rw [Nat.sub_add_cancel pos] at ne
  exact ne endp
