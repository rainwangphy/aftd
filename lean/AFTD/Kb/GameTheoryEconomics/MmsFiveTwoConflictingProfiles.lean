import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsThreeOccurrences
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mms_five_two_conflicting_profiles

Topic: fair_division   Node: 7fa243bf7e72

Provenance: helper lemma. OP-4106, arXiv:2612.31277 §4 via mms_block_selection. First conflicting supports for the trial method, experiments 74809 and 74817.

Five agents each have five pairwise disjoint classes of goods. Each class carries a monotone self-dual winning rule. Suppose every good belongs to at most three classes, or occurs only at label 4, or occurs only at label 4 for the first two agents and label 3 for the last three agents. Then choose one class per agent and pairwise disjoint winning sets for their classes.
-/

namespace MmsTwin
open Finset
abbrev I := Fin 5
abbrev L := I × I
abbrev T := I → I
abbrev Grouping := I → Equiv.Perm I

def free (i x : I) := i ≠ 0 → x ≠ 4 ∧ (i ≠ 1 → x ≠ 3)
def ordinary (l : L) := l.1 ≠ 0 ∧ free l.1 l.2
def full (x : T) := ∀ i, free i (x i)
def fits (i : I) (e : Equiv.Perm I) := i ≠ 0 → e 0 = 4 ∧ (i ≠ 1 → e i = 3)
def ok (g : Grouping) := ∀ i, fits i (g i)
def row (g : Grouping) (s : I) : T := fun i => g i s

lemma fits.free_iff {i : I} {e : Equiv.Perm I} (h : fits i e) (s : I) :
    free i (e s) ↔ (i ≠ 0 → s ≠ 0 ∧ (i ≠ 1 → s ≠ i)) := by
  constructor
  · intro hs n
    obtain ⟨f,k⟩ := hs n
    exact ⟨fun he => f (he ▸ (h n).1),fun m he => k m (by rw [he,(h n).2 m])⟩
  · intro hs n
    obtain ⟨f,k⟩ := hs n
    exact ⟨fun he => f (e.injective (he.trans (h n).1.symm)),
      fun m he => k m (e.injective (he.trans ((h n).2 m).symm))⟩

lemma fits.swap {i : I} {e : Equiv.Perm I} (h : fits i e) {x y : I}
    (fx : free i x) (fy : free i y) : fits i (e.trans (Equiv.swap x y)) := by
  intro n
  refine ⟨?_,fun m => ?_⟩
  · rw [Equiv.trans_apply,(h n).1,Equiv.swap_apply_of_ne_of_ne
      (Ne.symm (fx n).1) (Ne.symm (fy n).1)]
  rw [Equiv.trans_apply,(h n).2 m,Equiv.swap_apply_of_ne_of_ne
      (Ne.symm ((fx n).2 m)) (Ne.symm ((fy n).2 m))]

lemma fits.one {i : I} {e : Equiv.Perm I} (h : fits i e) : free i (e 1) :=
  (h.free_iff 1).mpr (fun _ => ⟨by decide,fun m => Ne.symm m⟩)

lemma init (i : I) : ∃ e : Equiv.Perm I, fits i e := by
  let f : Equiv.Perm I := Equiv.swap 0 4
  by_cases n : i = 0
  · exact ⟨f,fun h => (h n).elim⟩
  refine ⟨f.trans (Equiv.swap (f i) 3),fun _ => ⟨?_,fun _ => by simp⟩⟩
  rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (f.injective.ne (Ne.symm n))
    (show f 0 ≠ 3 by simp [f])]
  simp [f]

lemma at_one {i x : I} (fx : free i x) : ∃ e : Equiv.Perm I, fits i e ∧ e 1 = x := by
  obtain ⟨e,h⟩ := init i
  exact ⟨_,h.swap h.one fx,by simp⟩

lemma at_two {i x y s : I} (fx : free i x) (fy : free i y) (hxy : x ≠ y)
    (s0 : s ≠ 0) (s1 : s ≠ 1) (si : s ≠ i) :
    ∃ e : Equiv.Perm I, fits i e ∧ e 1 = x ∧ e s = y := by
  obtain ⟨e,h,rfl⟩ := at_one fx
  have fs := (h.free_iff s).mpr (fun _ => ⟨s0,fun _ => si⟩)
  exact ⟨_,h.swap fs fy,Equiv.swap_apply_of_ne_of_ne (e.injective.ne s1.symm) hxy,by simp⟩

lemma third (i x y : I) : ∃ z, free i z ∧ x ≠ z ∧ y ≠ z := by
  by_cases zero : x ≠ 0 ∧ y ≠ 0
  · exact ⟨0,fun _ => ⟨by decide,fun _ => by decide⟩,zero⟩
  by_cases one : x ≠ 1 ∧ y ≠ 1
  · exact ⟨1,fun _ => ⟨by decide,fun _ => by decide⟩,one⟩
  exact ⟨2,fun _ => ⟨by decide,fun _ => by decide⟩,by unfold I at *; omega⟩

lemma across {i x y s : I} (fx : free i x) (fy : free i y) (s1 : s ≠ 1) :
    ∃ e f : Equiv.Perm I, fits i e ∧ fits i f ∧ e 1 = x ∧ f 1 = y ∧ e s = f s := by
  obtain ⟨e,h,rfl⟩ := at_one fx
  by_cases ne : y ≠ e s
  · exact ⟨e,_,h,h.swap h.one fy,rfl,by simp,
      (Equiv.swap_apply_of_ne_of_ne (e.injective.ne s1) ne.symm).symm⟩
  have he : y = e s := not_not.mp ne
  subst y
  obtain ⟨z,fz,xz,yz⟩ := third i (e 1) (e s)
  have h' := h.swap fy fz
  let f := e.trans (Equiv.swap (e s) z)
  have fe : f 1 = e 1 := Equiv.swap_apply_of_ne_of_ne (e.injective.ne s1.symm) xz
  have fs : f s = z := by simp [f]
  refine ⟨f,_,h',h'.swap h.one fy,fe,?_,?_⟩
  · change Equiv.swap (e 1) (e s) (f 1) = _
    rw [fe,Equiv.swap_apply_left]
  · change f s = Equiv.swap (e 1) (e s) (f s)
    rw [fs,Equiv.swap_apply_of_ne_of_ne xz.symm yz.symm]

lemma group_of_full {x : T} (hx : full x) : ∃ g, ok g ∧ row g 1 = x := by
  choose g hg he using fun i => at_one (hx i)
  exact ⟨g,hg,funext he⟩

lemma paired {x y : T} (hx : full x) (hy : full y) (i b : I)
    (hb : free i b) (eq : x i = y i) (xb : x i ≠ b) :
    ∃ g h s, ok g ∧ ok h ∧ row g 1 = x ∧ row h 1 = y ∧ row g s = row h s ∧
      row g s i = b ∧ s ≠ 1 := by
  obtain ⟨s,s0,s1,si⟩ : ∃ s : I, s ≠ 0 ∧ s ≠ 1 ∧ s ≠ i := by
    by_cases e : i = 2
    · exact ⟨3,by decide,by decide,by subst i; decide⟩
    exact ⟨2,by decide,by decide,Ne.symm e⟩
  have each (k : I) : ∃ e f : Equiv.Perm I, fits k e ∧ fits k f ∧ e 1 = x k ∧ f 1 = y k ∧
      e s = f s ∧ (k = i → e s = b) := by
    by_cases ki : k = i
    · subst k
      obtain ⟨e,h,p,q⟩ := at_two (hx i) hb xb s0 s1 si
      exact ⟨e,e,h,h,p,p.trans eq,rfl,fun _ => q⟩
    obtain ⟨e,f,h,g,a,c,d⟩ := across (hx k) (hy k) s1
    exact ⟨e,f,h,g,a,c,d,fun w => (ki w).elim⟩
  choose g h hg hh a d r z using each
  exact ⟨g,h,s,hg,hh,funext a,funext d,funext r,z i rfl,s1⟩

def toggle (g : Grouping) (i s : I) : Grouping :=
  Function.update g i ((Equiv.swap 1 s).trans (g i))

lemma toggle_ok {g : Grouping} (hg : ok g) {i s} (hf : free i (row g s i)) :
    ok (toggle g i s) := by
  intro k
  by_cases ki : k = i
  · subst k
    have eq : (Equiv.swap 1 s).trans (g i) = (g i).trans (Equiv.swap (g i 1) (g i s)) := by
      ext x
      by_cases e : x = 1
      · subst x; simp
      by_cases f : x = s
      · subst x; simp
      rw [Equiv.trans_apply,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne e f,
        Equiv.swap_apply_of_ne_of_ne ((g i).injective.ne e) ((g i).injective.ne f)]
    simp only [toggle,Function.update_self,eq]
    exact (hg i).swap (hg i).one hf
  simp only [toggle,Function.update_of_ne ki]
  exact hg k

lemma toggle_one (g : Grouping) (i s : I) :
    row (toggle g i s) 1 = Function.update (row g 1) i (row g s i) := by
  ext k
  by_cases ki : k = i
  · subst k; simp [row,toggle]
  simp [row,toggle,ki]

lemma toggle_side (g : Grouping) (i s : I) :
    row (toggle g i s) s = Function.update (row g s) i (row g 1 i) := by
  ext k
  by_cases ki : k = i
  · subst k; simp [row,toggle]
  simp [row,toggle,ki]

lemma toggle_else (g : Grouping) (i s k : I) (h1 : k ≠ 1) (hs : k ≠ s) :
    row (toggle g i s) k = row g k := by
  ext l
  by_cases li : l = i
  · subst l; simp [row,toggle,Equiv.swap_apply_of_ne_of_ne h1 hs]
  simp [row,toggle,li]

lemma critical (F : T → Prop) (x y : T) (hx : full x) (hy : full y) (a : F x) (b : ¬ F y) :
    ∃ u i z, full u ∧ F u ∧ free i z ∧ u i ≠ z ∧ ¬ F (Function.update u i z) := by
  classical
  by_contra! bad
  let mix (S : Finset I) : T := fun i => if i ∈ S then y i else x i
  have stay (S : Finset I) : F (mix S) := by
    induction S using Finset.induction_on with
    | empty => simpa [mix] using a
    | @insert k S nk ih =>
      have eq : mix (insert k S) = Function.update (mix S) k (y k) := by
        ext i
        by_cases e : i = k <;> simp [mix,e]
      rw [eq]
      by_cases e : mix S k = y k
      · rw [← e,Function.update_eq_self]; exact ih
      exact bad _ k _ (fun i => by dsimp [mix]; split; exact hy _; exact hx _) ih (hy k) e
  exact b (by simpa [mix] using stay univ)

theorem cylinder (F : T → Prop)
    (hit : ∀ g, ok g → ∃ s, F (row g s))
    (inter : ∀ x y, F x → F y → ∃ i, i ≠ 0 ∧ x i = y i)
    (t : T) (ht : full t) (ft : F t) :
    ∃ i, i ≠ 0 ∧ ∀ y : T, full y → y i = t i → F y := by
  classical
  have unique (g : Grouping) (s r : I) (hs : F (row g s)) (hr : F (row g r)) : s = r := by
    obtain ⟨i,_,e⟩ := inter _ _ hs hr
    exact (g i).injective e
  choose v hv ne _ using fun i => third i (t i) (t i)
  have nv : ¬ F v := by
    intro h
    obtain ⟨i,_,e⟩ := inter _ _ ft h
    exact ne i e
  obtain ⟨x,i,b,hx,fx,hb,xb,lose⟩ := critical F t v ht hv ft nv
  have force (y : T) (hy : full y) (eq : y i = x i) : F y := by
    obtain ⟨g,h,s,hg,hh,eg,eh,same,es,s1⟩ := paired hx hy i b hb eq.symm xb
    have gr : F (row g 1) := eg.symm ▸ fx
    have switched : F (row (toggle g i s) s) := by
      obtain ⟨k,hk⟩ := hit _ (toggle_ok hg (i:=i) (s:=s) (by rwa [es]))
      by_cases e : k = 1
      · rw [e,toggle_one,eg,es] at hk
        exact (lose hk).elim
      by_cases e' : k = s
      · exact e' ▸ hk
      rw [toggle_else _ _ _ _ e e'] at hk
      exact (e (unique g _ _ hk gr)).elim
    have switched' : F (row (toggle h i s) s) := by
      rw [toggle_side,same,eg,← eq,← eh] at switched
      rwa [toggle_side]
    obtain ⟨k,hk⟩ := hit _ hh
    by_cases e : k = 1
    · rwa [e,eh] at hk
    by_cases e' : k = s
    · rw [e',← same] at hk
      exact (s1 (unique _ _ _ hk gr)).elim
    rw [← toggle_else h i s k e e'] at hk
    exact (e' (unique _ _ _ hk switched')).elim
  have common (u : T) (hu : F u) : i ≠ 0 ∧ u i = x i := by
    choose w hw nw _ using fun k => third k (u k) (u k)
    let z := Function.update w i (x i)
    have hz : full z := by
      intro k
      by_cases e : k = i
      · subst k; simpa [z] using hx i
      simpa [z,e] using hw k
    obtain ⟨k,hk,ek⟩ := inter _ _ hu (force z hz (by simp [z]))
    by_cases e : k = i
    · subst k; exact ⟨hk,by simpa [z] using ek⟩
    exact (nw k (by simpa [z,e] using ek)).elim
  exact ⟨i,(common _ ft).1,fun y hy e => force y hy (e.trans (common _ ft).2)⟩

end MmsTwin

namespace MmsTwin
open Finset
abbrev R := ZMod 5
abbrev Trial := I × I
local instance  aftdLocal_f33cb868a3f401d5_0 : Fact (Nat.Prime 5) := ⟨by decide⟩
def field (i : I) : R := i
def evalF (r : Trial) (k : I) : I := field r.2 + field (Equiv.swap (0:I) 1 k) * field r.1
def base : L := (0,4)

def prof (b : Bool) (i : I) : I := if b = true ∧ i ≠ 0 ∧ i ≠ 1 then 3 else 4
def change (b : Bool) (i : I) : Equiv.Perm I :=
  if b = true ∧ i ≠ 0 ∧ i ≠ 1 then Equiv.swap 3 4 else Equiv.refl I

def X (g : Grouping) (b : Bool) (r : Trial) (i : I) : I :=
  if i = 0 then Equiv.swap (0:I) 4 r.1
  else change b i (g i (evalF r i))

def pick (g : Grouping) (b : Bool) (r : Trial) (i : I) : L := (i,X g b r i)

lemma two_points {g : Grouping} {b : Bool} {r s : Trial} {i j : I} (ij : i ≠ j)
    (hi : X g b r i = X g b s i) (hj : X g b r j = X g b s j) : r = s := by
  have nz (k : I) (nk : k ≠ 0) (e : X g b r k = X g b s k) :
      field r.2 + field (Equiv.swap (0:I) 1 k) * field r.1 = field s.2 + field (Equiv.swap (0:I) 1 k) * field s.1 := by
    simp only [X,if_neg nk] at e
    exact (g k).injective ((change b k).injective e)
  have zero (e : X g b r 0 = X g b s 0) : r.1 = s.1 := by
    simp only [X] at e
    exact (Equiv.swap (0:I) 4).injective e
  have ded (k : I) (e : r.1 = s.1) (eq : field r.2 + field (Equiv.swap (0:I) 1 k) * field r.1 =
      field s.2 + field (Equiv.swap (0:I) 1 k) * field s.1) : r = s :=
    Prod.ext e (by change field r.2 = field s.2; rw [e] at eq; exact add_right_cancel eq)
  by_cases a : i = 0
  · subst i; exact ded j (zero hi) (nz j ij.symm hj)
  by_cases c : j = 0
  · subst j; exact ded i (zero hj) (nz i a hi)
  have ei := nz i a hi
  have ej := nz j c hj
  apply ded i _ ei
  have h : field (Equiv.swap (0:I) 1 i) - field (Equiv.swap (0:I) 1 j) ≠ 0 := sub_ne_zero.mpr ((Equiv.swap (0:I) 1).injective.ne ij)
  change field r.1 = field s.1
  apply mul_left_cancel₀ h
  linear_combination ei - ej

lemma meet (g : Grouping) (b : Bool) {i j : I} (ij : i ≠ j) (x y : I) :
    ∃ r, X g b r i = x ∧ X g b r j = y := by
  let f : Trial → Trial := fun r => (X g b r i,X g b r j)
  have h : Function.Injective f := fun _ _ e => two_points ij
    (congrArg Prod.fst e) (congrArg Prod.snd e)
  obtain ⟨r,hr⟩ := Finite.surjective_of_injective h (x,y)
  exact ⟨r,congrArg Prod.fst hr,congrArg Prod.snd hr⟩

def line (s : I) : Trial := (0,s)

@[simp] lemma first (g b s) : pick g b (line s) 0 = base := by simp [pick,line,X,base]

lemma base_iff (g b r i) : pick g b r i = base ↔ i = 0 ∧ r.1 = 0 := by
  constructor
  · intro eq
    have hi : i = 0 := congrArg Prod.fst eq
    subst i
    refine ⟨rfl,?_⟩
    have h : X g b r 0 = X g b (line 0) 0 := congrArg Prod.snd (eq.trans (first g b 0).symm)
    simp only [X] at h
    exact (Equiv.swap (0:I) 4).injective h
  rintro ⟨rfl,e⟩
  have h : r = line r.2 := Prod.ext e rfl
  exact (congrArg (fun t => pick g b t 0) h).trans (first _ _ _)

lemma plain (g b s i) (n : i ≠ 0) : X g b (line s) i = change b i (g i s) := by
  have q : ∀ u k : I, evalF (line u) k = u := by decide
  simp [X,n,q]

lemma fixed {i x} (h : free i x) (b : Bool) : change b i x = x := by
  unfold change
  split
  · next e => exact Equiv.swap_apply_of_ne_of_ne ((h e.2.1).2 e.2.2) (h e.2.1).1
  rfl

lemma original {g} (hg : ok g) (b i) (n : i ≠ 0) : X g b (line 0) i = prof b i := by
  rw [plain _ _ _ _ n,(hg i n).1]
  unfold change prof
  split <;> simp

lemma other {g} (hg : ok g) (b i) (n : i ≠ 0) : X g b (1,0) i = prof (!b) i := by
  have q : ∀ k : I, evalF (1,0) k = Equiv.swap (0:I) 1 k := by decide
  simp only [X,if_neg n,q]
  by_cases e : i = 1
  · subst i
    simp [change,prof,(hg 1 (by decide)).1]
  rw [Equiv.swap_apply_of_ne_of_ne n e,(hg i n).2 e]
  cases b <;> simp [prof,change,n,e]

end MmsTwin

namespace MmsTwin
open Finset
variable {α : Type} [DecidableEq α]

structure Instance (α : Type) [DecidableEq α] where
  C : L → Finset α
  U : L → Finset α → Prop
  sep : ∀ i, Pairwise (fun j k => Disjoint (C (i,j)) (C (i,k)))
  dual : ∀ l, mms_self_dual (C l) (U l)

variable (d : Instance α)

def Solved := ∃ x : T, ∃ Y : I → Finset α, Pairwise (fun i j => Disjoint (Y i) (Y j)) ∧
  ∀ i, d.U (i,x i) (Y i)

def feasible (t : T) := ∃ Y : I → Finset α,
  (∀ i, i ≠ 0 → Y i ⊆ d.C (i,t i) ∧ d.U (i,t i) (Y i)) ∧
  ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → Disjoint (Y i) (Y j)

def clean (t : T) := ∀ i, i ≠ 0 → ∃ S, S ⊆ d.C (i,t i) ∧ d.U (i,t i) S ∧
  ∀ j, j ≠ 0 → j ≠ i → Disjoint S (d.C (j,t j))

def controls (i x : I) := ordinary (i,x) ∧ ∀ t : T, full t → t i = x → clean d t

lemma alternatives {C : Finset α} {W : Finset α → Prop} (h : mms_self_dual C W)
    (S : Bool → Finset α) (hS : Disjoint (S false) (S true)) :
    ∃ b : Bool, ∃ X, X ⊆ C ∧ W X ∧ Disjoint X (S b) := by
  by_cases y : W (C \ S false)
  · exact ⟨false,_,sdiff_subset,y,disjoint_sdiff_self_left⟩
  have yes : W (S false) := (h.2 _).mpr y
  exact ⟨true,_,inter_subset_left,(mms_self_dual_local h _).mpr yes,hS.mono_left inter_subset_right⟩

lemma add_base (t : T) (X : I → Finset α)
    (win : ∀ i, i ≠ 0 → d.U (i,t i) (X i))
    (dis : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → Disjoint (X i) (X j))
    (S : Finset α) (good : d.U (0,4) S) (off : ∀ i, i ≠ 0 → Disjoint S (X i)) :
    Solved d := by
  refine ⟨Function.update t 0 4,Function.update X 0 S,?_,?_⟩
  · intro i j ne
    by_cases hi : i = 0
    · subst i; simpa [Ne.symm ne] using off j ne.symm
    by_cases hj : j = 0
    · subst j; simpa [ne] using (off i ne).symm
    simpa [hi,hj] using dis i j hi hj ne
  · intro i
    by_cases hi : i = 0
    · subst i; simpa using good
    simpa [hi] using win i hi

def heap (X : I → Finset α) := (univ.erase (0:I)).biUnion X

lemma in_heap (X : I → Finset α) {i : I} (hi : i ≠ 0) : X i ⊆ heap X :=
  subset_biUnion_of_mem X (mem_erase.mpr ⟨hi,mem_univ _⟩)

lemma union_wins (bad : ¬ Solved d) (t : T) (X : I → Finset α)
    (win : ∀ i, i ≠ 0 → d.U (i,t i) (X i))
    (dis : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → Disjoint (X i) (X j)) :
    d.U (0,4) (heap X) := by
  apply ((d.dual (0,4)).2 _).mpr
  intro no
  apply bad
  exact add_base d t X win dis _ no fun i hi => Disjoint.mono_right (in_heap X hi) disjoint_sdiff_self_left

lemma two_heaps (Y : Bool → I → Finset α)
    (dis : ∀ i j, i ≠ 0 → j ≠ 0 → Disjoint (Y false i) (Y true j)) :
    Disjoint (heap (Y false)) (heap (Y true)) := by
  refine disjoint_left.mpr ?_
  intro z hx hy
  obtain ⟨i,hi,a⟩ := mem_biUnion.mp hx
  obtain ⟨j,hj,b⟩ := mem_biUnion.mp hy
  exact disjoint_left.mp (dis i j (mem_erase.mp hi).1 (mem_erase.mp hj).1) a b

lemma cyclic (t : Bool → T) (active : I → Prop)
    (diff : ∀ i, active i → t false i ≠ t true i)
    (localWin : ∀ i, active i → ∀ b, ∀ u : I → Bool, ∃ S, S ⊆ d.C (i,t b i) ∧
      d.U (i,t b i) S ∧ ∀ j, active j → j ≠ i → Disjoint S (d.C (j,t (u j) j))) :
    ∃ Y : Bool → I → Finset α,
      (∀ b i, active i → Y b i ⊆ d.C (i,t b i) ∧ d.U (i,t b i) (Y b i)) ∧
      (∀ b i, ¬ active i → Y b i = ∅) ∧
      ∀ b c i j, i ≠ j ∨ b ≠ c → Disjoint (Y b i) (Y c j) := by
  classical
  let avoid (i : I) (b : Bool) (j : I) := if i < j then b else !b
  have make (b : Bool) (i : I) : ∃ S, (active i → S ⊆ d.C (i,t b i) ∧ d.U (i,t b i) S ∧
      ∀ j, active j → j ≠ i → Disjoint S (d.C (j,t (avoid i b j) j))) ∧ (¬ active i → S = ∅) := by
    by_cases hi : active i
    · obtain ⟨S,hS⟩ := localWin i hi b (avoid i b)
      exact ⟨S,fun _ => hS,fun a => (a hi).elim⟩
    exact ⟨∅,fun a => (hi a).elim,fun _ => rfl⟩
  choose Y hy ye using make
  have across (i j : I) (hi : active i) (hj : active j) (lt : i < j) (b c : Bool) :
      Disjoint (Y b i) (Y c j) := by
    by_cases e : b = c
    · subst c
      have h := (hy b i hi).2.2 j hj lt.ne'
      simp only [avoid,if_pos lt] at h
      exact h.mono_right (hy b j hj).1
    have he : (!c) = b := by cases b <;> cases c <;> first | contradiction | rfl
    have h := (hy c j hj).2.2 i hi lt.ne
    simp only [avoid,if_neg (not_lt.mpr lt.le),he] at h
    exact h.symm.mono_left (hy b i hi).1
  refine ⟨Y,fun b i hi => ⟨(hy b i hi).1,(hy b i hi).2.1⟩,ye,?_⟩
  intro b c i j ne
  by_cases hi : active i
  · by_cases hj : active j
    · rcases lt_trichotomy i j with l|e|l
      · exact across _ _ hi hj l b c
      · subst j
        refine Disjoint.mono (hy b i hi).1 (hy c i hi).1 (d.sep i ?_)
        have h := ne.resolve_left (not_ne_iff.mpr rfl)
        cases b <;> cases c <;> first | contradiction | exact diff i hi | exact (diff i hi).symm
      exact (across _ _ hj hi l c b).symm
    simp [ye c j hj]
  simp [ye b i hi]

lemma finish (bad : ¬ Solved d)
    (one : ∃ r x, controls d r x)
    (find : ∀ t : T, full t → feasible d t → ∃ i, controls d i (t i)) :
    False := by
  classical
  obtain ⟨r,x,hx⟩ := one
  have nr := hx.1.1
  have many : ∃ k a b, controls d k a ∧ controls d k b ∧ a ≠ b := by
    by_contra! uniq
    have options (i : I) : ∃ a b, free i a ∧ free i b ∧ a ≠ b ∧
        ¬ controls d i a ∧ ¬ controls d i b := by
      obtain ⟨c,hc⟩ : ∃ c, ∀ t, controls d i t → t = c := by
        by_cases e : ∃ c, controls d i c
        · obtain ⟨c,h⟩ := e
          exact ⟨c,fun t ht => uniq i t c ht h⟩
        exact ⟨0,fun t ht => (e ⟨t,ht⟩).elim⟩
      obtain ⟨a,ha,ca,_⟩ := third i c c
      obtain ⟨b,hb,cb,ab⟩ := third i c a
      exact ⟨a,b,ha,hb,ab,fun h => ca (hc _ h).symm,fun h => cb (hc _ h).symm⟩
    choose f g hf hg fg nf ng using options
    let t : Bool → T := fun b => if b then g else f
    have fs (b i) : free i (t b i) := by cases b; exact hf _; exact hg _
    let act := fun i : I => i ≠ 0 ∧ i ≠ r
    obtain ⟨Y,hw,empty,dis⟩ := cyclic d t act (fun i _ => fg i) (by
      intro i hi b u
      let v := fun j => if j = i then t b i else t (u j) j
      have fv : full v := by
        intro j
        by_cases e : j = i
        · subst j; simpa [v] using fs b i
        simpa [v,e] using fs (u j) j
      have ft : full (Function.update v r x) := by
        intro k
        by_cases e : k = r
        · subst k; simpa using hx.1.2
        simpa [e] using fv k
      obtain ⟨S,hS,wS,off⟩ := hx.2 _ ft (by simp) i hi.1
      have ei : Function.update v r x i = t b i := by simp [v,hi.2]
      rw [ei] at hS wS
      exact ⟨S,hS,wS,fun j hj ne => by simpa [v,hj.2,ne] using off j hj.1 ne⟩)
    have dh := two_heaps Y (fun i j _ _ => dis false true i j (Or.inr (by decide)))
    obtain ⟨b,S,sub,ws,ds⟩ := alternatives (d.dual (r,t false r)) (fun b => heap (Y b)) dh
    let v := Function.update (t b) r (t false r)
    have fv : full v := by
      intro i
      by_cases e : i = r
      · subst i; simpa [v] using fs false r
      simpa [v,e] using fs b i
    have good : feasible d v := by
      refine ⟨Function.update (Y b) r S,?_,?_⟩
      · intro i hi
        by_cases e : i = r
        · subst i; simpa [v] using And.intro sub ws
        simpa [v,e] using hw b i ⟨hi,e⟩
      intro i j hi hj ne
      by_cases ir : i = r
      · subst i
        simpa [ne.symm] using ds.mono_right (in_heap (Y b) hj)
      by_cases jr : j = r
      · subst j
        simpa [ne] using (ds.mono_right (in_heap (Y b) hi)).symm
      simpa [ir,jr] using dis b b i j (Or.inl ne)
    obtain ⟨i,ctrl⟩ := find v fv good
    by_cases e : i = r
    · subst i; exact nf r (by simpa [v,t] using ctrl)
    cases b
    · exact nf i (by simpa [v,t,e] using ctrl)
    exact ng i (by simpa [v,t,e] using ctrl)
  obtain ⟨k,a,b,ca,cb,ab⟩ := many
  have opts (i : I) : ∃ x y, free i x ∧ free i y ∧ x ≠ y ∧
      (i = k → controls d i x ∧ controls d i y) := by
    by_cases e : i = k
    · subst i; exact ⟨a,b,ca.1.2,cb.1.2,ab,fun _ => ⟨ca,cb⟩⟩
    exact ⟨0,1,fun _ => ⟨by decide,fun _ => by decide⟩,fun _ => ⟨by decide,fun _ => by decide⟩,
      by decide,fun h => (e h).elim⟩
  choose f g hf hg fg cc using opts
  let t : Bool → T := fun b => if b then g else f
  have fs (b i) : free i (t b i) := by cases b; exact hf _; exact hg _
  have ctrl (b) : controls d k (t b k) := by cases b; exact (cc k rfl).1; exact (cc k rfl).2
  obtain ⟨Y,hw,_,dis⟩ := cyclic d t (fun i => i ≠ 0) (fun i _ => fg i) (by
    intro i hi z u
    let v := Function.update u i z
    let w := fun l => t (v l) l
    obtain ⟨S,hS,wS,off⟩ := (ctrl (v k)).2 w (fun _ => fs _ _) rfl i hi
    have eq : w i = t z i := by simp [w,v]
    rw [eq] at hS wS
    exact ⟨S,hS,wS,fun j hj ne => by simpa [w,v,ne] using off j hj ne⟩)
  have dh := two_heaps Y (fun i j _ _ => dis false true i j (Or.inr (by decide)))
  obtain ⟨q,S,_,ws,ds⟩ := alternatives (d.dual (0,4)) (fun t => heap (Y t)) dh
  exact bad (add_base d (t q) (Y q) (fun i hi => (hw _ _ hi).2)
    (fun i j _ _ ne => dis q q i j (Or.inl ne)) S ws (fun i hi => ds.mono_right (in_heap _ hi)))

end MmsTwin

namespace MmsTwin
open Finset

variable {α : Type} [DecidableEq α] (d : Instance α)

def profile (z : α) (b : Bool) := ∀ l, z ∈ d.C l → l.2 = prof b l.1
def small (z : α) := (univ.filter fun l => z ∈ d.C l).card ≤ 3
def model := ∀ z, small d z ∨ ∃ b, profile d z b
def managed (z : α) := z ∈ d.C base ∨ ∃ b, profile d z b
def touches (g : Grouping) (b : Bool) (z : α) (s : I) :=
  ∃ i, i ≠ 0 ∧ z ∈ d.C (pick g b (line s) i)
def asks (g : Grouping) (b : Bool) (D : I → Finset α) :=
  (∀ s, D s ⊆ d.C base) ∧
  ∀ z s t, z ∈ D s → z ∈ D t → touches d g b z s → touches d g b z t → s = t

lemma bounded {z : α} (hs : small d z) (hz : z ∈ d.C base)
    {u v w : L} (hu : z ∈ d.C u) (hv : z ∈ d.C v) (hw : z ∈ d.C w)
    (nu : u.1 ≠ 0) (nv : v.1 ≠ 0) (nw : w.1 ≠ 0) (uv : u ≠ v) :
    w = u ∨ w = v := by
  by_contra! bad
  have h : ({w,u,v,base} : Finset L) ⊆ univ.filter (fun l => z ∈ d.C l) := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl|rfl <;> exact mem_filter.mpr ⟨mem_univ _,by assumption⟩
  have l := (card_le_card h).trans hs
  have un : u ≠ base := fun e => nu (congrArg Prod.fst e)
  have vn : v ≠ base := fun e => nv (congrArg Prod.fst e)
  have wn : w ≠ base := fun e => nw (congrArg Prod.fst e)
  simp [bad.1,bad.2,uv,un,vn,wn] at l

lemma hub (hm : model d) {g} (hg : ok g) (b : Bool) (z : α) (hz : managed d z) :
    ∃ h, ∀ l, z ∈ d.C l → (l.1 = 0 → l = base) ∧
      (l.1 ≠ 0 → X g b h l.1 = l.2) := by
  by_cases pr : ∃ c, profile d z c
  · obtain ⟨c,hc⟩ := pr
    refine ⟨if c = b then line 0 else (1,0), fun l hl => ⟨fun n => ?_, fun n => ?_⟩⟩
    · exact Prod.ext n (by rw [hc l hl,n]; simp [prof,base])
    rw [hc l hl]
    split
    · next e => subst c; exact original hg b _ n
    next e =>
      have : c = !b := by cases b <;> cases c <;> first | rfl | exact (e rfl).elim
      rw [this]
      exact other hg b _ n
  have z0 := hz.resolve_right pr
  have sz := (hm z).resolve_right pr
  have uniq (u v : L) (a : z ∈ d.C u) (c : z ∈ d.C v) (e : u.1 = v.1) : u = v := by
    refine Prod.ext e ?_
    by_contra ne
    exact disjoint_left.mp (d.sep u.1 ne) a (by rw [e]; exact c)
  have outer (l : L) (hl : z ∈ d.C l) (e : l.1 = 0) := uniq l base hl z0 e
  by_cases ex : ∃ u : L, z ∈ d.C u ∧ u.1 ≠ 0
  · obtain ⟨u,hu,nu⟩ := ex
    by_cases ex' : ∃ v : L, z ∈ d.C v ∧ v.1 ≠ 0 ∧ u ≠ v
    · obtain ⟨v,hv,nv,uv⟩ := ex'
      obtain ⟨r,h1,h2⟩ := meet g b (show u.1 ≠ v.1 from fun e => uv (uniq u v hu hv e)) u.2 v.2
      refine ⟨r,fun w hw => ⟨outer w hw,fun nw => ?_⟩⟩
      rcases bounded d sz z0 hu hv hw nu nv nw uv with e|e <;> rw [e] <;> assumption
    obtain ⟨r,h1,_⟩ := meet g b nu u.2 0
    refine ⟨r,fun w hw => ⟨outer w hw,fun nw => ?_⟩⟩
    have e : u = w := by by_contra ne; exact ex' ⟨w,hw,nw,ne⟩
    rwa [← e]
  exact ⟨line 0,fun w hw => ⟨outer w hw,fun nw => (ex ⟨w,hw,nw⟩).elim⟩⟩

def rule (g : Grouping) (b : Bool) (D : I → Finset α) (k : I) (z : α)
    (p : Trial → I → Prop) :=
  (∀ r i j, p r i → p r j → i = j) ∧
  (∀ s, z ∈ D s → p (line s) 0) ∧
  (∀ i, i ≠ 0 → i ≠ k → z ∈ d.C (pick g b (line 1) i) →
    z ∈ d.C (pick g b (line 1) k) → ¬ p (line 1) k) ∧
  ∀ r s i, r ≠ s → pick g b r i = pick g b s i → pick g b r i ≠ base →
    z ∈ d.C (pick g b r i) → p r i ∨ p s i

lemma common_rule (hm : model d) {g} (hg : ok g) (b) (D) (hd : asks d g b D)
    (k) (nk : k ≠ 0) (z) (hz : managed d z) : ∃ p, rule d g b D k z p := by
  obtain ⟨h,hh⟩ := hub d hm hg b z hz
  let taken (i : I) := ∃ s, z ∈ D s ∧ X g b (line s) i = X g b h i
  let p (r : Trial) (i : I) :=
    (i = 0 ∧ r.1 = 0 ∧ z ∈ D r.2) ∨
    (i ≠ 0 ∧ z ∈ d.C (pick g b r i) ∧
      ((r ≠ h ∧ (r.1 = 0 → z ∉ D r.2)) ∨ (r = h ∧ h.1 ≠ 0 ∧ taken i)))
  have align (r i) (ni : i ≠ 0) (hzr : z ∈ d.C (pick g b r i)) :
      X g b r i = X g b h i := ((hh _ hzr).2 ni).symm
  have fallback (r i) (ni : i ≠ 0) (hzr : z ∈ d.C (pick g b r i)) (rn : r ≠ h)
      (no : ¬p r i) : r.1 = 0 ∧ z ∈ D r.2 := by
    by_contra! n
    exact no (.inr ⟨ni,hzr,.inl ⟨rn,n⟩⟩)
  have together (r i j) (ne : i ≠ j) (ni : i ≠ 0) (nj : j ≠ 0)
      (a : z ∈ d.C (pick g b r i)) (c : z ∈ d.C (pick g b r j)) :
      r = h := two_points ne (align r i ni a) (align r j nj c)
  have both (r i j) (ne : i ≠ j) (ni : i ≠ 0) (nj : j ≠ 0)
      (a : z ∈ d.C (pick g b r i)) (c : z ∈ d.C (pick g b r j))
      (pi : p r i) (pj : p r j) : False := by
    have e := together r i j ne ni nj a c
    subst r
    have star (l) (nl : l ≠ 0) (pl : p h l) : h.1 ≠ 0 ∧ taken l := by
      rcases pl with ⟨w,_⟩|⟨_,_,u|u⟩
      · exact (nl w).elim
      · exact (u.1 rfl).elim
      exact u.2
    obtain ⟨hn,s,hs,es⟩ := star i ni pi
    obtain ⟨_,t,ht,et⟩ := star j nj pj
    have cs : z ∈ d.C (pick g b (line s) i) := by simpa only [pick,es] using a
    have ct : z ∈ d.C (pick g b (line t) j) := by simpa only [pick,et] using c
    have st := hd.2 z s t hs ht ⟨i,ni,cs⟩ ⟨j,nj,ct⟩
    subst t
    exact hn (congrArg Prod.fst (two_points ne es et).symm)
  have out (r : Trial) (i : I) (ni : i ≠ 0) (nz : r.1 = 0) (a : z ∈ D r.2) : ¬ p r i := by
    rintro (⟨w,_⟩|⟨_,_,u|u⟩)
    · exact ni w
    · exact u.2 nz a
    exact u.2.1 (u.1 ▸ nz)
  have back (r i) (ni : i ≠ 0) (a : z ∈ d.C (pick g b r i)) (e : r ≠ h)
      (n : ¬p r i) : p h i := by
    obtain ⟨r0,rz⟩ := fallback r i ni a e n
    have eq := align r i ni a
    have zh : z ∈ d.C (pick g b h i) := by simpa only [pick,eq] using a
    have nh : h.1 ≠ 0 := by
      intro ez
      exact e (two_points ni eq (by simp [X,r0,ez]))
    have lr : line r.2 = r := Prod.ext r0.symm rfl
    exact .inr ⟨ni,zh,.inr ⟨rfl,nh,r.2,rz,by rwa [lr]⟩⟩
  refine ⟨p,?_,fun s a => .inl ⟨rfl,rfl,a⟩,?_,?_⟩
  · intro r i j pi pj
    by_contra ne
    rcases pi with ⟨rfl,r0,a⟩|⟨ni,hi,ri⟩
    · exact out _ _ (Ne.symm ne) r0 a pj
    rcases pj with ⟨rfl,r0,a⟩|⟨nj,hj,rj⟩
    · exact out _ _ ni r0 a (.inr ⟨ni,hi,ri⟩)
    exact both r i j ne ni nj hi hj (.inr ⟨ni,hi,ri⟩) (.inr ⟨nj,hj,rj⟩)
  · intro i ni ne hi hk pk
    have e := together _ i k ne ni nk hi hk
    rcases pk with ⟨q,_⟩|⟨_,_,u|u⟩
    · exact nk q
    · exact u.1 e
    exact u.2.1 (congrArg Prod.fst e.symm)
  · intro r s i rs eq ne a
    have ni : i ≠ 0 := fun e => ne ((hh _ a).1 e)
    have c : z ∈ d.C (pick g b s i) := eq ▸ a
    by_contra! no
    have rh : r ≠ h := by
      rintro rfl
      exact no.1 (back _ _ ni c rs.symm no.2)
    have sh : s ≠ h := by
      rintro rfl
      exact no.2 (back _ _ ni a rs no.1)
    have r0 := (fallback _ _ ni a rh no.1).1
    have s0 := (fallback _ _ ni c sh no.2).1
    exact rs (two_points ni (congrArg Prod.snd eq) (by simp [X,r0,s0]))

lemma other_rule (hm : model d) {g} (b) (D) (hd : asks d g b D)
    (k) (z) (hz : ¬ managed d z) : ∃ p, rule d g b D k z p := by
  classical
  let G := univ.filter (fun l => z ∈ d.C l)
  have sz : G.card ≤ 3 := (hm z).resolve_right (fun h => hz (.inr h))
  let u := X g b (line 1)
  have exists_owner : ∃ r : I, (∀ i, MmsAxis.mark u i ∈ G → MmsAxis.mark u r ∈ G) ∧
      ∀ i, i ≠ k → MmsAxis.mark u i ∈ G → r ≠ k := by
    by_cases e : ∃ i, i ≠ k ∧ MmsAxis.mark u i ∈ G
    · obtain ⟨i,n,w⟩ := e
      exact ⟨i,fun _ _ => w,fun _ _ _ => n⟩
    refine ⟨k,fun i hi => ?_,fun i n hv => (e ⟨i,n,hv⟩).elim⟩
    by_cases ne : i = k
    · exact ne ▸ hi
    exact (e ⟨i,ne,hi⟩).elim
  obtain ⟨r,hr,hn⟩ := exists_owner
  obtain ⟨p,uniq,bias,link⟩ := MmsAxis.offer G sz u r hr
  refine ⟨fun t => p (X g b t),fun t => uniq _,?_,?_,?_⟩
  · intro s hs
    exact (hz (.inl (hd.1 s hs))).elim
  · intro i _ ne hi _ h
    exact hn i ne (mem_filter.mpr ⟨mem_univ _,hi⟩) (bias _ h).symm
  · intro x y i ne eq _ h
    exact link _ _ i ⟨congrArg Prod.snd eq,fun j ji e =>
      ne (two_points ji e (congrArg Prod.snd eq))⟩ (mem_filter.mpr ⟨mem_univ _,h⟩)
end MmsTwin

namespace MmsTwin
open Finset
variable {α : Type} [Fintype α] [DecidableEq α] (d : Instance α)

def privateWin (t : T) (k : I) := ∃ S, S ⊆ d.C (k,t k) ∧ d.U (k,t k) S ∧
    ∀ j, j ≠ 0 → j ≠ k → Disjoint S (d.C (j,t j))

lemma count (hm : model d) (bad : ¬ Solved d) {g} (hg : ok g) (b) (D)
    (hd : asks d g b D) (k) (nk : k ≠ 0) :
    ∃ s, ¬d.U base (D s) ∧ (s = 1 → privateWin d (X g b (line 1)) k) := by
  classical
  have exists_p (z : α) : ∃ p, rule d g b D k z p := by
    by_cases e : managed d z
    · exact common_rule d hm hg b D hd k nk z e
    exact other_rule d hm b D hd k z e
  choose p part need bias link using exists_p
  let M (r : Trial) (i : I) := univ.filter fun z => p z r i
  have dis (r) : Pairwise fun i j => Disjoint (M r i) (M r j) := by
    intro i j ne
    exact disjoint_left.mpr (fun {z} u v =>
      ne (part z _ _ _ (mem_filter.mp u).2 (mem_filter.mp v).2))
  have all : ∃ r, ∀ i, pick g b r i ≠ base → d.U (pick g b r i) (M r i) := by
    by_contra! no
    choose lose off fail using no
    let f (r : Trial) := pick g b r (lose r)
    have inj : Function.Injective f := by
      intro r s eq
      by_contra ne
      have same : lose r = lose s := congrArg Prod.fst eq
      have e : pick g b r (lose r) = pick g b s (lose r) := by
        change pick g b r (lose r) = pick g b s (lose s) at eq
        rw [← same] at eq; exact eq
      have h := d.dual (pick g b r (lose r))
      have win : d.U (pick g b r (lose r)) (d.C (pick g b r (lose r)) \ M r (lose r)) :=
        Classical.byContradiction fun l => fail r ((h.2 _).mpr l)
      apply fail s
      rw [← same,← e]
      apply h.1 _ _ _ win
      intro z hz
      obtain ⟨a,c⟩ := mem_sdiff.mp hz
      exact mem_filter.mpr ⟨mem_univ _,(link z r s _ ne e (off r) a).resolve_left
        (fun u => c (mem_filter.mpr ⟨mem_univ _,u⟩))⟩
    obtain ⟨r,er⟩ := Finite.surjective_of_injective inj base
    exact off r er
  obtain ⟨r,hr⟩ := all
  have lost : ∃ i, ¬d.U (pick g b r i) (M r i) := by
    by_contra! win
    exact bad ⟨X g b r,M r,dis r,win⟩
  obtain ⟨i,li⟩ := lost
  have eb : pick g b r i = base := Classical.byContradiction fun n => li (hr i n)
  obtain ⟨rfl,zero⟩ := (base_iff _ _ _ _).mp eb
  rw [eb] at li
  have er : line r.2 = r := Prod.ext zero.symm rfl
  refine ⟨r.2,fun w => li ((d.dual base).1 _ _ ?_ w),?_⟩
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _,by simpa only [er] using need z _ hz⟩
  intro e
  have e' : r = line 1 := er.symm.trans (congrArg line e)
  subst r
  have hw := hr k (fun he => nk (congrArg Prod.fst he))
  refine ⟨_,inter_subset_left,(mms_self_dual_local (d.dual _) _).mpr hw,?_⟩
  intro j nj ne
  exact disjoint_left.mpr fun {z} u v => bias z j nj ne v (mem_inter.mp u).1
    (mem_filter.mp (mem_inter.mp u).2).2

lemma no_common {l : L} (ord : ordinary l) (b : Bool) : l.2 ≠ prof b l.1 := by
  unfold prof
  split
  · next h => exact (ord.2 ord.1).2 h.2.2
  exact (ord.2 ord.1).1

omit [Fintype α] in
lemma rare (hm : model d) (l : L) {z} (ord : ordinary l) (h : z ∈ d.C l) :
    small d z ∧ ¬∃ b, profile d z b := by
  have no : ¬∃ b, profile d z b := fun ⟨b,hb⟩ => no_common ord b (hb l h)
  exact ⟨(hm z).resolve_right no,no⟩

def pool (t : T) : Finset α := heap (fun i => d.C (i,t i))

lemma clean_of_win (hm : model d) (bad : ¬ Solved d) (t : T)
    (ft : full t) (win : d.U base (pool d t)) : clean d t := by
  classical
  obtain ⟨g,hg,gt⟩ := group_of_full ft
  let D := fun s : I => if s = 1 then ∅ else d.C base ∩ pool d t
  have line_one (i : I) (n : i ≠ 0) : X g false (line 1) i = t i := by
    rw [plain _ _ _ _ n]
    change change false i (row g 1 i) = t i
    rw [gt,fixed (ft i)]
  have inject {i s u} (ni : i ≠ 0)
      (eq : pick g false (line s) i = pick g false (line u) i) : s = u := by
    have h := congrArg Prod.snd eq
    change X g false (line s) i = X g false (line u) i at h
    rw [plain _ _ _ _ ni,plain _ _ _ _ ni] at h
    exact (g i).injective ((change false i).injective h)
  have hd : asks d g false D := by
    refine ⟨fun s => ?_,?_⟩
    · dsimp [D]; split; exact empty_subset _; exact inter_subset_left
    intro z s u zs zu as au
    have ns : s ≠ 1 := fun e => by simp [D,e] at zs
    have nu : u ≠ 1 := fun e => by simp [D,e] at zu
    rw [show D s = d.C base ∩ pool d t from if_neg ns] at zs
    obtain ⟨hz,hp⟩ := mem_inter.mp zs
    obtain ⟨k,hk,zr⟩ := mem_biUnion.mp hp
    have kn := (mem_erase.mp hk).1
    have sz := (rare d hm (k,t k) ⟨kn,ft k⟩ zr).1
    have ht : z ∈ d.C (pick g false (line 1) k) := by simpa [pick,line_one k kn] using zr
    obtain ⟨i,ni,hi⟩ := as
    obtain ⟨j,nj,hj⟩ := au
    have eqslot (a b : I) (ia ib : I) (na : ia ≠ 0)
        (e : pick g false (line a) ia = pick g false (line b) ib) : a = b := by
      have q : ia = ib := congrArg Prod.fst e
      subst ib; exact inject na e
    have ne : pick g false (line 1) k ≠ pick g false (line s) i :=
      fun e => ns (eqslot _ _ _ _ kn e).symm
    rcases bounded d sz hz ht hi hj kn ni nj ne with e|e
    · exact (nu (eqslot _ _ _ _ nj e)).elim
    exact (eqslot _ _ _ _ nj e).symm
  intro k nk
  obtain ⟨s,ls,ps⟩ := count d hm bad hg false D hd k nk
  have e : s = 1 := by
    by_contra ne
    exact ls (by simpa [D,ne] using (mms_self_dual_local (d.dual base) _).mpr win)
  obtain ⟨S,hS,wS,off⟩ := ps e
  rw [line_one k nk] at hS wS
  exact ⟨S,hS,wS,fun i ni ne => by simpa [line_one i ni] using off i ni ne⟩

end MmsTwin

namespace MmsTwin
open Finset
variable {α : Type} [DecidableEq α] (d : Instance α)
open scoped Classical

def linked (z : α) := ∃ l, ordinary l ∧ z ∈ d.C l
noncomputable def H := (d.C base).filter (fun z => ¬linked d z ∧ ¬∃ b, profile d z b)

noncomputable def extra (b : Bool) :=
  (d.C base).filter (fun z => ¬profile d z b ∧ profile d z (!b))

def guides (a : α → L) := ∀ z, linked d z → ordinary (a z) ∧ z ∈ d.C (a z)

noncomputable def assigned (a : α → L) (x : T) :=
  (d.C base).filter (fun z => linked d z ∧ x (a z).1 = (a z).2)

noncomputable def pile (a : α → L) (g : Grouping) (s : I) :=
  if s = 0 then H d else assigned d a (row g s)

lemma not_free {l : L} {z} (hl : z ∈ d.C l) (n : l.1 ≠ 0) (hz : ¬linked d z)
    (b : Bool) (ne : l.2 ≠ prof b l.1) : l.2 = prof (!b) l.1 := by
  have h : ¬ free l.1 l.2 := fun f => hz ⟨l,⟨n,f⟩,hl⟩
  by_cases e : l.1 = 1
  · have q : l.2 = 4 := by
      by_contra ne4
      exact h (fun _ => ⟨ne4,fun k => (k e).elim⟩)
    simpa [prof,e] using q
  have q : l.2 = 4 ∨ l.2 = 3 := by
    by_contra! bad
    exact h (fun _ => ⟨bad.1,fun _ => bad.2⟩)
  cases b <;> simp [prof,n,e] at ne ⊢
  · exact q.resolve_left ne
  exact q.resolve_right ne

lemma base_only {z} (hz : z ∈ d.C base) (w : L) (hw : z ∈ d.C w)
    (e : w.1 = 0) : w = base := by
  refine Prod.ext e ?_
  by_contra n
  exact disjoint_left.mp (d.sep 0 n) (by rw [← e]; exact hw) hz

lemma limited {z} (hs : small d z) (hz : z ∈ d.C base)
    {u v : L} (hu : z ∈ d.C u) (hv : z ∈ d.C v)
    (nu : u.1 ≠ 0) (nv : v.1 ≠ 0) (uv : u ≠ v)
    {b : Bool} (pu : u.2 = prof b u.1) (pv : v.2 = prof b v.1) :
    profile d z b := by
  intro w hw
  by_cases e : w.1 = 0
  · rw [base_only d hz w hw e]
    simp [base,prof]
  rcases bounded d hs hz hu hv hw nu nv e uv with h|h
  · rwa [h]
  rwa [h]

lemma H_off (hm : model d) : Disjoint (H d) (d.C (1,4)) := by
  refine disjoint_left.mpr ?_
  intro z he ha
  obtain ⟨hz,n,p⟩ := mem_filter.mp he
  have sz := (hm z).resolve_right p
  have no : ¬profile d z false := fun h => p ⟨_,h⟩
  unfold profile at no
  push Not at no
  obtain ⟨w,hw,ne⟩ := no
  have wn : w.1 ≠ 0 := by
    intro e
    rw [base_only d hz w hw e] at ne
    exact ne rfl
  have pw := not_free d hw wn n false ne
  exact p ⟨_,limited d sz hz hw ha wn (by decide) (fun eq => ne (by rw [eq];rfl)) pw (by decide)⟩

lemma no_repeat {g : Grouping} {b} {s t : I} {i j : I} (ni : i ≠ 0) (ne : s ≠ t) :
    pick g b (line s) i ≠ pick g b (line t) j := by
  intro e
  have ij : i = j := congrArg Prod.fst e
  subst j
  have h : X g b (line s) i = X g b (line t) i := congrArg Prod.snd e
  rw [plain _ _ _ _ ni,plain _ _ _ _ ni] at h
  exact ne ((g i).injective ((change b i).injective h))

lemma avoid_origin {g : Grouping} (hg : ok g) {i s b} (ni : i ≠ 0) (ns : s ≠ 0) :
    X g b (line s) i ≠ prof b i := by
  rw [← original hg b i ni]
  exact fun e => no_repeat (g:=g) (b:=b) (j:=i) ni ns (Prod.ext rfl e)

lemma owns {g : Grouping} (hg : ok g) (a) (guide : guides d a) (b : Bool)
    {z s i} (l : linked d z) (hz : z ∈ d.C base) (e : a z = pick g b (line s) i) :
    z ∈ pile d a g s := by
  have ord := (guide z l).1
  rw [e] at ord
  have ni : i ≠ 0 := ord.1
  have ns : s ≠ 0 := by
    intro eq
    subst s
    exact no_common ord b (original hg b i ni)
  simp only [pile,if_neg ns]
  refine mem_filter.mpr ⟨hz,l,?_⟩
  rw [e]
  change g i s = X g b (line s) i
  have h := fixed ord.2 b
  change change b i (X g b (line s) i) = X g b (line s) i at h
  rw [plain _ _ _ _ ni] at h ⊢
  exact (change b i).injective h.symm

noncomputable def request (a : α → L) (g : Grouping) (b : Bool) (e s : I) :=
  d.C base \ (pile d a g s ∪ (if s = e then ∅ else extra d b))

lemma admit (hm : model d) {g} (hg : ok g) {a} (guide : guides d a) (b e) :
    asks d g b (request d a g b e) := by
  refine ⟨fun s => sdiff_subset,?_⟩
  rintro z s t zs zt ⟨i,ni,hi⟩ ⟨j,nj,hj⟩
  obtain ⟨hz,hs⟩ := mem_sdiff.mp zs
  obtain ⟨_,ht⟩ := mem_sdiff.mp zt
  by_contra ne
  have uv : pick g b (line s) i ≠ pick g b (line t) j := no_repeat ni ne
  have no : ¬profile d z b := by
    intro p
    have s0 : s = 0 := by by_contra ns; exact avoid_origin hg ni ns (p _ hi)
    have t0 : t = 0 := by by_contra nt; exact avoid_origin hg nj nt (p _ hj)
    exact ne (s0.trans t0.symm)
  have no' : ¬profile d z (!b) := by
    intro p
    have ze : z ∈ extra d b := mem_filter.mpr ⟨hz,no,p⟩
    have s' : s = e := by
      by_contra n
      exact hs (mem_union_right _ (by rw [if_neg n]; exact ze))
    have t' : t = e := by
      by_contra n
      exact ht (mem_union_right _ (by rw [if_neg n]; exact ze))
    exact ne (s'.trans t'.symm)
  have none : ¬∃ c, profile d z c := by
    rintro ⟨c,hc⟩
    by_cases c' : c = b
    · exact no (c' ▸ hc)
    have eq : c = !b := by cases c <;> cases b <;> first | rfl | exact (c' rfl).elim
    exact no' (eq ▸ hc)
  have sz := (hm z).resolve_right none
  by_cases l : linked d z
  · obtain ⟨ord,ha⟩ := guide z l
    rcases bounded d sz hz hi hj ha ni nj ord.1 uv with f|f
    · exact hs (mem_union_left _ (owns d hg a guide b l hz f))
    exact ht (mem_union_left _ (owns d hg a guide b l hz f))
  have zH : z ∈ H d := mem_filter.mpr ⟨hz,l,none⟩
  have ns : s ≠ 0 := fun h => hs (mem_union_left _ (by simpa [pile,h] using zH))
  have nt : t ≠ 0 := fun h => ht (mem_union_left _ (by simpa [pile,h] using zH))
  exact no' (limited d sz hz hi hj ni nj uv
    (not_free d hi ni l b (avoid_origin hg ni ns)) (not_free d hj nj l b (avoid_origin hg nj nt)))

end MmsTwin

namespace MmsTwin
open Finset
variable {α : Type} [DecidableEq α] (d : Instance α)
open scoped Classical

lemma incompatible {S T : Finset α} (hs : d.U base S) (ht : d.U base T) (dis : Disjoint S T) :
    False := by
  apply ((d.dual base).2 S).mp hs
  apply (d.dual base).1 _ _ _ ((mms_self_dual_local (d.dual base) T).mpr ht)
  intro z hz
  obtain ⟨a,b⟩ := mem_inter.mp hz
  exact mem_sdiff.mpr ⟨a,fun s => disjoint_left.mp dis s b⟩

lemma separated (hm : model d) {a} (guide : guides d a) (g)
    (s t : I) (ne : s ≠ t) :
    Disjoint (pile d a g s ∪ extra d false) (pile d a g t ∪ extra d true) := by
  have away (u b) : Disjoint (pile d a g u) (extra d b) := by
    refine disjoint_left.mpr (fun {z} hz he => ?_)
    have p := (mem_filter.mp he).2.2
    unfold pile at hz
    split at hz
    · exact (mem_filter.mp hz).2.2 ⟨_,p⟩
    have own := guide z (mem_filter.mp hz).2.1
    exact (rare d hm _ own.1 own.2).2 ⟨_,p⟩
  refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨?_,away _ _⟩,
    disjoint_union_right.mpr ⟨(away _ _).symm,?_⟩⟩
  · refine disjoint_left.mpr (fun {z} hs ht => ?_)
    unfold pile at hs ht
    split at hs <;> split at ht
    · exact ne (by subst_vars; rfl)
    · exact (mem_filter.mp hs).2.1 (mem_filter.mp ht).2.1
    · exact (mem_filter.mp ht).2.1 (mem_filter.mp hs).2.1
    exact ne ((g (a z).1).injective ((mem_filter.mp hs).2.2.trans (mem_filter.mp ht).2.2.symm))
  · refine disjoint_left.mpr (fun {z} hs ht => ?_)
    exact (mem_filter.mp ht).2.1 (mem_filter.mp hs).2.2

lemma pick_owner (t : T) :
    ∃ a, guides d a ∧ ∀ z, (∃ i, i ≠ 0 ∧ z ∈ d.C (i,t i)) → full t →
      t (a z).1 = (a z).2 := by
  have choose_one (z : α) : ∃ l : L, (linked d z → ordinary l ∧ z ∈ d.C l) ∧
      ((∃ i, i ≠ 0 ∧ z ∈ d.C (i,t i)) → full t → t l.1 = l.2) := by
    by_cases e : (∃ i, i ≠ 0 ∧ z ∈ d.C (i,t i)) ∧ full t
    · obtain ⟨⟨i,n,hi⟩,ft⟩ := e
      exact ⟨(i,t i),fun _ => ⟨⟨n,ft i⟩,hi⟩,fun _ _ => rfl⟩
    by_cases r : linked d z
    · obtain ⟨l,h⟩ := r
      exact ⟨l,fun _ => h,fun h p => (e ⟨h,p⟩).elim⟩
    exact ⟨base,fun h => (r h).elim,fun h p => (e ⟨h,p⟩).elim⟩
  choose a ha e using choose_one
  exact ⟨a,ha,e⟩

variable [Fintype α]

lemma force_slot (hm : model d) (bad : ¬ Solved d) (loss : ¬d.U base (H d))
    {a} (guide : guides d a) (g) (hg : ok g) :
    ∃ s, d.U base (assigned d a (row g s)) := by
  by_contra! fail
  have l (s) : ¬d.U base (pile d a g s) := by
    unfold pile
    split
    · exact loss
    exact fail _
  have two (b e) : ∃ s, s ≠ e ∧ d.U base (pile d a g s ∪ extra d b) := by
    obtain ⟨s,ls,_⟩ := count d hm bad hg b _ (admit d hm hg guide b e) 1 (by decide)
    have w := ((d.dual base).2 (pile d a g s ∪ (if s = e then ∅ else extra d b))).mpr ls
    by_cases ne : s = e
    · simp only [if_pos ne,union_empty] at w
      exact (l _ w).elim
    exact ⟨s,ne,by simpa only [if_neg ne] using w⟩
  obtain ⟨s,_,hs⟩ := two false 0
  obtain ⟨t,ne,ht⟩ := two true s
  exact incompatible d hs ht (separated d hm guide g s t ne.symm)

lemma controller (hm : model d) (bad : ¬ Solved d) (loss : ¬d.U base (H d))
    {a} (guide : guides d a) {t} (ft : full t) (w : d.U base (assigned d a t)) :
    ∃ i, controls d i (t i) := by
  let F (x : T) := d.U base (assigned d a x)
  have intersect (x y) (hx : F x) (hy : F y) : ∃ i, i ≠ 0 ∧ x i = y i := by
    by_contra no
    apply incompatible d hx hy
    refine disjoint_left.mpr (fun {z} hzx hzy => ?_)
    obtain ⟨l,e⟩ := (mem_filter.mp hzx).2
    exact no ⟨_,(guide z l).1.1,e.trans (mem_filter.mp hzy).2.2.symm⟩
  obtain ⟨i,n,ff⟩ := cylinder F (force_slot d hm bad loss guide) intersect t ft w
  refine ⟨i,⟨n,ft i⟩,fun y fy e => clean_of_win d hm bad y fy
    ((d.dual base).1 _ _ ?_ (ff y fy e))⟩
  intro z hz
  obtain ⟨lz,ez⟩ := (mem_filter.mp hz).2
  obtain ⟨o,h⟩ := guide z lz
  apply in_heap _ o.1
  rw [ez]
  exact h

lemma must_win_H (hm : model d) (bad : ¬ Solved d) : d.U base (H d) := by
  by_contra loss
  apply finish d bad
  · obtain ⟨a,guide,_⟩ := pick_owner d (fun _ => 0)
    choose g hg using init
    obtain ⟨s,hs⟩ := force_slot d hm bad loss guide g hg
    let t := fun i => if free i (row g s i) then row g s i else (0 : I)
    have ft : full t := by
      intro i
      dsimp [t]
      split
      · assumption
      exact fun _ => ⟨by decide,fun _ => by decide⟩
    have yes : d.U base (assigned d a t) := by
      refine (d.dual base).1 _ _ ?_ hs
      intro z hz
      obtain ⟨hz,l,e⟩ := mem_filter.mp hz
      have f : free (a z).1 (row g s (a z).1) := by rw [e]; exact (guide z l).1.2
      exact mem_filter.mpr ⟨hz,l,by dsimp [t]; rw [if_pos f,e]⟩
    obtain ⟨i,c⟩ := controller d hm bad loss guide ft yes
    exact ⟨_,_,c⟩
  intro t ft fe
  obtain ⟨a,guide,prio⟩ := pick_owner d t
  apply controller d hm bad loss guide ft
  obtain ⟨Y,hy,dis⟩ := fe
  have h := union_wins d bad t Y (fun i hi => (hy i hi).2) dis
  apply (d.dual base).1 _ _ _ ((mms_self_dual_local (d.dual base) _).mpr h)
  intro z hz
  obtain ⟨z0,m⟩ := mem_inter.mp hz
  obtain ⟨i,hi,zi⟩ := mem_biUnion.mp m
  have ni := (mem_erase.mp hi).1
  have c := (hy i ni).1 zi
  exact mem_filter.mpr ⟨z0,⟨(i,t i),⟨ni,ft i⟩,c⟩,prio z ⟨i,ni,c⟩ ft⟩

end MmsTwin
namespace MmsTwin
open Finset
variable {α : Type} [DecidableEq α] (d : Instance α)

def rev : Equiv.Perm I := Equiv.swap 0 1
def rot : Equiv.Perm L := Equiv.prodCongr rev (Equiv.refl I)
def flipD : Instance α where
  C := fun l => d.C (rot l)
  U := fun l => d.U (rot l)
  sep := fun i => d.sep (rev i)
  dual := fun l => d.dual (rot l)

lemma rev_rev (i) : rev (rev i) = i := by simp [rev]
lemma rot_rot (l) : rot (rot l) = l := Prod.ext (rev_rev _) rfl

lemma flip_model (hm : model d) : model (flipD d) := by
  intro z
  rcases hm z with sz|⟨b,p⟩
  · left
    apply le_trans _ sz
    exact card_le_card_of_injOn rot (fun l hl =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hl).2⟩) rot.injective.injOn
  right
  have eq : ∀ b i, prof b (rev i) = prof b i := by decide
  exact ⟨b,fun l h => (p (rot l) h).trans (eq b l.1)⟩

lemma flip_back (hs : Solved (flipD d)) : Solved d := by
  obtain ⟨t,Y,ds,h⟩ := hs
  refine ⟨t ∘ rev,Y ∘ rev,fun i j e => ds (rev.injective.ne e),fun i => ?_⟩
  have a : d.U (rev (rev i), t (rev i)) (Y (rev i)) := h _
  rwa [rev_rev] at a

def lower (i : Fin 3) : I := ⟨i.val + 2,by omega⟩
def digit (x : Fin 3) : I := ⟨x.val,by omega⟩
def idx (i : Fin 3 × Fin 3) : L := (lower i.1,digit i.2)

lemma low_ord : ∀ i : Fin 3 × Fin 3, ordinary (idx i) := by
  unfold ordinary free
  decide

lemma low_preserve : ∀ i, rot (idx i) = idx i := by decide

lemma low_solution [Fintype α] (hm : model d) (bad : ¬Solved d) : False := by
  classical
  have hf := flip_model d hm
  have w0 := must_win_H d hm bad
  have w1 := must_win_H _ hf (fun h => bad (flip_back d h))
  let A := H d
  let B := H (flipD d)
  have dis0 : Disjoint A B := (H_off d hm).mono_right (show B ⊆ d.C (1,4) from filter_subset _ _)
  let P := fun i => d.C (idx i)
  let W := fun i => d.U (idx i)
  have size (z) : (univ.filter (fun i => z ∈ P i)).card ≤ min 3 3 := by
    let S := univ.filter (fun i => z ∈ P i)
    by_cases he : S.Nonempty
    · obtain ⟨i,hi⟩ := he
      have h := (rare d hm _ (low_ord i) (mem_filter.mp hi).2).1
      simp only [min_self]
      refine le_trans ?_ h
      have inj : Function.Injective idx := by
        intro i j e
        have l : lower i.1 = lower j.1 := congrArg Prod.fst e
        have k : digit i.2 = digit j.2 := congrArg Prod.snd e
        exact Prod.ext (Fin.ext (Nat.add_right_cancel (congrArg Fin.val l))) (Fin.ext (congrArg (fun s : I => s.val) k))
      exact card_le_card_of_injOn idx (fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)
        inj.injOn
    change S.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp he,card_empty]
    exact Nat.zero_le _
  obtain ⟨t,Y,dis,win⟩ := MmsAxis.three (D:=P) (U:=W) (fun l => d.dual (idx l)) size
  let Z := fun i => P (i,t i) ∩ Y i
  have zwin (i) : d.U (lower i,digit (t i)) (Z i) :=
    (mms_self_dual_local (d.dual (idx (i,t i))) _).mpr (win i)
  have offA (i) : Disjoint A (Z i) := by
    exact disjoint_left.mpr fun {z} a y => (mem_filter.mp a).2.1
      ⟨_,low_ord (i,t i),(mem_inter.mp y).1⟩
  have offB (i) : Disjoint B (Z i) := by
    refine disjoint_left.mpr (fun {z} a y => (mem_filter.mp a).2.1 ⟨_,low_ord (i,t i),?_⟩)
    change z ∈ d.C (rot (idx (i,t i)))
    rw [low_preserve]
    exact (mem_inter.mp y).1
  let v : T := ![4,4,digit (t 0),digit (t 1),digit (t 2)]
  let F : I → Finset α := ![A,B,Z 0,Z 1,Z 2]
  have f (i) : F (lower i) = Z i := by fin_cases i <;> rfl
  have q (i) : v (lower i) = digit (t i) := by fin_cases i <;> rfl
  have split (i : I) : i = 0 ∨ i = 1 ∨ ∃ j, i = lower j := by
    revert i; decide
  apply bad
  refine ⟨v,F,?_,?_⟩
  · intro i j ne
    rcases split i with rfl|rfl|⟨k,rfl⟩ <;> rcases split j with rfl|rfl|⟨l,rfl⟩
    · exact (ne rfl).elim
    · exact dis0
    · rw [f]; exact offA l
    · exact dis0.symm
    · exact (ne rfl).elim
    · rw [f]; exact offB l
    · rw [f]; exact (offA k).symm
    · rw [f]; exact (offB k).symm
    · rw [f,f]
      exact Disjoint.mono inter_subset_right inter_subset_right
        (dis (show k ≠ l from fun e => ne (congrArg lower e)))
  intro i
  rcases split i with rfl|rfl|⟨k,rfl⟩
  · exact w0
  · exact w1
  rw [f,q]
  exact zwin _

end MmsTwin

theorem mms_five_two_conflicting_profiles {α : Type} [Fintype α] [DecidableEq α]
    (C : Fin 5 × Fin 5 → Finset α) (U : Fin 5 × Fin 5 → Finset α → Prop)
    (sep : ∀ i : Fin 5, Pairwise (fun j k : Fin 5 => Disjoint (C (i,j)) (C (i,k))))
    (h : ∀ l, mms_self_dual (C l) (U l))
    (profiles : ∀ z, (Finset.univ.filter fun l => z ∈ C l).card ≤ 3 ∨
      (∀ l, z ∈ C l → l.2 = 4) ∨
      (∀ l, z ∈ C l → l.2 = if l.1.val < 2 then 4 else 3)) :
    ∃ x : Fin 5 → Fin 5, ∃ X : Fin 5 → Finset α,
      Pairwise (fun i j => Disjoint (X i) (X j)) ∧ ∀ i, U (i,x i) (X i) := by
  let d : MmsTwin.Instance α := ⟨C,U,sep,h⟩
  have model : MmsTwin.model d := by
    intro z
    rcases profiles z with p|p|p
    · exact Or.inl p
    · exact Or.inr ⟨false,p⟩
    have eq : ∀ i : Fin 5, (if i.val < 2 then (4 : Fin 5) else 3) = MmsTwin.prof true i := by
      decide
    exact Or.inr ⟨true,fun l h => (p l h).trans (eq _)⟩
  exact Classical.byContradiction (MmsTwin.low_solution d model)
