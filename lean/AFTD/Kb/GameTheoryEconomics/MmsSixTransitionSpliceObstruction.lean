import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsIntersectingExtension
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_six_transition_splice_obstruction

Topic: fair_division   Node: 733b3fd49ca9

Provenance: helper lemma. IN-3213, OP-4106. Test of the route from mms_five_self_dual_rainbow to subadditive_half_mms. See state/campaigns/subadditive_half_mms/six_transitions.md. Compare arXiv:2502.05141 and arXiv:2612.31277 section 4. Experiment 86372.

Two rows A,B with six classes each can have all twelve classes mutually disjoint and winning. Four further rows in cyclic order have six internally disjoint classes each. All rules are monotone self-dual. Every pair of A slots activates the corresponding labels in each further row. Write P for matched slot unions. For every cyclic row r and permutation p,x,i,y,j,z, row r has wins L,M,O in classes p,x,z respectively, L inside the opposite pair Pp,Px and M,O outside Pi,Py,Bj. Every next-row label accepts Pi together with L and the part of Py union M in any prescribed class of row r+2. Nevertheless the two opposite rows 1 and 3 cannot take four wins apiece, all eight disjoint.
-/

set_option maxHeartbeats 2000000

namespace MmsSixGrid
open Finset
open scoped Classical
noncomputable section

abbrev I := Fin 6
abbrev Row := Fin 4
abbrev Good := I × Option (Row → I)
abbrev Pool := Finset Good
abbrev Rule := Row → I → Pool → Prop

def A (i : I) : Pool := univ.filter fun g => g.1 = i ∧ g.2 ≠ none
def B (i : I) : Pool := {(i, none)}
def P (i : I) := A i ∪ B i
def C (r : Row) (h : I) : Pool :=
  univ.filter fun g => g.2.getD (fun _ => 0) r = h

def twin (r : Row) : Row := if r = 1 then 3 else if r = 3 then 1 else r
def core (r : Row) (h : I) : Pool :=
  univ.filter fun g => ∃ x : Row → I, g.2 = some x ∧ x r = h ∧ x (twin r) = h

theorem inside (r : Row) (h : I) : core r h ⊆ C r h := by
  intro g hg
  obtain ⟨x,hx,eq,_⟩ := (mem_filter.mp hg).2
  simp [C,hx,eq]

theorem shared (h : I) : core 3 h = core 1 h := by
  ext g
  simp only [core,mem_filter]
  change (_ ∧ ∃ x : Row → I, g.2 = some x ∧ x 3 = h ∧ x 1 = h) ↔
    (_ ∧ ∃ x : Row → I, g.2 = some x ∧ x 1 = h ∧ x 3 = h)
  constructor <;> rintro ⟨a,x,b,c,d⟩ <;> exact ⟨a,x,b,d,c⟩

theorem point (r : Row) (h t : I) : (core r h ∩ A t).Nonempty := by
  refine ⟨(t, some (fun _ => h)),mem_inter.mpr ⟨?_,?_⟩⟩
  · exact mem_filter.mpr ⟨mem_univ _,fun _ => h,rfl,rfl,rfl⟩
  · simp [A]

theorem cross (r : Row) (h t a b : I) :
    ∃ g ∈ core (r+1) h ∩ A t, g ∈ C r a ∧ g ∈ C (r+2) b := by
  have rel : ∀ r : Row, r+1 ≠ r ∧ r+1 ≠ r+2 ∧ twin (r+1) ≠ r ∧
      twin (r+1) ≠ r+2 ∧ r+2 ≠ r := by decide
  obtain ⟨e,f,g,l,m⟩ := rel r
  let x := fun j : Row => if j = r then a else if j = r+2 then b else h
  refine ⟨(t,some x),mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,x,rfl,?_,?_⟩,?_⟩,?_,?_⟩
  · simp [x,e,f]
  · simp [x,g,l]
  · simp [A]
  · simp [C,x]
  · simp [C,x,m]

def Accept (h : I) (D S : Pool) : Prop :=
  (∃ k : I, k ≠ h ∧ D ∩ A h ⊆ S ∧ D ∩ A k ⊆ S) ∨
  ((∃ i : I, D ∩ A i ⊆ S) ∧ ∀ t : I, ∃ g ∈ D ∩ A t, g ∈ S)

theorem meet (h : I) (D : Pool) (hp : ∀ t, (D ∩ A t).Nonempty)
    {S T : Pool} (s : Accept h D S) (t : Accept h D T) : ¬ Disjoint S T := by
  intro hd
  have full {U : Pool} (u : Accept h D U) : ∃ i, D ∩ A i ⊆ U := by
    rcases u with ⟨_,_,w,_⟩|⟨w,_⟩
    · exact ⟨h,w⟩
    · exact w
  obtain ⟨i,si⟩ := full s
  obtain ⟨j,tj⟩ := full t
  rcases s with ⟨_,_,sh,_⟩|⟨_,s⟩
  · rcases t with ⟨_,_,th,_⟩|⟨_,t⟩
    · obtain ⟨g,hg⟩ := hp h
      exact disjoint_left.mp hd (sh hg) (th hg)
    · obtain ⟨g,hg,w⟩ := t i
      exact disjoint_left.mp hd (si hg) w
  · obtain ⟨g,hg,w⟩ := s j
    exact disjoint_left.mp hd w (tj hg)

theorem rules :
    ∃ R : Rule, (∀ r h, mms_self_dual (C r h) (R r h)) ∧ R 3 = R 1 ∧
      ∀ r h S, Accept h (core r h) S → R r h S := by
  have get (r : Row) (h : I) : ∃ W : Pool → Prop, mms_self_dual (core r h) W ∧
      ∀ S, Accept h (core r h) S → W S := by
    obtain ⟨W,hw,t⟩ := mms_intersecting_extension
      ((point r h 0).mono inter_subset_left)
      (fun S => S ⊆ core r h ∧ Accept h (core r h) S) (fun _ hy => hy.1)
      (fun _ _ u v => meet h _ (point r h) u.2 v.2)
    refine ⟨W,hw,fun S hs => hw.1 _ _ inter_subset_right (t (core r h ∩ S)
      ⟨inter_subset_left,?_⟩)⟩
    rcases hs with ⟨k,ne,a,b⟩|⟨⟨i,w⟩,all⟩
    · exact Or.inl ⟨k,ne,subset_inter inter_subset_left a,subset_inter inter_subset_left b⟩
    · refine Or.inr ⟨⟨i,subset_inter inter_subset_left w⟩,fun t => ?_⟩
      obtain ⟨g,hg,gs⟩ := all t
      exact ⟨g,hg,mem_inter.mpr ⟨(mem_inter.mp hg).1,gs⟩⟩
  choose W hw using get
  let rep := fun r : Row => if r = 3 then (1 : Row) else r
  have spec (r : Row) (h : I) : mms_self_dual (core r h) (W (rep r) h) ∧
      ∀ S, Accept h (core r h) S → W (rep r) h S := by
    by_cases e : r = 3
    · subst r
      rw [shared]
      exact hw 1 h
    · simpa [rep,e] using hw r h
  refine ⟨fun r => W (rep r),fun r h => ?_,rfl,fun r h => (spec r h).2⟩
  have w := (spec r h).1
  refine ⟨w.1,fun S => ?_⟩
  have eq : core r h ∩ (C r h \ S) = core r h \ S := by
    ext g
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,inside r h a.1,a.2⟩⟩
  change W (rep r) h S ↔ ¬ W (rep r) h (C r h \ S)
  rw [← mms_self_dual_local w (C r h \ S), eq]
  exact w.2 S


theorem sepA : Pairwise fun i j => Disjoint (A i) (A j) := by
  intro i j h
  exact disjoint_left.mpr fun _ a b => h
    ((mem_filter.mp a).2.1.symm.trans (mem_filter.mp b).2.1)

theorem sepB : Pairwise fun i j => Disjoint (B i) (B j) := by
  intro i j h
  simp [B,h]

theorem sepAB (i j : I) : Disjoint (A i) (B j) := by
  simp [A,B]

theorem sepC (r : Row) : Pairwise fun h k => Disjoint (C r h) (C r k) := by
  intro h k ne
  exact disjoint_left.mpr fun _ a b => ne ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)

theorem noEight (R : Rule) (hr : ∀ r h, mms_self_dual (C r h) (R r h)) (he : R 3 = R 1)
    (S : Bool × Fin 4 → Pool) (d : Pairwise fun u v => Disjoint (S u) (S v))
    (ok : ∀ u, ∃ h, R (if u.1 then 3 else 1) h (S u)) : False := by
  have ok' (u : Bool × Fin 4) : ∃ h, R 1 h (S u) := by
    obtain ⟨h,hh⟩ := ok u
    refine ⟨h,?_⟩
    split at hh
    · rwa [he] at hh
    · exact hh
  choose f hf using ok'
  have inj : Function.Injective f := by
    intro u v e
    by_contra ne
    have win : R 1 (f u) (S v) := e.symm ▸ hf v
    have prop := hr 1 (f u)
    apply (prop.2 (S u)).mp (hf u)
    apply prop.1 _ _ _ ((mms_self_dual_local prop _).mpr win)
    intro g hg
    exact mem_sdiff.mpr ⟨(mem_inter.mp hg).1,
      fun hu => disjoint_left.mp (d ne) hu (mem_inter.mp hg).2⟩
  have le := Fintype.card_le_of_injective f inj
  simp [I] at le

theorem pairAccept {r : Row} {p x : I} {S : Pool} (ne : p ≠ x)
    (a : C r p ∩ A p ⊆ S) (b : C r p ∩ A x ⊆ S) : Accept p (core r p) S :=
  Or.inl ⟨x,ne.symm,(inter_subset_inter_right (inside _ _)).trans a,
    (inter_subset_inter_right (inside _ _)).trans b⟩

theorem avoid {p i y j : I} (pi : p ≠ i) (py : p ≠ y) :
    Disjoint (A p) (P i ∪ P y ∪ B j) :=
  disjoint_union_right.mpr ⟨disjoint_union_right.mpr
    ⟨disjoint_union_right.mpr ⟨sepA pi,sepAB _ _⟩,
     disjoint_union_right.mpr ⟨sepA py,sepAB _ _⟩⟩,sepAB _ _⟩

theorem road (r : Row) (p x i y j z : I) (nd : [p,x,i,y,j,z].Nodup) :
    let G := P i ∪ P y ∪ B j
    ∃ L M O : Pool,
      L ⊆ C r p ∩ (P p ∪ P x) ∧ M ⊆ C r x \ G ∧ O ⊆ C r z \ G ∧
      Accept p (core r p) L ∧ Accept x (core r x) M ∧ Accept z (core r z) O ∧
      ∀ h k, Accept h (core (r+1) h) (P i ∪ L ∪ ((P y ∪ M) ∩ C (r+2) k)) := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  let G := P i ∪ P y ∪ B j
  let L := C r p ∩ (P p ∪ P x)
  let M := C r x \ G
  have keep {a : I} (b : I) (ai : a ≠ i) (ay : a ≠ y) :
      C r b ∩ A a ⊆ C r b \ G :=
    subset_sdiff.mpr ⟨inter_subset_left,(avoid ai ay).mono_left inter_subset_right⟩
  refine ⟨L,M,C r z \ G,Subset.rfl,Subset.rfl,Subset.rfl,?_,?_,?_,?_⟩
  · apply pairAccept (x := x) (by grind)
    · exact subset_inter inter_subset_left
        (inter_subset_right.trans (subset_union_left.trans subset_union_left))
    · exact subset_inter inter_subset_left
        (inter_subset_right.trans (subset_union_left.trans subset_union_right))
  · exact pairAccept (x := p) (by grind) (keep _ (by grind) (by grind)) (keep _ (by grind) (by grind))
  · exact pairAccept (x := p) (by grind) (keep _ (by grind) (by grind)) (keep _ (by grind) (by grind))
  intro h k
  refine .inr ⟨⟨i,inter_subset_right.trans
    (subset_union_left.trans (subset_union_left.trans subset_union_left))⟩,fun t => ?_⟩
  obtain ⟨g,hg,gx,gk⟩ := cross r h t x k
  have ag := (mem_inter.mp hg).2
  refine ⟨g,hg,?_⟩
  by_cases ti : t = i
  · subst t
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ ag))
  refine mem_union_right _ (mem_inter.mpr ⟨?_,gk⟩)
  by_cases ty : t = y
  · subst t
    exact mem_union_left _ (mem_union_left _ ag)
  exact mem_union_right _ (keep x ti ty (mem_inter.mpr ⟨gx,ag⟩))

end
end MmsSixGrid

open MmsSixGrid Finset

theorem mms_six_transition_splice_obstruction :
    let α := Fin 6 × Option (Fin 4 → Fin 6)
    ∃ (A B : Fin 6 → Finset α) (W V : Fin 6 → Finset α → Prop)
      (C : Fin 4 → Fin 6 → Finset α) (R : Fin 4 → Fin 6 → Finset α → Prop),
    let P := fun i => A i ∪ B i
    Pairwise (fun i j => Disjoint (A i) (A j)) ∧
    Pairwise (fun i j => Disjoint (B i) (B j)) ∧ (∀ i j, Disjoint (A i) (B j)) ∧
    (∀ i, mms_self_dual (A i) (W i) ∧ W i (A i)) ∧
    (∀ i, mms_self_dual (B i) (V i) ∧ V i (B i)) ∧
    (∀ r, Pairwise fun h k => Disjoint (C r h) (C r k)) ∧
    (∀ r h, mms_self_dual (C r h) (R r h)) ∧
    (∀ r p x, p ≠ x → R r p (A p ∪ A x)) ∧
    (∀ r p x i y j z, [p,x,i,y,j,z].Nodup →
      let G := P i ∪ P y ∪ B j
      ∃ L M O : Finset α,
        L ⊆ C r p ∩ (P p ∪ P x) ∧ M ⊆ C r x \ G ∧ O ⊆ C r z \ G ∧
        R r p L ∧ R r x M ∧ R r z O ∧
        ∀ h k, R (r+1) h (P i ∪ L ∪ ((P y ∪ M) ∩ C (r+2) k))) ∧
    ¬ ∃ S : Bool × Fin 4 → Finset α,
      (Pairwise fun u v => Disjoint (S u) (S v)) ∧
      ∀ u, ∃ h, R (if u.1 then 3 else 1) h (S u) := by
  obtain ⟨R,hr,he,ok⟩ := MmsSixGrid.rules
  have singleton (U : Pool) (g : Good) (hg : g ∈ U) :
      mms_self_dual U (fun S => g ∈ S) ∧ g ∈ U := by
    exact ⟨⟨fun _ _ sub h => sub h,fun S => by simp [hg]⟩,hg⟩
  let a := fun i : I => ((i,some (fun _ => 0)) : Good)
  let b := fun i : I => ((i,none) : Good)
  refine ⟨A,B,(fun i S => a i ∈ S),(fun i S => b i ∈ S),C,R,sepA,sepB,sepAB,
    fun i => singleton _ _ (by simp [A,a]),fun i => singleton _ _ (by simp [B,b]),
    sepC,hr,?_,?_,?_⟩
  · intro r p x px
    exact ok r p _ (pairAccept (x := x) px (inter_subset_right.trans subset_union_left)
      (inter_subset_right.trans subset_union_right))
  · intro r p x i y j z nd
    obtain ⟨L,M,O,l,m,o,hp,hx,hz,h⟩ := road r p x i y j z nd
    exact ⟨L,M,O,l,m,o,ok _ _ _ hp,ok _ _ _ hx,ok _ _ _ hz,fun k t => ok _ _ _ (h k t)⟩
  · rintro ⟨S,d,h⟩
    exact noEight R hr he S d h
