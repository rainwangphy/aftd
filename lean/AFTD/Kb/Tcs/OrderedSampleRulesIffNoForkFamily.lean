import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.TraceNoClashTeachingOneStableTwo
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.V

/-!
# ordered_sample_rules_iff_no_fork_family

Topic: learning   Node: 8db8d6bb47c4

Provenance: helper lemma. OP-3800, arXiv:2612.23478 Lemma 39 and Theorem 2 and arXiv:2612.21318 Proposition 2. Take a smallest downward closed family not covered by ordered rules. Any sample of size at most k there must admit two opposite extensions, or a rule could remove all its supersets. Iterating this branch gives the conditional cardinality lower bound. Conversely the first rule meeting the family is inconsistent with one of the two extensions.

For a binary concept class H on a finite domain X and k a natural number, an ordered list of rules predicting a total binary word from at most k tests, whose first matching rule extends every realizable sample, exists exactly when the following obstruction is absent. The obstruction is a nonempty family F of realizable labeled samples of size k+1. Every k-subset of a member admits both labels at some new coordinate as extensions in F. Every subset C of any member has at least 2^(k+1−|C|) consistent words in H. Here a rule tests containment of its labeled sample in the input.
-/

open Finset TraceTeachingStable
namespace SampleFork
open scoped Classical
noncomputable section
variable {X : Type*} {k : ℕ} {H : Set (X → Bool)}
abbrev Sample (X : Type*) := Finset (X × Bool)
def Matches (S : Sample X) (g : X → Bool) : Prop := ∀ e ∈ S, g e.1=e.2
def Works (D : Finset (Sample X)) (k : ℕ) :=
  ∃ L : List (Rule X), (∀ c ∈ L, c.1.card ≤ k) ∧ ∀ S ∈ D, Covers L S
def Down (D : Finset (Sample X)) :=
  ∀ S ∈ D, ∀ C : Sample X, C ⊆ S → C∈D
def Fork (D : Finset (Sample X)) (C : Sample X) :=
  ∃ x : X, ∀ b : Bool, (x,b)∉C ∧ insert (x,b) C ∈ D
lemma split_of_no_common {D : Finset (Sample X)} (hd : Down D)
    (r : ∀ S∈D,is_realizable_sample H S) (C : Sample X)
    (bad : ¬ ∃ g : X → Bool, ∀ S∈D,C⊆S → Matches S g) : Fork D C := by
  let g := fun x => decide (insert (x,true) C ∈ D)
  by_contra nf
  apply bad
  refine ⟨g,?_⟩
  intro S hS hC e he
  have q : insert (e.1,e.2) C ∈ D := hd S hS _ (insert_subset (by simpa using he) hC)
  by_cases t : e.2=true
  · rw [t] at q
    simp [g,t,q]
  have f := Bool.eq_false_iff.mpr t
  rw [f] at q
  have u : insert (e.1,true) C ∉ D := by
    intro y
    have ex (b : Bool) : insert (e.1,b) C ∈ D := by cases b <;> assumption
    apply nf
    refine ⟨e.1,fun b => ⟨?_,ex b⟩⟩
    intro m
    obtain ⟨h,_,ah⟩ := r _ (ex (!b))
    have u := ah (e.1,b) (mem_insert_of_mem m)
    have v := ah (e.1,!b) (mem_insert_self _ _)
    have z : b= !b := u.symm.trans v
    cases b <;> contradiction
  simp [g,u,f]

lemma closed [Fintype X] (bad : ¬∃ L : List (Rule X),
    (∀ c∈L,c.1.card≤k) ∧ ∀ S,is_realizable_sample H S → Covers L S) :
    ∃ D : Finset (Sample X), D.Nonempty ∧ Down D ∧ (∀ S∈D,is_realizable_sample H S) ∧
      ∀ C∈D,C.card≤k → Fork D C := by
  let all := (univ : Finset (Sample X)).filter (is_realizable_sample H)
  let family := (univ : Finset (Finset (Sample X))).filter fun D =>
    D ⊆ all ∧ Down D ∧ ¬Works D k
  have q : all∈family := by
    refine mem_filter.mpr ⟨mem_univ _,Subset.rfl,?_,?_⟩
    · intro S hs C hC
      obtain ⟨h,m,a⟩ := (mem_filter.mp hs).2
      exact mem_filter.mpr ⟨mem_univ _,h,m,fun e he => a e (hC he)⟩
    rintro ⟨L,l,v⟩
    exact bad ⟨L,l,fun S hS => v S (mem_filter.mpr ⟨mem_univ _,hS⟩)⟩
  obtain ⟨D,hd,minimal⟩ := exists_min_image family Finset.card ⟨all,q⟩
  obtain ⟨s,d,b⟩ := (mem_filter.mp hd).2
  have r : ∀ S∈D,is_realizable_sample H S := fun S hs => (mem_filter.mp (s hs)).2
  refine ⟨D,?_,d,r,?_⟩
  · by_contra! ne
    apply b
    exact ⟨[],by simp,by simp [ne]⟩
  intro C m l
  apply split_of_no_common d r
  rintro ⟨g,ag⟩
  let D' := D.filter fun S => ¬ C ⊆ S
  have ok : Works D' k := by
    by_contra nb
    have t : D'∈family := by
      refine mem_filter.mpr ⟨mem_univ _,(filter_subset _ _).trans s,?_,nb⟩
      intro S hs V hv
      obtain ⟨a,y⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨d S a V hv,fun e => y (e.trans hv)⟩
    have a := eq_of_subset_of_card_le (show D'⊆D from filter_subset _ _) (minimal _ t)
    have u : C ∈ D' := a.symm ▸ m
    exact (mem_filter.mp u).2 Subset.rfl
  obtain ⟨L,c,v⟩ := ok
  apply b
  refine ⟨(C,g)::L,?_,?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl|z
    · exact l
    exact c _ z
  intro S hs
  by_cases t : C ⊆ S
  · exact ⟨[],(C,g),L,rfl,t,by simp,ag S hs t⟩
  exact covers_append_right (L:=[(C,g)]) (by simpa using t) (v S (mem_filter.mpr ⟨hs,t⟩))

def versions (H : Set (X → Bool)) (C : Sample X) := {w ∈ H | Matches C w}
lemma rich [Fintype X] (D : Finset (Sample X)) (r : ∀ S∈D,is_realizable_sample H S)
    (f : ∀ C∈D,C.card≤k → Fork D C) (d : ℕ) (C : Sample X) (m : C∈D)
    (h : C.card+d=k+1) : 2^d ≤ (versions H C).ncard ∧
      ∃ S∈D,C⊆S ∧ S.card=k+1 := by
  induction d generalizing C with
  | zero =>
    obtain ⟨g,hg,s⟩ := r C m
    exact ⟨by rw [pow_zero]; exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨g,hg,s⟩,C,m,Subset.rfl,by omega⟩
  | succ d ih =>
    obtain ⟨x,z⟩ := f C m (by omega)
    have t (y : Bool) := ih (insert (x,y) C) (z y).2
      (by rw [card_insert_of_notMem (z y).1];omega)
    obtain ⟨S,a,c,b⟩ := (t false).2
    refine ⟨?_,S,a,(subset_insert _ _).trans c,b⟩
    have dis : Disjoint (versions H (insert (x,false) C)) (versions H (insert (x,true) C)) := by
      refine Set.disjoint_left.mpr ?_
      intro g hg hk
      have i : g x=false := hg.2 _ (mem_insert_self _ _)
      have j : g x=true := hk.2 _ (mem_insert_self _ _)
      exact Bool.false_ne_true (i.symm.trans j)
    have sub (y : Bool) : versions H (insert (x,y) C) ⊆ versions H C :=
      fun _ hg => ⟨hg.1,fun _ he => hg.2 _ (mem_insert_of_mem he)⟩
    have a := Set.ncard_le_ncard (Set.union_subset (sub false) (sub true)) (Set.toFinite _)
    rw [Set.ncard_union_eq dis] at a
    rw [pow_succ,mul_two]
    exact (Nat.add_le_add (t false).1 (t true).1).trans a

def Family (H : Set (X → Bool)) (k : ℕ) (F : Finset (Sample X)) : Prop :=
  F.Nonempty ∧ (∀ S∈F, S.card=k+1 ∧ is_realizable_sample H S) ∧
    ∀ S∈F,∀ C : Sample X, C⊆S → C.card=k → Fork F C
lemma blocks {F : Finset (Sample X)} (h : Family H k F) (L : List (Rule X))
    (l : ∀ c∈L,c.1.card≤k) (v : ∀ S∈F,Covers L S) : False := by
  induction L with
  | nil =>
    obtain ⟨S,m⟩ := h.1
    obtain ⟨P,c,Q,e,_⟩ := v S m
    simp at e
  | cons r L ih =>
    by_cases used : ∃ S∈F, r.1 ⊆ S
    · obtain ⟨S,m,b⟩ := used
      obtain ⟨C,s,c,z⟩ := exists_subsuperset_card_eq b (l r (List.mem_cons_self))
        (by rw [(h.2.1 S m).1];omega)
      obtain ⟨x,t⟩ := h.2.2 S m C c z
      have u (y : Bool) : r.2 x=y := by
        obtain ⟨P,d,Q,e,_,none,g⟩ := v _ (t y).2
        cases P with
        | nil =>
          have eq : r=d := (List.cons.inj e).1
          rw [eq]
          exact g _ (mem_insert_self _ _)
        | cons a P =>
          have q : r=a := (List.cons.inj e).1
          exact False.elim (none r (by simp [q]) (s.trans (subset_insert _ _)))
      exact Bool.false_ne_true ((u false).symm.trans (u true))
    refine ih (fun c hc => l c (List.mem_cons_of_mem r hc)) ?_
    intro S m
    obtain ⟨P,c,Q,e,hit,none,g⟩ := v S m
    cases P with
    | nil =>
      have eq : r=c := (List.cons.inj e).1
      exact False.elim (used ⟨S,m,eq.symm ▸ hit⟩)
    | cons a P =>
      exact ⟨P,c,Q,(List.cons.inj e).2,hit,fun d hd => none d (List.mem_cons_of_mem a hd),g⟩

end
end SampleFork

open SampleFork TraceTeachingStable in

theorem ordered_sample_rules_iff_no_fork_family {X : Type*} [Fintype X]
    (H : Set (X → Bool)) (k : ℕ) :
    (∃ L : List (Rule X), (∀ c∈L,c.1.card≤k) ∧ ∀ S,is_realizable_sample H S → Covers L S) ↔
    ¬ ∃ F : Finset (Finset (X × Bool)), Family H k F ∧
      ∀ S∈F,∀ C : Finset (X × Bool), C⊆S → 2^(k+1-C.card) ≤ (versions H C).ncard := by
  classical
  constructor
  · rintro ⟨L,l,v⟩ ⟨F,a,_⟩
    exact blocks a L l (fun S m => v S (a.2.1 S m).2)
  intro no
  by_contra b
  obtain ⟨D,ne,d,r,f⟩ := SampleFork.closed b
  let F := D.filter fun S => S.card=k+1
  apply no
  refine ⟨F,⟨?_,?_,?_⟩,?_⟩
  · obtain ⟨S,m⟩ := ne
    obtain ⟨V,y,_,z⟩ := (rich D r f (k+1) ∅ (d S m _ (empty_subset _)) (by simp)).2
    exact ⟨V,mem_filter.mpr ⟨y,z⟩⟩
  · intro S hs
    exact ⟨(mem_filter.mp hs).2,r S (mem_filter.mp hs).1⟩
  · intro S hs C c a
    obtain ⟨x,t⟩ := f C (d S (mem_filter.mp hs).1 C c) a.le
    exact ⟨x,fun y => ⟨(t y).1,mem_filter.mpr ⟨(t y).2,by rw [card_insert_of_notMem (t y).1,a]⟩⟩⟩
  intro S hs C c
  have z := (card_le_card c).trans (mem_filter.mp hs).2.le
  exact (rich D r f _ C (d S (mem_filter.mp hs).1 _ c) (by omega)).1
