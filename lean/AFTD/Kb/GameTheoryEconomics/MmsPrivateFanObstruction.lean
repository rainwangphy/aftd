import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_private_fan_obstruction

Topic: fair_division   Node: 78a2469529fd

Provenance: helper lemma. OP-4106 IN-2718, extension of mms_common_tip_obstruction in state/campaigns/subadditive_half_mms/session8.md. Compare mms_adjacent_shared_private_reserve. Experiment 77184 tests d=2.

For positive d and n there are d+1 fixed finite classes (a center and d pairwise disjoint outer classes) and d pairwise disjoint alternatives with monotone self-dual predicates. The goods are d tips, a grid of n to the d cells and two banks of d groups of n leaves. All classes have a private winning subset avoiding the other classes. Each alternative meets no other outer class than its counterpart and has a single common good with that class and the center. For each alternative there are n disjoint test sets such that in every pair of realizations of all fixed rules and that alternative, by disjoint winning sets within each realization, the occupied unions intersect on every test.
-/

namespace MmsFan
open Finset
open scoped Classical
noncomputable section
variable {d n : ℕ}
abbrev Good (d n : ℕ) := Fin d ⊕ ((Fin d → Fin n) ⊕ (Bool × Fin d × Fin n))
abbrev Bag (d n : ℕ) := Finset (Good d n)

def pin (i : Fin d) : Good d n := .inl i
def cell (f : Fin d → Fin n) : Good d n := .inr (.inl f)
def leaf (a : Bool) (i : Fin d) (j : Fin n) : Good d n := .inr (.inr (a,i,j))
def grid (d n : ℕ) : Bag d n := univ.image cell
def hub (d n : ℕ) : Bag d n := grid d n ∪ univ.image pin
def leaves (n : ℕ) (a : Bool) (i : Fin d) : Bag d n := univ.image (leaf a i)
def outer (n : ℕ) (a : Bool) (i : Fin d) : Bag d n := insert (pin i) (leaves n a i)
def spoke (a : Bool) (i : Fin d) (S : Bag d n) :=
  (pin i ∈ S ∧ ∃ j, leaf a i j ∈ S) ∨ ∀ j, leaf a i j ∈ S
def slice (S : Bag d n) :=
  ∃ f : Fin d → Fin n, ∀ g, (∀ i, pin i ∈ S → g i = f i) → cell g ∈ S
def rule (o : Fin d) (S : Bag d n) :=
  if pin o ∈ S then ¬ slice (hub d n \ S) else slice S
def cut (e : Fin d) (j : Fin n) : Bag d n :=
  (univ.image fun b : Bool × Fin d => leaf b.1 b.2 j) ∪
    (univ.filter fun f : Fin d → Fin n => f e = j).image cell

lemma onPin (i : Fin d) : pin i ∈ hub d n :=
  mem_union_right _ (mem_image_of_mem _ (mem_univ i))
lemma onCell (f : Fin d → Fin n) : cell f ∈ hub d n :=
  mem_union_left _ (mem_image_of_mem _ (mem_univ f))

lemma satellite (hn : 0 < n) (a : Bool) (i : Fin d) :
    mms_self_dual (outer n a i) (spoke a i) := by
  constructor
  · intro S T sub
    rintro (⟨h,j,p⟩|p)
    · exact Or.inl ⟨sub h,j,sub p⟩
    exact Or.inr fun j => sub (p j)
  intro S
  have m (j : Fin n) : leaf a i j ∈ outer n a i :=
    mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  have r : pin i ∈ outer n a i := mem_insert_self _ _
  have z := m ⟨0,hn⟩
  simp only [spoke,mem_sdiff,m,r,true_and]
  by_cases h : pin i ∈ S <;> simp [h] <;> grind

lemma grow {S T : Bag d n} (q : S ⊆ T) (w : slice S) : slice T := by
  obtain ⟨f,p⟩ := w
  exact ⟨f,fun g h => q (p g fun i a => h i (q a))⟩

lemma meetSlice {S T : Bag d n} (p : slice S) (q : slice T)
    (h : ∀ i, pin i ∈ S → pin i ∉ T) :
    ∃ g, cell g ∈ S ∧ cell g ∈ T := by
  obtain ⟨f,a⟩ := p
  obtain ⟨g,b⟩ := q
  refine ⟨fun i => if pin i ∈ S then f i else g i, a _ ?_, b _ ?_⟩
  · intro i m
    exact if_pos m
  intro i m
  exact if_neg (fun v => h i v m)

lemma central (o : Fin d) (n : ℕ) : mms_self_dual (hub d n) (rule o) := by
  constructor
  · intro S T q
    unfold rule
    split_ifs with a b b
    · exact fun r h => r (grow (sdiff_subset_sdiff Subset.rfl q) h)
    · exact (b (q a)).elim
    · intro p v
      obtain ⟨g,w,k⟩ := meetSlice p v (fun _ h l => (mem_sdiff.mp l).2 (q h))
      exact (mem_sdiff.mp k).2 (q w)
    exact grow q
  intro S
  have p : slice (hub d n \ (hub d n \ S)) ↔ slice S := by
    simp only [slice,mem_sdiff,onPin,onCell,true_and,not_not]
  by_cases q : pin o ∈ S <;> simp only [rule,mem_sdiff,onPin,true_and,p,q,↓reduceIte] <;> simp

lemma touch {o e : Fin d} {S T : Bag d n} (p : slice S) (q : rule o T)
    (a : pin e ∉ S) (b : pin e ∉ T) (sep : ∀ i, pin i ∈ S → pin i ∉ T)
    (j : Fin n) : ∃ g, cell g ∈ S ∧ cell g ∈ T ∧ g e = j := by
  obtain ⟨f,r⟩ := p
  unfold rule at q
  split at q
  · by_contra! no
    apply q
    refine ⟨fun i => if i = e then j else f i, fun g u => mem_sdiff.mpr ⟨onCell _,?_⟩⟩
    have z : g e = j := by simpa using u e (mem_sdiff.mpr ⟨onPin _,b⟩)
    apply fun t => no g (r g ?_) t z
    intro i m
    have ne : i ≠ e := by rintro rfl; contradiction
    simpa [ne] using u i (mem_sdiff.mpr ⟨onPin _,sep i m⟩)
  obtain ⟨g,w⟩ := q
  refine ⟨fun i => if i = e then j else if pin i ∈ S then f i else g i,
    r _ ?_,w _ ?_,if_pos rfl⟩
  · intro i m
    have ne : i ≠ e := by rintro rfl; contradiction
    simp [ne,m]
  intro i m
  have ne : i ≠ e := by rintro rfl; contradiction
  simp [ne,show pin i ∉ S from fun v => sep i v m]

def fixed (d n : ℕ) : Option (Fin d) → Bag d n
  | none => hub d n
  | some i => outer n false i
def localPart (d n : ℕ) : Option (Fin d) → Bag d n
  | none => grid d n
  | some i => leaves n false i
def wins (o : Fin d) : Option (Fin d) → Bag d n → Prop
  | none => rule o
  | some i => spoke false i

lemma clashPins (o e : Fin d) (j : Fin n) (S T : Option (Fin d) → Bag d n) (A B : Bag d n)
    (w : ∀ i, wins o i (S i) ∧ wins o i (T i)) (u : spoke true e A) (v : spoke true e B)
    (s : Pairwise fun i k => Disjoint (S i) (S k))
    (t : Pairwise fun i k => Disjoint (T i) (T k))
    (l : ∀ i, Disjoint (S i) A) (m : ∀ i, Disjoint (T i) B)
    (h : Disjoint (((univ.biUnion S) ∪ A) ∩ cut e j) ((univ.biUnion T) ∪ B)) : False := by
  have inside (a : Bool) (i : Fin d) : leaf a i j ∈ cut e j :=
    mem_union_left _ (mem_image_of_mem (fun b : Bool × Fin d => leaf b.1 b.2 j) (mem_univ (a,i)))
  have left (i) {x} (p : x ∈ S i) : x ∈ univ.biUnion S ∪ A :=
    mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,p⟩)
  have right (i) {x} (p : x ∈ T i) : x ∈ univ.biUnion T ∪ B :=
    mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,p⟩)
  have each (i : Fin d) : pin i ∈ S (some i) ∨ pin i ∈ T (some i) := by
    by_contra! k
    have x : spoke false i (S (some i)) := (w (some i)).1
    have y : spoke false i (T (some i)) := (w (some i)).2
    exact disjoint_left.mp h (mem_inter.mpr ⟨left _ ((x.resolve_left (fun z => k.1 z.1)) j),
      inside _ _⟩) (right _ ((y.resolve_left (fun z => k.2 z.1)) j))
  have last : pin e ∈ A ∨ pin e ∈ B := by
    by_contra! k
    exact disjoint_left.mp h (mem_inter.mpr ⟨mem_union_right _
      ((u.resolve_left (fun z => k.1 z.1)) j), inside _ _⟩)
      (mem_union_right _ ((v.resolve_left (fun z => k.2 z.1)) j))
  have excl (i : Fin d) : pin i ∈ S none → pin i ∉ T none := by
    intro a b
    exact (each i).elim (disjoint_left.mp (s (by simp)) a) (disjoint_left.mp (t (by simp)) b)
  have a : pin e ∉ S none := by
    intro r
    have y := last.resolve_left (disjoint_left.mp (l _) r)
    have z := (each e).resolve_left (disjoint_left.mp (s (by simp)) r)
    exact disjoint_left.mp (m _) z y
  have b : pin e ∉ T none := by
    intro r
    have y := last.resolve_right (disjoint_left.mp (m _) r)
    have z := (each e).resolve_right (disjoint_left.mp (t (by simp)) r)
    exact disjoint_left.mp (l _) z y
  have both : ∃ g, cell g ∈ S none ∧ cell g ∈ T none ∧ g e = j := by
    by_cases z : pin o ∈ S none
    · have q : rule o (T none) := (w none).2
      obtain ⟨g,g₁,g₂,g₃⟩ := touch (by simpa only [rule,if_neg (excl _ z)] using q)
        (show rule o (S none) from (w none).1) b a (fun i y x => excl i x y) j
      exact ⟨g,g₂,g₁,g₃⟩
    have q : rule o (S none) := (w none).1
    exact touch (by simpa only [rule,if_neg z] using q)
      (show rule o (T none) from (w none).2) a b excl j
  obtain ⟨g,x,y,r⟩ := both
  have c : cell g ∈ cut e j := mem_union_right _
    (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,r⟩))
  exact disjoint_left.mp h (mem_inter.mpr ⟨left none x,c⟩) (right none y)
end
end MmsFan
open MmsFan Finset

theorem mms_private_fan_obstruction (d n : ℕ) (hd : 0 < d) (hn : 0 < n) :
    let G := Fin d ⊕ ((Fin d → Fin n) ⊕ (Bool × Fin d × Fin n))
    ∃ (C P : Option (Fin d) → Finset G) (W : Option (Fin d) → Finset G → Prop)
      (F Q : Fin d → Finset G) (Z : Fin d → Finset G → Prop),
      (∀ i, mms_self_dual (C i) (W i)) ∧
      (∀ i, P i ⊆ C i ∧ W i (P i)) ∧
      (Pairwise fun i l => Disjoint (P i) (C l)) ∧
      (Pairwise fun i l => Disjoint (C (some i)) (C (some l))) ∧
      (Pairwise fun i l => Disjoint (F i) (F l)) ∧
      (∀ e, mms_self_dual (F e) (Z e)) ∧
      (∀ e, Q e ⊆ F e ∧ Z e (Q e)) ∧
      (∀ i e, Disjoint (P i) (F e) ∧ Disjoint (C i) (Q e)) ∧
      (∀ i e, i ≠ e → Disjoint (C (some i)) (F e)) ∧
      (∀ e, (C none ∩ C (some e) ∩ F e).card = 1) ∧
      ∀ e, ∃ D : Fin n → Finset G, (Pairwise fun j k => Disjoint (D j) (D k)) ∧
        ∀ (j : Fin n) (S T : Option (Fin d) → Finset G) (A B : Finset G),
          (∀ i, W i (S i) ∧ W i (T i)) → Z e A → Z e B →
          (Pairwise fun i k => Disjoint (S i) (S k)) →
          (Pairwise fun i k => Disjoint (T i) (T k)) →
          (∀ i, Disjoint (S i) A) → (∀ i, Disjoint (T i) B) →
          ¬ Disjoint (((Finset.univ.biUnion S) ∪ A) ∩ D j) ((Finset.univ.biUnion T) ∪ B) := by
  let o : Fin d := ⟨0,hd⟩
  dsimp only
  refine ⟨fixed d n,localPart d n,wins o,outer n true,leaves n true,spoke true,?_,?_,?_,?_,?_,
    satellite hn true,?_,?_,?_,?_,?_⟩
  · rintro (_|i)
    · exact central o n
    exact satellite hn false i
  · rintro (_|i)
    · refine ⟨subset_union_left,?_⟩
      have a : pin o ∉ grid d n := by simp [grid,pin,cell]
      change rule o (grid d n)
      rw [rule,if_neg a]
      exact ⟨fun _ => ⟨0,hn⟩,fun g _ => mem_image_of_mem _ (mem_univ g)⟩
    exact ⟨subset_insert _ _,Or.inr fun j => mem_image_of_mem _ (mem_univ j)⟩
  · rintro (_|i) (_|k) ne <;> simp [localPart,fixed,grid,hub,outer,leaves,
      disjoint_left,pin,cell,leaf] at ne ⊢ <;> grind
  · intro i l ne
    simp [fixed,outer,leaves,disjoint_left,pin,leaf]
    grind
  · intro i l ne
    simp [outer,leaves,disjoint_left,pin,leaf]
    grind
  · exact fun e => ⟨subset_insert _ _,Or.inr fun j => mem_image_of_mem _ (mem_univ j)⟩
  · rintro (_|i) e <;> simp [localPart,fixed,grid,hub,outer,leaves,disjoint_left,pin,cell,leaf]
  · intro i e ne
    simp [fixed,outer,leaves,disjoint_left,pin,leaf]
    grind
  · intro e
    have a : fixed d n none ∩ fixed d n (some e) ∩ outer n true e = {pin e} := by
      ext x
      simp [fixed,hub,grid,outer,leaves,pin,leaf,cell]
      grind
    rw [a,card_singleton]
  intro e
  refine ⟨cut e,?_,clashPins o e⟩
  intro i j ne
  simp [cut,disjoint_left,leaf,cell]
  grind
