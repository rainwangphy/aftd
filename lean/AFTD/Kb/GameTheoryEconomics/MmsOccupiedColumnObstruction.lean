import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_occupied_column_obstruction

Topic: fair_division   Node: 28ebf1e3c471

Provenance: helper lemma. OP-4106, session 5 of subadditive_half_mms. Obstruction to testing extension on each tuple separately. Experiments 76230 and 76231, state/campaigns/subadditive_half_mms/session5.md. Compare arXiv:2612.31277 §4 on the open question and arXiv:2502.05141 on the few-agent case.

For all 2 ≤ k < n there are k rows with n disjoint classes each on (k+1)n goods, monotone self-dual winning rules and a surjective coloring of the goods into n columns. All n^k label tuples admit disjoint wins. Each tuple has at least k certified columns, each with a good occupied in every realization of that tuple. The total number of certified incidences exceeds k n^k.
-/

set_option maxHeartbeats 1600000
namespace MmsOverlap
open Finset
variable {k n : ℕ} [NeZero k] [NeZero n]

abbrev Goods (k n : ℕ) := Fin (k+1) × Fin n
abbrev Box (k n : ℕ) := Finset (Goods k n)
def game (U : Box k n) (z : Goods k n) (S : Box k n) : Prop :=
  U ⊆ S ∨ (z ∈ S ∧ ∃ x ∈ U, x ∈ S)
lemma game_dual {U C : Box k n} {z : Goods k n} (non : U.Nonempty) (inc : U ⊆ C) (mem : z ∈ C) :
    mms_self_dual C (game U z) := by
  constructor
  · rintro S T sub (h|⟨a,x,h,b⟩)
    · exact Or.inl (h.trans sub)
    exact Or.inr ⟨sub a,x,h,sub b⟩
  intro S
  have one : U ⊆ C \ S ↔ ¬ ∃ x ∈ U, x ∈ S := by
    constructor
    · rintro h ⟨x,a,b⟩
      exact (mem_sdiff.mp (h a)).2 b
    intro h x hx
    exact mem_sdiff.mpr ⟨inc hx,fun s => h ⟨x,hx,s⟩⟩
  have two : (∃ x ∈ U, x ∈ C \ S) ↔ ¬ U ⊆ S := by
    constructor
    · rintro ⟨x,hx,q⟩ e
      exact (mem_sdiff.mp q).2 (e hx)
    intro h
    obtain ⟨x,u,w⟩ := not_subset.mp h
    exact ⟨x,u,mem_sdiff.mpr ⟨inc u,w⟩⟩
  have three : U ⊆ S → ∃ x ∈ U, x ∈ S := by
    intro h
    obtain ⟨x,hx⟩ := non
    exact ⟨x,hx,h hx⟩
  unfold game
  rw [one,two,mem_sdiff]
  constructor
  · rintro (h|⟨u,v⟩) (a|⟨⟨_,b⟩,c⟩)
    · exact a (three h)
    · exact c h
    · exact a v
    exact b u
  intro w
  by_cases sub : U ⊆ S
  · exact Or.inl sub
  exact Or.inr ⟨Classical.byContradiction fun h => w (Or.inr ⟨⟨mem,h⟩,sub⟩),
    Classical.byContradiction fun h => w (Or.inl h)⟩

def own (i : Fin k) (j : Fin n) : Goods k n := (i.succ,j)
def pad (k : ℕ) (j : Fin n) : Goods k n := (0,j)
def tip (k n : ℕ) [NeZero k] [NeZero n] : Goods k n := own 0 0
def leaves (k n : ℕ) [NeZero k] [NeZero n] : Box k n :=
  univ.filter fun g => g.1.val = 0 ∨ (g.1.val = 1 ∧ g.2 ≠ 0)

lemma pm (j : Fin n) : pad k j ∈ leaves k n := by simp [leaves,pad]

def C (i : Fin k) (j : Fin n) : Box k n :=
  if i.val = 1 ∧ j = 0 then insert (tip k n) (leaves k n) else {own i j}

def W (i : Fin k) (j : Fin n) (U : Box k n) : Prop :=
  if i.val = 1 ∧ j = 0 then game (leaves k n) (tip k n) U else own i j ∈ U

lemma dual (i : Fin k) (j : Fin n) : mms_self_dual (C i j) (W i j) := by
  by_cases g : i.val = 1 ∧ j = 0
  · have e : W i j = game (leaves k n) (tip k n) := by funext U; simp [W,g]
    rw [e,C,if_pos g]
    exact game_dual ⟨_,pm 0⟩ (subset_insert _ _) (mem_insert_self _ _)
  constructor
  · intro A B h v
    simp [W,g] at v ⊢
    exact h v
  intro S
  simp [W,C,g]

lemma sep (i : Fin k) : Pairwise fun j l : Fin n => Disjoint (C i j) (C i l) := by
  intro a b ne
  have q (u : Fin n) (e : i.val = 1) : own i u ∉ insert (tip k n) (leaves k n) := by
    simp only [own,tip,mem_insert,Prod.mk.injEq,Fin.succ_inj]
    simp [leaves,e,show i ≠ 0 by intro g; simp [g] at e]
  unfold C
  split_ifs with h g g
  · exact (ne (h.2.trans g.2.symm)).elim
  · exact disjoint_singleton_right.mpr (q _ h.1)
  · exact disjoint_singleton_left.mpr (q _ g.1)
  simp [own,ne]

def winsAt (p : Fin k → Fin n) (X : Fin k → Box k n) :=
  (∀ i, W i (p i) (X i)) ∧ Pairwise fun i j => Disjoint (X i) (X j)

lemma feasible (p : Fin k → Fin n) : ∃ X, winsAt p X := by
  let U : Box k n := if p 0 = 0 then leaves k n else {tip k n,pad k 0}
  have ok : game (leaves k n) (tip k n) U := by
    unfold U
    split
    · exact Or.inl Subset.rfl
    exact Or.inr ⟨mem_insert_self _ _,_,pm 0,mem_insert_of_mem (mem_singleton_self _)⟩
  have away (j : Fin k) : own j (p j) ∉ U := by
    by_cases z : j = 0
    · subst j
      by_cases a : p 0 = 0 <;> simp [U,a,own,tip,pad,leaves]
    have nz : j.val ≠ 0 := fun e => z (Fin.ext e)
    unfold U
    split
    · simp [leaves,own,nz]
    simp only [own,tip,mem_insert,Prod.mk.injEq,Fin.succ_inj]
    simp [pad,z]
  refine ⟨fun i => if i.val = 1 ∧ p i = 0 then U else {own i (p i)},?_,?_⟩
  · intro i
    by_cases h : i.val = 1 ∧ p i = 0 <;> simp [W,h,ok]
  intro i j ne
  by_cases h : i.val = 1 ∧ p i = 0
  · have d : ¬(j.val = 1 ∧ p j = 0) := fun b => ne (Fin.ext (h.1.trans b.1.symm))
    simpa only [h,d,and_self,↓reduceIte,disjoint_singleton_right] using away j
  by_cases d : j.val = 1 ∧ p j = 0
  · simpa only [h,d,and_self,↓reduceIte,disjoint_singleton_left] using away i
  simp [h,d,own,ne]

def col (kn : k < n) (g : Goods k n) : Fin n :=
  if g.1.val = 0 then g.2 else if g.1.val = 1 ∧ g.2 = 0 then 0 else
    ⟨g.1.val,lt_of_le_of_lt (Nat.le_of_lt_succ g.1.isLt) kn⟩

def forced (kn : k < n) (p : Fin k → Fin n) (z : Fin n) : Prop :=
  ∃ g : Goods k n, col kn g = z ∧ ∀ X, winsAt p X → ∃ i, g ∈ X i

def anchor (kn : k < n) (p : Fin k → Fin n) (i : Fin k) : Goods k n :=
  if i.val = 1 ∧ p i = 0 then
    if p 0 = 0 then pad k ⟨1,by have := NeZero.pos k; omega⟩ else tip k n
  else own i (p i)

lemma first {p : Fin k → Fin n} {X} (h : winsAt p X) : own 0 (p 0) ∈ X 0 := by
  simpa [W] using h.1 0

lemma compel {p : Fin k → Fin n} {X} (h : winsAt p X) (i : Fin k)
    (a : i.val = 1 ∧ p i = 0) :
    (p 0 = 0 → leaves k n ⊆ X i) ∧ (p 0 ≠ 0 → tip k n ∈ X i) := by
  have e : (0 : Fin k) ≠ i := by intro eq; simp [←eq] at a
  have no := disjoint_left.mp (h.2 e) (first h)
  have win : game (leaves k n) (tip k n) (X i) := by simpa [W,a] using h.1 i
  rcases win with l|⟨t,_⟩
  · exact ⟨fun _ => l,fun g => (no (l (by simp [own,leaves,g,NeZero.pos k]))).elim⟩
  exact ⟨fun g => (no (by simpa [tip,g] using t)).elim,fun _ => t⟩

lemma forced_anchor (kn : k < n) (p : Fin k → Fin n) (i : Fin k) :
    forced kn p (col kn (anchor kn p i)) := by
  refine ⟨_,rfl,fun X h => ⟨i,?_⟩⟩
  unfold anchor
  split
  next a =>
    split
    next g => exact (compel h i a).1 g (pm _)
    next g => exact (compel h i a).2 g
  next a => simpa [W,a] using h.1 i

lemma unique (kn : k < n) (p : Fin k → Fin n) :
    Function.Injective (fun i => col kn (anchor kn p i)) := by
  have loc (i : Fin k) : (col kn (anchor kn p i)).val =
      if i.val = 0 then (if p 0 = 0 then 0 else 1)
      else if i.val = 1 ∧ p i = 0 then (if p 0 = 0 then 1 else 0)
      else i.val + 1 := by
    by_cases e : i.val = 0
    · have h : i = 0 := Fin.ext e
      subst i
      by_cases v : p 0 = 0 <;> simp [col,anchor,own,v,NeZero.ne k,Nat.mod_eq_of_lt (show 1 < k+1 from Nat.succ_lt_succ (NeZero.pos k))]
    by_cases g : i.val = 1 ∧ p i = 0
    · by_cases v : p 0 = 0 <;> simp [e,g,v,col,anchor,pad,tip,own]
    simp [e,g,col,anchor,own]
  intro i j h
  have w := congrArg Fin.val h
  change (col kn (anchor kn p i)).val = (col kn (anchor kn p j)).val at w
  rw [loc,loc] at w
  apply Fin.ext
  split_ifs at w <;> omega

end MmsOverlap

open Finset in
theorem mms_occupied_column_obstruction (k n : ℕ) (hk : 2 ≤ k) (kn : k < n) :
    ∃ (C : Fin k → Fin n → Finset (Fin (k+1) × Fin n))
      (W : Fin k → Fin n → Finset (Fin (k+1) × Fin n) → Prop)
      (c : Fin (k+1) × Fin n → Fin n)
      (B : (Fin k → Fin n) → Finset (Fin n)),
      (∀ i, Pairwise fun a b => Disjoint (C i a) (C i b)) ∧
      (∀ i j, mms_self_dual (C i j) (W i j)) ∧ Function.Surjective c ∧
      (∀ p : Fin k → Fin n, ∃ X : Fin k → Finset (Fin (k+1) × Fin n), (∀ i, W i (p i) (X i)) ∧
        Pairwise fun i j => Disjoint (X i) (X j)) ∧
      (∀ p, ∀ j ∈ B p, ∃ g, c g = j ∧ ∀ X : Fin k → Finset (Fin (k+1) × Fin n), (∀ i, W i (p i) (X i)) →
        (Pairwise fun i j => Disjoint (X i) (X j)) → ∃ i, g ∈ X i) ∧
      (∀ p, k ≤ (B p).card) ∧ k*n^k < ∑ p, (B p).card := by
  classical
  have nk : NeZero k := ⟨by omega⟩
  have nn : NeZero n := ⟨by omega⟩
  let B (p : Fin k → Fin n) := univ.filter (MmsOverlap.forced kn p)
  have sz (p) : k ≤ (B p).card := by
    let f (i) := MmsOverlap.col kn (MmsOverlap.anchor kn p i)
    have s : univ.image f ⊆ B p := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_univ _,MmsOverlap.forced_anchor kn p i⟩
    have v := card_le_card s
    rw [card_image_of_injective _ (MmsOverlap.unique kn p),card_univ,Fintype.card_fin] at v
    exact v
  have sur (j : Fin n) : MmsOverlap.col kn (MmsOverlap.pad k j) = j :=
    by simp [MmsOverlap.col,MmsOverlap.pad]
  refine ⟨MmsOverlap.C,MmsOverlap.W,MmsOverlap.col kn,B,MmsOverlap.sep,MmsOverlap.dual,
    fun j => ⟨_,sur j⟩,MmsOverlap.feasible,?_,sz,?_⟩
  · intro p j hj
    obtain ⟨g,hg,w⟩ := (mem_filter.mp hj).2
    exact ⟨g,hg,fun X a b => w X ⟨a,b⟩⟩
  let p : Fin k → Fin n := fun _ => 0
  have all : B p = univ := by
    apply eq_univ_of_forall
    intro j
    let i : Fin k := ⟨1,hk⟩
    refine mem_filter.mpr ⟨mem_univ _,_,sur j,fun X h => ⟨i,?_⟩⟩
    exact (MmsOverlap.compel h i ⟨rfl,rfl⟩).1 rfl (MmsOverlap.pm j)
  have eq : k*n^k = ∑ _p : Fin k → Fin n, k := by
    rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,smul_eq_mul,mul_comm]
  rw [eq]
  exact sum_lt_sum (fun t _ => sz t) ⟨p,mem_univ _,by rw [all,card_univ,Fintype.card_fin]; exact kn⟩
