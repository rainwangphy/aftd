import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_three_win_maximal_octahedron

Topic: fair_division   Node: 763b89a080de

Provenance: helper lemma. OP-4106, session 4 of subadditive_half_mms. Obstruction to the sufficient homological criterion for rainbow matchings applied to the union of minimal winners in mms_block_selection. Experiments 75797 and 75799. Compare arXiv:2502.05141 and the discussion at https://www.maths.ox.ac.uk/node/6772.

For each r at least three, on goods indexed by three rows of r cells plus three tips and r extras, there are r+1 agents each partitioning the goods into r+1 classes with a monotone self-dual winning rule in each. There are three pairs of distinct, intersecting, globally minimal winners. Any two sets from different pairs are disjoint. One choice of three, one per pair, is maximal, in the sense that every winning set meets some member of that choice.
-/

set_option maxHeartbeats 1800000
namespace MmsOct
open Finset
variable {r : ℕ} [NeZero r]

abbrev Item (r : ℕ) := (Fin 3 × Fin r) ⊕ (Fin 3 ⊕ Fin r)
abbrev Box (r : ℕ) := Finset (Item r)
def pin (i : Fin 3) : Item r := Sum.inr (.inl i)
def cell (i : Fin 3) (a : Fin r) : Item r := Sum.inl (i,a)
def aux (a : Fin r) : Item r := Sum.inr (.inr a)
def row (i : Fin 3) : Box r := univ.image (cell i)
def col (i : Fin 3) (a : Fin r) : Box r := (univ.erase i).image (fun j => cell j a)
def game (U : Box r) (z : Item r) (S : Box r) : Prop :=
  U ⊆ S ∨ (z ∈ S ∧ ∃ x ∈ U, x ∈ S)
def cut (i : Fin 3) : Fin (r+1) → Box r :=
  Fin.cases (row i ∪ univ.image pin) (fun a => insert (aux a) (col i a))
def rule (i : Fin 3) : Fin (r+1) → Box r → Prop :=
  Fin.cases (game (row i) (pin i)) (fun a => game (col i a) (aux a))
def face (i : Fin 3) (b : Bool) : Box r :=
  if b then {pin i,cell i 0} else row i

lemma game_dual {U C : Box r} {z : Item r} (non : U.Nonempty) (inc : U ⊆ C) (mem : z ∈ C) :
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

lemma dual (i : Fin 3) (j : Fin (r+1)) : mms_self_dual (cut i j) (rule i j) := by
  cases j using Fin.cases with
  | zero =>
    simp only [cut,rule,Fin.cases_zero]
    exact game_dual ⟨cell i 0,mem_image_of_mem _ (mem_univ _)⟩ subset_union_left
      (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
  | succ a =>
    simp only [cut,rule,Fin.cases_succ]
    obtain ⟨k,ne⟩ := exists_ne i
    exact game_dual ⟨cell k a,mem_image_of_mem _ (mem_erase.mpr ⟨ne,mem_univ _⟩)⟩
      (subset_insert _ _) (mem_insert_self _ _)

lemma part (i : Fin 3) (x : Item r) : ∃! j, x ∈ cut i j := by
  have e (j : Fin 3) (a : Fin r) (k : Fin (r+1)) :
      cell j a ∈ cut i k ↔ k = if j = i then 0 else a.succ := by
    cases k using Fin.cases <;> by_cases h : j = i <;>
      simp [cut,row,col,cell,aux,pin,h] <;> grind
  rcases x with ⟨j,a⟩|j|a
  · exact ⟨_,(e j a _).mpr rfl,fun k h => (e j a k).mp h⟩
  · refine ⟨0,by simp [cut,pin],?_⟩
    intro k hk
    cases k using Fin.cases <;> simp [cut,col,cell,aux] at *
  · refine ⟨a.succ,by simp [cut,aux],?_⟩
    intro k hk
    cases k using Fin.cases <;> simp [cut,col,row,pin,cell,aux,eq_comm] at * <;> assumption

lemma wins (i : Fin 3) (b : Bool) : rule i (0 : Fin (r+1)) (face i b) := by
  simp only [rule,Fin.cases_zero]
  cases b
  · exact Or.inl (Subset.refl _)
  exact Or.inr ⟨mem_insert_self _ _,cell i 0,mem_image_of_mem _ (mem_univ _),by simp [face]⟩

lemma dis (i j : Fin 3) (ne : i ≠ j) (a b : Bool) :
    Disjoint (face (r:=r) i a) (face j b) := by
  apply disjoint_left.mpr
  rintro (⟨k,u⟩|k|u)
  all_goals cases a <;> cases b <;> simp [face,cell,pin,row] <;> grind

lemma cell_part {i j : Fin 3} {a : Fin r} {b : Bool} (e : cell j a ∈ face i b) :
    j = i := by
  cases b <;> simp [face,row,cell,pin] at e <;> grind

lemma minimal (hr : 3 ≤ r) {i j : Fin 3} {a : Fin (r+1)} {b : Bool} {S : Box r}
    (sub : S ⊆ face i b) (win : rule j a S) : face i b ⊆ S := by
  cases a using Fin.cases with
  | zero =>
    simp only [rule,Fin.cases_zero,game] at win
    have e : j = i := by
      rcases win with h|⟨_,x,h,q⟩
      · exact cell_part (a:=(0:Fin r)) (sub (h (mem_image_of_mem _ (mem_univ _))))
      obtain ⟨u,_,rfl⟩ := mem_image.mp h
      exact cell_part (sub q)
    subst j
    cases b with
    | false =>
      exact win.resolve_right fun h => by
        have t := sub h.1
        simp [face,row,pin,cell] at t
    | true =>
      have short := win.resolve_left fun h => by
        let k : Fin r := ⟨1,by omega⟩
        have a : cell i k ∈ S := h (mem_image_of_mem _ (mem_univ _))
        have t := sub a
        have ne : k ≠ 0 := by simp [k,Fin.ext_iff]
        simp [face,pin,cell,ne] at t
      obtain ⟨t,x,h,q⟩ := short
      obtain ⟨u,_,rfl⟩ := mem_image.mp h
      have a := sub q
      simp [face,cell,pin] at a
      subst u
      simpa [face] using (show ({pin i,cell i 0} : Box r) ⊆ S from
        insert_subset t (singleton_subset_iff.mpr q))
  | succ k =>
    simp only [rule,Fin.cases_succ,game] at win
    have e : ∃ l : Fin 3, l ≠ j ∧ l ≠ i := by
      exact (by decide : ∀ i j : Fin 3, ∃ l : Fin 3, l ≠ j ∧ l ≠ i) i j
    obtain ⟨l,lj,li⟩ := e
    rcases win with h|⟨h,_⟩
    · have m : cell l k ∈ col j k := mem_image_of_mem _ (mem_erase.mpr ⟨lj,mem_univ _⟩)
      exact (li (cell_part (sub (h m)))).elim
    have t := sub h
    cases b <;> simp [face,row,cell,pin,aux] at t

lemma hits {j : Fin 3} {a : Fin (r+1)} {S : Box r} (w : rule j a S) :
    ∃ i, ¬ Disjoint S (face i false) := by
  have u : ∃ i k, cell i k ∈ S := by
    cases a using Fin.cases with
    | zero =>
      simp only [rule,Fin.cases_zero,game] at w
      rcases w with h|⟨_,x,h,q⟩
      · exact ⟨j,0,h (mem_image_of_mem _ (mem_univ _))⟩
      obtain ⟨k,_,rfl⟩ := mem_image.mp h
      exact ⟨_,_,q⟩
    | succ k =>
      simp only [rule,Fin.cases_succ,game] at w
      rcases w with h|⟨_,x,h,q⟩
      · obtain ⟨i,ne⟩ := exists_ne j
        exact ⟨i,k,h (mem_image_of_mem _ (mem_erase.mpr ⟨ne,mem_univ _⟩))⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact ⟨_,_,q⟩
  obtain ⟨i,k,h⟩ := u
  exact ⟨i,not_disjoint_iff.mpr ⟨_,h,mem_image_of_mem (cell i) (mem_univ k)⟩⟩

lemma distinct (i : Fin 3) : (face i true : Box r) ≠ face i false := by
  intro h
  have u : (pin i : Item r) ∈ face i true := by simp [face]
  rw [h] at u
  simp [face,row,pin,cell] at u

end MmsOct

theorem mms_three_win_maximal_octahedron (r : ℕ) (hr : 3 ≤ r) :
    ∃ (C : Fin (r+1) → Fin (r+1) → Finset ((Fin 3 × Fin r) ⊕ (Fin 3 ⊕ Fin r)))
      (W : Fin (r+1) → Fin (r+1) → Finset ((Fin 3 × Fin r) ⊕ (Fin 3 ⊕ Fin r)) → Prop)
      (V : Fin 3 → Bool → Finset ((Fin 3 × Fin r) ⊕ (Fin 3 ⊕ Fin r))),
      (∀ i z, ∃! a, z ∈ C i a) ∧ (∀ i a, mms_self_dual (C i a) (W i a)) ∧
      (∀ i b, ∃ j a, W j a (V i b)) ∧
      (∀ i b j a S, S ⊆ V i b → W j a S → V i b ⊆ S) ∧
      (∀ i, V i true ≠ V i false ∧ ¬ Disjoint (V i true) (V i false)) ∧
      (∀ i j, i ≠ j → ∀ b c, Disjoint (V i b) (V j c)) ∧
      (∀ j a S, W j a S → ∃ i, ¬ Disjoint S (V i false)) := by
  haveI : NeZero r := ⟨by omega⟩
  let kind (i : Fin (r+1)) : Fin 3 := ⟨i.val % 3,by omega⟩
  refine ⟨fun i => MmsOct.cut (kind i),fun i => MmsOct.rule (kind i),MmsOct.face,
    fun i => MmsOct.part _,fun i => MmsOct.dual _,?_,?_,?_,MmsOct.dis,?_⟩
  · intro i b
    let u : Fin (r+1) := ⟨i.val, by omega⟩
    have e : kind u = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    exact ⟨u,0,by change MmsOct.rule (kind u) 0 (MmsOct.face (r:=r) i b); rw [e]; exact MmsOct.wins i b⟩
  · exact fun _ _ _ _ _ => MmsOct.minimal hr
  · intro i
    refine ⟨MmsOct.distinct i,Finset.not_disjoint_iff.mpr ⟨MmsOct.cell i 0,by simp [MmsOct.face],?_⟩⟩
    exact Finset.mem_image_of_mem (MmsOct.cell i) (Finset.mem_univ 0)
  · exact fun _ _ _ => MmsOct.hits
