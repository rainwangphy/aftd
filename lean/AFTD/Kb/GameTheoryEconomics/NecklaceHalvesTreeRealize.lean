import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OpenNecklaceCuts
import AFTD.Kb.GameTheoryEconomics.IsFairNecklaceSplitting
import AFTD.Kb.GameTheoryEconomics.IsEf1NecklaceSplitting
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# necklace_halves_tree_realize

Topic: fair_division   Node: ae1344ea745f

Provenance: helper lemma. OP-3243, arXiv:2612.09956 §6.1. For one color, elementary parity induction for every power of two. The paper handles two and three recipients and reports four.

If a recursive binary splitting of the ordered list of n beads by rotations and equal halves at depth a has positive leaf size m and all leaves contain the real q in their EF1 value intervals, then there is an equal-count one-color EF1 allocation to 2^a recipients with at most 2(2^a−1) cuts.
-/

namespace NecklaceHalves
variable {α : Type} (v : α → ℝ) (m : ℕ) (q : ℝ)

def Hit (l : List α) : Prop :=
  q ≤ (l.map v).sum ∧ ((l.map v).sum ≤ q ∨
    ∃ a ∈ l, (l.map v).sum - v a ≤ q)

inductive Tree : ℕ → List α → Prop where
  | leaf {l : List α} (len : l.length = m) (hit : Hit v q l) : Tree 0 l
  | node {a : ℕ} {l r : List α} (hl : Tree a l) (hr : Tree a r) :
      Tree (a+1) (l ++ r)
  | rot {a : ℕ} {l : List α} (h : Tree a l) (i : ℕ) : Tree a (l.rotate i)

end NecklaceHalves

namespace NecklaceHalves
namespace Cuts

/-- Count changes between two labels. -/
def edge (x y : ℕ) : ℕ := if x ≠ y then 1 else 0

/-- Count the changes along a path, with both endpoints specified. -/
def walk (x : ℕ) : List ℕ → ℕ → ℕ
  | [], z => edge x z
  | y :: ys, z => edge x y + walk y ys z

def circle : List ℕ → ℕ
  | [] => 0
  | x :: xs => walk x xs x

lemma walk_append (x y z : ℕ) (l r : List ℕ) :
    walk x (l ++ y :: r) z = walk x l y + walk y r z := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append, walk, ih, Nat.add_assoc]

lemma walk_end (x y z : ℕ) (l : List ℕ) :
    walk x l y ≤ walk x l z + 1 := by
  induction l generalizing x with
  | nil => simp only [walk, edge]; split_ifs <;> omega
  | cons a l ih =>
    simp only [walk]
    have := ih a
    omega

lemma circle_comm (l r : List ℕ) : circle (l ++ r) = circle (r ++ l) := by
  cases l with
  | nil => simp
  | cons x l =>
    cases r with
    | nil => simp
    | cons y r =>
      simp only [List.cons_append, circle, walk_append]
      exact Nat.add_comm _ _

lemma circle_rotate (l : List ℕ) (i : ℕ) : circle (l.rotate i) = circle l := by
  rw [List.rotate_eq_drop_append_take_mod, circle_comm, List.take_append_drop]

lemma circle_append (l r : List ℕ) :
    circle (l ++ r) ≤ circle l + circle r + 2 := by
  cases l with
  | nil => simp [circle]
  | cons x l =>
    cases r with
    | nil => simp [circle]
    | cons y r =>
      simp only [List.cons_append, circle, walk_append]
      have := walk_end x y x l
      have := walk_end y x y r
      omega

lemma walk_offset (k x y : ℕ) (l : List ℕ) :
    walk (k+x) (l.map (k + ·)) (k+y) = walk x l y := by
  induction l generalizing x with
  | nil => simp [walk, edge]
  | cons a l ih => simp [walk, ih, edge]

lemma circle_offset (k : ℕ) (l : List ℕ) :
    circle (l.map (k + ·)) = circle l := by
  cases l with
  | nil => rfl
  | cons x l => exact walk_offset k x x l

lemma circle_zero {α : Type} (l : List α) :
    circle (l.map (fun _ => 0)) = 0 := by
  have h (r : List α) : walk 0 (r.map (fun _ => 0)) 0 = 0 := by
    induction r with
    | nil => simp [walk, edge]
    | cons x xs ih => rw [List.map_cons, walk, ih] <;> simp [edge]
  cases l with
  | nil => rfl
  | cons a l => exact h l

def onward (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: ys => edge x y + onward y ys

def line : List ℕ → ℕ
  | [] => 0
  | x :: xs => onward x xs

lemma line_le_circle (l : List ℕ) : line l ≤ circle l := by
  have h (x y : ℕ) (r : List ℕ) : onward x r ≤ walk x r y := by
    induction r generalizing x with
    | nil => exact Nat.zero_le _
    | cons a r ih => exact Nat.add_le_add_left (ih a) _
  cases l with
  | nil => exact le_rfl
  | cons x xs => exact h x x xs

def fee {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : ℕ :=
  if h : i.val + 1 < n then edge (f i) (f ⟨i.val+1,h⟩) else 0

lemma sum_fee {n : ℕ} (f : Fin n → ℕ) :
    (∑ i, fee f i) = line ((List.finRange n).map f) := by
  induction n with
  | zero => simp [line]
  | succ n ih =>
    have tail (i : Fin n) : fee f i.succ = fee (f ∘ Fin.succ) i := by
      by_cases h : i.val + 1 < n
      · have he : i.succ.val + 1 < n + 1 := by simp only [Fin.val_succ]; omega
        rw [fee, dif_pos he, fee, dif_pos h]
        rfl
      · have he : ¬ i.succ.val + 1 < n + 1 := by simp only [Fin.val_succ]; omega
        rw [fee, dif_neg he, fee, dif_neg h]
    rw [Fin.sum_univ_succ]
    simp only [tail]
    rw [ih (f ∘ Fin.succ), List.finRange_succ, List.map_cons, List.map_map]
    cases n with
    | zero => simp [fee, line, onward]
    | succ n =>
      have he : (0 : Fin (n+1+1)).val + 1 < n+1+1 := by simp
      rw [fee, dif_pos he, List.finRange_succ, List.map_cons]
      rfl

lemma open_le_circle {n t : ℕ} (σ : Fin n → Fin t) :
    open_necklace_cuts σ ≤ circle ((List.finRange n).map fun i => (σ i).val) := by
  let p : Fin n → Prop := fun i =>
    if h : i.val + 1 < n then σ i ≠ σ ⟨i.val+1,h⟩ else false
  change (Finset.univ.filter p).card ≤ _
  apply le_trans _ (line_le_circle _)
  rw [← sum_fee]
  apply le_of_eq
  calc
    _ = ∑ i : Fin n, if p i then (1 : ℕ) else 0 := by simp
    _ = ∑ i : Fin n, fee (fun j => (σ j).val) i := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i.val + 1 < n <;> simp [p, fee, edge, h, Fin.val_inj]

variable {α : Type} [DecidableEq α]

def share (l : List α) (f : α → ℕ) (j : ℕ) : Finset α :=
  l.toFinset.filter (fun x => f x = j)

def Good (v : α → ℝ) (m : ℕ) (q : ℝ) (S : Finset α) : Prop :=
  S.card = m ∧ q ≤ ∑ x ∈ S, v x ∧
    ((∑ x ∈ S, v x) ≤ q ∨ ∃ a ∈ S, (∑ x ∈ S, v x) - v a ≤ q)

/-- A node uses disjoint consecutive ranges of labels for its two children.
Each join adds at most two changes on the circle. -/
lemma realize {v : α → ℝ} {m a : ℕ} {q : ℝ} {l : List α}
    (h : Tree v m q a l) (hd : l.Nodup) :
    ∃ f : α → ℕ, (∀ x ∈ l, f x < 2^a) ∧
      circle (l.map f) ≤ 2 * (2^a - 1) ∧
      ∀ j < 2^a, Good v m q (share l f j) := by
  induction h with
  | @leaf l len hit =>
    refine ⟨fun _ => 0, by simp, ?_, ?_⟩
    · rw [circle_zero] <;> exact Nat.zero_le _
    intro j hj
    have hj0 : j = 0 := by simpa using hj
    subst j
    have e : share l (fun _ => 0) 0 = l.toFinset := by ext; simp [share]
    rw [e]
    unfold Good
    rw [List.toFinset_card_of_nodup hd, List.sum_toFinset _ hd]
    exact ⟨len, by simpa only [Hit, List.mem_toFinset] using hit⟩
  | @rot a l h i ih =>
    obtain ⟨f,hf,hc,hb⟩ := ih (List.nodup_rotate.mp hd)
    refine ⟨f, fun x hx => hf x (List.mem_rotate.mp hx), ?_, ?_⟩
    · rwa [List.map_rotate, circle_rotate]
    · intro j hj
      have e : share (l.rotate i) f j = share l f j := by ext; simp [share]
      rw [e]
      exact hb j hj
  | @node a l r hl hr ihl ihr =>
    obtain ⟨dl,dr,dis⟩ := List.nodup_append.mp hd
    obtain ⟨f,hf,cf,bf⟩ := ihl dl
    obtain ⟨g,hg,cg,bg⟩ := ihr dr
    let k : ℕ := 2^a
    let u : α → ℕ := fun x => if x ∈ l then f x else k + g x
    have left (x) (hx : x ∈ l) : u x = f x := if_pos hx
    have right (x) (hx : x ∈ r) : u x = k + g x :=
      if_neg (fun h => dis x h x hx rfl)
    have size : (2:ℕ)^(a+1) = k + k := by rw [pow_succ, Nat.mul_two]
    rw [size]
    refine ⟨u, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · rw [left x hx]
        exact lt_of_lt_of_le (hf x hx) (Nat.le_add_right _ _)
      · rw [right x hx]
        exact Nat.add_lt_add_left (hg x hx) _
    · have el : l.map u = l.map f := List.map_congr_left left
      have er : r.map u = (r.map g).map (k + ·) := by
        rw [List.map_map]
        exact List.map_congr_left right
      rw [List.map_append, el, er]
      apply le_trans (circle_append _ _)
      rw [circle_offset]
      have hk : 0 < k := by unfold k; positivity
      change circle (l.map f) ≤ 2 * (k - 1) at cf
      change circle (r.map g) ≤ 2 * (k - 1) at cg
      omega
    · intro j hj
      by_cases h : j < k
      · have e : share (l ++ r) u j = share l f j := by
          ext x
          simp only [share, Finset.mem_filter, List.mem_toFinset, List.mem_append]
          constructor
          · rintro ⟨hx,he⟩
            rcases hx with hx | hx
            · exact ⟨hx, (left x hx).symm.trans he⟩
            · rw [right x hx] at he
              omega
          · rintro ⟨hx,he⟩
            exact ⟨Or.inl hx, (left x hx).trans he⟩
        rw [e]
        exact bf j h
      · have e : share (l ++ r) u j = share r g (j-k) := by
          ext x
          simp only [share, Finset.mem_filter, List.mem_toFinset, List.mem_append]
          constructor
          · rintro ⟨hx,he⟩
            rcases hx with hx | hx
            · have hh : f x < k := hf x hx
              rw [left x hx] at he
              omega
            · rw [right x hx] at he
              exact ⟨hx, by omega⟩
          · rintro ⟨hx,he⟩
            exact ⟨Or.inr hx, by rw [right x hx]; omega⟩
        rw [e]
        apply bg
        change j - k < k
        omega

end Cuts
end NecklaceHalves

open NecklaceHalves NecklaceHalves.Cuts in
theorem necklace_halves_tree_realize {n a m : ℕ} (v : Fin n → ℝ) (q : ℝ)
    (h : NecklaceHalves.Tree v m q a (List.finRange n)) (hm : 0 < m) :
    ∃ σ : Fin n → Fin (2^a), open_necklace_cuts σ ≤ 2 * (2^a - 1) ∧
      is_fair_necklace_splitting (fun _ : Fin n => (0 : Fin 1)) σ ∧
      is_ef1_necklace_splitting v σ := by
  have _ := hm
  obtain ⟨f,hf,hc,hb⟩ := realize h (List.nodup_finRange n)
  let σ : Fin n → Fin (2^a) := fun x => ⟨f x,hf x (List.mem_finRange x)⟩
  have good (j : Fin (2^a)) : Good v m q (bundle_of σ j) := by
    have e : bundle_of σ j = share (List.finRange n) f j.val := by
      ext x
      simp [bundle_of,share,σ,Fin.ext_iff]
    rw [e]
    exact hb _ j.isLt
  refine ⟨σ,(open_le_circle σ).trans hc,?_,?_⟩
  · intro i j c
    have eq : c = 0 := Subsingleton.elim _ _
    subst c
    simpa using ((good i).1.trans (good j).1.symm)
  · intro i j
    have low := (good i).2.1
    rcases (good j).2.2 with le | ⟨g,hg,le⟩
    · exact Or.inl (le.trans low)
    · refine Or.inr ⟨g,hg,?_⟩
      rw [Finset.sum_erase_eq_sub hg]
      exact le.trans low
