import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelTriplingPeriods

/-!
# pinwheel_tripling_base_bound

Topic: combinatorics   Node: e6765a94f2cf

Provenance: helper lemma. OP-4711, IN-3654, arXiv:2612.45509 §8 Problem 2. Tripling family from earlier attempts, including experiments 95312 and 95424. Two forbidden patterns and explicit words from 95622, 95623, 95625 and 95633.

In any time line respecting the periods (3,5,6,6) of the four tracked symbols, let R denote a run of six tracked symbols and B one of five. Tracked runs have length at most six. Neither R.R nor R.B.B.R is possible, with each dot one unrestricted slot.
-/

namespace WheelCap
def Run (P : ℕ → Prop) (s n : ℕ) : Prop := ∀ t : ℕ, s ≤ t → t < s + n → P t

def Safe {m : ℕ} (a : Fin m → ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ (i : Fin m) (t u : ℕ), t < u → f t = i.val → f u = i.val → t + a i ≤ u

structure Fence (P : ℕ → Prop) (L : ℕ) : Prop where
  bound : ∀ s n, Run P s n → n ≤ L
  two : ∀ s, Run P s L → Run P (s+L+1) L → False
  four : ∀ s, Run P s L → Run P (s+L+1) (L-1) → Run P (s+2*L+1) (L-1) →
    Run P (s+3*L+1) L → False

end WheelCap
namespace WheelCap

section Base

variable (f : ℕ → ℕ) (ok : Safe (pinwheel_tripling_periods 0) f)
include ok

lemma baseOne (x y : ℕ) (xy : x < y) (hx : f x = 1) (hy : f y = 1) : x + 5 ≤ y :=
  ok 1 x y xy hx hy

-- In six slots, the fast agent can occur once per half. If the
-- period-five agent occurs at most once, there are only five choices.
lemma countBase (s n : ℕ) (hn : n ≤ 6) (r : Run (fun t => f t < 4) s n)
    (single : ∀ x y : ℕ, s ≤ x → x < y → y < s + n → f x = 1 → f y = 1 → False) :
    n ≤ 5 ∧ (n = 5 → ∃ x, s ≤ x ∧ x < s + n ∧ f x = 1) := by
  let I := Finset.Ico s (s+n)
  let tag (x : ℕ) := if f x = 0 ∧ s+3 ≤ x then 4 else f x
  have val (x : ℕ) (hx : x ∈ I) : f x < 4 := by
    obtain ⟨l,u⟩ := Finset.mem_Ico.mp hx
    exact r x l u
  have unique (x y : ℕ) (hx : x ∈ I) (hy : y ∈ I) (xy : x < y) (e : tag x = tag y) : False := by
    have bx := val x hx
    have by' := val y hy
    obtain ⟨lx,ux⟩ := Finset.mem_Ico.mp hx
    obtain ⟨ly,uy⟩ := Finset.mem_Ico.mp hy
    dsimp only [tag] at e
    have same : f y = f x := by split_ifs at e <;> omega
    interval_cases h : f x
    · have h0 : x + 3 ≤ y := ok 0 x y xy h same
      split_ifs at e <;> omega
    · exact single x y lx xy uy h same
    · have h2 : x + 6 ≤ y := ok 2 x y xy h same
      omega
    · have h3 : x + 6 ≤ y := ok 3 x y xy h same
      omega
  have card : (I.image tag).card = n := by
    have inj : Set.InjOn tag (↑I : Set ℕ) := by
      intro x hx y hy h
      rcases lt_trichotomy x y with lt | eq | gt
      · exact (unique x y hx hy lt h).elim
      · exact eq
      · exact (unique y x hy hx gt h.symm).elim
    rw [Finset.card_image_of_injOn inj]
    dsimp only [I]
    rw [Nat.card_Ico]
    omega
  have sub : I.image tag ⊆ Finset.range 5 := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    have := val x hx
    simp only [Finset.mem_range,tag]
    split <;> omega
  have le := Finset.card_le_card sub
  rw [card, Finset.card_range] at le
  refine ⟨le, ?_⟩
  intro eq
  have all : I.image tag = Finset.range 5 :=
    Finset.eq_of_subset_of_card_le sub (by rw [card, Finset.card_range, eq])
  obtain ⟨x,hx,h⟩ := Finset.mem_image.mp (show 1 ∈ I.image tag by rw [all]; decide)
  refine ⟨x, (Finset.mem_Ico.mp hx).1, (Finset.mem_Ico.mp hx).2, ?_⟩
  dsimp only [tag] at h
  split at h <;> omega

lemma baseFive (s : ℕ) (r : Run (fun t => f t < 4) s 5) :
    ∃ x, s ≤ x ∧ x < s + 5 ∧ f x = 1 := by
  refine (countBase f ok s 5 (by decide) r ?_).2 rfl
  intro x y sx xy uy hx hy
  have := baseOne f ok x y xy hx hy
  omega

lemma baseSix (s : ℕ) (r : Run (fun t => f t < 4) s 6) :
    f s = 1 ∧ f (s+5) = 1 := by
  by_contra bad
  have le : 6 ≤ 5 := by
    refine (countBase f ok s 6 le_rfl r ?_).1
    intro x y sx xy uy hx hy
    have := baseOne f ok x y xy hx hy
    have xeq : x = s := by omega
    have yeq : y = s+5 := by omega
    exact bad ⟨xeq ▸ hx, yeq ▸ hy⟩
  omega

end Base

end WheelCap

open WheelCap

theorem pinwheel_tripling_base_bound (f : ℕ → ℕ) (ok : Safe (pinwheel_tripling_periods 0) f) :
    Fence (fun t => f t < 4) 6 := by
  constructor
  · intro s n r
    by_contra! big
    have h : f s = 1 := (baseSix f ok s fun x a b => r x a (by omega)).1
    have h' : f (s+1) = 1 := (baseSix f ok (s+1) fun x a b => r x (by omega) (by omega)).1
    have := baseOne f ok s (s+1) (by omega) h h'
    omega
  · intro s r₁ r₂
    have h := (baseSix f ok s r₁).2
    have h' := (baseSix f ok _ r₂).1
    have := baseOne f ok _ _ (by omega) h h'
    omega
  · intro s r₁ b₁ b₂ r₂
    obtain ⟨x,lx,ux,hx⟩ := baseFive f ok _ b₁
    obtain ⟨y,ly,uy,hy⟩ := baseFive f ok _ b₂
    have h := (baseSix f ok s r₁).2
    have h' := (baseSix f ok _ r₂).1
    have left := baseOne f ok _ x (by omega) h hx
    have mid := baseOne f ok x y (by omega) hx hy
    have right := baseOne f ok y _ (by omega) hy h'
    omega
