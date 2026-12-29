import AFTD.Prelude

/-!
# hamming_path_prescribed_differences

Topic: graphs   Node: af531a6cd1cd

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1. Endpoint control inside a cell of coordinate lines.

Consider an alternating simple sequence of n words and n lines, incident consecutively, where words on a line agree off its direction. Suppose its consecutive line directions are related by a fixed symmetric relation, as are an initial direction and the first line direction. Specify d more directions, all d+1 distinct, with consecutive ones unrelated. If each of the d directions has a line on the sequence through every word, there is such a simple alternating sequence of the same size with the same last line whose first word differs from the original first word in precisely those d coordinates. The resulting sequence only needs to preserve simplicity, incidence and the final line.
-/

namespace WGRotation

def rev (r i : ℕ) : ℕ := if i < r then r-1-i else i

lemma rev_twice (r i : ℕ) : rev r (rev r i) = i := by
  unfold rev
  split_ifs <;> omega

lemma rev_lt {r i n : ℕ} (hr : r ≤ n) (hi : i < n) : rev r i < n := by
  unfold rev
  split <;> omega

lemma rev_inj {V : Type*} {r n : ℕ} (hr : r ≤ n) {x : ℕ → V}
    (hx : Set.InjOn x (Set.Iio n)) :
    Set.InjOn (fun i => x (rev r i)) (Set.Iio n) := by
  intro i hi j hj h
  have e := hx (rev_lt hr hi) (rev_lt hr hj) h
  simpa only [rev_twice] using congrArg (rev r) e

variable {I C L : Type*}
    (dir : L → I) (onL : (I → C) → L → Prop)
    (near : I → I → Prop) (t : ℕ → I) (n d : ℕ) (u : I → C) (b : L)

structure State (j : ℕ) (x : ℕ → I → C) (l : ℕ → L) : Prop where
  xi : Set.InjOn x (Set.Iio n)
  li : Set.InjOn l (Set.Iio n)
  left : ∀ i < n, onL (x i) (l i)
  right : ∀ i, i+1 < n → onL (x (i+1)) (l i)
  last : l (n-1) = b
  changes : ∀ z, x 0 z ≠ u z ↔ ∃ i < j, t (i+1) = z
  first : near (t j) (dir (l 0))
  avail : ∀ k < d, ∀ v : I → C, ∃ r < n, dir (l r) = t (k+1) ∧ onL v (l r)
  pair : ∀ i, 0 < i → i < n → ∀ k, j ≤ k → k < d → x i (t (k+1)) ≠ u (t (k+1)) →
    near (dir (l (i-1))) (dir (l i))

variable {dir onL near t n d u b}

theorem turn (agree : ∀ {v w : I → C} {a : L}, onL v a → onL w a →
      ∀ z, z ≠ dir a → v z = w z)
    (sym : ∀ {c e : I}, near c e → near e c)
    (tin : Set.InjOn t (Set.Iic d)) (far : ∀ i < d, ¬ near (t i) (t (i+1)))
    {j : ℕ} (hj : j < d) {x : ℕ → I → C} {l : ℕ → L}
    (h : State dir onL near t n d u b j x l) :
    ∃ x' l', State dir onL near t n d u b (j+1) x' l' := by
  obtain ⟨r,hr,he,ha⟩ := h.avail j hj (x 0)
  have hp : 0 < r := by
    by_contra! hr0
    have er : r=0 := by omega
    rw [er] at he
    exact far j hj (he ▸ h.first)
  have same (z : I) (hz : z ≠ t (j+1)) : x r z = x 0 z :=
    agree (h.left r hr) ha z (he ▸ hz)
  have fresh (k : ℕ) (hk : j ≤ k) (hkd : k < d) : x 0 (t (k+1)) = u (t (k+1)) := by
    by_contra hh
    obtain ⟨i,hi,e⟩ := (h.changes _).mp hh
    have := tin (show i+1 ≤ d by omega) (show k+1 ≤ d by omega) e
    omega
  have diff : x r (t (j+1)) ≠ u (t (j+1)) := by
    rw [← fresh j le_rfl hj]
    intro ee
    have : x r = x 0 := by
      funext z
      by_cases hz : z = t (j+1)
      · rwa [hz]
      · exact same z hz
    have := h.xi hr (show 0 < n by omega) this
    omega
  refine ⟨fun i => x (rev (r+1) i), fun i => l (rev r i),
    rev_inj (by omega : r+1 ≤ n) h.xi,rev_inj hr.le h.li,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    rcases lt_trichotomy i r with hh|hh|hh
    · rw [show rev (r+1) i = (r-1-i)+1 by unfold rev; split <;> omega,
          show rev r i = r-1-i by exact if_pos hh]
      exact h.right _ (by omega)
    · subst i
      simpa [rev] using ha
    · simpa [rev,show ¬ i < r+1 by omega,show ¬ i < r by omega] using h.left i hi
  · intro i hi
    by_cases hv : i < r
    · rw [show rev (r+1) (i+1) = r-1-i by unfold rev; split <;> omega,
          show rev r i = r-1-i by exact if_pos hv]
      exact h.left _ (by omega)
    · simpa [rev,hv] using h.right i hi
  · simpa [rev,show ¬ n-1 < r by omega] using h.last
  · intro z
    rw [show rev (r+1) 0 = r by simp [rev]]
    by_cases hz : z = t (j+1)
    · subst z
      exact iff_of_true diff ⟨j,by omega,rfl⟩
    rw [same _ hz,h.changes]
    constructor
    · rintro ⟨i,hi,e⟩
      exact ⟨i,by omega,e⟩
    · rintro ⟨i,hi,e⟩
      refine ⟨i,?_,e⟩
      have : i ≠ j := fun eq => hz (by rw [eq] at e; exact e.symm)
      omega
  · rw [show rev r 0 = r-1 by simp [rev,hp],← he]
    exact sym (h.pair r hp hr j le_rfl hj diff)
  · intro k hk v
    obtain ⟨i,hi,hd,ho⟩ := h.avail k hk v
    refine ⟨rev r i,rev_lt hr.le hi,?_⟩
    simpa only [rev_twice] using And.intro hd ho
  · intro i hi hin k hk hkd hv
    rcases lt_trichotomy i r with he'|he'|he'
    · rw [show rev (r+1) i = r-i by unfold rev; split <;> omega] at hv
      rw [show rev r (i-1) = r-i by unfold rev; split <;> omega,
        show rev r i = r-i-1 by unfold rev; split <;> omega]
      exact sym (h.pair (r-i) (by omega) (by omega) k (by omega) hkd hv)
    · subst i
      rw [show rev (r+1) r = 0 by simp [rev]] at hv
      exact (hv (fresh k (by omega) hkd)).elim
    · rw [show rev (r+1) i = i by unfold rev; split <;> omega] at hv
      rw [show rev r (i-1) = i-1 by unfold rev; split <;> omega,
        show rev r i = i by unfold rev; split <;> omega]
      exact h.pair i hi hin k (by omega) hkd hv

end WGRotation

theorem hamming_path_prescribed_differences {I C L : Type*}
    (dir : L → I) (onL : (I → C) → L → Prop)
    (agree : ∀ {v w : I → C} {a : L}, onL v a → onL w a →
      ∀ z, z ≠ dir a → v z = w z)
    (near : I → I → Prop) (sym : ∀ {c e : I}, near c e → near e c)
    (n d : ℕ) (t : ℕ → I) (tin : Set.InjOn t (Set.Iic d))
    (far : ∀ i < d, ¬ near (t i) (t (i+1)))
    (x : ℕ → I → C) (l : ℕ → L) (xi : Set.InjOn x (Set.Iio n))
    (li : Set.InjOn l (Set.Iio n)) (left : ∀ i < n, onL (x i) (l i))
    (right : ∀ i, i+1 < n → onL (x (i+1)) (l i))
    (first : near (t 0) (dir (l 0)))
    (pair : ∀ i, 0 < i → i < n → near (dir (l (i-1))) (dir (l i)))
    (avail : ∀ k < d, ∀ v : I → C, ∃ r < n, dir (l r) = t (k+1) ∧ onL v (l r)) :
    ∃ (y : ℕ → I → C) (a : ℕ → L), Set.InjOn y (Set.Iio n) ∧ Set.InjOn a (Set.Iio n) ∧
      (∀ i < n, onL (y i) (a i)) ∧ (∀ i, i+1 < n → onL (y (i+1)) (a i)) ∧
      a (n-1) = l (n-1) ∧ ∀ z, y 0 z ≠ x 0 z ↔ ∃ i < d, t (i+1) = z := by
  have go (j : ℕ) (hj : j ≤ d) :
      ∃ y a, WGRotation.State dir onL near t n d (x 0) (l (n-1)) j y a := by
    induction j with
    | zero => exact ⟨x,l,xi,li,left,right,rfl,by simp,first,avail,
        fun i hi hi' _ _ _ _ => pair i hi hi'⟩
    | succ j ih =>
      obtain ⟨y,a,h⟩ := ih (by omega)
      exact WGRotation.turn (dir := dir) (onL := onL) (near := near) agree sym tin far (by omega : j<d) h
  obtain ⟨y,a,h⟩ := go d le_rfl
  exact ⟨y,a,h.xi,h.li,h.left,h.right,h.last,h.changes⟩
