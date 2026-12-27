import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mixed_manna_price_grid

Topic: fair_division   Node: 784803cd360a

Provenance: helper lemma. OP-13, arXiv:1807.10684. Standard two-dimensional simplex coloring lemma, used here on a finite grid of logarithmic weights.

Color every lattice vertex (i,j) in the triangle i,j ≥ 0 and i+j ≤ n with 0,1,2. Forbid 0 on i=0, 1 on j=0 and 2 on i+j=n. Some unit triangle with vertices (i,j),(i+1,j),(i,j+1) or (i+1,j+1),(i+1,j),(i,j+1) lies inside and uses all three colors.
-/

namespace MannaGrid

def edge (a b : Fin 3) : ℤ :=
  if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0

theorem thin : ∀ a b c : Fin 3, ¬ (∀ d : Fin 3, d = a ∨ d = b ∨ d = c) →
    edge a b + edge b c = edge a c ∧ edge b c + edge c a = edge b a := by
  decide +kernel

theorem left_side : ∀ a b : Fin 3, a ≠ 0 → b ≠ 0 → edge a b = 0 := by
  decide +kernel

theorem bottom_side : ∀ a b : Fin 3, a ≠ 1 → b ≠ 1 → edge a b = 0 := by
  decide +kernel

theorem diagonal : ∀ a b : Fin 3, a ≠ 2 → b ≠ 2 → edge a b + edge b 1 = edge a 1 := by
  decide +kernel

def row (f : ℕ → ℕ → Fin 3) (j : ℕ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => row f j i + edge (f i j) (f (i + 1) j)

end MannaGrid
open MannaGrid

theorem mixed_manna_price_grid (n : ℕ) (f : ℕ → ℕ → Fin 3)
    (h0 : ∀ j, j ≤ n → f 0 j ≠ 0)
    (h1 : ∀ i, i ≤ n → f i 0 ≠ 1)
    (h2 : ∀ i j, i + j = n → f i j ≠ 2) :
    ∃ i j : ℕ, (i + j < n ∧
      ∀ c : Fin 3, c = f i j ∨ c = f (i + 1) j ∨ c = f i (j + 1)) ∨
      (i + j + 2 ≤ n ∧
      ∀ c : Fin 3, c = f (i + 1) (j + 1) ∨ c = f (i + 1) j ∨ c = f i (j + 1)) := by
  by_contra hn
  have up (i j : ℕ) (h : i + j < n) :
      edge (f i j) (f (i + 1) j) + edge (f (i + 1) j) (f i (j + 1)) =
        edge (f i j) (f i (j + 1)) :=
    (thin _ _ _ (fun hc => hn ⟨i,j,Or.inl ⟨h,hc⟩⟩)).1
  have down (i j : ℕ) (h : i + j + 2 ≤ n) :
      edge (f (i + 1) j) (f i (j + 1)) + edge (f i (j + 1)) (f (i + 1) (j + 1)) =
        edge (f (i + 1) j) (f (i + 1) (j + 1)) :=
    (thin _ _ _ (fun hc => hn ⟨i,j,Or.inr ⟨h,hc⟩⟩)).2
  have strip (i j : ℕ) (h : i + j < n) :
      row f j i + edge (f i j) (f i (j + 1)) = row f (j + 1) i := by
    induction i with
    | zero =>
      rw [row,row,left_side _ _ (h0 j (by omega)) (h0 (j + 1) (by omega)),add_zero]
    | succ i ih =>
      rw [row,row]
      linarith only [ih (by omega),up i j (by omega),down i j (by omega)]
  have side (i j : ℕ) (h : i + j = n) : row f j i + edge (f i j) 1 = 0 := by
    induction i generalizing j with
    | zero =>
      rw [row,left_side _ _ (h0 j (by omega)) (by decide),add_zero]
    | succ i ih =>
      rw [row]
      have d := diagonal _ _ (h2 (i + 1) j h) (h2 i (j + 1) (by omega))
      linarith only [ih (j + 1) (by omega),strip i j (by omega),up i j (by omega),d]
  have bottom (i : ℕ) (h : i ≤ n) : row f 0 i = 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [row,ih (by omega),bottom_side _ _ (h1 i (by omega)) (h1 (i + 1) h),add_zero]
  have last : edge (f n 0) 1 = 1 := by
    have tip : ∀ a : Fin 3, a ≠ 1 → a ≠ 2 → edge a 1 = 1 := by decide +kernel
    exact tip _ (h1 n le_rfl) (h2 n 0 rfl)
  have impossible := side n 0 rfl
  rw [bottom n le_rfl,last] at impossible
  omega
