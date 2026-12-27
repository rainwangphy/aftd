import AFTD.Prelude

/-!
# ef1_asymmetric_two_spares

Topic: fair_division   Node: b7486f8cca6d

Provenance: helper lemma. Obstruction to the local switch strategy for two rows with two spare items in OP-4560, experiments 82800 and 82801. Only one pair of neighboring cuts is tested.

At a fixed pair of neighboring cuts in two rows, corresponding A or B slots have equal ranks across rows, both with and without the moving item of their row. Before adding two spare items, A is below enlarged B and B is below enlarged A. Yet there are ranks for slots carrying spares such that every allocation of the two moving items within their rows and the two spares anywhere leaves a strict envy even after any one deletion outside the fixed bases.
-/

namespace EfTwoAsym

-- Slots 0,1,2,3 are A₀,A₁,B₀,B₁. A true bit sends that row's moving item to A.
def hasX (a b : Bool) (p : Fin 4) : Bool :=
  if p = 0 then a else if p = 1 then b else if p = 2 then !a else !b

-- d = 0 leaves the slot intact. The other codes remove x, y, z respectively.
-- If the chosen item is absent, the value is unchanged.
def score (v : Fin 4 → Bool → Bool → Bool → ℕ) (a b : Bool)
    (y z p d : Fin 4) : ℕ :=
  v p (hasX a b p && !(d == 1)) ((p == y) && !(d == 2)) ((p == z) && !(d == 3))

-- Experiment 82801. Within each slot the column number is x + 2y + 4z.
def ranks (p : Fin 4) (x y z : Bool) : ℕ :=
  let col : Fin 8 :=
    if z then
      if y then (if x then 7 else 6) else (if x then 5 else 4)
    else
      if y then (if x then 3 else 2) else (if x then 1 else 0)
  if p = 0 then ![12,19,13,10,9,11,0,1] col
  else if p = 1 then ![12,19,22,16,24,17,18,2] col
  else if p = 2 then ![15,14,21,25,23,26,20,27] col
  else ![15,14,3,4,5,6,7,8] col

end EfTwoAsym

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

open EfTwoAsym in
theorem ef1_asymmetric_two_spares :
    ∃ v : Fin 4 → Bool → Bool → Bool → ℕ,
      (∀ x : Bool, v 0 x false false = v 1 x false false ∧
        v 2 x false false = v 3 x false false) ∧
      v 0 false false false < v 2 true false false ∧
      v 2 false false false < v 0 true false false ∧
      ∀ a b : Bool, ∀ y z : Fin 4, ∃ p q : Fin 4, p ≠ q ∧
        ∀ d : Fin 4, score v a b y z p d < score v a b y z q 0 ∧
          score v a b y z p 0 < score v a b y z q d := by
  refine ⟨ranks,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  decide +kernel
