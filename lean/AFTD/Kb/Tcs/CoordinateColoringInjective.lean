import AFTD.Prelude

/-!
# coordinate_coloring_injective

Topic: graphs   Node: 632f3432054f

Provenance: helper lemma. arXiv:2612.47663, Lemma 3.1

Let m ≥ 1 and let r_fn : Fin m → ℕ satisfy 2 ≤ r_fn i for all i : Fin m. Let H be a simple graph with vertex set Π_{i : Fin m} Fin(r_fn i) whose adjacency satisfies H.Adj x y ↔ ∀ i : Fin m, x i ≠ y i. Let α be a type, let j : Fin m, and let π : Fin(r_fn j) → α. If for all vertices x and y, H.Adj x y implies π(x j) ≠ π(y j), then π is injective.
-/

/-- If a coordinate-projected coloring of the categorical product of complete graphs is proper, the projection function is injective. -/
theorem coordinate_coloring_injective {m : ℕ} (hm : 1 ≤ m) (r_fn : Fin m → ℕ)
    (hr2 : ∀ i, 2 ≤ r_fn i) {α : Type*}
    (H : SimpleGraph (∀ i, Fin (r_fn i)))
    (hH : ∀ x y, H.Adj x y ↔ ∀ i, x i ≠ y i)
    (j : Fin m) (π : Fin (r_fn j) → α)
    (hproper : ∀ x y : (∀ i, Fin (r_fn i)), H.Adj x y → π (x j) ≠ π (y j)) :
    Function.Injective π := by
  have _ := hm
  intro a b hab
  by_contra hne
  let x : (i : Fin m) → Fin (r_fn i) := fun i =>
    if hj : i = j then hj ▸ a else ⟨0, by have := hr2 i; omega⟩
  let y : (i : Fin m) → Fin (r_fn i) := fun i =>
    if hj : i = j then hj ▸ b else ⟨1, by have := hr2 i; omega⟩
  have hadj : H.Adj x y := by
    rw [hH]
    intro i
    dsimp [x, y]
    split_ifs with hj
    · subst hj
      simpa using hne
    · intro h
      have : (0 : ℕ) = 1 := congr_arg Fin.val h
      omega
  have hpi := hproper x y hadj
  have hxj : x j = a := by
    change (if hj : j = j then hj ▸ a else _) = a
    rw [dif_pos rfl]
  have hyj : y j = b := by
    change (if hj : j = j then hj ▸ b else _) = b
    rw [dif_pos rfl]
  rw [hxj, hyj] at hpi
  exact hpi hab
