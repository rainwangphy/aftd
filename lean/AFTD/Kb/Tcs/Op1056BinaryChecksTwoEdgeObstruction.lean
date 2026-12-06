import AFTD.Prelude

/-!
# op1056_binary_checks_two_edge_obstruction

Topic: combinatorics   Node: 1608ee9fbe27

Provenance: helper lemma.

If a prefix space contains a two-edge path whose ends have distance two, then two or more binary checks plus one unrestricted check cannot give the full prefix a code distance larger than the suffix length.
-/

theorem op1056_binary_checks_two_edge_obstruction (A : Type*) (dist : A → A → ℕ)
    (r q : ℕ) (hr : 2 ≤ r) (x y z : A)
    (hxz : x ≠ z) (hyz : y ≠ z) (hxy : x ≠ y)
    (hdxz : dist x z = 1) (hdyz : dist y z = 1) (hdxy : dist x y = 2) :
    ¬ ∃ f : A → Fin r → Bool, ∃ g : A → Fin q,
      ∀ u v, u ≠ v →
        r + 1 < dist u v + hammingDist (f u) (f v) +
          (if g u = g v then 0 else 1) := by
  rintro ⟨f, g, h⟩
  have h_le (u v : A) : hammingDist (f u) (f v) ≤ r := by
    have h_card := hammingDist_le_card_fintype (x := f u) (y := f v)
    rwa [Fintype.card_fin] at h_card
  have h_g (u v : A) : (if g u = g v then 0 else 1) ≤ 1 := by
    split_ifs <;> omega
  have hxz_bound := h x z hxz
  rw [hdxz] at hxz_bound
  have hxz_dist : hammingDist (f x) (f z) = r := by
    have := h_le x z
    have := h_g x z
    omega
  have hyz_bound := h y z hyz
  rw [hdyz] at hyz_bound
  have hyz_dist : hammingDist (f y) (f z) = r := by
    have := h_le y z
    have := h_g y z
    omega
  have h_bool_eq {a b c : Bool} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
    revert a b c
    decide
  have h_eq : f x = f y := by
    have hx_ne : ∀ i : Fin r, f x i ≠ f z i := by
      have h1 : Finset.filter (fun j => f x j ≠ f z j) Finset.univ = Finset.univ := by
        apply Finset.eq_univ_of_card
        exact hxz_dist.trans (Fintype.card_fin r).symm
      intro i
      have hi : i ∈ Finset.filter (fun j => f x j ≠ f z j) Finset.univ := by
        rw [h1]
        exact Finset.mem_univ i
      simpa using hi
    have hy_ne : ∀ i : Fin r, f y i ≠ f z i := by
      have h1 : Finset.filter (fun j => f y j ≠ f z j) Finset.univ = Finset.univ := by
        apply Finset.eq_univ_of_card
        exact hyz_dist.trans (Fintype.card_fin r).symm
      intro i
      have hi : i ∈ Finset.filter (fun j => f y j ≠ f z j) Finset.univ := by
        rw [h1]
        exact Finset.mem_univ i
      simpa using hi
    funext i
    exact h_bool_eq (hx_ne i) (hy_ne i)
  have hxy_bound := h x y hxy
  rw [hdxy, h_eq, hammingDist_self] at hxy_bound
  have := h_g x y
  omega
