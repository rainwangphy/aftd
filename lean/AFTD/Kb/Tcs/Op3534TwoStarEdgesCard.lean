import AFTD.Prelude
import AFTD.Kb.Tcs.CycleTwoStarEdges
import AFTD.Kb.Tcs.C

/-!
# op3534_two_star_edges_card

Topic: graphs   Node: a3c312cb21ca

Provenance: helper lemma. arXiv:2612.13631, OP-3534

For k ≥ 2, any injective map v : Fin (2 * k) → Fin n, and any odd index g : Fin (2 * k), the finset cycle_two_star_edges n k v g contains exactly 2 * k - 2 edges.
-/

open Finset

lemma op3534_two_star_edges_card_even_fin (k : ℕ) :
    ((univ : Finset (Fin (2 * k))).filter (fun i => Even i.val)).card = k := by
  have h := card_bij' (s := (univ : Finset (Fin k)))
    (t := (univ : Finset (Fin (2 * k))).filter (fun i => Even i.val))
    (fun (m : Fin k) _ => (⟨2 * m.val, by omega⟩ : Fin (2 * k)))
    (fun (i : Fin (2 * k)) _ => (⟨i.val / 2, by omega⟩ : Fin k))
    (by
      intro m _
      rw [mem_filter]
      refine ⟨mem_univ _, even_two_mul m.val⟩)
    (by
      intro i hi
      exact mem_univ _)
    (by
      intro m _
      ext
      dsimp
      omega)
    (by
      intro i hi
      rw [mem_filter] at hi
      ext
      dsimp
      obtain ⟨c, hc⟩ := hi.2
      omega)
  rw [← h]
  exact card_fin k

lemma op3534_two_star_edges_card_odd_fin (k : ℕ) :
    ((univ : Finset (Fin (2 * k))).filter (fun i => Odd i.val)).card = k := by
  have h := card_bij' (s := (univ : Finset (Fin k)))
    (t := (univ : Finset (Fin (2 * k))).filter (fun i => Odd i.val))
    (fun (m : Fin k) _ => (⟨2 * m.val + 1, by omega⟩ : Fin (2 * k)))
    (fun (i : Fin (2 * k)) _ => (⟨i.val / 2, by omega⟩ : Fin k))
    (by
      intro m _
      rw [mem_filter]
      refine ⟨mem_univ _, ⟨m.val, rfl⟩⟩)
    (by
      intro i hi
      exact mem_univ _)
    (by
      intro m _
      ext
      dsimp
      omega)
    (by
      intro i hi
      rw [mem_filter] at hi
      ext
      dsimp
      obtain ⟨c, hc⟩ := hi.2
      omega)
  rw [← h]
  exact card_fin k

/-- The two-star construction on 2k distinct cycle endpoints contains exactly 2k - 2 edges. -/
theorem op3534_two_star_edges_card (n k : ℕ) (hk : 2 ≤ k) (v : Fin (2 * k) → Fin n)
    (hv : Function.Injective v) (g : Fin (2 * k)) (hg : Odd g.val) :
    (cycle_two_star_edges n k v g).card = 2 * k - 2 := by
  let S1 : Finset (Fin (2 * k)) := (Finset.univ : Finset (Fin (2 * k))).filter (fun i => Even i.val ∧ i.val ≠ 0)
  let S2 : Finset (Fin (2 * k)) := (Finset.univ : Finset (Fin (2 * k))).filter (fun j => Odd j.val ∧ j ≠ g)
  let E1 : Finset (Sym2 (Fin n)) := S1.image (fun i => s(v ⟨0, by have := i.isLt; omega⟩, v i))
  let E2 : Finset (Sym2 (Fin n)) := S2.image (fun j => s(v g, v j))
  have h_union : cycle_two_star_edges n k v g = E1 ∪ E2 := rfl
  have hS1 : S1 = ((Finset.univ : Finset (Fin (2 * k))).filter (fun i => Even i.val)).erase ⟨0, by omega⟩ := by
    dsimp [S1]
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨he, hne⟩
      refine ⟨?_, he⟩
      intro hx
      apply hne
      rw [hx]
    · rintro ⟨hne, he⟩
      refine ⟨he, ?_⟩
      intro hx
      apply hne
      ext
      exact hx
  have hS2 : S2 = ((Finset.univ : Finset (Fin (2 * k))).filter (fun j => Odd j.val)).erase g := by
    dsimp [S2]
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
    tauto
  have h0_mem : (⟨0, by omega⟩ : Fin (2 * k)) ∈ ((Finset.univ : Finset (Fin (2 * k))).filter (fun i => Even i.val)) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ⟨0, rfl⟩⟩
  have hg_mem : g ∈ ((Finset.univ : Finset (Fin (2 * k))).filter (fun j => Odd j.val)) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hg⟩
  have hcard_S1 : S1.card = k - 1 := by
    rw [hS1, Finset.card_erase_of_mem h0_mem, op3534_two_star_edges_card_even_fin]
  have hcard_S2 : S2.card = k - 1 := by
    rw [hS2, Finset.card_erase_of_mem hg_mem, op3534_two_star_edges_card_odd_fin]
  have hcard_E1 : E1.card = S1.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy h_eq
    rw [Finset.mem_coe, Finset.mem_filter] at hx hy
    have hx0 : (⟨0, by have := x.isLt; omega⟩ : Fin (2 * k)) = ⟨0, by omega⟩ := rfl
    have hy0 : (⟨0, by have := y.isLt; omega⟩ : Fin (2 * k)) = ⟨0, by omega⟩ := rfl
    change s(v ⟨0, by omega⟩, v x) = s(v ⟨0, by omega⟩, v y) at h_eq
    rw [Sym2.eq_iff] at h_eq
    rcases h_eq with (⟨-, h2⟩ | ⟨h1, h2⟩)
    · exact hv h2
    · have hx_zero : x = ⟨0, by omega⟩ := hv h2
      have : x.val = 0 := by rw [hx_zero]
      exact (hx.2.2 this).elim
  have hcard_E2 : E2.card = S2.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy h_eq
    rw [Finset.mem_coe, Finset.mem_filter] at hx hy
    dsimp at h_eq
    rw [Sym2.eq_iff] at h_eq
    rcases h_eq with (⟨-, h2⟩ | ⟨h1, h2⟩)
    · exact hv h2
    · have hx_g : x = g := hv h2
      exact (hx.2.2 hx_g).elim
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [Finset.mem_image] at he1 he2
    rcases he1 with ⟨i, hi, rfl⟩
    rcases he2 with ⟨j, hj, heq⟩
    rw [Finset.mem_filter] at hi hj
    have heq' : s(v ⟨0, by omega⟩, v i) = s(v g, v j) := heq.symm
    rw [Sym2.eq_iff] at heq'
    rcases heq' with (⟨h1, -⟩ | ⟨h1, -⟩)
    · have h0g : (⟨0, by omega⟩ : Fin (2 * k)) = g := hv h1
      have hg0 : g.val = 0 := by rw [← h0g]
      rw [hg0, Nat.odd_iff] at hg
      omega
    · have h0j : (⟨0, by omega⟩ : Fin (2 * k)) = j := hv h1
      have hj0 : j.val = 0 := by rw [← h0j]
      have hodd := hj.2.1
      rw [hj0, Nat.odd_iff] at hodd
      omega
  rw [h_union, Finset.card_union_eq_card_add_card.mpr hdisj, hcard_E1, hcard_E2, hcard_S1, hcard_S2]
  omega
