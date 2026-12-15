import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AllocationDist
import AFTD.Kb.GameTheoryEconomics.OnePassRepair

/-!
# one_pass_repair_allocation_dist_le

Topic: fair_division   Node: dc097a19b295

Provenance: helper lemma. arXiv:2612.18859 Proposition 5.3

For any allocation A of m goods among n agents, any valuation profile v, and any duplicate-free list of agents `order`, the allocation returned by `one_pass_repair A v order` has allocation distance from A at most min(order.length, m).
-/

private lemma one_pass_repair_allocation_dist_le_hamming_ite {m n : ℕ}
    (A cur : Fin m → Fin n) (g : Fin m) (a : Fin n) :
    hammingDist A (fun x => if x = g then a else cur x) ≤ hammingDist A cur + 1 := by
  classical
  have hsub :
      (Finset.univ.filter fun x : Fin m => A x ≠ (if x = g then a else cur x)) ⊆
        (Finset.univ.filter fun x : Fin m => A x ≠ cur x) ∪ {g} := by
    intro x hx
    by_cases hxg : x = g
    · apply Finset.mem_union.mpr
      apply Or.inr
      simp [hxg]
    · apply Finset.mem_union.mpr
      apply Or.inl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      simpa [hxg] using hx
  calc
    (Finset.univ.filter fun x : Fin m => A x ≠ (if x = g then a else cur x)).card
        ≤ ((Finset.univ.filter fun x : Fin m => A x ≠ cur x) ∪ {g}).card :=
          Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter fun x : Fin m => A x ≠ cur x).card + ({g} : Finset (Fin m)).card :=
          Finset.card_union_le _ _
    _ = (Finset.univ.filter fun x : Fin m => A x ≠ cur x).card + 1 := by simp

private lemma one_pass_repair_allocation_dist_le_foldl
    {m n : ℕ} {σ : Type*} (get : σ → Fin m → Fin n) (step : σ → Fin n → σ)
    (hstep : ∀ s i, hammingDist (get s) (get (step s i)) ≤ 1)
    (A : Fin m → Fin n) (L : List (Fin n)) (s : σ) :
    hammingDist A (get (List.foldl step s L)) ≤
      hammingDist A (get s) + L.length := by
  induction L generalizing s with
  | nil => simp
  | cons i L ih =>
      rw [List.foldl_cons]
      have h1 := ih (step s i)
      have htri := hammingDist_triangle A (get s) (get (step s i))
      have hs := hstep s i
      calc
        hammingDist A (get (List.foldl step (step s i) L))
            ≤ hammingDist A (get (step s i)) + L.length := h1
        _ ≤ (hammingDist A (get s) + hammingDist (get s) (get (step s i))) + L.length := by
              gcongr
        _ ≤ (hammingDist A (get s) + 1) + L.length := by
              gcongr
        _ = hammingDist A (get s) + (i :: L).length := by
              simp only [List.length_cons]
              omega

/-- The allocation distance between an initial allocation A and the one-pass repair allocation is at most min(order.length, m) when agents are visited without duplicates. -/
theorem one_pass_repair_allocation_dist_le {m n : ℕ}
    (A : Fin m → Fin n) (v : Fin n → Fin m → ℝ)
    (order : List (Fin n)) (hnodup : order.Nodup) :
    allocation_dist A (one_pass_repair A v order) ≤ min order.length m := by
  classical
  unfold allocation_dist one_pass_repair
  dsimp only
  let step : Finset (Fin m) × (Fin m → Fin n) → Fin n →
      Finset (Fin m) × (Fin m → Fin n) :=
    fun state i =>
      let (rem, cur) := state
      if h : rem.Nonempty then
        let g := Classical.choose (show ∃ g ∈ rem, ∀ h ∈ rem, v i h ≤ v i g from
          Finset.exists_max_image rem (v i) h)
        (rem.erase g, fun x => if x = g then i else cur x)
      else
        (rem, cur)
  have hstep : ∀ (s : Finset (Fin m) × (Fin m → Fin n)) (i : Fin n),
      hammingDist s.2 (step s i).2 ≤ 1 := by
    intro s i
    rcases s with ⟨rem, cur⟩
    dsimp only [step]
    by_cases h : rem.Nonempty
    · simp only [dif_pos h]
      have hupd := one_pass_repair_allocation_dist_le_hamming_ite
        (A := cur) (cur := cur)
        (g := Classical.choose (show ∃ g ∈ rem, ∀ h ∈ rem, v i h ≤ v i g from
          Finset.exists_max_image rem (v i) h)) (a := i)
      simpa using hupd
    · simp [h]
  have hlen : hammingDist A (List.foldl step (Finset.univ, A) order).2 ≤ order.length := by
    have h := one_pass_repair_allocation_dist_le_foldl (fun s : Finset (Fin m) × (Fin m → Fin n) => s.2)
      step hstep A order (Finset.univ, A)
    simpa [hammingDist_self] using h
  have hm : hammingDist A (List.foldl step (Finset.univ, A) order).2 ≤ m := by
    have h := hammingDist_le_card_fintype (x := A)
      (y := (List.foldl step (Finset.univ, A) order).2)
    simpa using h
  exact le_min hlen hm
