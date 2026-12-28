import AFTD.Prelude
import AFTD.Kb.Tcs.PrefixTwoSparseSubsetTelescope

/-!
# prefix_two_sparse_static_charge_barrier

Topic: combinatorics   Node: b5bce7930cee

Provenance: helper lemma. OP-4561, IN-3025, Section 6 of https://hexagonmath.org/pdf/2612.08645v1. Limitation of the payment for missing neighbors in the method of prefix_two_sparse_star_neighbor_cuts. See state/campaigns/prefix_two_tools/s3025/charges.md.

Let p be prime and let V be the plane over the field of order p. Let P be nonnegative ordered pair prices with zero diagonal. A real function F on subsets has value zero on the empty set, singleton values at most D and F(V without j) at most F(V) plus F({j}) for each j. Suppose that for each pair of distinct points i,j and every partition S,T of the other points, adding i to both parts increases the sum of their F values by at least twice P(i,j). Assume also that on each line of finite slope, the prices on ordered pairs of distinct points of the line sum to at least 2(p−C). Then F(V)+D is at least 2(p−C).
-/

open Finset

private def lineLabel {p : ℕ} (b : ZMod p × ZMod p) (t : ZMod p) : ZMod p × ZMod p :=
  (t, b.1 * t + b.2)

private theorem line_label_pair_unique {p : ℕ} [Fact p.Prime]
    {b c : ZMod p × ZMod p} {t u v w : ZMod p} (htu : t ≠ u)
    (ht : lineLabel b t = lineLabel c v) (hu : lineLabel b u = lineLabel c w) :
    b = c ∧ t = v ∧ u = w := by
  have ht' : t = v := congrArg Prod.fst ht
  have hu' : u = w := congrArg Prod.fst hu
  subst v
  subst w
  have et : b.1 * t + b.2 = c.1 * t + c.2 := congrArg Prod.snd ht
  have eu : b.1 * u + b.2 = c.1 * u + c.2 := congrArg Prod.snd hu
  have h₁ : b.1 = c.1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr htu)
    linear_combination et - eu
  rw [h₁] at et
  exact ⟨Prod.ext h₁ (add_left_cancel et), rfl, rfl⟩

private theorem line_price_sum_le {p : ℕ} [Fact p.Prime]
    (price : (ZMod p × ZMod p) → (ZMod p × ZMod p) → ℝ)
    (hprice : ∀ i j, 0 ≤ price i j) :
    (∑ b, ∑ t, ∑ u ∈ univ.erase t, price (lineLabel b t) (lineLabel b u))
      ≤ ∑ i, ∑ j, price i j := by
  let pairs : Finset (ZMod p × ZMod p) :=
    (univ ×ˢ univ).filter (fun x => x.2 ≠ x.1)
  have hpairs (q : ZMod p × ZMod p) :
      q ∈ pairs ↔ q.1 ∈ (univ : Finset (ZMod p)) ∧ q.2 ∈ univ.erase q.1 := by
    simp [pairs]
  let S := (univ : Finset (ZMod p × ZMod p)) ×ˢ pairs
  let enc (x : (ZMod p × ZMod p) × (ZMod p × ZMod p)) :=
    (lineLabel x.1 x.2.1, lineLabel x.1 x.2.2)
  have hinj : Set.InjOn enc ↑S := by
    intro x hx y _ he
    have hne : x.2.2 ≠ x.2.1 :=
      (mem_erase.mp ((hpairs x.2).mp (mem_product.mp hx).2).2).1
    have h₁ : lineLabel x.1 x.2.1 = lineLabel y.1 y.2.1 := congrArg Prod.fst he
    have h₂ : lineLabel x.1 x.2.2 = lineLabel y.1 y.2.2 := congrArg Prod.snd he
    obtain ⟨hb, ht, hu⟩ := line_label_pair_unique hne.symm h₁ h₂
    exact Prod.ext hb (Prod.ext ht hu)
  calc
    _ = ∑ z ∈ S.image enc, price z.1 z.2 := by
      rw [sum_image hinj]
      unfold S
      rw [sum_product]
      apply sum_congr rfl
      intro b _
      rw [sum_finset_product pairs univ (fun t => univ.erase t) hpairs]
    _ ≤ ∑ z ∈ (univ ×ˢ univ), price z.1 z.2 := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro z _
        exact mem_product.mpr ⟨mem_univ _, mem_univ _⟩
      · exact fun z _ _ => hprice _ _
    _ = _ := sum_product' univ univ price

theorem prefix_two_sparse_static_charge_barrier (p : ℕ) [Fact p.Prime]
    (P : (ZMod p × ZMod p) → (ZMod p × ZMod p) → ℝ)
    (F : Finset (ZMod p × ZMod p) → ℝ) (C D : ℝ)
    (hn : ∀ i j, 0 ≤ P i j) (hd : ∀ i, P i i = 0)
    (h0 : F ∅ = 0) (h1 : ∀ j, F {j} ≤ D)
    (hfull : ∀ j, F (univ.erase j) ≤ F univ + F {j})
    (hstep : ∀ i j, i ≠ j → ∀ S T : Finset (ZMod p × ZMod p),
      Disjoint S T → S ∪ T = (univ.erase j).erase i →
      2 * P i j ≤ F (insert i S) + F (insert i T) - F S - F T)
    (hline : ∀ s b : ZMod p, 2 * ((p : ℝ) - C) ≤
      ∑ t : ZMod p, ∑ u ∈ univ.erase t, P (t, s * t + b) (u, s * u + b)) :
    2 * ((p : ℝ) - C) ≤ F univ + D := by
  have each (j : ZMod p × ZMod p) : ∑ i, P i j ≤ F univ + D := by
    have he := prefix_two_sparse_subset_telescope (univ.erase j) F (fun i => P i j)
      (fun i hi => hstep i j (mem_erase.mp hi).1)
    rw [← sum_erase_add _ (fun i => P i j) (mem_univ j), hd, add_zero]
    exact he.trans (by rw [h0, sub_zero]; exact (hfull j).trans (add_le_add_right (h1 j) _))
  let V := (univ : Finset (ZMod p × ZMod p))
  have line (b : ZMod p × ZMod p) : 2 * ((p : ℝ) - C) ≤
      ∑ t, ∑ u ∈ univ.erase t, P (lineLabel b t) (lineLabel b u) :=
    hline b.1 b.2
  have total : (∑ _b ∈ V, 2 * ((p : ℝ) - C)) ≤ ∑ _j ∈ V, (F univ + D) := by
    calc
      _ ≤ _ := sum_le_sum (s := V) fun b _ => line b
      _ ≤ ∑ i, ∑ j, P i j := line_price_sum_le P hn
      _ = ∑ j, ∑ i, P i j := sum_comm
      _ ≤ _ := sum_le_sum fun j _ => each j
  simp only [sum_const, nsmul_eq_mul] at total
  have hV : 0 < (V.card : ℝ) := by
    exact_mod_cast card_pos.mpr (show V.Nonempty from ⟨(0,0),mem_univ _⟩)
  exact le_of_mul_le_mul_left total hV
