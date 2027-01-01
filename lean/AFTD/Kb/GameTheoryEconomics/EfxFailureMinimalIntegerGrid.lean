import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods

/-!
# efx_failure_minimal_integer_grid

Topic: fair_division   Node: 2f684b2aac32

Provenance: helper lemma. OP-7, IN-3744. Reduction to simultaneous tight comparisons by removing one unit. Compare perturbation of additive comparisons in efx_integer_independent_perturbation.

From any failure of complete EFX for nonnegative additive values obtain a failing nonnegative integer table with the same dimensions having the fewest positive entries among all failing real tables. Every nonnegative integer table supported on its positive entries with smaller total sum admits a complete EFX allocation.
-/

set_option maxHeartbeats 600000
namespace EfxIntegerGrid
open Finset
variable {n m : ℕ}
abbrev NatRow (v : Fin n → Fin m → ℕ) (i : Fin n) (x : Fin m) := (v i x : ℝ)
abbrev weight (u : Fin n → Fin m → ℝ) (i : Fin n) := additive_valuation (u i)
noncomputable def supp (u : Fin n → Fin m → ℝ) : Finset (Fin n × Fin m) :=
  univ.filter fun t => 0 < u t.1 t.2

lemma grid (u : Fin n → Fin m → ℝ) (hu : ∀ i x, 0 ≤ u i x) :
    ∃ v : Fin n → Fin m → ℕ, supp (NatRow v) ⊆ supp u ∧
      (∀ σ, is_efx_goods (NatRow v) σ → is_efx_goods u σ) := by
  let α := Fin n × Finset (Fin m) × Finset (Fin m)
  let r (a : α) := (m : ℝ) / (weight u a.1 a.2.2 - weight u a.1 a.2.1)
  obtain ⟨N,hN⟩ := exists_nat_gt (∑ a : α, |r a|)
  let v (i : Fin n) (x : Fin m) := ⌊(N : ℝ) * u i x⌋₊
  have below (i x) : NatRow v i x ≤ (N : ℝ) * u i x := Nat.floor_le (mul_nonneg (by positivity) (hu i x))
  have upper (i S) : weight (NatRow v) i S ≤ N * weight u i S := by
    unfold weight additive_valuation
    rw [mul_sum]
    exact sum_le_sum (fun x _ => below i x)
  have lower (i S) : N * weight u i S ≤ weight (NatRow v) i S + (m : ℝ) := by
    have b : (S.card : ℝ) ≤ m := by exact_mod_cast (card_le_univ S).trans_eq (Fintype.card_fin _)
    calc
      _ = ∑ x ∈ S, (N : ℝ) * u i x := mul_sum _ _ _
      _ ≤ ∑ x ∈ S, (NatRow v i x + 1) := sum_le_sum (fun x _ => (Nat.lt_floor_add_one _).le)
      _ = weight (NatRow v) i S + S.card := by simp [weight,additive_valuation,sum_add_distrib]
      _ ≤ _ := by gcongr
  have strict (i S D) (h : weight u i S < weight u i D) :
      weight (NatRow v) i S < weight (NatRow v) i D := by
    have z : r (i,S,D) ≤ ∑ a : α, |r a| :=
      (le_abs_self _).trans (single_le_sum (f := fun a : α => |r a|)
        (fun _ _ => abs_nonneg _) (mem_univ (i,S,D)))
    have b := (div_lt_iff₀ (sub_pos.mpr h)).mp (z.trans_lt hN)
    linarith [upper i S,lower i D]
  refine ⟨v,?_,?_⟩
  · rintro ⟨i,x⟩ hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have p : 0 < (N : ℝ) * u i x := ((mem_filter.mp hx).2).trans_le (below i x)
    exact pos_of_mul_pos_right p (by positivity)
  · intro σ h i j ij x hx
    exact le_of_not_gt (fun g => (strict i _ _ g).not_ge (h i j ij x hx))

def total (v : Fin n → Fin m → ℕ) := ∑ i, ∑ x, v i x

lemma minGrid (u : Fin n → Fin m → ℝ) (hu : ∀ i x, 0 ≤ u i x)
    (no : ¬ ∃ σ, is_efx_goods u σ) :
    ∃ v : Fin n → Fin m → ℕ, (¬ ∃ σ, is_efx_goods (NatRow v) σ) ∧
      (∀ w : Fin n → Fin m → ℝ, (∀ i x, 0 ≤ w i x) →
        (supp w).card < (supp (NatRow v)).card → ∃ σ, is_efx_goods w σ) ∧
      ∀ z : Fin n → Fin m → ℕ, supp (NatRow z) ⊆ supp (NatRow v) →
        total z < total v → ∃ σ, is_efx_goods (NatRow z) σ := by
  classical
  obtain ⟨v,_,lift⟩ := grid u hu
  let P (k : ℕ) := ∃ a : Fin n → Fin m → ℕ, (¬ ∃ σ, is_efx_goods (NatRow a) σ) ∧
    (supp (NatRow a)).card = k
  have e : ∃ k, P k := ⟨_,v,fun ⟨σ,h⟩ => no ⟨σ,lift _ h⟩,rfl⟩
  obtain ⟨a,na,ca⟩ := Nat.find_spec e
  let Q (l : ℕ) := ∃ b : Fin n → Fin m → ℕ, (¬ ∃ σ, is_efx_goods (NatRow b) σ) ∧
    (supp (NatRow b)).card ≤ Nat.find e ∧ total b = l
  have f : ∃ l, Q l := ⟨_,a,na,ca.le,rfl⟩
  obtain ⟨b,nb,cb,tb⟩ := Nat.find_spec f
  refine ⟨b,nb,?_,?_⟩
  · intro w hw small
    by_contra fail
    obtain ⟨c,sub,back⟩ := grid w hw
    have g : Nat.find e ≤ (supp (NatRow c)).card :=
      Nat.find_min' e ⟨c,fun ⟨σ,h⟩ => fail ⟨σ,back σ h⟩,rfl⟩
    exact small.not_ge (cb.trans (g.trans (card_le_card sub)))
  · intro z sub lt
    by_contra fail
    have h : Nat.find f ≤ total z := Nat.find_min' f ⟨z,fail,(card_le_card sub).trans cb,rfl⟩
    exact lt.not_ge (tb.le.trans h)
end EfxIntegerGrid

theorem efx_failure_minimal_integer_grid {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i x, 0 ≤ u i x) (no : ¬ ∃ σ, is_efx_goods u σ) :
    let S := fun (w : Fin n → Fin m → ℝ) => Finset.univ.filter
      (fun a : Fin n × Fin m => 0 < w a.1 a.2)
    let cast := fun (v : Fin n → Fin m → ℕ) i x => (v i x : ℝ)
    ∃ v : Fin n → Fin m → ℕ, (¬ ∃ σ, is_efx_goods (cast v) σ) ∧
      (∀ w : Fin n → Fin m → ℝ, (∀ i x, 0 ≤ w i x) →
        (S w).card < (S (cast v)).card → ∃ σ, is_efx_goods w σ) ∧
      ∀ z : Fin n → Fin m → ℕ, S (cast z) ⊆ S (cast v) →
        (∑ i, ∑ x, z i x) < (∑ i, ∑ x, v i x) → ∃ σ, is_efx_goods (cast z) σ := by
  exact EfxIntegerGrid.minGrid u hu no
