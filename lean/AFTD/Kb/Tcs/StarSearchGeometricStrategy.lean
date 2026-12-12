import AFTD.Prelude

/-!
# starSearchGeometricStrategy

Topic: online_algorithms   Node: f57da0f0baea

Provenance: helper lemma. step towards star_search_tradeoff_conjecture

For m ≥ 1 and a growth factor c, the cyclic geometric star-search strategy that on turn n visits ray (n mod m) to depth c^n: the per-turn-geometric depth schedule S n = (c^n, n mod m).
-/

/-- The cyclic geometric star-search schedule: turn n visits ray n % m to depth c ^ n. -/
def starSearchGeometricStrategy (m : ℕ) (hm : 0 < m) (c : ℝ) : ℕ → ℝ × Fin m := fun n => (c ^ n, ⟨n % m, Nat.mod_lt n hm⟩)
