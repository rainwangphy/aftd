import AFTD.Prelude

/-!
# pinwheel_cover_schedulable

Topic: algorithms   Node: caf1b91a20e0

Provenance: formalization of a published result. Source: Aarav Jalan, A Sharp Density Threshold for Pinwheel Covering with Three Distinct Periods, §§1–2 and Conjecture 8.1, https://arxiv.org/html/2612.00099v1.

For an implicit natural number m and a period function a from the finite labelled set Fin m to the natural numbers, this predicate holds exactly when there exists f from ℕ to Fin m assigning one of those m agents to every slot, such that for all natural t<u with f(t)=f(u), the natural difference u−t is at least a(f(t)). The period function in this predicate may take any natural values. The threshold definition separately assumes positivity.
-/

def pinwheel_cover_schedulable {m : ℕ} (a : Fin m → ℕ) : Prop := ∃ f : ℕ → Fin m, ∀ t u : ℕ, t < u → f t = f u → a (f t) ≤ u - t
