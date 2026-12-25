import AFTD.Prelude
import AFTD.Kb.Tcs.MrGridCode

/-!
# mr_grid_code_column_subcode

Topic: information   Node: b8c695b82b45

Provenance: helper lemma. scout/2612-39280-an-unbounded-characteristic-gap-for-maximally-recoverable-g.md:806

If $\Lambda$ defines an MR grid code for $T_{m \times n}(1, 1, 1)$ over $F$, then restricting the columns via an injective index map $e : \mathrm{Fin}\,n' \to \mathrm{Fin}\,n$ yields an MR grid code for $T_{m \times n'}(1, 1, 1)$.
-/

/-- Restricting an MR grid code to a subset of columns preserves the MR property (column shortening). -/
theorem mr_grid_code_column_subcode {F : Type*} [AddCommGroup F] {m n n' : ℕ} (Λ : Fin m → Fin n → F) (h : mr_grid_code m n Λ) (e : Fin n' → Fin n) (he : Function.Injective e) : mr_grid_code m n' (fun r c => Λ r (e c)) := fun k hk r hr c hc => h k hk r hr (e ∘ c) (he.comp hc)
