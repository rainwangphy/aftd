import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AdmitsDecisiveCoalitionLe
import AFTD.Kb.GameTheoryEconomics.SocialChoiceFunction
import AFTD.Kb.GameTheoryEconomics.PreferenceRelation
import AFTD.Kb.GameTheoryEconomics.KellyStrictlyPrefers
import AFTD.Kb.GameTheoryEconomics.IsEfficient
import AFTD.Kb.GameTheoryEconomics.IsDecisiveCoalition
import AFTD.Kb.GameTheoryEconomics.IsResponsivelyEfficient
import AFTD.Kb.GameTheoryEconomics.IsStrategyproof

/-!
# not_op_4800_decisive_coalition_bound_six

Topic: social_choice   Node: 777b8a96ff1f

Provenance: original. Related work: refutes `op_4800_decisive_coalition_bound_six`

The statement `op_4800_decisive_coalition_bound_six` is false: The definition `admits_decisive_coalition_le (k : ℕ)` is:
  `∀ (n m : ℕ), 5 ≤ m → ∀ (f : SocialChoiceFunction (Fin n) (Fin m)), is_efficient f → is_strategyproof f → ∃ J, J.card ≤ k ∧ is_decisive_coalition f J`
Crucially, it omits any condition that the electorate is non-empty (`1 ≤ n`).
When `n = 0`, the voter set is `Fin 0` (empty). Consider the constant social choice function `f` on `Fin 0` voters and `Fin 5` alternatives returning `{0}`. Since `Fin 0` has no elements, responsive efficiency and Kelly-strategyproofness hold vacuously.
However, any coalition `J : Finset (Fin 0)` must be `∅`. But the empty coalition cannot be decisive: taking a preference relation `p` on `Fin 5` that strictly prefers `1` to `0`, all members of `∅` vacuously rank alternatives according to `p`, yet the output `{0}` does not place `0` above `1` in `p`.
Thus no decisive coalition exists for `f`, refuting `admits_decisive_coalition_le 6`.
-/

theorem not_op_4800_decisive_coalition_bound_six : ¬ (admits_decisive_coalition_le 6) := by
  intro h
  let f : SocialChoiceFunction (Fin 0) (Fin 5) := {
    apply := fun _ => {0}
    nonempty := fun _ => Finset.singleton_nonempty 0
  }
  have heff : is_efficient f := by
    intro R
    dsimp [is_responsively_efficient, is_responsively_dominated]
    intro ⟨X, Y, hXne, hXS, hcard, φ, hrel, i, x, hi⟩
    exact Fin.elim0 i
  have hsp : is_strategyproof f := by
    intro R i
    exact Fin.elim0 i
  have ⟨J, hJle, hJdec⟩ := h 0 5 (by omega) f heff hsp
  have hJempty : J = ∅ := by
    ext x
    exact Fin.elim0 x
  subst hJempty
  have hne : (f.apply (fun i => nomatch i)).Nonempty := f.nonempty _
  rcases hne with ⟨x, hx⟩
  have hy : ∃ y : Fin 5, y ≠ x := by
    by_cases hx0 : x = 0
    · refine ⟨1, ?_⟩
      intro heq
      have : (1 : Fin 5).val = (0 : Fin 5).val := by rw [heq, hx0]
      contradiction
    · refine ⟨0, ?_⟩
      intro heq; exact hx0 heq.symm
  rcases hy with ⟨y, hyx⟩
  let g : Fin 5 → ℕ := fun z => if z = y then 1 else 0
  let p : PreferenceRelation (Fin 5) := ⟨fun a b => g a ≥ g b, fun a b => le_total (g b) (g a), fun _ _ _ => ge_trans⟩
  have hp : ∀ j ∈ (∅ : Finset (Fin 0)), (fun i => nomatch i) j = p := fun j hj => by cases hj
  have htop := hJdec (fun i => nomatch i) p hp x hx y
  change g x ≥ g y at htop
  have hgy : g y = 1 := if_pos rfl
  have hgx : g x = 0 := if_neg (Ne.symm hyx)
  omega
