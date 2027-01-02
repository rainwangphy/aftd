import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MinDecisiveCoalitionBound
import AFTD.Kb.GameTheoryEconomics.SocialChoiceFunction
import AFTD.Kb.GameTheoryEconomics.IsResponsivelyEfficient
import AFTD.Kb.GameTheoryEconomics.IsStrategyproof
import AFTD.Kb.GameTheoryEconomics.PreferenceRelation
import AFTD.Kb.GameTheoryEconomics.KellyStrictlyPrefers
import AFTD.Kb.GameTheoryEconomics.AdmitsDecisiveCoalitionLe
import AFTD.Kb.GameTheoryEconomics.IsEfficient
import AFTD.Kb.GameTheoryEconomics.IsDecisiveCoalition

/-!
# not_op_4800_five_le_min_decisive_coalition_bound

Topic: social_choice   Node: cdc6df685a06

Provenance: original. Related work: refutes `op_4800_five_le_min_decisive_coalition_bound`

The statement `op_4800_five_le_min_decisive_coalition_bound` is false: The statement `op_4800_five_le_min_decisive_coalition_bound : 5 ≤ min_decisive_coalition_bound` is false in Lean.
1. `min_decisive_coalition_bound` is defined as `sInf {k : ℕ | admits_decisive_coalition_le k}`.
2. `admits_decisive_coalition_le k` quantifies over all `n m : ℕ` with `5 ≤ m` and all `f : SocialChoiceFunction (Fin n) (Fin m)`. Crucially, it omits any requirement that `n ≥ 1`.
3. For `n = 0` and `m = 5`, consider the constant SCF `f` returning `{0}`. Since `Fin 0` is empty, `f` is vacuously efficient and strategyproof.
4. Any decisive coalition `J` must be empty, but `is_decisive_coalition f ∅` requires that for any profile where the coalition has unanimous top choice `p`, `f` selects only alternatives maximal under `p`. Setting `p` to prefer 1 over 0 yields a contradiction since `f` outputs `{0}`.
5. Thus `admits_decisive_coalition_le k` is false for every `k`, so the set is empty, and `min_decisive_coalition_bound = sInf ∅ = 0`.
6. Therefore `5 ≤ min_decisive_coalition_bound` evaluates to `5 ≤ 0`, which is false.
-/

theorem not_op_4800_five_le_min_decisive_coalition_bound : ¬ (5 ≤ min_decisive_coalition_bound) := by
  have h_empty : {k : ℕ | admits_decisive_coalition_le k} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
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
  have hmin : min_decisive_coalition_bound = 0 := by
    change sInf {k : ℕ | admits_decisive_coalition_le k} = 0
    rw [h_empty]
    exact Nat.sInf_empty
  rw [hmin]
  decide
