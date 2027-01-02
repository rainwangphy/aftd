import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MinDecisiveCoalitionBound
import AFTD.Kb.GameTheoryEconomics.SocialChoiceFunction
import AFTD.Kb.GameTheoryEconomics.PreferenceRelation
import AFTD.Kb.GameTheoryEconomics.KellyStrictlyPrefers
import AFTD.Kb.GameTheoryEconomics.IsEfficient
import AFTD.Kb.GameTheoryEconomics.IsDecisiveCoalition
import AFTD.Kb.GameTheoryEconomics.IsResponsivelyEfficient
import AFTD.Kb.GameTheoryEconomics.IsStrategyproof
import AFTD.Kb.GameTheoryEconomics.AdmitsDecisiveCoalitionLe

/-!
# not_op_4800_statement

Topic: social_choice   Node: 0d11d8918ae0

Provenance: original. Related work: refutes `op_4800_statement`

The statement `op_4800_statement` is false: The statement `op_4800_statement : min_decisive_coalition_bound = 5` is mathematically false as defined in Lean.

1. `min_decisive_coalition_bound` is defined as `sInf {k : ℕ | admits_decisive_coalition_le k}`.
2. `admits_decisive_coalition_le (k : ℕ)` is defined as:
   `∀ (n m : ℕ) (_hm : 5 ≤ m) (f : SocialChoiceFunction (Fin n) (Fin m)), is_efficient f → is_strategyproof f → ∃ J : Finset (Fin n), J.card ≤ k ∧ is_decisive_coalition f J`
   It omits any lower bound on the electorate size `n` (such as `1 ≤ n` or `5 ≤ n`).
3. For `n = 0`, consider the constant SCF `f` on `Fin 0` voters and `Fin 5` alternatives returning `{0}`. Since `Fin 0` is uninhabited, `f` is vacuously efficient and strategyproof.
4. Any coalition `J : Finset (Fin 0)` must be `∅`. But `is_decisive_coalition f ∅` is false because `0` is not maximal for a preference relation where `1` is strictly preferred to `0`.
5. Thus `admits_decisive_coalition_le k` fails for every `k : ℕ`, making `{k : ℕ | admits_decisive_coalition_le k} = ∅`.
6. By `Nat.sInf_empty`, `min_decisive_coalition_bound = sInf ∅ = 0 ≠ 5`.
-/

theorem not_op_4800_statement : ¬ (min_decisive_coalition_bound = 5) := by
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
