import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BordaScore
import AFTD.Kb.GameTheoryEconomics.UnitBallotsOfMirrorDeviations
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# tournament_scores_unit_ballots_mirror

Topic: social_choice   Node: d46e9351e449

Provenance: original. Related work: OP-3476, arXiv:2612.15764 §10, Conjecture 1, https://arxiv.org/pdf/2612.15764#page=17. A class with no bound on positive or negative deviations, extending the transfer method of tournament_scores_unit_ballots_one_sided. Experiments 99312, 99314 and 99315 tested the route and found a modular obstruction to universality.

Let d be nondecreasing on Fin n with all values natural and less than n. Assume that all positive deviations d(x)−x precede all negative deviations in zero-based order, and a permutation mir of the indices satisfies d(x)+d(mir(x))=x+mir(x) for all x. Then there are three linear ballots given by permutations of the n candidates, with smaller rank preferred, such that for each ordered pair of distinct candidates some ballot prefers the first to the second, and the sum over ballots of the number ranked below x is n minus one plus d(x) for every x.
-/

theorem tournament_scores_unit_ballots_mirror (n : ℕ) (d : Fin n → ℕ)
    (hd : Monotone d) (bd : ∀ x, d x < n)
    (ho : ∀ x y : Fin n, x.val < d x → d y < y.val → x < y)
    (mir : Equiv.Perm (Fin n)) (hm : ∀ x, d x + d (mir x) = x.val + (mir x).val) :
    ∃ P : Fin 3 → Equiv.Perm (Fin n),
      (∀ x y : Fin n, x ≠ y → ∃ v : Fin 3, P v x < P v y) ∧
      ∀ x : Fin n, borda_score 3 n P x = n - 1 + d x := by
  apply unit_ballots_of_mirror_deviations n d ho _ mir hm
  intro x hx
  let T := Finset.univ.filter fun y : Fin n => d x + y.val ≤ d y + x.val + 1
  have ne : T.Nonempty := ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩⟩
  let y := T.max' ne
  have hy : d x + y.val ≤ d y + x.val + 1 := (Finset.mem_filter.mp (T.max'_mem ne)).2
  refine ⟨y,?_⟩
  by_contra h
  have := bd y
  let z : Fin n := ⟨y.val+1,by omega⟩
  have e : z.val = y.val+1 := rfl
  have := hd (show y ≤ z by omega)
  have hz : z ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
  have : z ≤ y := T.le_max' _ hz
  omega
