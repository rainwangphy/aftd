import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# unit_ballot_rank_of_injective

Topic: social_choice   Node: 4c3bd2661d46

Provenance: helper lemma. OP-3476, Conjecture 1 of arXiv:2612.15764, Section 10. Helper for realizing the tournament scores by three ballots via reversals of the order of indices.

An injective integer key on Fin n can be ranked by a permutation with exactly the same strict comparisons.
-/

theorem unit_ballot_rank_of_injective (n : ℕ) (f : Fin n → ℤ) (hf : Function.Injective f) :
    ∃ p : Equiv.Perm (Fin n), ∀ x y, p x < p y ↔ f x < f y := by
  let S (i : Fin n) := Finset.univ.filter fun j : Fin n => f j < f i
  have b (i : Fin n) : (S i).card < n := by
    suffices t : (S i).card < (Finset.univ : Finset (Fin n)).card by simpa using t
    exact Finset.card_lt_card ⟨Finset.subset_univ _,fun e => by
      have : i ∈ S i := e (Finset.mem_univ i)
      simp [S] at this⟩
  let g (i : Fin n) : Fin n := ⟨(S i).card,b i⟩
  have step (x y) (xy : f x < f y) : g x < g y := by
    change (S x).card < (S y).card
    apply Finset.card_lt_card
    constructor
    · intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_trans (Finset.mem_filter.mp hz).2 xy⟩
    · intro e
      have : x ∈ S x := e (Finset.mem_filter.mpr ⟨Finset.mem_univ x,xy⟩)
      simp [S] at this
  have inj : Function.Injective g := by
    intro x y eq
    rcases lt_trichotomy (f x) (f y) with h|h|h
    · exact ((step x y h).ne eq).elim
    · exact hf h
    · exact ((step y x h).ne eq.symm).elim
  refine ⟨Equiv.ofBijective g (Fintype.bijective_iff_injective_and_card g |>.mpr
    ⟨inj,rfl⟩),?_⟩
  intro x y
  change g x < g y ↔ _
  refine ⟨fun e => ?_,step x y⟩
  rcases lt_trichotomy (f x) (f y) with h|h|h
  · exact h
  · exact (e.ne (congrArg g (hf h))).elim
  · exact ((step y x h).not_ge e.le).elim
