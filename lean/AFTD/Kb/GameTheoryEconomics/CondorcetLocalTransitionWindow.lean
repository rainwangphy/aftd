import AFTD.Prelude

/-!
# condorcet_local_transition_window

Topic: social_choice   Node: da68f0759201

Provenance: helper lemma. OP-4157, IN-2563 local scoring approach, 2026-12-22. A fresh reduction using a uniform truncation radius and a high-girth common predecessor graph. Related lower bounds https://hexagonmath.org/pdf/2611.00898v1 and upper bound https://arxiv.org/abs/2506.22133 .

For a finite label set X with fresh uniform mark at x, if m does not depend on that mark and t has disjoint intervals from each t(i) to twice t(i), then the probability of m falling in the interval selected by the mark is at most 1/N for positive N (cross multiplied).
-/

open Finset
set_option maxHeartbeats 2500000

theorem condorcet_local_transition_window
    {X : Type} [Fintype X] [DecidableEq X] {N : ℕ} (x : X)
    (t : Fin N → ℕ) (sep : ∀ i j, i < j → 2*t i < t j)
    (m : (X → Fin N) → ℕ) (free : ∀ u i, m (Function.update u x i) = m u) :
    N * (Finset.univ.filter (fun u : X → Fin N => t (u x) ≤ m u ∧ m u ≤ 2*t (u x))).card ≤
      Fintype.card (X → Fin N) := by
  classical
  let B := univ.filter (fun u : X → Fin N => t (u x) ≤ m u ∧ m u ≤ 2*t (u x))
  let h (u : ↥B × Fin N) := Function.update u.1.val x u.2
  have hinj : Function.Injective h := by
    rintro ⟨⟨u,hu⟩,i⟩ ⟨⟨v,hv⟩,j⟩ e
    change Function.update u x i = Function.update v x j at e
    have ij : i = j := by simpa using congrFun e x
    have eq : m u = m v := by rw [← free u i,e,free]
    obtain ⟨a,b⟩ := (mem_filter.mp hu).2
    obtain ⟨c,d⟩ := (mem_filter.mp hv).2
    have uv : u x = v x := by
      rcases lt_trichotomy (u x) (v x) with lt|same|gt
      · have := sep _ _ lt
        omega
      · exact same
      · have := sep _ _ gt
        omega
    have same : u = v := by
      funext y
      by_cases he : y = x
      · exact he.symm ▸ uv
      simpa [he] using congrFun e y
    subst v
    subst j
    rfl
  have z := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,mul_comm] at z
  exact z
