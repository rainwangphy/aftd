import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.G3Vertex
import AFTD.Kb.GameTheoryEconomics.G3Edge
import AFTD.Kb.GameTheoryEconomics.G3IsAdam
import AFTD.Kb.GameTheoryEconomics.G3Target
import AFTD.Kb.GameTheoryEconomics.G3AdamStrategy
import AFTD.Kb.GameTheoryEconomics.G3AdamWinsPlay

/-!
# g3_adam_three_memory_states

Topic: combinatorial_games   Node: ac354a1c5216

Provenance: formalization of a published result. Source: arXiv:2611.38855 Theorem 3.2

In the generalized reachability game G3 on G3Vertex with edges g3_edge, Adam choice vertices g3_is_adam, and target sets g3_target, Adam has a winning strategy σ : G3AdamStrategy (Fin 3) with three memory states, and every winning strategy σ : G3AdamStrategy M of Adam with finite memory M requires at least three memory states (3 ≤ Fintype.card M), where an Adam strategy is winning if every play starting at G3Vertex.s consistent with σ avoids at least one of the five target sets.
-/

private def g3_adam_three_memory_states_strategy : G3AdamStrategy (Fin 3) where
  init := 0
  step := fun q u v =>
    if u = G3Vertex.s ∧ v = G3Vertex.a2 then 1
    else if u = G3Vertex.a2 ∧ v = G3Vertex.a4 then 2
    else q
  choice := fun v q =>
    match v with
    | G3Vertex.c1 => if q = 2 then G3Vertex.b4 else G3Vertex.y
    | G3Vertex.c2 => if q = 0 then G3Vertex.b3 else G3Vertex.b2
    | _ => G3Vertex.bot
  choice_edge := by
    intro v q hv
    cases v
    case c1 => by_cases hq : q = 2 <;> simp [hq, g3_edge]
    case c2 => by_cases hq : q = 0 <;> simp [hq, g3_edge]
    all_goals simp [g3_is_adam] at hv

private def g3_adam_three_memory_states_mem_at {M : Type} (σ : G3AdamStrategy M)
    (p : ℕ → G3Vertex) : ℕ → M :=
  Nat.rec σ.init (fun n q => σ.step q (p n) (p (n + 1)))

private lemma g3_adam_three_memory_states_mem_at_zero {M : Type} (σ : G3AdamStrategy M)
    (p : ℕ → G3Vertex) : g3_adam_three_memory_states_mem_at σ p 0 = σ.init := rfl

private lemma g3_adam_three_memory_states_mem_at_succ {M : Type} (σ : G3AdamStrategy M)
    (p : ℕ → G3Vertex) (n : ℕ) :
    g3_adam_three_memory_states_mem_at σ p (n + 1) =
      σ.step (g3_adam_three_memory_states_mem_at σ p n) (p n) (p (n + 1)) := rfl

private def g3_adam_three_memory_states_is_play (p : ℕ → G3Vertex) : Prop :=
  p 0 = G3Vertex.s ∧ ∀ n, g3_edge (p n) (p (n + 1)) = true

private def g3_adam_three_memory_states_is_consistent {M : Type} (σ : G3AdamStrategy M)
    (p : ℕ → G3Vertex) : Prop :=
  ∀ n, g3_is_adam (p n) = true →
    p (n + 1) = σ.choice (p n) (g3_adam_three_memory_states_mem_at σ p n)

private def g3_adam_three_memory_states_strategy_wins {M : Type} (σ : G3AdamStrategy M) : Prop :=
  ∀ p, g3_adam_three_memory_states_is_play p →
    g3_adam_three_memory_states_is_consistent σ p → g3_adam_wins_play p

private lemma g3_adam_three_memory_states_edge_s (v : G3Vertex) (h : g3_edge G3Vertex.s v = true) :
    v = G3Vertex.a1 ∨ v = G3Vertex.a2 := by cases v <;> simp_all [g3_edge]
private lemma g3_adam_three_memory_states_edge_a1 (v : G3Vertex) (h : g3_edge G3Vertex.a1 v = true) :
    v = G3Vertex.a3 := by cases v <;> simp_all [g3_edge]
private lemma g3_adam_three_memory_states_edge_a2 (v : G3Vertex) (h : g3_edge G3Vertex.a2 v = true) :
    v = G3Vertex.a3 ∨ v = G3Vertex.a4 := by cases v <;> simp_all [g3_edge]
private lemma g3_adam_three_memory_states_edge_a3 (v : G3Vertex) (h : g3_edge G3Vertex.a3 v = true) :
    v = G3Vertex.x := by cases v <;> simp_all [g3_edge]
private lemma g3_adam_three_memory_states_edge_a4 (v : G3Vertex) (h : g3_edge G3Vertex.a4 v = true) :
    v = G3Vertex.x := by cases v <;> simp_all [g3_edge]
private lemma g3_adam_three_memory_states_edge_x (v : G3Vertex) (h : g3_edge G3Vertex.x v = true) :
    v = G3Vertex.a5 ∨ v = G3Vertex.b4 := by cases v <;> simp_all [g3_edge]
private lemma g3_adam_three_memory_states_edge_a5 (v : G3Vertex) (h : g3_edge G3Vertex.a5 v = true) :
    v = G3Vertex.c1 := by cases v <;> simp_all [g3_edge]
private lemma g3_adam_three_memory_states_edge_c1 (v : G3Vertex) (h : g3_edge G3Vertex.c1 v = true) :
    v = G3Vertex.y ∨ v = G3Vertex.b4 := by cases v <;> simp_all [g3_edge]
private lemma g3_adam_three_memory_states_edge_y (v : G3Vertex) (h : g3_edge G3Vertex.y v = true) :
    v = G3Vertex.b3 := by cases v <;> simp_all [g3_edge]
private lemma g3_adam_three_memory_states_edge_b4 (v : G3Vertex) (h : g3_edge G3Vertex.b4 v = true) :
    v = G3Vertex.z := by cases v <;> simp_all [g3_edge]
private lemma g3_adam_three_memory_states_edge_z (v : G3Vertex) (h : g3_edge G3Vertex.z v = true) :
    v = G3Vertex.b1 ∨ v = G3Vertex.b2 ∨ v = G3Vertex.b5 := by cases v <;> simp_all [g3_edge]
private lemma g3_adam_three_memory_states_edge_b5 (v : G3Vertex) (h : g3_edge G3Vertex.b5 v = true) :
    v = G3Vertex.c2 := by cases v <;> simp_all [g3_edge]
private lemma g3_adam_three_memory_states_edge_c2 (v : G3Vertex) (h : g3_edge G3Vertex.c2 v = true) :
    v = G3Vertex.b2 ∨ v = G3Vertex.b3 := by cases v <;> simp_all [g3_edge]
private lemma g3_adam_three_memory_states_edge_b3 (v : G3Vertex) (h : g3_edge G3Vertex.b3 v = true) :
    v = G3Vertex.b1 := by cases v <;> simp_all [g3_edge]
private lemma g3_adam_three_memory_states_edge_b2 (v : G3Vertex) (h : g3_edge G3Vertex.b2 v = true) :
    v = G3Vertex.bot := by cases v <;> simp_all [g3_edge]
private lemma g3_adam_three_memory_states_edge_b1 (v : G3Vertex) (h : g3_edge G3Vertex.b1 v = true) :
    v = G3Vertex.bot := by cases v <;> simp_all [g3_edge]

private lemma g3_adam_three_memory_states_bot_step (v : G3Vertex)
    (h : g3_edge G3Vertex.bot v = true) : v = G3Vertex.bot := by cases v <;> simp_all [g3_edge]

private lemma g3_adam_three_memory_states_tail_bot (p : ℕ → G3Vertex)
    (hpE : ∀ n, g3_edge (p n) (p (n + 1)) = true) {m : ℕ}
    (hm : p m = G3Vertex.bot) : ∀ n, m ≤ n → p n = G3Vertex.bot := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hm
  | succ n hn ih =>
      have hstep := hpE n
      rw [ih] at hstep
      exact g3_adam_three_memory_states_bot_step _ hstep

private lemma g3_adam_three_memory_states_bot_not_mem (j : Fin 5) :
    G3Vertex.bot ∉ g3_target j := by fin_cases j <;> simp [g3_target]

private lemma g3_adam_three_memory_states_finish_at (p : ℕ → G3Vertex)
    (hpE : ∀ n, g3_edge (p n) (p (n + 1)) = true) {m : ℕ}
    (hm : p m = G3Vertex.bot) (j : Fin 5)
    (h : ∀ n, n < m → p n ∉ g3_target j) : g3_adam_wins_play p := by
  refine ⟨j, ?_⟩
  intro n
  by_cases hn : n < m
  · exact h n hn
  · have hb : m ≤ n := by omega
    rw [g3_adam_three_memory_states_tail_bot p hpE hm n hb]
    exact g3_adam_three_memory_states_bot_not_mem j

private lemma g3_adam_three_memory_states_mem_congr_upto {M : Type} (σ : G3AdamStrategy M)
    (p q : ℕ → G3Vertex) :
    ∀ m N : ℕ, m ≤ N →
      g3_adam_three_memory_states_mem_at σ p m = g3_adam_three_memory_states_mem_at σ q m →
      (∀ k, m ≤ k → k ≤ N → p k = q k) →
      g3_adam_three_memory_states_mem_at σ p N = g3_adam_three_memory_states_mem_at σ q N := by
  intro m N
  induction N with
  | zero =>
      intro hmN hmem h
      have hm0 : m = 0 := by omega
      subst hm0
      simpa using hmem
  | succ N ih =>
      intro hmN hmem h
      by_cases hmN' : m ≤ N
      · have ih' := ih hmN' hmem (fun k hk hk' => h k hk (by omega))
        rw [g3_adam_three_memory_states_mem_at_succ, g3_adam_three_memory_states_mem_at_succ, ih',
          h N hmN' (by omega), h (N + 1) (by omega) (by omega)]
      · have hm' : m = N + 1 := by omega
        subst hm'
        simpa using hmem

private lemma g3_adam_three_memory_states_upper :
    g3_adam_three_memory_states_strategy_wins g3_adam_three_memory_states_strategy := by
  intro p hp hcons
  obtain ⟨hp0, hpE⟩ := hp
  have he1 : g3_edge G3Vertex.s (p 1) = true := by rw [← hp0]; exact hpE 0
  rcases g3_adam_three_memory_states_edge_s (p 1) he1 with h1 | h1
  · have h2 : p 2 = G3Vertex.a3 :=
      g3_adam_three_memory_states_edge_a1 (p 2) (by rw [← h1]; exact hpE 1)
    have h3 : p 3 = G3Vertex.x :=
      g3_adam_three_memory_states_edge_a3 (p 3) (by rw [← h2]; exact hpE 2)
    have he4 : g3_edge G3Vertex.x (p 4) = true := by rw [← h3]; exact hpE 3
    rcases g3_adam_three_memory_states_edge_x (p 4) he4 with h4 | h4
    · have h5 : p 5 = G3Vertex.c1 :=
        g3_adam_three_memory_states_edge_a5 (p 5) (by rw [← h4]; exact hpE 4)
      have hm5 : g3_adam_three_memory_states_mem_at g3_adam_three_memory_states_strategy p 5 = (0 : Fin 3) := by
        simp [g3_adam_three_memory_states_mem_at_succ, g3_adam_three_memory_states_mem_at_zero,
          g3_adam_three_memory_states_strategy, hp0, h1, h2, h3, h4, h5]
      have h6 : p 6 = G3Vertex.y := by
        have hc := hcons 5 (by rw [h5]; rfl)
        rw [h5, hm5] at hc
        simpa [g3_adam_three_memory_states_strategy] using hc
      have h7 : p 7 = G3Vertex.b3 :=
        g3_adam_three_memory_states_edge_y (p 7) (by rw [← h6]; exact hpE 6)
      have h8 : p 8 = G3Vertex.b1 :=
        g3_adam_three_memory_states_edge_b3 (p 8) (by rw [← h7]; exact hpE 7)
      have h9 : p 9 = G3Vertex.bot :=
        g3_adam_three_memory_states_edge_b1 (p 9) (by rw [← h8]; exact hpE 8)
      refine g3_adam_three_memory_states_finish_at p hpE h9 (1 : Fin 5) ?_
      intro n hn
      interval_cases n <;> simp_all [g3_target]
    · have h5 : p 5 = G3Vertex.z :=
        g3_adam_three_memory_states_edge_b4 (p 5) (by rw [← h4]; exact hpE 4)
      have he6 : g3_edge G3Vertex.z (p 6) = true := by rw [← h5]; exact hpE 5
      rcases g3_adam_three_memory_states_edge_z (p 6) he6 with h6 | h6 | h6
      · have h7 : p 7 = G3Vertex.bot :=
          g3_adam_three_memory_states_edge_b1 (p 7) (by rw [← h6]; exact hpE 6)
        refine g3_adam_three_memory_states_finish_at p hpE h7 (1 : Fin 5) ?_
        intro n hn
        interval_cases n <;> simp_all [g3_target]
      · have h7 : p 7 = G3Vertex.bot :=
          g3_adam_three_memory_states_edge_b2 (p 7) (by rw [← h6]; exact hpE 6)
        refine g3_adam_three_memory_states_finish_at p hpE h7 (4 : Fin 5) ?_
        intro n hn
        interval_cases n <;> simp_all [g3_target]
      · have h7 : p 7 = G3Vertex.c2 :=
          g3_adam_three_memory_states_edge_b5 (p 7) (by rw [← h6]; exact hpE 6)
        have hm7 : g3_adam_three_memory_states_mem_at g3_adam_three_memory_states_strategy p 7 = (0 : Fin 3) := by
          simp [g3_adam_three_memory_states_mem_at_succ, g3_adam_three_memory_states_mem_at_zero,
            g3_adam_three_memory_states_strategy, hp0, h1, h2, h3, h4, h5, h6, h7]
        have h8 : p 8 = G3Vertex.b3 := by
          have hc := hcons 7 (by rw [h7]; rfl)
          rw [h7, hm7] at hc
          simpa [g3_adam_three_memory_states_strategy] using hc
        have h9 : p 9 = G3Vertex.b1 :=
          g3_adam_three_memory_states_edge_b3 (p 9) (by rw [← h8]; exact hpE 8)
        have h10 : p 10 = G3Vertex.bot :=
          g3_adam_three_memory_states_edge_b1 (p 10) (by rw [← h9]; exact hpE 9)
        refine g3_adam_three_memory_states_finish_at p hpE h10 (1 : Fin 5) ?_
        intro n hn
        interval_cases n <;> simp_all [g3_target]
  · have he2 : g3_edge G3Vertex.a2 (p 2) = true := by rw [← h1]; exact hpE 1
    rcases g3_adam_three_memory_states_edge_a2 (p 2) he2 with h2 | h2
    · have h3 : p 3 = G3Vertex.x :=
        g3_adam_three_memory_states_edge_a3 (p 3) (by rw [← h2]; exact hpE 2)
      have he4 : g3_edge G3Vertex.x (p 4) = true := by rw [← h3]; exact hpE 3
      rcases g3_adam_three_memory_states_edge_x (p 4) he4 with h4 | h4
      · have h5 : p 5 = G3Vertex.c1 :=
          g3_adam_three_memory_states_edge_a5 (p 5) (by rw [← h4]; exact hpE 4)
        have hm5 : g3_adam_three_memory_states_mem_at g3_adam_three_memory_states_strategy p 5 = (1 : Fin 3) := by
          simp [g3_adam_three_memory_states_mem_at_succ, g3_adam_three_memory_states_mem_at_zero,
            g3_adam_three_memory_states_strategy, hp0, h1, h2, h3, h4, h5]
        have h6 : p 6 = G3Vertex.y := by
          have hc := hcons 5 (by rw [h5]; rfl)
          rw [h5, hm5] at hc
          simpa [g3_adam_three_memory_states_strategy] using hc
        have h7 : p 7 = G3Vertex.b3 :=
          g3_adam_three_memory_states_edge_y (p 7) (by rw [← h6]; exact hpE 6)
        have h8 : p 8 = G3Vertex.b1 :=
          g3_adam_three_memory_states_edge_b3 (p 8) (by rw [← h7]; exact hpE 7)
        have h9 : p 9 = G3Vertex.bot :=
          g3_adam_three_memory_states_edge_b1 (p 9) (by rw [← h8]; exact hpE 8)
        refine g3_adam_three_memory_states_finish_at p hpE h9 (3 : Fin 5) ?_
        intro n hn
        interval_cases n <;> simp_all [g3_target]
      · have h5 : p 5 = G3Vertex.z :=
          g3_adam_three_memory_states_edge_b4 (p 5) (by rw [← h4]; exact hpE 4)
        have he6 : g3_edge G3Vertex.z (p 6) = true := by rw [← h5]; exact hpE 5
        rcases g3_adam_three_memory_states_edge_z (p 6) he6 with h6 | h6 | h6
        · have h7 : p 7 = G3Vertex.bot :=
            g3_adam_three_memory_states_edge_b1 (p 7) (by rw [← h6]; exact hpE 6)
          refine g3_adam_three_memory_states_finish_at p hpE h7 (4 : Fin 5) ?_
          intro n hn
          interval_cases n <;> simp_all [g3_target]
        · have h7 : p 7 = G3Vertex.bot :=
            g3_adam_three_memory_states_edge_b2 (p 7) (by rw [← h6]; exact hpE 6)
          refine g3_adam_three_memory_states_finish_at p hpE h7 (0 : Fin 5) ?_
          intro n hn
          interval_cases n <;> simp_all [g3_target]
        · have h7 : p 7 = G3Vertex.c2 :=
            g3_adam_three_memory_states_edge_b5 (p 7) (by rw [← h6]; exact hpE 6)
          have hm7 : g3_adam_three_memory_states_mem_at g3_adam_three_memory_states_strategy p 7 = (1 : Fin 3) := by
            simp [g3_adam_three_memory_states_mem_at_succ, g3_adam_three_memory_states_mem_at_zero,
              g3_adam_three_memory_states_strategy, hp0, h1, h2, h3, h4, h5, h6, h7]
          have h8 : p 8 = G3Vertex.b2 := by
            have hc := hcons 7 (by rw [h7]; rfl)
            rw [h7, hm7] at hc
            simpa [g3_adam_three_memory_states_strategy] using hc
          have h9 : p 9 = G3Vertex.bot :=
            g3_adam_three_memory_states_edge_b2 (p 9) (by rw [← h8]; exact hpE 8)
          refine g3_adam_three_memory_states_finish_at p hpE h9 (0 : Fin 5) ?_
          intro n hn
          interval_cases n <;> simp_all [g3_target]
    · have h3 : p 3 = G3Vertex.x :=
        g3_adam_three_memory_states_edge_a4 (p 3) (by rw [← h2]; exact hpE 2)
      have he4 : g3_edge G3Vertex.x (p 4) = true := by rw [← h3]; exact hpE 3
      rcases g3_adam_three_memory_states_edge_x (p 4) he4 with h4 | h4
      · have h5 : p 5 = G3Vertex.c1 :=
          g3_adam_three_memory_states_edge_a5 (p 5) (by rw [← h4]; exact hpE 4)
        have hm5 : g3_adam_three_memory_states_mem_at g3_adam_three_memory_states_strategy p 5 = (2 : Fin 3) := by
          simp [g3_adam_three_memory_states_mem_at_succ, g3_adam_three_memory_states_mem_at_zero,
            g3_adam_three_memory_states_strategy, hp0, h1, h2, h3, h4, h5]
        have h6 : p 6 = G3Vertex.b4 := by
          have hc := hcons 5 (by rw [h5]; rfl)
          rw [h5, hm5] at hc
          simpa [g3_adam_three_memory_states_strategy] using hc
        have h7 : p 7 = G3Vertex.z :=
          g3_adam_three_memory_states_edge_b4 (p 7) (by rw [← h6]; exact hpE 6)
        have he8 : g3_edge G3Vertex.z (p 8) = true := by rw [← h7]; exact hpE 7
        rcases g3_adam_three_memory_states_edge_z (p 8) he8 with h8 | h8 | h8
        · have h9 : p 9 = G3Vertex.bot :=
            g3_adam_three_memory_states_edge_b1 (p 9) (by rw [← h8]; exact hpE 8)
          refine g3_adam_three_memory_states_finish_at p hpE h9 (2 : Fin 5) ?_
          intro n hn
          interval_cases n <;> simp_all [g3_target]
        · have h9 : p 9 = G3Vertex.bot :=
            g3_adam_three_memory_states_edge_b2 (p 9) (by rw [← h8]; exact hpE 8)
          refine g3_adam_three_memory_states_finish_at p hpE h9 (2 : Fin 5) ?_
          intro n hn
          interval_cases n <;> simp_all [g3_target]
        · have h9 : p 9 = G3Vertex.c2 :=
            g3_adam_three_memory_states_edge_b5 (p 9) (by rw [← h8]; exact hpE 8)
          have hm9 : g3_adam_three_memory_states_mem_at g3_adam_three_memory_states_strategy p 9 = (2 : Fin 3) := by
            simp [g3_adam_three_memory_states_mem_at_succ, g3_adam_three_memory_states_mem_at_zero,
              g3_adam_three_memory_states_strategy, hp0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
          have h10 : p 10 = G3Vertex.b2 := by
            have hc := hcons 9 (by rw [h9]; rfl)
            rw [h9, hm9] at hc
            simpa [g3_adam_three_memory_states_strategy] using hc
          have h11 : p 11 = G3Vertex.bot :=
            g3_adam_three_memory_states_edge_b2 (p 11) (by rw [← h10]; exact hpE 10)
          refine g3_adam_three_memory_states_finish_at p hpE h11 (2 : Fin 5) ?_
          intro n hn
          interval_cases n <;> simp_all [g3_target]
      · have h5 : p 5 = G3Vertex.z :=
          g3_adam_three_memory_states_edge_b4 (p 5) (by rw [← h4]; exact hpE 4)
        have he6 : g3_edge G3Vertex.z (p 6) = true := by rw [← h5]; exact hpE 5
        rcases g3_adam_three_memory_states_edge_z (p 6) he6 with h6 | h6 | h6
        · have h7 : p 7 = G3Vertex.bot :=
            g3_adam_three_memory_states_edge_b1 (p 7) (by rw [← h6]; exact hpE 6)
          refine g3_adam_three_memory_states_finish_at p hpE h7 (4 : Fin 5) ?_
          intro n hn
          interval_cases n <;> simp_all [g3_target]
        · have h7 : p 7 = G3Vertex.bot :=
            g3_adam_three_memory_states_edge_b2 (p 7) (by rw [← h6]; exact hpE 6)
          refine g3_adam_three_memory_states_finish_at p hpE h7 (0 : Fin 5) ?_
          intro n hn
          interval_cases n <;> simp_all [g3_target]
        · have h7 : p 7 = G3Vertex.c2 :=
            g3_adam_three_memory_states_edge_b5 (p 7) (by rw [← h6]; exact hpE 6)
          have hm7 : g3_adam_three_memory_states_mem_at g3_adam_three_memory_states_strategy p 7 = (2 : Fin 3) := by
            simp [g3_adam_three_memory_states_mem_at_succ, g3_adam_three_memory_states_mem_at_zero,
              g3_adam_three_memory_states_strategy, hp0, h1, h2, h3, h4, h5, h6, h7]
          have h8 : p 8 = G3Vertex.b2 := by
            have hc := hcons 7 (by rw [h7]; rfl)
            rw [h7, hm7] at hc
            simpa [g3_adam_three_memory_states_strategy] using hc
          have h9 : p 9 = G3Vertex.bot :=
            g3_adam_three_memory_states_edge_b2 (p 9) (by rw [← h8]; exact hpE 8)
          refine g3_adam_three_memory_states_finish_at p hpE h9 (0 : Fin 5) ?_
          intro n hn
          interval_cases n <;> simp_all [g3_target]

private def g3_adam_three_memory_states_play1 : ℕ → G3Vertex
  | 0 => G3Vertex.s
  | 1 => G3Vertex.a1
  | 2 => G3Vertex.a3
  | 3 => G3Vertex.x
  | 4 => G3Vertex.a5
  | 5 => G3Vertex.c1
  | 6 => G3Vertex.y
  | 7 => G3Vertex.b3
  | 8 => G3Vertex.b1
  | _ => G3Vertex.bot

private def g3_adam_three_memory_states_play2 : ℕ → G3Vertex
  | 0 => G3Vertex.s
  | 1 => G3Vertex.a2
  | 2 => G3Vertex.a3
  | 3 => G3Vertex.x
  | 4 => G3Vertex.a5
  | 5 => G3Vertex.c1
  | 6 => G3Vertex.y
  | 7 => G3Vertex.b3
  | 8 => G3Vertex.b1
  | _ => G3Vertex.bot

private def g3_adam_three_memory_states_play3 : ℕ → G3Vertex
  | 0 => G3Vertex.s
  | 1 => G3Vertex.a2
  | 2 => G3Vertex.a4
  | 3 => G3Vertex.x
  | 4 => G3Vertex.a5
  | 5 => G3Vertex.c1
  | 6 => G3Vertex.y
  | 7 => G3Vertex.b3
  | 8 => G3Vertex.b1
  | _ => G3Vertex.bot

private def g3_adam_three_memory_states_playB : ℕ → G3Vertex
  | 0 => G3Vertex.s
  | 1 => G3Vertex.a1
  | 2 => G3Vertex.a3
  | 3 => G3Vertex.x
  | 4 => G3Vertex.a5
  | 5 => G3Vertex.c1
  | 6 => G3Vertex.b4
  | 7 => G3Vertex.z
  | 8 => G3Vertex.b2
  | _ => G3Vertex.bot

private def g3_adam_three_memory_states_playC : ℕ → G3Vertex
  | 0 => G3Vertex.s
  | 1 => G3Vertex.a2
  | 2 => G3Vertex.a3
  | 3 => G3Vertex.x
  | 4 => G3Vertex.a5
  | 5 => G3Vertex.c1
  | 6 => G3Vertex.b4
  | 7 => G3Vertex.z
  | 8 => G3Vertex.b1
  | _ => G3Vertex.bot

private def g3_adam_three_memory_states_playD : ℕ → G3Vertex
  | 0 => G3Vertex.s
  | 1 => G3Vertex.a1
  | 2 => G3Vertex.a3
  | 3 => G3Vertex.x
  | 4 => G3Vertex.b4
  | 5 => G3Vertex.z
  | 6 => G3Vertex.b5
  | 7 => G3Vertex.c2
  | 8 => G3Vertex.b2
  | _ => G3Vertex.bot

private def g3_adam_three_memory_states_playE : ℕ → G3Vertex
  | 0 => G3Vertex.s
  | 1 => G3Vertex.a2
  | 2 => G3Vertex.a3
  | 3 => G3Vertex.x
  | 4 => G3Vertex.b4
  | 5 => G3Vertex.z
  | 6 => G3Vertex.b5
  | 7 => G3Vertex.c2
  | 8 => G3Vertex.b3
  | 9 => G3Vertex.b1
  | _ => G3Vertex.bot

private lemma g3_adam_three_memory_states_play1_is_play :
    g3_adam_three_memory_states_is_play g3_adam_three_memory_states_play1 := by
  refine ⟨rfl, ?_⟩
  intro n
  match n with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
  | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | k + 9 => rfl

private lemma g3_adam_three_memory_states_play2_is_play :
    g3_adam_three_memory_states_is_play g3_adam_three_memory_states_play2 := by
  refine ⟨rfl, ?_⟩
  intro n
  match n with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
  | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | k + 9 => rfl

private lemma g3_adam_three_memory_states_play3_is_play :
    g3_adam_three_memory_states_is_play g3_adam_three_memory_states_play3 := by
  refine ⟨rfl, ?_⟩
  intro n
  match n with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
  | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | k + 9 => rfl

private lemma g3_adam_three_memory_states_playB_is_play :
    g3_adam_three_memory_states_is_play g3_adam_three_memory_states_playB := by
  refine ⟨rfl, ?_⟩
  intro n
  match n with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
  | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | k + 9 => rfl

private lemma g3_adam_three_memory_states_playC_is_play :
    g3_adam_three_memory_states_is_play g3_adam_three_memory_states_playC := by
  refine ⟨rfl, ?_⟩
  intro n
  match n with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
  | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | k + 9 => rfl

private lemma g3_adam_three_memory_states_playD_is_play :
    g3_adam_three_memory_states_is_play g3_adam_three_memory_states_playD := by
  refine ⟨rfl, ?_⟩
  intro n
  match n with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
  | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | k + 9 => rfl

private lemma g3_adam_three_memory_states_playE_is_play :
    g3_adam_three_memory_states_is_play g3_adam_three_memory_states_playE := by
  refine ⟨rfl, ?_⟩
  intro n
  match n with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
  | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | k + 10 => rfl

private lemma g3_adam_three_memory_states_play3_not_wins :
    ¬ g3_adam_wins_play g3_adam_three_memory_states_play3 := by
  rintro ⟨j, hj⟩
  fin_cases j
  · exact (hj 8) (by simp [g3_adam_three_memory_states_play3, g3_target])
  · exact (hj 1) (by simp [g3_adam_three_memory_states_play3, g3_target])
  · exact (hj 7) (by simp [g3_adam_three_memory_states_play3, g3_target])
  · exact (hj 2) (by simp [g3_adam_three_memory_states_play3, g3_target])
  · exact (hj 4) (by simp [g3_adam_three_memory_states_play3, g3_target])

private lemma g3_adam_three_memory_states_playB_not_wins :
    ¬ g3_adam_wins_play g3_adam_three_memory_states_playB := by
  rintro ⟨j, hj⟩
  fin_cases j
  · exact (hj 1) (by simp [g3_adam_three_memory_states_playB, g3_target])
  · exact (hj 8) (by simp [g3_adam_three_memory_states_playB, g3_target])
  · exact (hj 2) (by simp [g3_adam_three_memory_states_playB, g3_target])
  · exact (hj 6) (by simp [g3_adam_three_memory_states_playB, g3_target])
  · exact (hj 4) (by simp [g3_adam_three_memory_states_playB, g3_target])

private lemma g3_adam_three_memory_states_playC_not_wins :
    ¬ g3_adam_wins_play g3_adam_three_memory_states_playC := by
  rintro ⟨j, hj⟩
  fin_cases j
  · exact (hj 8) (by simp [g3_adam_three_memory_states_playC, g3_target])
  · exact (hj 1) (by simp [g3_adam_three_memory_states_playC, g3_target])
  · exact (hj 2) (by simp [g3_adam_three_memory_states_playC, g3_target])
  · exact (hj 6) (by simp [g3_adam_three_memory_states_playC, g3_target])
  · exact (hj 4) (by simp [g3_adam_three_memory_states_playC, g3_target])

private lemma g3_adam_three_memory_states_playD_not_wins :
    ¬ g3_adam_wins_play g3_adam_three_memory_states_playD := by
  rintro ⟨j, hj⟩
  fin_cases j
  · exact (hj 1) (by simp [g3_adam_three_memory_states_playD, g3_target])
  · exact (hj 8) (by simp [g3_adam_three_memory_states_playD, g3_target])
  · exact (hj 2) (by simp [g3_adam_three_memory_states_playD, g3_target])
  · exact (hj 4) (by simp [g3_adam_three_memory_states_playD, g3_target])
  · exact (hj 6) (by simp [g3_adam_three_memory_states_playD, g3_target])

private lemma g3_adam_three_memory_states_playE_not_wins :
    ¬ g3_adam_wins_play g3_adam_three_memory_states_playE := by
  rintro ⟨j, hj⟩
  fin_cases j
  · exact (hj 9) (by simp [g3_adam_three_memory_states_playE, g3_target])
  · exact (hj 1) (by simp [g3_adam_three_memory_states_playE, g3_target])
  · exact (hj 8) (by simp [g3_adam_three_memory_states_playE, g3_target])
  · exact (hj 4) (by simp [g3_adam_three_memory_states_playE, g3_target])
  · exact (hj 6) (by simp [g3_adam_three_memory_states_playE, g3_target])

private lemma g3_adam_three_memory_states_play3_consistent {M : Type} (σ : G3AdamStrategy M)
    (h : σ.choice G3Vertex.c1 (g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_play3 5) = G3Vertex.y) :
    g3_adam_three_memory_states_is_consistent σ g3_adam_three_memory_states_play3 := by
  intro n hn
  match n with
  | 0 => simp [g3_adam_three_memory_states_play3, g3_is_adam] at hn
  | 1 => simp [g3_adam_three_memory_states_play3, g3_is_adam] at hn
  | 2 => simp [g3_adam_three_memory_states_play3, g3_is_adam] at hn
  | 3 => simp [g3_adam_three_memory_states_play3, g3_is_adam] at hn
  | 4 => simp [g3_adam_three_memory_states_play3, g3_is_adam] at hn
  | 5 => simpa [g3_adam_three_memory_states_play3] using h.symm
  | 6 => simp [g3_adam_three_memory_states_play3, g3_is_adam] at hn
  | 7 => simp [g3_adam_three_memory_states_play3, g3_is_adam] at hn
  | 8 => simp [g3_adam_three_memory_states_play3, g3_is_adam] at hn
  | k + 9 => simp [g3_adam_three_memory_states_play3, g3_is_adam] at hn

private lemma g3_adam_three_memory_states_playB_consistent {M : Type} (σ : G3AdamStrategy M)
    (h : σ.choice G3Vertex.c1 (g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_playB 5) = G3Vertex.b4) :
    g3_adam_three_memory_states_is_consistent σ g3_adam_three_memory_states_playB := by
  intro n hn
  match n with
  | 0 => simp [g3_adam_three_memory_states_playB, g3_is_adam] at hn
  | 1 => simp [g3_adam_three_memory_states_playB, g3_is_adam] at hn
  | 2 => simp [g3_adam_three_memory_states_playB, g3_is_adam] at hn
  | 3 => simp [g3_adam_three_memory_states_playB, g3_is_adam] at hn
  | 4 => simp [g3_adam_three_memory_states_playB, g3_is_adam] at hn
  | 5 => simpa [g3_adam_three_memory_states_playB] using h.symm
  | 6 => simp [g3_adam_three_memory_states_playB, g3_is_adam] at hn
  | 7 => simp [g3_adam_three_memory_states_playB, g3_is_adam] at hn
  | 8 => simp [g3_adam_three_memory_states_playB, g3_is_adam] at hn
  | k + 9 => simp [g3_adam_three_memory_states_playB, g3_is_adam] at hn

private lemma g3_adam_three_memory_states_playC_consistent {M : Type} (σ : G3AdamStrategy M)
    (h : σ.choice G3Vertex.c1 (g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_playC 5) = G3Vertex.b4) :
    g3_adam_three_memory_states_is_consistent σ g3_adam_three_memory_states_playC := by
  intro n hn
  match n with
  | 0 => simp [g3_adam_three_memory_states_playC, g3_is_adam] at hn
  | 1 => simp [g3_adam_three_memory_states_playC, g3_is_adam] at hn
  | 2 => simp [g3_adam_three_memory_states_playC, g3_is_adam] at hn
  | 3 => simp [g3_adam_three_memory_states_playC, g3_is_adam] at hn
  | 4 => simp [g3_adam_three_memory_states_playC, g3_is_adam] at hn
  | 5 => simpa [g3_adam_three_memory_states_playC] using h.symm
  | 6 => simp [g3_adam_three_memory_states_playC, g3_is_adam] at hn
  | 7 => simp [g3_adam_three_memory_states_playC, g3_is_adam] at hn
  | 8 => simp [g3_adam_three_memory_states_playC, g3_is_adam] at hn
  | k + 9 => simp [g3_adam_three_memory_states_playC, g3_is_adam] at hn

private lemma g3_adam_three_memory_states_playD_consistent {M : Type} (σ : G3AdamStrategy M)
    (h : σ.choice G3Vertex.c2 (g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_playD 7) = G3Vertex.b2) :
    g3_adam_three_memory_states_is_consistent σ g3_adam_three_memory_states_playD := by
  intro n hn
  match n with
  | 0 => simp [g3_adam_three_memory_states_playD, g3_is_adam] at hn
  | 1 => simp [g3_adam_three_memory_states_playD, g3_is_adam] at hn
  | 2 => simp [g3_adam_three_memory_states_playD, g3_is_adam] at hn
  | 3 => simp [g3_adam_three_memory_states_playD, g3_is_adam] at hn
  | 4 => simp [g3_adam_three_memory_states_playD, g3_is_adam] at hn
  | 5 => simp [g3_adam_three_memory_states_playD, g3_is_adam] at hn
  | 6 => simp [g3_adam_three_memory_states_playD, g3_is_adam] at hn
  | 7 => simpa [g3_adam_three_memory_states_playD] using h.symm
  | 8 => simp [g3_adam_three_memory_states_playD, g3_is_adam] at hn
  | k + 9 => simp [g3_adam_three_memory_states_playD, g3_is_adam] at hn

private lemma g3_adam_three_memory_states_playE_consistent {M : Type} (σ : G3AdamStrategy M)
    (h : σ.choice G3Vertex.c2 (g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_playE 7) = G3Vertex.b3) :
    g3_adam_three_memory_states_is_consistent σ g3_adam_three_memory_states_playE := by
  intro n hn
  match n with
  | 0 => simp [g3_adam_three_memory_states_playE, g3_is_adam] at hn
  | 1 => simp [g3_adam_three_memory_states_playE, g3_is_adam] at hn
  | 2 => simp [g3_adam_three_memory_states_playE, g3_is_adam] at hn
  | 3 => simp [g3_adam_three_memory_states_playE, g3_is_adam] at hn
  | 4 => simp [g3_adam_three_memory_states_playE, g3_is_adam] at hn
  | 5 => simp [g3_adam_three_memory_states_playE, g3_is_adam] at hn
  | 6 => simp [g3_adam_three_memory_states_playE, g3_is_adam] at hn
  | 7 => simpa [g3_adam_three_memory_states_playE] using h.symm
  | 8 => simp [g3_adam_three_memory_states_playE, g3_is_adam] at hn
  | 9 => simp [g3_adam_three_memory_states_playE, g3_is_adam] at hn
  | k + 10 => simp [g3_adam_three_memory_states_playE, g3_is_adam] at hn

private lemma g3_adam_three_memory_states_lower {M : Type} [Fintype M]
    (σ : G3AdamStrategy M)
    (hwin : g3_adam_three_memory_states_strategy_wins σ) :
    3 ≤ Fintype.card M := by
  have h13 : g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_play1 3 ≠
      g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_play3 3 := by
    intro heq
    have hB1 : g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_playB 3 =
        g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_play1 3 := by
      refine g3_adam_three_memory_states_mem_congr_upto σ g3_adam_three_memory_states_playB
        g3_adam_three_memory_states_play1 0 3 (by omega) rfl ?_
      intro k hk hk'
      interval_cases k <;> rfl
    have hmem : g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_play3 5 =
        g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_playB 5 := by
      refine g3_adam_three_memory_states_mem_congr_upto σ g3_adam_three_memory_states_play3
        g3_adam_three_memory_states_playB 3 5 (by omega) ?_ ?_
      · rw [hB1, ← heq]
      · intro k hk hk'
        interval_cases k <;> rfl
    by_cases hc : σ.choice G3Vertex.c1
        (g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_play3 5) = G3Vertex.y
    · exact g3_adam_three_memory_states_play3_not_wins
        (hwin g3_adam_three_memory_states_play3 g3_adam_three_memory_states_play3_is_play
          (g3_adam_three_memory_states_play3_consistent σ hc))
    · have hc' : σ.choice G3Vertex.c1
          (g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_play3 5) = G3Vertex.b4 := by
        rcases g3_adam_three_memory_states_edge_c1 _
          (σ.choice_edge G3Vertex.c1 _ rfl) with hy | hb
        · exact absurd hy hc
        · exact hb
      have hcB : σ.choice G3Vertex.c1
          (g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_playB 5) = G3Vertex.b4 := by
        rw [← hmem]; exact hc'
      exact g3_adam_three_memory_states_playB_not_wins
        (hwin g3_adam_three_memory_states_playB g3_adam_three_memory_states_playB_is_play
          (g3_adam_three_memory_states_playB_consistent σ hcB))
  have h23 : g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_play2 3 ≠
      g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_play3 3 := by
    intro heq
    have hC2 : g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_playC 3 =
        g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_play2 3 := by
      refine g3_adam_three_memory_states_mem_congr_upto σ g3_adam_three_memory_states_playC
        g3_adam_three_memory_states_play2 0 3 (by omega) rfl ?_
      intro k hk hk'
      interval_cases k <;> rfl
    have hmem : g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_play3 5 =
        g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_playC 5 := by
      refine g3_adam_three_memory_states_mem_congr_upto σ g3_adam_three_memory_states_play3
        g3_adam_three_memory_states_playC 3 5 (by omega) ?_ ?_
      · rw [hC2]; exact heq.symm
      · intro k hk hk'
        interval_cases k <;> rfl
    by_cases hc : σ.choice G3Vertex.c1
        (g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_play3 5) = G3Vertex.y
    · exact g3_adam_three_memory_states_play3_not_wins
        (hwin g3_adam_three_memory_states_play3 g3_adam_three_memory_states_play3_is_play
          (g3_adam_three_memory_states_play3_consistent σ hc))
    · have hc' : σ.choice G3Vertex.c1
          (g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_play3 5) = G3Vertex.b4 := by
        rcases g3_adam_three_memory_states_edge_c1 _
          (σ.choice_edge G3Vertex.c1 _ rfl) with hy | hb
        · exact absurd hy hc
        · exact hb
      have hcC : σ.choice G3Vertex.c1
          (g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_playC 5) = G3Vertex.b4 := by
        rw [← hmem]; exact hc'
      exact g3_adam_three_memory_states_playC_not_wins
        (hwin g3_adam_three_memory_states_playC g3_adam_three_memory_states_playC_is_play
          (g3_adam_three_memory_states_playC_consistent σ hcC))
  have h12 : g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_play1 3 ≠
      g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_play2 3 := by
    intro heq
    have hD1 : g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_playD 3 =
        g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_play1 3 := by
      refine g3_adam_three_memory_states_mem_congr_upto σ g3_adam_three_memory_states_playD
        g3_adam_three_memory_states_play1 0 3 (by omega) rfl ?_
      intro k hk hk'
      interval_cases k <;> rfl
    have hE2 : g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_playE 3 =
        g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_play2 3 := by
      refine g3_adam_three_memory_states_mem_congr_upto σ g3_adam_three_memory_states_playE
        g3_adam_three_memory_states_play2 0 3 (by omega) rfl ?_
      intro k hk hk'
      interval_cases k <;> rfl
    have hmem : g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_playD 7 =
        g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_playE 7 := by
      refine g3_adam_three_memory_states_mem_congr_upto σ g3_adam_three_memory_states_playD
        g3_adam_three_memory_states_playE 3 7 (by omega) ?_ ?_
      · rw [hD1, hE2]; exact heq
      · intro k hk hk'
        interval_cases k <;> rfl
    by_cases hc : σ.choice G3Vertex.c2
        (g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_playD 7) = G3Vertex.b2
    · exact g3_adam_three_memory_states_playD_not_wins
        (hwin g3_adam_three_memory_states_playD g3_adam_three_memory_states_playD_is_play
          (g3_adam_three_memory_states_playD_consistent σ hc))
    · have hc' : σ.choice G3Vertex.c2
          (g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_playD 7) = G3Vertex.b3 := by
        rcases g3_adam_three_memory_states_edge_c2 _
          (σ.choice_edge G3Vertex.c2 _ rfl) with h2 | h3
        · exact absurd h2 hc
        · exact h3
      have hcE : σ.choice G3Vertex.c2
          (g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_playE 7) = G3Vertex.b3 := by
        rw [← hmem]; exact hc'
      exact g3_adam_three_memory_states_playE_not_wins
        (hwin g3_adam_three_memory_states_playE g3_adam_three_memory_states_playE_is_play
          (g3_adam_three_memory_states_playE_consistent σ hcE))
  have hinj : Function.Injective
      (fun i : Fin 3 => ![(g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_play1 3),
        (g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_play2 3),
        (g3_adam_three_memory_states_mem_at σ g3_adam_three_memory_states_play3 3)] i) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have h := Fintype.card_le_of_injective _ hinj
  simpa using h

/-- Adam wins the acyclic generalized reachability game G3 with three memory states, and any winning Adam strategy with finite memory requires at least three states (Theorem 3.2). -/
theorem g3_adam_three_memory_states :
    let mem_at (M : Type) (σ : G3AdamStrategy M) (p : ℕ → G3Vertex) : ℕ → M :=
      Nat.rec σ.init (fun n q => σ.step q (p n) (p (n + 1)))
    let is_play (p : ℕ → G3Vertex) : Prop :=
      p 0 = G3Vertex.s ∧ ∀ n, g3_edge (p n) (p (n + 1)) = true
    let is_consistent (M : Type) (σ : G3AdamStrategy M) (p : ℕ → G3Vertex) : Prop :=
      ∀ n, g3_is_adam (p n) = true → p (n + 1) = σ.choice (p n) (mem_at M σ p n)
    let wins_play (p : ℕ → G3Vertex) : Prop :=
      ∃ j : Fin 5, ∀ n : ℕ, p n ∉ g3_target j
    let strategy_wins (M : Type) (σ : G3AdamStrategy M) : Prop :=
      ∀ p : ℕ → G3Vertex, is_play p → is_consistent M σ p → wins_play p
    (∃ (σ : G3AdamStrategy (Fin 3)), strategy_wins (Fin 3) σ) ∧
    (∀ (M : Type) [Fintype M] (σ : G3AdamStrategy M),
      strategy_wins M σ → 3 ≤ Fintype.card M) := by
  dsimp only
  constructor
  · exact ⟨g3_adam_three_memory_states_strategy, g3_adam_three_memory_states_upper⟩
  · intro M _ σ hwin
    exact g3_adam_three_memory_states_lower σ hwin
