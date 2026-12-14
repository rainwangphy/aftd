import AFTD.Prelude

/-!
# cyclic_hanoi_color_shift_invariance

Topic: combinatorial_games   Node: 93c501e99030

Provenance: formalization of a published result. Source: arXiv:2612.09902 Lemma 2.10

Let $n \geq 1$, let $c, c' \in \mathbb{Z}_3$, let $p_s, p_t \in \mathrm{Fin}(3)$ be distinct pegs ($p_s \ne p_t$), and let $\gamma = (\gamma_s, \gamma_a, \gamma_t) \in (\mathbb{Z}_3 \cup \{\mathtt{N}\})^3$ be endpoint-compatible with $(c, c')$ (that is, $\gamma_s \in \{\mathtt{N}, c\}$ and $\gamma_t \in \{\mathtt{N}, c'\}$). In the cyclic-colors Tower of Hanoi on 3 pegs where each move increments disk color by 1 modulo 3 and respects disk size, monochromatic peg stacking, and empty-peg constraints, define $\phi_c(a) = a - c \pmod 3$ for $a \in \mathbb{Z}_3$ and $\phi_c(\mathtt{N}) = \mathtt{N}$, and let $\delta_c(\gamma) = (\phi_c(\gamma_s), \phi_c(\gamma_a), \phi_c(\gamma_t))$. Then a state sequence $S$ is a legal solution sequence for the $(n, \gamma, p_s, p_t, c, c')$-problem if and only if the color-shifted sequence $S.\mathrm{map}(\mathrm{shift}_c)$ (subtracting $c$ modulo 3 from each disk color) is a legal solution sequence for the $(n, \delta_c(\gamma), p_s, p_t, 0, c' - c)$-problem, and the optimal solution costs in $\mathbb{N}_\infty$ satisfy $C_\gamma(n, p_s, p_t, c, c') = C_{\delta_c(\gamma)}(n, p_s, p_t, 0, c' - c)$.
-/

/-- Color shift invariance of legal solution sequences and optimal costs in the Cyclic-Colors Tower of Hanoi. -/
theorem cyclic_hanoi_color_shift_invariance (n : ℕ) (hn : 1 ≤ n) (c c' : ZMod 3)
    (p_s p_t : Fin 3) (hp : p_s ≠ p_t)
    (γ : Option (ZMod 3) × Option (ZMod 3) × Option (ZMod 3))
    (hγ : (γ.1 = none ∨ γ.1 = some c) ∧ (γ.2.2 = none ∨ γ.2.2 = some c')) :
    let phi (x : Option (ZMod 3)) : Option (ZMod 3) := x.map (· - c)
    let delta : Option (ZMod 3) × Option (ZMod 3) × Option (ZMod 3) :=
      (phi γ.1, phi γ.2.1, phi γ.2.2)
    let peg_constraint (pat : Option (ZMod 3) × Option (ZMod 3) × Option (ZMod 3)) (p : Fin 3) : Option (ZMod 3) :=
      if p = p_s then pat.1 else if p = p_t then pat.2.2 else pat.2.1
    let step (pat : Option (ZMod 3) × Option (ZMod 3) × Option (ZMod 3)) (s s' : Fin n → ZMod 3 × Fin 3) : Prop :=
      ∃ (d : Fin n) (p' : Fin 3),
        p' ≠ (s d).2 ∧
        (∀ i, (s i).2 = (s d).2 → d ≤ i) ∧
        (∀ i, (s i).2 = p' → d < i) ∧
        (∀ i, (s i).2 = p' → (s' d).1 = (s i).1) ∧
        ((∀ i, (s i).2 ≠ p') → ∀ k, peg_constraint pat p' = some k → (s' d).1 = k) ∧
        (s' d).2 = p' ∧
        (s' d).1 = (s d).1 + 1 ∧
        (∀ i, i ≠ d → s' i = s i)
    let is_sol (pat : Option (ZMod 3) × Option (ZMod 3) × Option (ZMod 3)) (c_init c_goal : ZMod 3) (S : List (Fin n → ZMod 3 × Fin 3)) : Prop :=
      S.head? = some (fun _ => (c_init, p_s)) ∧
      S.getLast? = some (fun _ => (c_goal, p_t)) ∧
      S.IsChain (step pat)
    let shift (s : Fin n → ZMod 3 × Fin 3) : Fin n → ZMod 3 × Fin 3 :=
      fun d => ((s d).1 - c, (s d).2)
    let opt_cost (pat : Option (ZMod 3) × Option (ZMod 3) × Option (ZMod 3)) (c_init c_goal : ZMod 3) : ℕ∞ :=
      sInf { (S.length - 1 : ℕ∞) | (S : List (Fin n → ZMod 3 × Fin 3)) (_ : is_sol pat c_init c_goal S) }
    (∀ S : List (Fin n → ZMod 3 × Fin 3),
      is_sol γ c c' S ↔ is_sol delta 0 (c' - c) (S.map shift)) ∧
    opt_cost γ c c' = opt_cost delta 0 (c' - c) := by
  intro phi delta peg_constraint step is_sol shift opt_cost
  let shift_inv : (Fin n → ZMod 3 × Fin 3) → (Fin n → ZMod 3 × Fin 3) :=
    fun s d => ((s d).1 + c, (s d).2)
  have h_shift_inv : ∀ s, shift (shift_inv s) = s := by
    intro s; funext d; dsimp [shift, shift_inv]; ext <;> [ring; rfl]
  have h_inv_shift : ∀ s, shift_inv (shift s) = s := by
    intro s; funext d; dsimp [shift, shift_inv]; ext <;> [ring; rfl]
  have h_peg : ∀ p', peg_constraint delta p' = (peg_constraint γ p').map (· - c) := by
    intro p'
    dsimp [peg_constraint, delta, phi]
    split_ifs <;> rfl
  have h_step : ∀ s s', step γ s s' ↔ step delta (shift s) (shift s') := by
    intro s s'
    constructor
    · rintro ⟨d, p', h1, h2, h3, h4, h5, h6, h7, h8⟩
      refine ⟨d, p', h1, h2, h3, ?_, ?_, h6, ?_, ?_⟩
      · intro i hi
        have := h4 i hi
        dsimp [shift]
        rw [this]
      · intro hi k hk
        rw [h_peg, Option.map_eq_some_iff] at hk
        rcases hk with ⟨k₀, hk₀, rfl⟩
        have := h5 hi k₀ hk₀
        dsimp [shift]
        rw [this]
      · dsimp [shift]
        rw [h7]
        ring
      · intro i hi
        have := h8 i hi
        dsimp [shift]
        rw [this]
    · rintro ⟨d, p', h1, h2, h3, h4, h5, h6, h7, h8⟩
      refine ⟨d, p', h1, h2, h3, ?_, ?_, h6, ?_, ?_⟩
      · intro i hi
        have h4' := h4 i hi
        dsimp [shift] at h4'
        exact sub_left_inj.mp h4'
      · intro hi k hk
        have hk' : peg_constraint delta p' = some (k - c) := by
          rw [h_peg, Option.map_eq_some_iff]
          exact ⟨k, hk, rfl⟩
        have h5' := h5 hi (k - c) hk'
        dsimp [shift] at h5'
        exact sub_left_inj.mp h5'
      · dsimp [shift] at h7
        apply sub_left_inj.mp
        rw [h7]
        ring
      · intro i hi
        have h8' := h8 i hi
        dsimp [shift] at h8'
        have h8'1 : (s' i).1 - c = (s i).1 - c := by simpa using congr_arg Prod.fst h8'
        have h8'2 : (s' i).2 = (s i).2 := by simpa using congr_arg Prod.snd h8'
        exact Prod.ext (sub_left_inj.mp h8'1) h8'2
  have h_sol : ∀ S : List (Fin n → ZMod 3 × Fin 3),
      is_sol γ c c' S ↔ is_sol delta 0 (c' - c) (S.map shift) := by
    intro S
    dsimp [is_sol]
    have h_head : (S.map shift).head? = some (fun _ => (0, p_s)) ↔ S.head? = some (fun _ => (c, p_s)) := by
      rw [List.head?_map, Option.map_eq_some_iff]
      constructor
      · rintro ⟨s, hs, hs_eq⟩
        have hs_val : s = fun _ => (c, p_s) := by
          rw [← h_inv_shift s, hs_eq]
          funext d
          dsimp [shift_inv]
          ext <;> [ring; rfl]
        rw [hs, hs_val]
      · intro hs
        have h_shift_init : shift (fun _ => (c, p_s)) = fun _ => (0, p_s) := by
          funext d; dsimp [shift]; ext <;> [ring; rfl]
        exact ⟨_, hs, h_shift_init⟩
    have h_last : (S.map shift).getLast? = some (fun _ => (c' - c, p_t)) ↔ S.getLast? = some (fun _ => (c', p_t)) := by
      rw [List.getLast?_map, Option.map_eq_some_iff]
      constructor
      · rintro ⟨s, hs, hs_eq⟩
        have hs_val : s = fun _ => (c', p_t) := by
          rw [← h_inv_shift s, hs_eq]
          funext d
          dsimp [shift_inv]
          ext <;> [ring; rfl]
        rw [hs, hs_val]
      · intro hs
        refine ⟨_, hs, ?_⟩
        funext d
        rfl
    have h_chain : (S.map shift).IsChain (step delta) ↔ S.IsChain (step γ) := by
      rw [List.isChain_map]
      constructor
      · exact List.IsChain.imp (fun a b hab => (h_step a b).mpr hab)
      · exact List.IsChain.imp (fun a b hab => (h_step a b).mp hab)
    rw [h_head, h_last, h_chain]
  constructor
  · exact h_sol
  · dsimp [opt_cost]
    have h_set : { (S.length - 1 : ℕ∞) | (S : List (Fin n → ZMod 3 × Fin 3)) (_ : is_sol γ c c' S) } =
        { (S.length - 1 : ℕ∞) | (S : List (Fin n → ZMod 3 × Fin 3)) (_ : is_sol delta 0 (c' - c) S) } := by
      ext x
      constructor
      · rintro ⟨S, hS, rfl⟩
        refine ⟨S.map shift, (h_sol S).mp hS, ?_⟩
        rw [List.length_map]
      · rintro ⟨S', hS', rfl⟩
        refine ⟨S'.map shift_inv, ?_, ?_⟩
        · rw [h_sol]
          have h_map : (S'.map shift_inv).map shift = S' := by
            rw [List.map_map]
            have : shift ∘ shift_inv = id := by funext s; exact h_shift_inv s
            rw [this, List.map_id]
          rw [h_map]
          exact hS'
        · rw [List.length_map]
    rw [h_set]
