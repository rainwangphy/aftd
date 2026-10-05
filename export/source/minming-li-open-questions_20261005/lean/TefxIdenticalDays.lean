import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 3

open Finset

-- KB declarations start

/-- Temporal fair division under the identical-days setting (arXiv 2607.17224, arXiv 2601.12835):
two agents, `T` rounds, and in every round one fresh copy of each of `m` good types arrives
(so all rounds carry identical sets of goods).  An allocation `σ` gives the copy of type `g`
arriving in round `s` to agent `σ s g`.  `tfx_bval v σ t i j` is agent `i`'s (additive) value
for the cumulative bundle of agent `j` after rounds `0, …, t`. -/
noncomputable def tfx_bval {T m : ℕ} (v : Fin 2 → Fin m → ℝ) (σ : Fin T → Fin m → Fin 2)
    (t : ℕ) (i j : Fin 2) : ℝ :=
  ∑ s : Fin T, ∑ g : Fin m, if s.val ≤ t ∧ σ s g = j then v i g else 0

/-- `α`-EFX of the cumulative allocation after round `t`: for all agents `i ≠ j` and every good
(copy of type `g` from round `s ≤ t`) in `j`'s bundle,
`v_i(A_i) ≥ α · v_i(A_j \ {that good})`. -/
def tfx_alphaEFXAt {T m : ℕ} (α : ℝ) (v : Fin 2 → Fin m → ℝ) (σ : Fin T → Fin m → Fin 2)
    (t : ℕ) : Prop :=
  ∀ i j : Fin 2, i ≠ j → ∀ (s : Fin T) (g : Fin m), s.val ≤ t → σ s g = j →
    α * (tfx_bval v σ t i j - v i g) ≤ tfx_bval v σ t i i

/-- `α`-TEFX: the cumulative allocation is `α`-EFX after every round. -/
def tfx_alphaTEFX {T m : ℕ} (α : ℝ) (v : Fin 2 → Fin m → ℝ) (σ : Fin T → Fin m → Fin 2) :
    Prop :=
  ∀ t : ℕ, t < T → tfx_alphaEFXAt α v σ t

/-- The identical valuation used in the counterexample: good types `z, a, b` worth `0, 1, x`. -/
noncomputable def tfx_val (x : ℝ) : Fin 2 → Fin 3 → ℝ := fun _ => ![0, 1, x]

/-- Round 1 of the counterexample: the agent receiving `b` must receive nothing else. -/
lemma tfx_round1 (α x : ℝ) (hα0 : 0 < α) (hx0 : 0 < x) (h1 : 2 < α * x)
    (h2 : 2 + x < 2 * (α * x)) (h3 : x < 2 * α + α * x)
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Fin 2)
    (d0 : tfx_alphaEFXAt α (tfx_val x) (![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]] : Fin 3 → Fin 3 → Fin 2) 0) :
    (a00 = 1 ∧ a01 = 1 ∧ a02 = 0) ∨ (a00 = 0 ∧ a01 = 0 ∧ a02 = 1) := by
  unfold tfx_alphaEFXAt at d0
  simp only [Fin.forall_fin_two, Fin.forall_fin_succ, Fin.forall_fin_one] at d0
  fin_cases a00 <;> fin_cases a01 <;> fin_cases a02 <;>
  first | (simp; done) | (exfalso; simp [tfx_bval, tfx_val, Fin.sum_univ_three] at d0 <;> linarith)

/-- Round 2 of the counterexample after round-1 allocation `1, 1, 0`. -/
lemma tfx_round2A (α x : ℝ) (hα0 : 0 < α) (hx0 : 0 < x) (h1 : 2 < α * x)
    (h2 : 2 + x < 2 * (α * x)) (h3 : x < 2 * α + α * x)
    (a10 a11 a12 a20 a21 a22 : Fin 2)
    (d1 : tfx_alphaEFXAt α (tfx_val x) (![![1, 1, 0], ![a10, a11, a12], ![a20, a21, a22]] : Fin 3 → Fin 3 → Fin 2) 1) :
    (a10 = 1 ∧ a11 = 0 ∧ a12 = 1) ∨ (a10 = 0 ∧ a11 = 0 ∧ a12 = 1) := by
  unfold tfx_alphaEFXAt at d1
  simp only [Fin.forall_fin_two, Fin.forall_fin_succ, Fin.forall_fin_one] at d1
  fin_cases a10 <;> fin_cases a11 <;> fin_cases a12 <;>
  first | (simp; done) | (exfalso; simp [tfx_bval, tfx_val, Fin.sum_univ_three] at d1 <;> linarith)

/-- Round 2 of the counterexample after round-1 allocation `0, 0, 1`. -/
lemma tfx_round2B (α x : ℝ) (hα0 : 0 < α) (hx0 : 0 < x) (h1 : 2 < α * x)
    (h2 : 2 + x < 2 * (α * x)) (h3 : x < 2 * α + α * x)
    (a10 a11 a12 a20 a21 a22 : Fin 2)
    (d1 : tfx_alphaEFXAt α (tfx_val x) (![![0, 0, 1], ![a10, a11, a12], ![a20, a21, a22]] : Fin 3 → Fin 3 → Fin 2) 1) :
    (a10 = 1 ∧ a11 = 1 ∧ a12 = 0) ∨ (a10 = 0 ∧ a11 = 1 ∧ a12 = 0) := by
  unfold tfx_alphaEFXAt at d1
  simp only [Fin.forall_fin_two, Fin.forall_fin_succ, Fin.forall_fin_one] at d1
  fin_cases a10 <;> fin_cases a11 <;> fin_cases a12 <;>
  first | (simp; done) | (exfalso; simp [tfx_bval, tfx_val, Fin.sum_univ_three] at d1 <;> linarith)

/-- Round 3 of the counterexample after rounds 1–2 allocations `1, 1, 0` and `1, 0, 1`: every
allocation of the third round violates `α`-EFX. -/
lemma tfx_round3_1 (α x : ℝ) (hα0 : 0 < α) (hx0 : 0 < x) (h1 : 2 < α * x)
    (h2 : 2 + x < 2 * (α * x)) (h3 : x < 2 * α + α * x)
    (a20 a21 a22 : Fin 2)
    (d2 : tfx_alphaEFXAt α (tfx_val x) (![![1, 1, 0], ![1, 0, 1], ![a20, a21, a22]] : Fin 3 → Fin 3 → Fin 2) 2) : False := by
  unfold tfx_alphaEFXAt at d2
  simp only [Fin.forall_fin_two, Fin.forall_fin_succ, Fin.forall_fin_one] at d2
  fin_cases a20 <;> fin_cases a21 <;> fin_cases a22 <;>
  (simp [tfx_bval, tfx_val, Fin.sum_univ_three] at d2 <;> linarith)

/-- Round 3 of the counterexample after rounds 1–2 allocations `1, 1, 0` and `0, 0, 1`: every
allocation of the third round violates `α`-EFX. -/
lemma tfx_round3_2 (α x : ℝ) (hα0 : 0 < α) (hx0 : 0 < x) (h1 : 2 < α * x)
    (h2 : 2 + x < 2 * (α * x)) (h3 : x < 2 * α + α * x)
    (a20 a21 a22 : Fin 2)
    (d2 : tfx_alphaEFXAt α (tfx_val x) (![![1, 1, 0], ![0, 0, 1], ![a20, a21, a22]] : Fin 3 → Fin 3 → Fin 2) 2) : False := by
  unfold tfx_alphaEFXAt at d2
  simp only [Fin.forall_fin_two, Fin.forall_fin_succ, Fin.forall_fin_one] at d2
  fin_cases a20 <;> fin_cases a21 <;> fin_cases a22 <;>
  (simp [tfx_bval, tfx_val, Fin.sum_univ_three] at d2 <;> linarith)

/-- Round 3 of the counterexample after rounds 1–2 allocations `0, 0, 1` and `1, 1, 0`: every
allocation of the third round violates `α`-EFX. -/
lemma tfx_round3_3 (α x : ℝ) (hα0 : 0 < α) (hx0 : 0 < x) (h1 : 2 < α * x)
    (h2 : 2 + x < 2 * (α * x)) (h3 : x < 2 * α + α * x)
    (a20 a21 a22 : Fin 2)
    (d2 : tfx_alphaEFXAt α (tfx_val x) (![![0, 0, 1], ![1, 1, 0], ![a20, a21, a22]] : Fin 3 → Fin 3 → Fin 2) 2) : False := by
  unfold tfx_alphaEFXAt at d2
  simp only [Fin.forall_fin_two, Fin.forall_fin_succ, Fin.forall_fin_one] at d2
  fin_cases a20 <;> fin_cases a21 <;> fin_cases a22 <;>
  (simp [tfx_bval, tfx_val, Fin.sum_univ_three] at d2 <;> linarith)

/-- Round 3 of the counterexample after rounds 1–2 allocations `0, 0, 1` and `0, 1, 0`: every
allocation of the third round violates `α`-EFX. -/
lemma tfx_round3_4 (α x : ℝ) (hα0 : 0 < α) (hx0 : 0 < x) (h1 : 2 < α * x)
    (h2 : 2 + x < 2 * (α * x)) (h3 : x < 2 * α + α * x)
    (a20 a21 a22 : Fin 2)
    (d2 : tfx_alphaEFXAt α (tfx_val x) (![![0, 0, 1], ![0, 1, 0], ![a20, a21, a22]] : Fin 3 → Fin 3 → Fin 2) 2) : False := by
  unfold tfx_alphaEFXAt at d2
  simp only [Fin.forall_fin_two, Fin.forall_fin_succ, Fin.forall_fin_one] at d2
  fin_cases a20 <;> fin_cases a21 <;> fin_cases a22 <;>
  (simp [tfx_bval, tfx_val, Fin.sum_univ_three] at d2 <;> linarith)

/-- Core case analysis: with three rounds of the goods `{z, a, b}` (values `0, 1, x`), no
allocation (given by its nine entries) is `α`-TEFX as soon as `α x > 2`, `2αx > x + 2` and
`α(x + 2) > x`. -/
theorem tfx_core (α x : ℝ) (hα0 : 0 < α) (hx0 : 0 < x) (h1 : 2 < α * x)
    (h2 : 2 + x < 2 * (α * x)) (h3 : x < 2 * α + α * x)
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Fin 2)
    (h : tfx_alphaTEFX α (tfx_val x) (![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]] : Fin 3 → Fin 3 → Fin 2)) :
    False := by
  have d0 := h 0 (by norm_num)
  have d1 := h 1 (by norm_num)
  have d2 := h 2 (by norm_num)
  rcases tfx_round1 α x hα0 hx0 h1 h2 h3 _ _ _ _ _ _ _ _ _ d0 with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rcases tfx_round2A α x hα0 hx0 h1 h2 h3 _ _ _ _ _ _ d1 with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact tfx_round3_1 α x hα0 hx0 h1 h2 h3 _ _ _ d2
    · exact tfx_round3_2 α x hα0 hx0 h1 h2 h3 _ _ _ d2
  · rcases tfx_round2B α x hα0 hx0 h1 h2 h3 _ _ _ _ _ _ d1 with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact tfx_round3_3 α x hα0 hx0 h1 h2 h3 _ _ _ d2
    · exact tfx_round3_4 α x hα0 hx0 h1 h2 h3 _ _ _ d2

/-- For the explicit instance with values `0, 1, x` and three identical rounds, no allocation
is `α`-TEFX whenever `α x > 2`, `2αx > x + 2` and `α(x + 2) > x`. -/
theorem tfx_no_alphaTEFX (α x : ℝ) (hα0 : 0 < α) (hx0 : 0 < x) (h1 : 2 < α * x)
    (h2 : 2 + x < 2 * (α * x)) (h3 : x < 2 * α + α * x) (σ : Fin 3 → Fin 3 → Fin 2) :
    ¬ tfx_alphaTEFX α (tfx_val x) σ := by
  intro h
  have hσ : σ = ![![σ 0 0, σ 0 1, σ 0 2], ![σ 1 0, σ 1 1, σ 1 2], ![σ 2 0, σ 2 1, σ 2 2]] := by
    funext s g
    fin_cases s <;> fin_cases g <;> rfl
  rw [hσ] at h
  exact tfx_core α x hα0 hx0 h1 h2 h3 _ _ _ _ _ _ _ _ _ h

/-- **Identical days, two agents: no `α`-TEFX guarantee beyond `1/√2`.**
For every `α > √2/2` there is an identical-days instance with two agents having identical
non-negative additive valuations (three goods per round, worth `0`, `1` and `2 + 2√2`, over three
rounds) that admits no `α`-TEFX allocation.  Hence the best approximation ratio for TEFX under
identical days with two agents (open question of arXiv 2607.17224, Section 7; the paper proves
`1/2` is achievable) is at most `1/√2`. -/
theorem tfx_identical_days_upper_bound (α : ℝ) (hα : Real.sqrt 2 / 2 < α) :
    ∃ v : Fin 2 → Fin 3 → ℝ, (∀ i g, 0 ≤ v i g) ∧ (∀ i, v i = v 0) ∧
      ∀ σ : Fin 3 → Fin 3 → Fin 2, ¬ tfx_alphaTEFX α v σ := by
  set s := Real.sqrt 2 with hs
  have hs0 : 0 < s := by positivity
  have hs2 : s * s = 2 := Real.mul_self_sqrt (by norm_num)
  have hα0 : 0 < α := lt_trans (by positivity) hα
  refine ⟨tfx_val (2 + 2 * s), ?_, fun _ => rfl, ?_⟩
  · intro i g
    fin_cases g <;> simp [tfx_val] <;> positivity
  · intro σ
    apply tfx_no_alphaTEFX α (2 + 2 * s) hα0 (by positivity)
    · nlinarith [mul_pos (sub_pos.mpr hα) (by positivity : (0:ℝ) < 2 + 2 * s)]
    · nlinarith [mul_pos (sub_pos.mpr hα) (by positivity : (0:ℝ) < 4 + 4 * s)]
    · nlinarith [mul_pos (sub_pos.mpr hα) (by positivity : (0:ℝ) < 4 + 2 * s)]

#print axioms tfx_identical_days_upper_bound
#print axioms tfx_no_alphaTEFX
