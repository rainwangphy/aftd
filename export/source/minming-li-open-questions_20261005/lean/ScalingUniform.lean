import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 3

open Finset

-- KB declarations start

/-- Facility location with scaling effects (arXiv 2402.18908): an agent located at `x`
incurs cost `q y * |x - y|` when the facility is placed at `y`, where `q` is the
(public) scaling function. -/
noncomputable def fse_cost (q : ℝ → ℝ) (y x : ℝ) : ℝ := q y * |x - y|

/-- A location profile of `n` agents lies in the domain `[0,1]`. -/
def fse_InDomain {n : ℕ} (x : Fin n → ℝ) : Prop := ∀ i, x i ∈ Set.Icc (0 : ℝ) 1

/-- A scaling function in the sense of arXiv 2402.18908: continuous and positive on `[0,1]`. -/
def fse_IsScaling (q : ℝ → ℝ) : Prop :=
  ContinuousOn q (Set.Icc 0 1) ∧ ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < q y

/-- A deterministic mechanism maps every profile in `[0,1]^n` to a facility location in `[0,1]`. -/
def fse_MapsToDomain {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x : Fin n → ℝ, fse_InDomain x → f x ∈ Set.Icc (0 : ℝ) 1

/-- Strategyproofness for the scaling function `q`: no agent can lower her scaled cost by
misreporting her location (any misreport in `[0,1]`). -/
def fse_SP {n : ℕ} (q : ℝ → ℝ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x : Fin n → ℝ, fse_InDomain x → ∀ i : Fin n, ∀ x' : ℝ, x' ∈ Set.Icc (0 : ℝ) 1 →
    fse_cost q (f x) (x i) ≤ fse_cost q (f (Function.update x i x')) (x i)

/-- Surjectivity (onto `[0,1]`). -/
def fse_Surjective {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ y ∈ Set.Icc (0 : ℝ) 1, ∃ x : Fin n → ℝ, fse_InDomain x ∧ f x = y

/-- Anonymity: permuting the agents' labels does not change the outcome. -/
def fse_Anonymous {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), f (x ∘ σ) = f x

/-- `f` is a dictatorship: some fixed agent always gets her own location. -/
def fse_Dictatorship {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ i : Fin n, ∀ x : Fin n → ℝ, fse_InDomain x → f x = x i

/-- The (weak) single-peakedness of the preference of an agent at `x` under scaling `q`:
the cost does not decrease when the facility moves away from `x` on either side. -/
def fse_SinglePeaked (q : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ y y' : ℝ, y ∈ Set.Icc (0 : ℝ) 1 → y' ∈ Set.Icc (0 : ℝ) 1 →
    ((x ≤ y ∧ y ≤ y') ∨ (y' ≤ y ∧ y ≤ x)) → fse_cost q y x ≤ fse_cost q y' x

/-- The leftmost mechanism: place the facility at the leftmost reported location. -/
noncomputable def fse_leftmost {n : ℕ} [NeZero n] (x : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty x

/-- The linear scaling function `q(y) = 1 - 9y/10`. -/
noncomputable def fse_q0 (y : ℝ) : ℝ := 1 - 9 / 10 * y

/-- The leftmost location is at most every agent's location. -/
lemma fse_leftmost_le {n : ℕ} [NeZero n] (x : Fin n → ℝ) (i : Fin n) :
    fse_leftmost x ≤ x i :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- The leftmost location is attained by some agent. -/
lemma fse_leftmost_attained {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    ∃ j : Fin n, fse_leftmost x = x j := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin n)) x
  exact ⟨j, hj⟩

/-- The leftmost mechanism maps `[0,1]^n` into `[0,1]`. -/
lemma fse_leftmost_mapsTo {n : ℕ} [NeZero n] : fse_MapsToDomain (fse_leftmost (n := n)) := by
  intro x hx
  obtain ⟨j, hj⟩ := fse_leftmost_attained x
  rw [hj]; exact hx j

/-- Key lemma: for every scaling function that is non-negative and non-increasing on `[0,1]`,
the leftmost mechanism is strategyproof. -/
theorem fse_leftmost_SP_of_antitone {n : ℕ} [NeZero n] (q : ℝ → ℝ)
    (hq : AntitoneOn q (Set.Icc 0 1)) (hpos : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q y) :
    fse_SP q (fse_leftmost (n := n)) := by
  intro x hx i x' hx'
  have hdom' : fse_InDomain (Function.update x i x') := by
    intro k
    by_cases hk : k = i
    · subst hk; simp [hx']
    · simp [Function.update_of_ne hk, hx k]
  set m := fse_leftmost x with hm
  set m' := fse_leftmost (Function.update x i x') with hm'
  have hmI : m ∈ Set.Icc (0 : ℝ) 1 := fse_leftmost_mapsTo x hx
  have hm'I : m' ∈ Set.Icc (0 : ℝ) 1 := fse_leftmost_mapsTo _ hdom'
  have hle : m ≤ x i := fse_leftmost_le x i
  by_cases hmi : m = x i
  · -- the facility is already at the agent's location: cost zero
    have h0 : fse_cost q m (x i) = 0 := by simp [fse_cost, hmi]
    rw [h0]
    exact mul_nonneg (hpos _ hm'I) (abs_nonneg _)
  · -- the leftmost agent is someone else, so a misreport can only move the facility left
    obtain ⟨j, hj⟩ := fse_leftmost_attained x
    have hji : j ≠ i := by
      intro h; subst h; exact hmi hj
    have hm'm : m' ≤ m := by
      have := fse_leftmost_le (Function.update x i x') j
      rw [Function.update_of_ne hji] at this
      show fse_leftmost (Function.update x i x') ≤ fse_leftmost x
      rw [hj]; exact this
    have hlt : m < x i := lt_of_le_of_ne hle hmi
    have hq' : q m ≤ q m' := hq hm'I hmI hm'm
    have h1 : |x i - m| = x i - m := abs_of_pos (by linarith)
    have h2 : |x i - m'| = x i - m' := abs_of_pos (by linarith)
    simp only [fse_cost]
    rw [h1, h2]
    exact mul_le_mul hq' (by linarith) (by linarith) (hpos _ hm'I)

/-- `q0(y) = 1 - 9y/10` is a scaling function (continuous and positive on `[0,1]`). -/
lemma fse_q0_isScaling : fse_IsScaling fse_q0 := by
  refine ⟨?_, ?_⟩
  · unfold fse_q0; fun_prop
  · intro y hy; unfold fse_q0; nlinarith [hy.1, hy.2]

/-- `q0` is non-increasing on `[0,1]`. -/
lemma fse_q0_antitone : AntitoneOn fse_q0 (Set.Icc 0 1) := by
  intro a _ b _ hab; unfold fse_q0; nlinarith

/-- Under `q0`, the preference of the agent located at `0` is not single-peaked:
the facility at `1/2` costs her `11/40`, but the farther location `1` costs only `1/10`. -/
theorem fse_q0_not_singlePeaked : ¬ fse_SinglePeaked fse_q0 0 := by
  intro h
  have := h (1 / 2) 1 (by norm_num) (by norm_num) (Or.inl ⟨by norm_num, by norm_num⟩)
  simp only [fse_cost, fse_q0] at this
  norm_num [abs_of_neg] at this

/-- The leftmost mechanism is surjective onto `[0,1]` (unanimous profiles). -/
lemma fse_leftmost_surjective {n : ℕ} [NeZero n] : fse_Surjective (fse_leftmost (n := n)) := by
  intro y hy
  refine ⟨fun _ => y, fun _ => hy, ?_⟩
  obtain ⟨j, hj⟩ := fse_leftmost_attained (fun _ : Fin n => y)
  exact hj

/-- The leftmost mechanism is anonymous. -/
lemma fse_leftmost_anonymous {n : ℕ} [NeZero n] : fse_Anonymous (fse_leftmost (n := n)) := by
  intro σ x
  apply le_antisymm
  · obtain ⟨j, hj⟩ := fse_leftmost_attained x
    rw [hj]
    have := fse_leftmost_le (x ∘ σ) (σ.symm j)
    simpa using this
  · obtain ⟨j, hj⟩ := fse_leftmost_attained (x ∘ σ)
    rw [hj]
    exact fse_leftmost_le x (σ j)

/-- With at least two agents the leftmost mechanism is not a dictatorship. -/
lemma fse_leftmost_not_dictatorship {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ¬ fse_Dictatorship (fse_leftmost (n := n)) := by
  rintro ⟨i, hi⟩
  -- another agent `j ≠ i`
  obtain ⟨j, hji⟩ : ∃ j : Fin n, j ≠ i := by
    by_cases h : i.val = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro hc; rw [← hc] at h; simp at h
    · refine ⟨⟨0, by omega⟩, ?_⟩
      intro hc; rw [← hc] at h; simp at h
  let x : Fin n → ℝ := fun k => if k = i then 1 else 0
  have hx : fse_InDomain x := by
    intro k; by_cases hk : k = i <;> simp [x, hk]
  have h1 := hi x hx
  have h2 := fse_leftmost_le x j
  simp only [x, if_neg hji, if_pos rfl] at h1 h2
  linarith

/-- **Refutation of the dictatorship conjecture of arXiv 2402.18908 (Section 8).**
For every number `n ≥ 2` of agents there is a scaling function (namely `q(y) = 1 - 9y/10`)
under which some agent's preference is not single-peaked, and yet there is a deterministic
mechanism into `[0,1]` that is strategyproof, surjective and anonymous but is not a
dictatorship (the leftmost mechanism). -/
theorem fse_dictatorship_conjecture_false (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ∃ q : ℝ → ℝ, fse_IsScaling q ∧ (∃ x ∈ Set.Icc (0 : ℝ) 1, ¬ fse_SinglePeaked q x) ∧
      ∃ f : (Fin n → ℝ) → ℝ, fse_MapsToDomain f ∧ fse_SP q f ∧ fse_Surjective f ∧
        fse_Anonymous f ∧ ¬ fse_Dictatorship f :=
  ⟨fse_q0, fse_q0_isScaling, ⟨0, by norm_num, fse_q0_not_singlePeaked⟩,
    fse_leftmost, fse_leftmost_mapsTo,
    fse_leftmost_SP_of_antitone fse_q0 fse_q0_antitone
      (fun y hy => le_of_lt (fse_q0_isScaling.2 y hy)),
    fse_leftmost_surjective, fse_leftmost_anonymous, fse_leftmost_not_dictatorship hn⟩


/-- A scaling-oblivious mechanism is strategyproof for *every* scaling function: the mechanism
does not know `q`, and no agent can gain under any continuous positive `q`. -/
def fse_SPAll {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ q : ℝ → ℝ, fse_IsScaling q → fse_SP q f

/-- Key consequence of strategyproofness for all scaling functions: a unilateral deviation can
change the outcome only if the outcome was at the deviator's own location. -/
lemma fse_lemmaC {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hSP : fse_SPAll f)
    (x : Fin n → ℝ) (hx : fse_InDomain x) (i : Fin n) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    f x = x i ∨ f (Function.update x i t) = f x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  set y := f x with hy
  set y' := f (Function.update x i t) with hy'
  have hyy : 0 < |y - y'| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm h2))
  have hxy : 0 < |x i - y| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm h1))
  have hden : 0 < |x i - y'| + 1 := by positivity
  set δ := |y - y'| * |x i - y| / (|x i - y'| + 1) with hδ
  have hδpos : 0 < δ := div_pos (mul_pos hyy hxy) hden
  have hδeq : δ * (|x i - y'| + 1) = |y - y'| * |x i - y| := by
    rw [hδ]; field_simp
  let q : ℝ → ℝ := fun z => |z - y'| + δ
  have hq : fse_IsScaling q := by
    refine ⟨?_, ?_⟩
    · exact (Continuous.continuousOn (by fun_prop))
    · intro z _; positivity
  have := hSP q hq x hx i t ht
  simp only [fse_cost, q] at this
  rw [← hy, ← hy', sub_self, abs_zero, zero_add] at this
  nlinarith [abs_nonneg (x i - y'), abs_nonneg (y - y')]

/-- Profiles obtained from `c` by replacing the first `k` coordinates with those of `z`. -/
def fse_mix {n : ℕ} (c z : Fin n → ℝ) (k : ℕ) : Fin n → ℝ := fun j => if j.val < k then z j else c j

/-- Path lemma: if the outcome at `c` is `v`, and every coordinate in which `z` differs from `c`
has `c`-value different from `v`, then the outcome at `z` is also `v`. -/
lemma fse_path {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hSP : fse_SPAll f)
    (c z : Fin n → ℝ) (hc : fse_InDomain c) (hz : fse_InDomain z) (v : ℝ) (hv : f c = v)
    (hdiff : ∀ j, c j ≠ z j → c j ≠ v) : f z = v := by
  have hmixD : ∀ k, fse_InDomain (fse_mix c z k) := by
    intro k j; unfold fse_mix; split_ifs
    · exact hz j
    · exact hc j
  have key : ∀ k : ℕ, k ≤ n → f (fse_mix c z k) = v := by
    intro k
    induction k with
    | zero =>
      intro _
      have : fse_mix c z 0 = c := by funext j; simp [fse_mix]
      rw [this]; exact hv
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      set jk : Fin n := ⟨k, by omega⟩ with hjk
      have hupd : fse_mix c z (k + 1) = Function.update (fse_mix c z k) jk (z jk) := by
        funext j
        by_cases hj : j = jk
        · rw [hj, Function.update_self]; simp [fse_mix, hjk]
        · rw [Function.update_of_ne hj]
          have hne : j.val ≠ k := fun h => hj (Fin.ext (by simp [hjk, h]))
          simp only [fse_mix]
          by_cases hlt : j.val < k
          · simp [hlt, show j.val < k + 1 by omega]
          · simp [hlt, show ¬ j.val < k + 1 by omega]
      have hval : fse_mix c z k jk = c jk := by simp [fse_mix, hjk]
      by_cases hcz : c jk = z jk
      · have : fse_mix c z (k + 1) = fse_mix c z k := by
          rw [hupd, ← hcz, ← hval, Function.update_eq_self]
        rw [this]; exact ih'
      · have hne : f (fse_mix c z k) ≠ fse_mix c z k jk := by
          rw [ih', hval]; exact fun h => hdiff jk hcz h.symm
        rcases fse_lemmaC f hSP _ (hmixD k) jk (z jk) (hz jk) with h | h
        · exact absurd h hne
        · rw [hupd, h, ih']
  have hfin : fse_mix c z n = z := by
    funext j; simp [fse_mix, j.isLt]
  rw [← hfin]; exact key n le_rfl

/-- Some point of `[0,1]` avoids any given finite set. -/
lemma fse_exists_avoid (S : Set ℝ) (hS : S.Finite) : ∃ e ∈ Set.Icc (0 : ℝ) 1, e ∉ S := by
  obtain ⟨e, he1, he2⟩ := ((Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).sdiff hS).nonempty
  exact ⟨e, he1, he2⟩

/-- A surjective mechanism that is strategyproof for all scaling functions always outputs some
agent's reported location. -/
lemma fse_mem_range {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hSP : fse_SPAll f) (hsurj : fse_Surjective f)
    (x : Fin n → ℝ) (hx : fse_InDomain x) : ∃ i, f x = x i := by
  by_contra hcon
  push Not at hcon
  set c := f x with hcdef
  obtain ⟨d, hd, hdc⟩ := fse_exists_avoid {c} (Set.finite_singleton c)
  obtain ⟨e, he, hecd⟩ := fse_exists_avoid {c, d} (Set.toFinite _)
  simp only [Set.mem_singleton_iff] at hdc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hecd
  obtain ⟨w, hw, hfw⟩ := hsurj d hd
  let w' : Fin n → ℝ := fun i => if w i = c then e else w i
  have hw' : fse_InDomain w' := by
    intro i; simp only [w']; split_ifs
    · exact he
    · exact hw i
  have h1 : f w' = d := by
    apply fse_path f hSP w w' hw hw' d hfw
    intro j hj
    simp only [w'] at hj
    split_ifs at hj with hjc
    · rw [hjc]; exact fun h => hdc h.symm
    · exact absurd rfl hj
  have h2 : f w' = c := by
    apply fse_path f hSP x w' hx hw' c rfl
    intro j _ h
    exact hcon j h.symm
  exact hdc (h1.symm.trans h2)

/-- Moving the coordinate of agent `i` when `i`'s location is not shared and the outcome is
at `i`'s location: the outcome follows agent `i`. -/
lemma fse_follow {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hSP : fse_SPAll f) (hsurj : fse_Surjective f)
    (c : Fin n → ℝ) (hc : fse_InDomain c) (i : Fin n) (hfc : f c = c i)
    (huniq : ∀ k, k ≠ i → c k ≠ c i) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    f (Function.update c i t) = t := by
  have hc' : fse_InDomain (Function.update c i t) := by
    intro k
    by_cases hk : k = i
    · subst hk; simp [ht]
    · simp [Function.update_of_ne hk, hc k]
  by_contra hne
  obtain ⟨k, hk⟩ := fse_mem_range f hSP hsurj _ hc'
  have hki : k ≠ i := by
    intro h; subst h; simp at hk; exact hne hk
  rcases fse_lemmaC f hSP _ hc' i (c i) (hc i) with h | h
  · simp at h; exact hne h
  · rw [Function.update_idem, Function.update_eq_self] at h
    rw [Function.update_of_ne hki] at hk
    exact huniq k hki (by rw [← hk, ← h, hfc])

/-- **The dictatorship conjecture holds for scaling-oblivious mechanisms.**
If a mechanism into `[0,1]` does not depend on the scaling function and is strategyproof for every
continuous positive scaling function, and it is surjective onto `[0,1]`, then it is a dictatorship. -/
theorem fse_scaling_oblivious_dictatorship {n : ℕ} [NeZero n] (f : (Fin n → ℝ) → ℝ)
    (hSP : fse_SPAll f) (hsurj : fse_Surjective f) : fse_Dictatorship f := by
  -- a profile with distinct coordinates
  let p0 : Fin n → ℝ := fun i => (i.val : ℝ) / n
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hp0 : fse_InDomain p0 := by
    intro i
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hn]; exact_mod_cast i.isLt.le
  have hp0inj : ∀ a b : Fin n, p0 a = p0 b → a = b := by
    intro a b h
    simp only [p0] at h
    rw [div_left_inj' hn.ne'] at h
    exact Fin.ext (by exact_mod_cast h)
  obtain ⟨istar, hstar⟩ := fse_mem_range f hSP hsurj p0 hp0
  refine ⟨istar, fun x hx => ?_⟩
  obtain ⟨t0, ht0, ht0n⟩ := fse_exists_avoid (Set.range x ∪ Set.range p0)
    ((Set.finite_range x).union (Set.finite_range p0))
  simp only [Set.mem_union, Set.mem_range, not_or, not_exists] at ht0n
  obtain ⟨hx0, hp00⟩ := ht0n
  -- step a: move agent istar to t0 in p0
  have ha : f (Function.update p0 istar t0) = t0 :=
    fse_follow f hSP hsurj p0 hp0 istar hstar
      (fun k hk h => hk (hp0inj k istar h)) t0 ht0
  -- step b: move all other agents to their x-locations
  have hz : fse_InDomain (Function.update x istar t0) := by
    intro k
    by_cases hk : k = istar
    · subst hk; simp [ht0]
    · simp [Function.update_of_ne hk, hx k]
  have hc1 : fse_InDomain (Function.update p0 istar t0) := by
    intro k
    by_cases hk : k = istar
    · subst hk; simp [ht0]
    · simp [Function.update_of_ne hk, hp0 k]
  have hb : f (Function.update x istar t0) = t0 := by
    apply fse_path f hSP _ _ hc1 hz t0 ha
    intro j hj
    by_cases hjs : j = istar
    · subst hjs; simp at hj
    · rw [Function.update_of_ne hjs]; exact fun h => hp00 j h
  -- step c: move agent istar back to x istar
  have hc := fse_follow f hSP hsurj (Function.update x istar t0) hz istar
    (by simp [hb]) (fun k hk => by
      rw [Function.update_of_ne hk, Function.update_self]; exact fun h => hx0 k h)
    (x istar) (hx istar)
  rw [Function.update_idem, Function.update_eq_self] at hc
  exact hc

/-- The `q`-dependent mechanism used for the refutation in the model where the mechanism also
receives the scaling function: the leftmost mechanism when `q` is non-increasing on `[0,1]`,
and agent `0`'s dictatorship otherwise. -/
noncomputable def fse_F {n : ℕ} [NeZero n] (q : ℝ → ℝ) (x : Fin n → ℝ) : ℝ := by
  classical
  exact if AntitoneOn q (Set.Icc 0 1) then fse_leftmost x else x 0

/-- A dictatorship is strategyproof for every non-negative scaling function. -/
lemma fse_dictator_SP {n : ℕ} (q : ℝ → ℝ) (hpos : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q y) (d : Fin n) :
    fse_SP q (fun x : Fin n → ℝ => x d) := by
  intro x hx i x' hx'
  by_cases hid : i = d
  · subst hid
    have h0 : fse_cost q (x i) (x i) = 0 := by simp [fse_cost]
    rw [h0]
    have hm : Function.update x i x' i ∈ Set.Icc (0 : ℝ) 1 := by simp [hx']
    exact mul_nonneg (hpos _ hm) (abs_nonneg _)
  · simp [Function.update_of_ne (Ne.symm hid)]

/-- **Refutation in the model with the scaling function as input.**  The mechanism `fse_F`
(which receives `q`) is strategyproof and surjective for every scaling function, yet it is not a
dictatorship: for `q(y) = 1 - 9y/10`, under which some agent's preference is not single-peaked,
it is the (anonymous) leftmost mechanism. -/
theorem fse_conjecture_false_qdep (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    (∀ q : ℝ → ℝ, fse_IsScaling q →
        fse_SP q (fse_F (n := n) q) ∧ fse_Surjective (fse_F (n := n) q) ∧
        fse_MapsToDomain (fse_F (n := n) q)) ∧
      ¬ fse_SinglePeaked fse_q0 0 ∧ ¬ fse_Dictatorship (fse_F (n := n) fse_q0) ∧
      fse_Anonymous (fse_F (n := n) fse_q0) := by
  have hF0 : fse_F (n := n) fse_q0 = fse_leftmost := by
    funext x; simp [fse_F, fse_q0_antitone]
  refine ⟨fun q hq => ?_, fse_q0_not_singlePeaked, ?_, ?_⟩
  · have hpos : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q y := fun y hy => le_of_lt (hq.2 y hy)
    by_cases ha : AntitoneOn q (Set.Icc 0 1)
    · have hF : fse_F (n := n) q = fse_leftmost := by funext x; simp [fse_F, ha]
      rw [hF]
      exact ⟨fse_leftmost_SP_of_antitone q ha hpos, fse_leftmost_surjective, fse_leftmost_mapsTo⟩
    · have hF : fse_F (n := n) q = fun x => x 0 := by funext x; simp [fse_F, ha]
      rw [hF]
      refine ⟨fse_dictator_SP q hpos 0, fun y hy => ⟨fun _ => y, fun _ => hy, rfl⟩,
        fun x hx => hx 0⟩
  · rw [hF0]; exact fse_leftmost_not_dictatorship hn
  · rw [hF0]; exact fse_leftmost_anonymous

#print axioms fse_conjecture_false_qdep
#print axioms fse_dictatorship_conjecture_false
#print axioms fse_scaling_oblivious_dictatorship
