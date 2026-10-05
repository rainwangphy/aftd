import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 3

open Finset

-- KB declarations start

/-- An anonymous game with `n` players and `s` strategies (setting of arXiv 0710.5582,
"Computing equilibria in anonymous games", Section 2): the payoff of player `p` for strategy
`i` depends only on the vector `y : Fin s → ℕ` of counts of the *other* players on each
strategy. -/
structure AGGame (n s : ℕ) where
  u : Fin n → Fin s → (Fin s → ℕ) → ℚ

/-- Payoffs lie in `[0, 1]` (the normalisation of arXiv 0710.5582) on all partitions of the
other `n − 1` players. -/
def AGGame.Normalized {n s : ℕ} (G : AGGame n s) : Prop :=
  ∀ p i (y : Fin s → ℕ), ∑ j, y j = n - 1 → 0 ≤ G.u p i y ∧ G.u p i y ≤ 1

/-- `λ`-Lipschitz utilities: `|u(x) − u(y)| ≤ λ ‖x − y‖₁` for all partitions `x, y` of the
other `n − 1` players. -/
def AGGame.Lipschitz {n s : ℕ} (G : AGGame n s) (lam : ℚ) : Prop :=
  ∀ p i (x y : Fin s → ℕ), ∑ j, x j = n - 1 → ∑ j, y j = n - 1 →
    |G.u p i x - G.u p i y| ≤ lam * ∑ j, |(x j : ℚ) - (y j : ℚ)|

/-- Number of players other than `p` using strategy `j` in the pure profile `σ`. -/
def agCnt {n s : ℕ} (σ : Fin n → Fin s) (p : Fin n) (j : Fin s) : ℕ :=
  (univ.filter (fun q => q ≠ p ∧ σ q = j)).card

/-- The pure profile `σ` is an `ε`-approximate pure Nash equilibrium. -/
def AGGame.PureNE {n s : ℕ} (G : AGGame n s) (ε : ℚ) (σ : Fin n → Fin s) : Prop :=
  ∀ p : Fin n, ∀ j : Fin s, G.u p j (agCnt σ p) ≤ G.u p (σ p) (agCnt σ p) + ε

/-- The counts of the others always form a partition of `n − 1`. -/
theorem agCnt_sum {n s : ℕ} (σ : Fin n → Fin s) (p : Fin n) :
    ∑ j, agCnt σ p j = n - 1 := by
  unfold agCnt
  rw [← Finset.card_biUnion]
  · have : (univ.biUnion fun j => univ.filter (fun q => q ≠ p ∧ σ q = j)) = univ.erase p := by
      ext q; simp [and_comm]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_filter]
    intro q _ h1 h2
    exact hij (h1.2.symm.trans h2.2)

/-- Two-strategy count vector with `k` others on strategy `1`. -/
def agY2 (n k : ℕ) : Fin 2 → ℕ := fun j => if j = 1 then k else n - 1 - k

/-- **Upper bound for two strategies.**  Every `λ`-Lipschitz anonymous game with two
strategies (any number of players) has a `2λ`-approximate pure Nash equilibrium. -/
theorem ag_two_upper {n : ℕ} (G : AGGame n 2) (lam : ℚ) (hlam : 0 ≤ lam)
    (hL : G.Lipschitz lam) :
    ∃ σ : Fin n → Fin 2, G.PureNE (2 * lam) σ := by
  -- payoff advantage of strategy 1 when `k` others play 1
  set d : Fin n → ℕ → ℚ := fun p k => G.u p 1 (agY2 n k) - G.u p 0 (agY2 n k) with hd
  have hsumY : ∀ k, k ≤ n - 1 → ∑ j, agY2 n k j = n - 1 := by
    intro k hk
    simp [agY2, Fin.sum_univ_two]; omega
  -- one step of `k` moves each payoff by at most `2λ`
  have hstep : ∀ p i k, k + 1 ≤ n - 1 →
      |G.u p i (agY2 n (k + 1)) - G.u p i (agY2 n k)| ≤ 2 * lam := by
    intro p i k hk
    have := hL p i (agY2 n (k + 1)) (agY2 n k) (hsumY _ hk) (hsumY _ (by omega))
    have hl1 : ∑ j, |((agY2 n (k + 1) j : ℕ) : ℚ) - (agY2 n k j : ℚ)| = 2 := by
      simp only [Fin.sum_univ_two, agY2]
      simp only [show (0 : Fin 2) ≠ 1 by decide, if_false, if_true]
      have h1 : ((n - 1 - (k + 1) : ℕ) : ℚ) = (n : ℚ) - 1 - k - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      have h2 : ((n - 1 - k : ℕ) : ℚ) = (n : ℚ) - 1 - k := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [h1, h2]; push_cast
      rw [show (n : ℚ) - 1 - k - 1 - (n - 1 - k) = -1 by ring,
        show ((k : ℚ) + 1 - k) = 1 by ring]
      norm_num
    rw [hl1] at this; linarith
  set A : ℕ → Finset (Fin n) := fun m => univ.filter (fun p => m < n ∧ 2 * lam < d p m)
    with hA
  set B : ℕ → Finset (Fin n) :=
    fun m => univ.filter (fun p => 0 < m ∧ d p (m - 1) < -(2 * lam)) with hB
  have hex : ∃ m, (A m).card ≤ m := ⟨n, by
    have : A n = ∅ := by
      ext p; simp [hA]
    rw [this]; simp⟩
  classical
  set m := Nat.find hex with hm
  have hmA : (A m).card ≤ m := Nat.find_spec hex
  have hmn : m ≤ n := Nat.find_min' hex (by
    have : A n = ∅ := by ext p; simp [hA]
    rw [this]; simp)
  have hB_le : (B m).card ≤ n - m := by
    by_cases h0 : m = 0
    · have : B m = ∅ := by ext p; simp [hB, h0]
      rw [this]; simp
    · have hlt : ¬ (A (m - 1)).card ≤ m - 1 := Nat.find_min hex (by omega)
      have hdisj : Disjoint (A (m - 1)) (B m) := by
        rw [Finset.disjoint_filter]
        intro p _ h1 h2
        linarith [h1.2, h2.2]
      have := Finset.card_union_of_disjoint hdisj
      have := Finset.card_le_univ (A (m - 1) ∪ B m)
      simp only [Fintype.card_fin] at this
      omega
  have hAB : Disjoint (A m) (B m) := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    have hm1 : m - 1 + 1 = m := by omega
    have := hstep p 1 (m - 1) (by omega)
    have h0 := hstep p 0 (m - 1) (by omega)
    rw [hm1] at this h0
    have e1 := (abs_le.1 this).2
    have e2 := (abs_le.1 h0).1
    have : d p m - d p (m - 1) ≤ 4 * lam := by
      simp only [hd]; linarith
    linarith [h1.2, h2.2]
  -- choose the set `S` of players on strategy 1
  have hsub : A m ⊆ univ \ B m := by
    intro p hp
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact Finset.disjoint_left.1 hAB hp
  have hcardt : m ≤ (univ \ B m).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨S, hAS, hSB, hScard⟩ := Finset.exists_subsuperset_card_eq hsub hmA hcardt
  refine ⟨fun p => if p ∈ S then 1 else 0, ?_⟩
  intro p j
  -- the count vector seen by `p`
  have hc1 : agCnt (fun q => if q ∈ S then (1 : Fin 2) else 0) p 1 = (S.erase p).card := by
    unfold agCnt; congr 1; ext q; by_cases hq : q ∈ S <;> simp [hq, and_comm]
  have hsum := agCnt_sum (fun q => if q ∈ S then (1 : Fin 2) else 0) p
  rw [Fin.sum_univ_two] at hsum
  by_cases hp : p ∈ S
  · have hk : (S.erase p).card = m - 1 := by rw [Finset.card_erase_of_mem hp, hScard]
    have hm0 : 0 < m := by
      rw [← hScard]; exact Finset.card_pos.2 ⟨p, hp⟩
    have hcnt : agCnt (fun q => if q ∈ S then (1 : Fin 2) else 0) p = agY2 n (m - 1) := by
      funext i
      fin_cases i
      · simp [agY2]; rw [hc1, hk] at hsum; omega
      · simp [agY2]; rw [hc1, hk]
    have hpB : p ∉ B m := fun h => (Finset.mem_sdiff.1 (hSB hp)).2 h
    simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hpB
    have := hpB hm0
    simp only [hp, if_true, hcnt]
    fin_cases j
    · simp only [hd] at this; simp; linarith
    · simp; linarith
  · have hk : (S.erase p).card = m := by rw [Finset.erase_eq_of_notMem hp, hScard]
    have hmlt : m < n := by
      have : S ⊆ univ.erase p := fun q hq => Finset.mem_erase.2 ⟨fun e => hp (e ▸ hq), mem_univ _⟩
      have hle := Finset.card_le_card this
      rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin,
        hScard] at hle
      have := p.isLt
      omega
    have hcnt : agCnt (fun q => if q ∈ S then (1 : Fin 2) else 0) p = agY2 n m := by
      funext i
      fin_cases i
      · simp [agY2]; rw [hc1, hk] at hsum; omega
      · simp [agY2]; rw [hc1, hk]
    have hpA : p ∉ A m := fun h => hp (hAS h)
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hpA
    have := hpA hmlt
    simp only [hp, if_false, hcnt]
    fin_cases j
    · simp; linarith
    · simp only [hd] at this; simp; linarith

/-- Matching pennies as a 2-player, 2-strategy anonymous game: player `0` wants to match the
other player, player `1` wants to mismatch. -/
def agMP : AGGame 2 2 where
  u p i y := if p = 0 then (if y i = 1 then 1 else 0) else (if y i = 0 then 1 else 0)

theorem agMP_normalized : agMP.Normalized := by
  intro p i y _
  simp only [agMP]
  split_ifs <;> norm_num

theorem agMP_lipschitz : agMP.Lipschitz (1 / 2) := by
  intro p i x y hx hy
  simp only [Fin.sum_univ_two] at hx hy
  have hx' : (x 0 = 1 ∧ x 1 = 0) ∨ (x 0 = 0 ∧ x 1 = 1) := by omega
  have hy' : (y 0 = 1 ∧ y 1 = 0) ∨ (y 0 = 0 ∧ y 1 = 1) := by omega
  simp only [Fin.sum_univ_two, agMP]
  fin_cases p <;> fin_cases i <;>
    rcases hx' with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hy' with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    simp [a1, a2, b1, b2] <;> norm_num

/-- Integer form of the matching-pennies payoffs. -/
def agMPv (p i : Fin 2) (y : Fin 2 → ℕ) : ℕ :=
  if p = 0 then (if y i = 1 then 1 else 0) else (if y i = 0 then 1 else 0)

theorem agMP_u_eq (p i : Fin 2) (y : Fin 2 → ℕ) : agMP.u p i y = (agMPv p i y : ℚ) := by
  simp only [agMP, agMPv]
  split_ifs <;> simp

/-- Finite check: in matching pennies, every pure profile `![a, b]` leaves some player with
regret at least `1`. -/
theorem agMP_check : ∀ a b : Fin 2, ∃ p j : Fin 2,
    agMPv p (![a, b] p) (agCnt ![a, b] p) + 1 ≤ agMPv p j (agCnt ![a, b] p) := by
  decide

/-- In matching pennies every pure profile leaves a player with regret `1 = 2λ`. -/
theorem agMP_no_pureNE (ε : ℚ) (hε : ε < 2 * (1 / 2)) (σ : Fin 2 → Fin 2) :
    ¬ agMP.PureNE ε σ := by
  intro h
  have hσ : σ = ![σ 0, σ 1] := by
    funext q; fin_cases q <;> rfl
  obtain ⟨p, j, hpj⟩ := agMP_check (σ 0) (σ 1)
  rw [← hσ] at hpj
  have := h p j
  rw [agMP_u_eq, agMP_u_eq] at this
  have hq : ((agMPv p (σ p) (agCnt σ p) + 1 : ℕ) : ℚ) ≤ (agMPv p j (agCnt σ p) : ℚ) := by
    exact_mod_cast hpj
  push_cast at hq
  linarith

/-- **Exact answer for two strategies.**  For anonymous games with `s = 2` strategies the
best possible pure approximation is exactly `2λ = sλ`: every `λ`-Lipschitz game has a pure
`2λ`-equilibrium, and (normalised, `1/2`-Lipschitz) matching pennies has no pure
`ε`-equilibrium with `ε < 2λ`. -/
theorem ag_two_exact :
    (∀ (n : ℕ) (G : AGGame n 2) (lam : ℚ), 0 ≤ lam → G.Lipschitz lam →
        ∃ σ : Fin n → Fin 2, G.PureNE (2 * lam) σ) ∧
    (∃ G : AGGame 2 2, G.Normalized ∧ G.Lipschitz (1 / 2) ∧
        ∀ ε : ℚ, ε < 2 * (1 / 2) → ∀ σ : Fin 2 → Fin 2, ¬ G.PureNE ε σ) :=
  ⟨fun _ G lam hlam hL => ag_two_upper G lam hlam hL,
    ⟨agMP, agMP_normalized, agMP_lipschitz, agMP_no_pureNE⟩⟩

/-- The cyclic game `u_i(y) = (y_{i+1} + min(y_i, 2)) / 4`: a player on strategy `i` gains
from others on the "next" strategy `i+1` and from company on its own strategy (up to two). -/
def agCyc (n s : ℕ) [NeZero s] : AGGame n s where
  u _ i y := ((y (i + 1) : ℚ) + min (y i : ℚ) 2) / 4

/-- Integer numerator of the cyclic game's payoff. -/
def agCycV {s : ℕ} [NeZero s] (i : Fin s) (y : Fin s → ℕ) : ℕ := y (i + 1) + min (y i) 2

theorem agCyc_u_eq {n s : ℕ} [NeZero s] (p : Fin n) (i : Fin s) (y : Fin s → ℕ) :
    (agCyc n s).u p i y = (agCycV i y : ℚ) / 4 := by
  simp [agCyc, agCycV, Nat.cast_min]

/-- Elementary inequality behind the Lipschitz bound. -/
theorem ag_abs_aux (a b d : ℚ) (hb : (0 ≤ b ∧ b ≤ d) ∨ (d ≤ b ∧ b ≤ 0)) :
    2 * |a + b| ≤ |a| + |d| + |a + d| := by
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases abs_cases (a + b) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
    rcases abs_cases a with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
    rcases abs_cases d with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
    rcases abs_cases (a + d) with ⟨e4, _⟩ | ⟨e4, _⟩ <;>
    linarith

theorem ag_min_aux (X Y : ℚ) :
    (0 ≤ min X 2 - min Y 2 ∧ min X 2 - min Y 2 ≤ X - Y) ∨
      (X - Y ≤ min X 2 - min Y 2 ∧ min X 2 - min Y 2 ≤ 0) := by
  rcases le_total Y X with h | h
  · left
    constructor
    · have := min_le_min_right 2 h; linarith
    · simp only [min_def]; split_ifs <;> linarith
  · right
    constructor
    · simp only [min_def]; split_ifs <;> linarith
    · have := min_le_min_right 2 h; linarith

/-- The cyclic game is `1/8`-Lipschitz (for at least two strategies). -/
theorem agCyc_lipschitz (n s : ℕ) [NeZero s] (hs : 2 ≤ s) : (agCyc n s).Lipschitz (1 / 8) := by
  intro p i x y hx hy
  have hi : i + 1 ≠ i := by
    intro h
    have h' := congrArg Fin.val h
    rw [Fin.val_add] at h'
    have : (1 : Fin s).val = 1 := by
      rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    rw [this] at h'
    have hi := i.isLt
    rcases Nat.lt_or_ge (i.val + 1) s with h2 | h2
    · rw [Nat.mod_eq_of_lt h2] at h'; omega
    · have : i.val + 1 = s := by omega
      rw [this, Nat.mod_self] at h'; omega
  set D : Fin s → ℚ := fun j => (x j : ℚ) - (y j : ℚ) with hD
  have hsum0 : ∑ j, D j = 0 := by
    simp only [hD, Finset.sum_sub_distrib]
    have hx' : ∑ j, (x j : ℚ) = ((n - 1 : ℕ) : ℚ) := by exact_mod_cast hx
    have hy' : ∑ j, (y j : ℚ) = ((n - 1 : ℕ) : ℚ) := by exact_mod_cast hy
    rw [hx', hy', sub_self]
  -- split the sums at `i` and `i + 1`
  have hmem : i + 1 ∈ (univ : Finset (Fin s)).erase i := Finset.mem_erase.2 ⟨hi, mem_univ _⟩
  have split : ∀ f : Fin s → ℚ, ∑ j, f j =
      f i + f (i + 1) + ∑ j ∈ ((univ.erase i).erase (i + 1)), f j := by
    intro f
    rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ hmem]
    ring
  have hrest : ∑ j ∈ ((univ.erase i).erase (i + 1)), D j = -(D (i + 1) + D i) := by
    have := split D; rw [hsum0] at this; linarith
  have habs : |D (i + 1) + D i| ≤ ∑ j ∈ ((univ.erase i).erase (i + 1)), |D j| := by
    rw [← abs_neg, ← hrest]; exact Finset.abs_sum_le_sum_abs _ _
  have htot : |D (i + 1)| + |D i| + |D (i + 1) + D i| ≤ ∑ j, |D j| := by
    rw [split (fun j => |D j|)]; linarith
  have key := ag_abs_aux (D (i + 1)) (min (x i : ℚ) 2 - min (y i : ℚ) 2) (D i)
    (ag_min_aux (x i) (y i))
  simp only [agCyc]
  have : ((x (i + 1) : ℚ) + min (x i : ℚ) 2) / 4 - ((y (i + 1) : ℚ) + min (y i : ℚ) 2) / 4
      = (D (i + 1) + (min (x i : ℚ) 2 - min (y i : ℚ) 2)) / 4 := by
    simp only [hD]; ring
  rw [this, abs_div, show |(4 : ℚ)| = 4 by norm_num]
  show _ ≤ 1 / 8 * ∑ j, |D j|
  linarith

/-- The cyclic game with `n = 5` players has payoffs in `[0, 1]`. -/
theorem agCyc_normalized (s : ℕ) [NeZero s] (hs : 2 ≤ s) : (agCyc 5 s).Normalized := by
  intro p i y hy
  have hi : i + 1 ≠ i := by
    intro h
    have h' := congrArg Fin.val h
    rw [Fin.val_add] at h'
    have : (1 : Fin s).val = 1 := by
      rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    rw [this] at h'
    have hi := i.isLt
    rcases Nat.lt_or_ge (i.val + 1) s with h2 | h2
    · rw [Nat.mod_eq_of_lt h2] at h'; omega
    · have : i.val + 1 = s := by omega
      rw [this, Nat.mod_self] at h'; omega
  have h2 : y (i + 1) + y i ≤ 4 := by
    have := Finset.sum_le_sum_of_subset (f := y) (Finset.subset_univ {i + 1, i})
    rw [Finset.sum_pair hi, hy] at this
    simpa using this
  rw [agCyc_u_eq]
  simp only [agCycV]
  constructor
  · positivity
  · have : y (i + 1) + min (y i) 2 ≤ 4 := by omega
    have : ((y (i + 1) + min (y i) 2 : ℕ) : ℚ) ≤ 4 := by exact_mod_cast this
    linarith

/-- Total number of players on each strategy. -/
def agTot {n s : ℕ} (σ : Fin n → Fin s) (j : Fin s) : ℕ := (univ.filter (fun q => σ q = j)).card

theorem agCnt_eq {n s : ℕ} (σ : Fin n → Fin s) (p : Fin n) (j : Fin s) :
    agCnt σ p j = agTot σ j - (if σ p = j then 1 else 0) := by
  unfold agCnt agTot
  have : univ.filter (fun q => q ≠ p ∧ σ q = j) = (univ.filter (fun q => σ q = j)).erase p := by
    ext q; simp [and_comm]
  rw [this]
  by_cases h : σ p = j
  · rw [if_pos h, Finset.card_erase_of_mem (by simp [h])]
  · rw [if_neg h, Finset.erase_eq_of_notMem (by simp [h])]; simp

theorem agTot_sum {n s : ℕ} (σ : Fin n → Fin s) : ∑ j, agTot σ j = n := by
  unfold agTot
  rw [← Finset.card_biUnion]
  · have : (univ.biUnion fun j => univ.filter (fun q => σ q = j)) = univ := by
      ext q; simp
    rw [this, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_filter]
    intro q _ h1 h2
    exact hij (h1.symm.trans h2)

/-- Count vector seen by a player on strategy `i` when the totals are `c`. -/
def agSub {s : ℕ} (c : Fin s → ℕ) (i : Fin s) : Fin s → ℕ := fun k => c k - if k = i then 1 else 0

/-- Finite check for three strategies and five players (totals `a + b + d = 5`). -/
theorem agCyc3_check : ∀ a b d : Fin 6, a.val + b.val + d.val = 5 → ∃ i j : Fin 3,
    0 < (![a.val, b.val, d.val] i) ∧
    agCycV i (agSub ![a.val, b.val, d.val] i) + 2 ≤ agCycV j (agSub ![a.val, b.val, d.val] i) := by
  decide

/-- Finite check for four strategies and five players. -/
theorem agCyc4_check : ∀ a b d e : Fin 6, a.val + b.val + d.val + e.val = 5 → ∃ i j : Fin 4,
    0 < (![a.val, b.val, d.val, e.val] i) ∧
    agCycV i (agSub ![a.val, b.val, d.val, e.val] i) + 2 ≤
      agCycV j (agSub ![a.val, b.val, d.val, e.val] i) := by
  decide

/-- From a regret-2 certificate on the totals to a player with regret `1/2`. -/
theorem agCyc_regret {s : ℕ} [NeZero s] (σ : Fin 5 → Fin s) (i j : Fin s)
    (hpos : 0 < agTot σ i)
    (hreg : agCycV i (agSub (agTot σ) i) + 2 ≤ agCycV j (agSub (agTot σ) i)) :
    ∃ p : Fin 5, (agCyc 5 s).u p (σ p) (agCnt σ p) + 1 / 2 ≤ (agCyc 5 s).u p j (agCnt σ p) := by
  obtain ⟨p, hp⟩ := Finset.card_pos.1 hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  refine ⟨p, ?_⟩
  have hc : agCnt σ p = agSub (agTot σ) i := by
    funext k
    rw [agCnt_eq, hp]
    unfold agSub
    by_cases h : i = k
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h)]
  rw [hc, hp, agCyc_u_eq, agCyc_u_eq]
  have : ((agCycV i (agSub (agTot σ) i) + 2 : ℕ) : ℚ) ≤ (agCycV j (agSub (agTot σ) i) : ℚ) := by
    exact_mod_cast hreg
  push_cast at this
  linarith

/-- **Three strategies: the lower bound exceeds `sλ`.**  The 5-player, 3-strategy cyclic game
is normalised and `λ = 1/8`-Lipschitz, yet has no pure `ε`-equilibrium for any `ε < 4λ`
(and `4λ > 3λ = sλ`). -/
theorem ag_three_lower :
    ∃ G : AGGame 5 3, G.Normalized ∧ G.Lipschitz (1 / 8) ∧
      ∀ ε : ℚ, ε < 4 * (1 / 8) → ∀ σ : Fin 5 → Fin 3, ¬ G.PureNE ε σ := by
  refine ⟨agCyc 5 3, agCyc_normalized 3 (by norm_num), agCyc_lipschitz 5 3 (by norm_num), ?_⟩
  intro ε hε σ hNE
  have hsum := agTot_sum σ
  rw [Fin.sum_univ_three] at hsum
  have hc : agTot σ = ![agTot σ 0, agTot σ 1, agTot σ 2] := by
    funext k; fin_cases k <;> rfl
  obtain ⟨i, j, hpos, hreg⟩ := agCyc3_check ⟨agTot σ 0, by omega⟩ ⟨agTot σ 1, by omega⟩
    ⟨agTot σ 2, by omega⟩ (by simpa using hsum)
  simp only at hpos hreg
  rw [← hc] at hpos hreg
  obtain ⟨p, hp⟩ := agCyc_regret σ i j hpos hreg
  have := hNE p j
  linarith

/-- **Four strategies: the lower bound `sλ` is attained.**  The 5-player, 4-strategy cyclic
game is normalised and `λ = 1/8`-Lipschitz, yet has no pure `ε`-equilibrium for any
`ε < 4λ = sλ`. -/
theorem ag_four_lower :
    ∃ G : AGGame 5 4, G.Normalized ∧ G.Lipschitz (1 / 8) ∧
      ∀ ε : ℚ, ε < 4 * (1 / 8) → ∀ σ : Fin 5 → Fin 4, ¬ G.PureNE ε σ := by
  refine ⟨agCyc 5 4, agCyc_normalized 4 (by norm_num), agCyc_lipschitz 5 4 (by norm_num), ?_⟩
  intro ε hε σ hNE
  have hsum := agTot_sum σ
  rw [Fin.sum_univ_four] at hsum
  have hc : agTot σ = ![agTot σ 0, agTot σ 1, agTot σ 2, agTot σ 3] := by
    funext k; fin_cases k <;> rfl
  obtain ⟨i, j, hpos, hreg⟩ := agCyc4_check ⟨agTot σ 0, by omega⟩ ⟨agTot σ 1, by omega⟩
    ⟨agTot σ 2, by omega⟩ ⟨agTot σ 3, by omega⟩ (by simpa using hsum)
  simp only at hpos hreg
  rw [← hc] at hpos hreg
  obtain ⟨p, hp⟩ := agCyc_regret σ i j hpos hreg
  have := hNE p j
  linarith

#print axioms ag_two_exact
#print axioms ag_three_lower
#print axioms ag_four_lower
