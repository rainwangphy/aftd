import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 3

open Finset

-- KB declarations start

/-- The three possible answers of a comparison query `(a, b)` on a poset:
`a ≺ b`, `b ≺ a`, or `a ∥ b` (incomparable).  Setting of arXiv 0707.1532
("Sorting and Selection in Posets"), Section 4. -/
inductive PMAns
  | lt
  | gt
  | inc
  deriving DecidableEq

/-- A strict partial order on the ground set `Fin n`, given by a Boolean relation `lt`
(`lt a b = true` means `a ≺ b`). -/
structure PMPoset (n : ℕ) where
  lt : Fin n → Fin n → Bool
  irrefl : ∀ a, lt a a = false
  trans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true

/-- The poset has width at most `2`: among any three distinct elements some two are
comparable. -/
def PMPoset.Width2 {n : ℕ} (P : PMPoset n) : Prop :=
  ∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c →
    P.lt a b = true ∨ P.lt b a = true ∨ P.lt b c = true ∨ P.lt c b = true ∨
      P.lt a c = true ∨ P.lt c a = true

/-- The comparison oracle: the answer to query `(a, b)` on the poset `P`. -/
def PMPoset.ans {n : ℕ} (P : PMPoset n) (a b : Fin n) : PMAns :=
  if P.lt a b then PMAns.lt else if P.lt b a then PMAns.gt else PMAns.inc

/-- The set of minimal elements of `P` (the output of the 1-selection problem). -/
def PMPoset.minSet {n : ℕ} (P : PMPoset n) : Finset (Fin n) :=
  univ.filter (fun a => ∀ b, P.lt b a = false)

/-- A deterministic adaptive comparison algorithm, as a decision tree: a leaf outputs a set,
an internal node queries the pair `(a, b)` and branches on the answer. -/
inductive PMTree (n : ℕ)
  | leaf : Finset (Fin n) → PMTree n
  | node : Fin n → Fin n → (PMAns → PMTree n) → PMTree n

/-- The output of the algorithm `T` on the poset `P`. -/
def PMTree.run {n : ℕ} : PMTree n → PMPoset n → Finset (Fin n) := fun
  | PMTree.leaf s, _ => s
  | PMTree.node a b k, P => (k (P.ans a b)).run P

/-- The number of queries the algorithm `T` makes on the poset `P`. -/
def PMTree.cost {n : ℕ} : PMTree n → PMPoset n → ℕ := fun
  | PMTree.leaf _, _ => 0
  | PMTree.node a b k, P => (k (P.ans a b)).cost P + 1

/-- `T` correctly finds the minimal elements of every poset of width at most `2` on `Fin n`. -/
def PMTree.Correct2 {n : ℕ} (T : PMTree n) : Prop :=
  ∀ P : PMPoset n, P.Width2 → T.run P = P.minSet

/-- The poset that is a disjoint union of (at most) two chains: elements of the same colour
`c` are ordered by the rank `ρ`, elements of different colours are incomparable. -/
def pmFam {n : ℕ} (c : Fin n → Bool) (ρ : Fin n → ℤ) : PMPoset n where
  lt a b := decide (c a = c b ∧ ρ a < ρ b)
  irrefl a := by simp
  trans a b d h1 h2 := by
    simp only [decide_eq_true_eq] at h1 h2 ⊢
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- A list of query/answer facts is satisfied by `P`. -/
def PMSat {n : ℕ} (P : PMPoset n) (F : List (Fin n × Fin n × PMAns)) : Prop :=
  ∀ f ∈ F, P.ans f.1 f.2.1 = f.2.2

/-- Explicit form of the oracle on a two-chain poset. -/
theorem pm_ans_fam {n : ℕ} (c : Fin n → Bool) (ρ : Fin n → ℤ) (a b : Fin n) :
    (pmFam c ρ).ans a b =
      if c a = c b ∧ ρ a < ρ b then PMAns.lt
      else if c b = c a ∧ ρ b < ρ a then PMAns.gt else PMAns.inc := by
  simp [PMPoset.ans, pmFam]

/-- Two-chain posets with injective rank have width at most `2`. -/
theorem pm_fam_width2 {n : ℕ} (c : Fin n → Bool) (ρ : Fin n → ℤ)
    (hρ : Function.Injective ρ) : (pmFam c ρ).Width2 := by
  intro a b d hab hbd had
  simp only [pmFam, decide_eq_true_eq]
  have hne : ∀ x y : Fin n, x ≠ y → ρ x < ρ y ∨ ρ y < ρ x := fun x y h =>
    lt_or_gt_of_ne (fun e => h (hρ e))
  by_cases h1 : c a = c b
  · rcases hne a b hab with h | h
    · exact Or.inl ⟨h1, h⟩
    · exact Or.inr (Or.inl ⟨h1.symm, h⟩)
  · by_cases h2 : c b = c d
    · rcases hne b d hbd with h | h
      · exact Or.inr (Or.inr (Or.inl ⟨h2, h⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2.symm, h⟩)))
    · have h3 : c a = c d := by
        cases ha : c a <;> cases hb : c b <;> cases hd : c d <;> simp_all
      rcases hne a d had with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h3.symm, h⟩))))

/-- The state of the adversary: a colouring (which of the two chains), ranks, a component
label, the set of "alive" elements (not yet shown to have anything below them), and the
list of answered queries. -/
structure PMState (n : ℕ) where
  col : Fin n → Bool
  rk : Fin n → ℤ
  comp : Fin n → Fin n
  alive : Finset (Fin n)
  facts : List (Fin n × Fin n × PMAns)

/-- The adversary invariant. -/
def PMState.Inv {n : ℕ} (S : PMState n) : Prop :=
  (∀ f ∈ S.facts, S.comp f.1 = S.comp f.2.1) ∧
  PMSat (pmFam S.col S.rk) S.facts ∧
  (∀ f ∈ S.facts, f.1 ∈ S.alive → f.2.1 ∈ S.alive → f.1 ≠ f.2.1 →
      S.col f.1 ≠ S.col f.2.1) ∧
  (∀ x ∈ S.alive, S.rk x = (x.val : ℤ)) ∧
  (∀ x, x ∉ S.alive → (n : ℤ) + S.alive.card ≤ S.rk x) ∧
  Function.Injective S.rk ∧
  (∀ x, ∃ a ∈ S.alive, S.comp a = S.comp x)

/-- The potential: (number of components − 1) + (number of alive elements − 2). -/
def PMState.pot {n : ℕ} (S : PMState n) : ℤ :=
  ((univ.image S.comp).card : ℤ) - 1 + (S.alive.card : ℤ) - 2

/-- Changing an alive element's rank to anything below `n + #alive` does not change any
recorded answer (used both for the adversary's "kill" step and for the final fooling pair). -/
theorem pm_rerank {n : ℕ} (S : PMState n) (hI : S.Inv) (c : Fin n → Bool)
    (hc : ∀ f ∈ S.facts, (c f.1 = c f.2.1 ↔ S.col f.1 = S.col f.2.1))
    (z : Fin n) (hz : z ∈ S.alive) (r : ℤ) (hr : r < (n : ℤ) + S.alive.card) :
    ∀ f ∈ S.facts, (pmFam c (Function.update S.rk z r)).ans f.1 f.2.1 =
      (pmFam c S.rk).ans f.1 f.2.1 := by
  obtain ⟨_, _, hI3, hI4, hI5, _, _⟩ := hI
  intro f hf
  obtain ⟨x, y, t⟩ := f
  simp only at hf ⊢
  have hzr : S.rk z < (n : ℤ) + S.alive.card := by
    rw [hI4 z hz]
    have : (z.val : ℤ) < n := by exact_mod_cast z.isLt
    have : (0 : ℤ) ≤ S.alive.card := by positivity
    linarith
  rw [pm_ans_fam, pm_ans_fam]
  by_cases hcol : c x = c y
  · by_cases hxy : x = y
    · subst hxy; simp
    have hold : S.col x = S.col y := (hc _ hf).1 hcol
    by_cases hx : x = z
    · subst hx
      have hy : y ∉ S.alive := fun hy => hI3 _ hf hz hy hxy hold
      have := hI5 y hy
      have hyz : y ≠ x := fun e => hxy e.symm
      simp [hyz, hcol]
      rw [if_pos (by linarith), if_pos (by linarith)]
    · by_cases hy : y = z
      · subst hy
        have hxa : x ∉ S.alive := fun hxa => hI3 _ hf hxa hz hxy hold
        have := hI5 x hxa
        simp [hx, hcol]
        rw [if_neg (by linarith), if_pos (by linarith), if_neg (by linarith),
          if_pos (by linarith)]
      · simp [Function.update_apply, hx, hy]
  · have hcol' : ¬ c y = c x := fun e => hcol e.symm
    simp [hcol, hcol']

/-- Recolouring that preserves colour-equality on every fact preserves all answers. -/
theorem pm_recolor {n : ℕ} (F : List (Fin n × Fin n × PMAns)) (c c' : Fin n → Bool)
    (ρ : Fin n → ℤ) (hc : ∀ f ∈ F, (c' f.1 = c' f.2.1 ↔ c f.1 = c f.2.1)) :
    ∀ f ∈ F, (pmFam c' ρ).ans f.1 f.2.1 = (pmFam c ρ).ans f.1 f.2.1 := by
  intro f hf
  have h := hc f hf
  rw [pm_ans_fam, pm_ans_fam]
  have h' : (c' f.2.1 = c' f.1 ↔ c f.2.1 = c f.1) := by
    constructor <;> intro e <;> exact (by
      first
      | exact (h.1 e.symm).symm
      | exact (h.2 e.symm).symm)
  simp only [h, h']

/-- The adversary's move on query `(a, b)`: the answer, and the new state. -/
def PMState.step {n : ℕ} (S : PMState n) (a b : Fin n) : PMAns × PMState n :=
  if a = b then (PMAns.inc, { S with facts := (a, b, PMAns.inc) :: S.facts })
  else if S.comp a ≠ S.comp b then
    (PMAns.inc,
      { S with
        col := fun x => if S.comp x = S.comp b then
            (if S.col a = S.col b then !S.col x else S.col x) else S.col x
        comp := fun x => if S.comp x = S.comp b then S.comp a else S.comp x
        facts := (a, b, PMAns.inc) :: S.facts })
  else if S.col a ≠ S.col b then
    (PMAns.inc, { S with facts := (a, b, PMAns.inc) :: S.facts })
  else if a ∈ S.alive ∧ b ∈ S.alive then
    (if a.val < b.val then
      (PMAns.lt,
        { S with
          rk := Function.update S.rk b ((n : ℤ) + S.alive.card - 1)
          alive := S.alive.erase b
          facts := (a, b, PMAns.lt) :: S.facts })
    else
      (PMAns.gt,
        { S with
          rk := Function.update S.rk a ((n : ℤ) + S.alive.card - 1)
          alive := S.alive.erase a
          facts := (a, b, PMAns.gt) :: S.facts }))
  else
    ((pmFam S.col S.rk).ans a b,
      { S with facts := (a, b, (pmFam S.col S.rk).ans a b) :: S.facts })

/-- The adversary only appends the query and its answer to the list of facts. -/
theorem pm_step_facts {n : ℕ} (S : PMState n) (a b : Fin n) :
    (S.step a b).2.facts = (a, b, (S.step a b).1) :: S.facts := by
  unfold PMState.step
  split_ifs <;> rfl

/-- Adversary case `a = b`: invariant kept, potential unchanged. -/
theorem pm_inv_same {n : ℕ} (S : PMState n) (hI : S.Inv) (a : Fin n) :
    ({ S with facts := (a, a, PMAns.inc) :: S.facts } : PMState n).Inv ∧
    S.pot ≤ ({ S with facts := (a, a, PMAns.inc) :: S.facts } : PMState n).pot + 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hI
  refine ⟨⟨?_, ?_, ?_, h4, h5, h6, h7⟩, ?_⟩
  · intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · rfl
    · exact h1 f hf
  · intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · simp [pm_ans_fam]
    · exact h2 f hf
  · intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · intro _ _ h; exact absurd rfl h
    · exact h3 f hf
  · simp [PMState.pot]

/-- Adversary case: same component, different colours (answer `∥`, forced). -/
theorem pm_inv_diffcol {n : ℕ} (S : PMState n) (hI : S.Inv) (a b : Fin n)
    (hcomp : S.comp a = S.comp b) (hcol : S.col a ≠ S.col b) :
    ({ S with facts := (a, b, PMAns.inc) :: S.facts } : PMState n).Inv ∧
    S.pot ≤ ({ S with facts := (a, b, PMAns.inc) :: S.facts } : PMState n).pot + 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hI
  refine ⟨⟨?_, ?_, ?_, h4, h5, h6, h7⟩, ?_⟩
  · intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact hcomp
    · exact h1 f hf
  · intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · have hcol' : ¬ S.col b = S.col a := fun e => hcol e.symm
      simp [pm_ans_fam, hcol, hcol']
    · exact h2 f hf
  · intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · intro _ _ _; exact hcol
    · exact h3 f hf
  · simp [PMState.pot]

/-- Adversary case: same component and colour, not both alive (answer read off the
current two-chain realisation). -/
theorem pm_inv_dead {n : ℕ} (S : PMState n) (hI : S.Inv) (a b : Fin n)
    (hcomp : S.comp a = S.comp b) (hal : ¬ (a ∈ S.alive ∧ b ∈ S.alive)) :
    ({ S with facts := (a, b, (pmFam S.col S.rk).ans a b) :: S.facts } : PMState n).Inv ∧
    S.pot ≤
      ({ S with facts := (a, b, (pmFam S.col S.rk).ans a b) :: S.facts } : PMState n).pot
        + 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hI
  refine ⟨⟨?_, ?_, ?_, h4, h5, h6, h7⟩, ?_⟩
  · intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact hcomp
    · exact h1 f hf
  · intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · rfl
    · exact h2 f hf
  · intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · intro ha hb _; exact absurd ⟨ha, hb⟩ hal
    · exact h3 f hf
  · simp [PMState.pot]

/-- Adversary case: two different components are merged (answer `∥`); the second component
is recoloured if necessary.  The number of components drops by at most one. -/
theorem pm_inv_merge {n : ℕ} (S : PMState n) (hI : S.Inv) (a b : Fin n)
    (hcomp : S.comp a ≠ S.comp b) :
    ({ S with
        col := fun x => if S.comp x = S.comp b then
            (if S.col a = S.col b then !S.col x else S.col x) else S.col x
        comp := fun x => if S.comp x = S.comp b then S.comp a else S.comp x
        facts := (a, b, PMAns.inc) :: S.facts } : PMState n).Inv ∧
    S.pot ≤ ({ S with
        col := fun x => if S.comp x = S.comp b then
            (if S.col a = S.col b then !S.col x else S.col x) else S.col x
        comp := fun x => if S.comp x = S.comp b then S.comp a else S.comp x
        facts := (a, b, PMAns.inc) :: S.facts } : PMState n).pot + 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hI
  set c' : Fin n → Bool := fun x => if S.comp x = S.comp b then
            (if S.col a = S.col b then !S.col x else S.col x) else S.col x with hc'
  set k' : Fin n → Fin n := fun x => if S.comp x = S.comp b then S.comp a else S.comp x
    with hk'
  -- colour equality is preserved inside a component
  have hceq : ∀ x y : Fin n, S.comp x = S.comp y → (c' x = c' y ↔ S.col x = S.col y) := by
    intro x y hxy
    simp only [hc', hxy]
    split_ifs <;> simp
  have hca : c' a = S.col a := by simp [hc', hcomp]
  have hcb : c' b ≠ S.col a := by
    simp only [hc']
    cases h : S.col a <;> cases h' : S.col b <;> simp [h, h']
  refine ⟨⟨?_, ?_, ?_, h4, h5, h6, ?_⟩, ?_⟩
  · intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · simp [hk', hcomp]
    · have := h1 f hf
      simp only [hk', this]
  · intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · show (pmFam c' S.rk).ans a b = PMAns.inc
      have hne : ¬ c' a = c' b := by rw [hca]; exact fun e => hcb e.symm
      have hne' : ¬ c' b = c' a := fun e => hne e.symm
      simp [pm_ans_fam, hne, hne']
    · show (pmFam c' S.rk).ans f.1 f.2.1 = f.2.2
      rw [pm_recolor S.facts S.col c' S.rk (fun g hg => hceq _ _ (h1 g hg)) f hf]
      exact h2 f hf
  · intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · intro _ _ _
      show c' a ≠ c' b
      rw [hca]; exact fun e => hcb e.symm
    · intro hx hy hxy
      show c' f.1 ≠ c' f.2.1
      rw [Ne, hceq _ _ (h1 f hf)]
      exact h3 f hf hx hy hxy
  · intro x
    obtain ⟨a', ha', hax⟩ := h7 x
    exact ⟨a', ha', by simp only [hk', hax]⟩
  · simp only [PMState.pot]
    have hsub : univ.image S.comp ⊆ insert (S.comp b) (univ.image k') := by
      intro t ht
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 ht
      by_cases hx : S.comp x = S.comp b
      · rw [hx]; exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        exact Finset.mem_image.2 ⟨x, Finset.mem_univ _, by simp [hk', hx]⟩
    have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have : ((univ.image S.comp).card : ℤ) ≤ (univ.image k').card + 1 := by exact_mod_cast this
    linarith

/-- Adversary case: comparison of two alive elements of the same component and colour; the
larger one (`z`) dies and is re-ranked just below all previously dead elements. -/
theorem pm_inv_kill {n : ℕ} (S : PMState n) (hI : S.Inv) (z w : Fin n)
    (hz : z ∈ S.alive) (hw : w ∈ S.alive) (hzw : z ≠ w)
    (hcz : S.comp w = S.comp z)
    (f : Fin n × Fin n × PMAns)
    (hfsat : (pmFam S.col (Function.update S.rk z ((n : ℤ) + S.alive.card - 1))).ans
        f.1 f.2.1 = f.2.2)
    (hfcomp : S.comp f.1 = S.comp f.2.1) (hfz : f.1 = z ∨ f.2.1 = z) :
    ({ S with
        rk := Function.update S.rk z ((n : ℤ) + S.alive.card - 1)
        alive := S.alive.erase z
        facts := f :: S.facts } : PMState n).Inv ∧
    S.pot ≤ ({ S with
        rk := Function.update S.rk z ((n : ℤ) + S.alive.card - 1)
        alive := S.alive.erase z
        facts := f :: S.facts } : PMState n).pot + 1 := by
  have hI' := hI
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hI
  set r : ℤ := (n : ℤ) + S.alive.card - 1 with hr
  have hcard2 : 2 ≤ S.alive.card := by
    have : ({z, w} : Finset (Fin n)) ⊆ S.alive := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hz
      · rw [Finset.mem_singleton.1 hx]; exact hw
    have h := Finset.card_le_card this
    rwa [Finset.card_pair hzw] at h
  have hcardE : ((S.alive.erase z).card : ℤ) = S.alive.card - 1 := by
    rw [Finset.card_erase_of_mem hz]
    have : 1 ≤ S.alive.card := by omega
    push_cast [Nat.cast_sub this]
    ring
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact hfcomp
    · exact h1 g hg
  · intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact hfsat
    · show (pmFam S.col (Function.update S.rk z r)).ans g.1 g.2.1 = g.2.2
      rw [pm_rerank S hI' S.col (fun _ _ => Iff.rfl) z hz r (by rw [hr]; linarith) g hg]
      exact h2 g hg
  · intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · intro hx hy _
      rcases hfz with e | e
      · rw [e] at hx; exact absurd hx (Finset.notMem_erase _ _)
      · rw [e] at hy; exact absurd hy (Finset.notMem_erase _ _)
    · intro hx hy hxy
      exact h3 g hg (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy
  · intro x hx
    have hxz : x ≠ z := Finset.ne_of_mem_erase hx
    show Function.update S.rk z r x = x.val
    rw [Function.update_of_ne hxz]
    exact h4 x (Finset.mem_of_mem_erase hx)
  · intro x hx
    show (n : ℤ) + (S.alive.erase z).card ≤ Function.update S.rk z r x
    rw [hcardE]
    by_cases hxz : x = z
    · subst hxz; rw [Function.update_self, hr]; linarith
    · rw [Function.update_of_ne hxz]
      have hxa : x ∉ S.alive := fun h => hx (Finset.mem_erase.2 ⟨hxz, h⟩)
      have := h5 x hxa
      linarith
  · have hfresh : ∀ y, y ≠ z → S.rk y ≠ r := by
      intro y hy e
      by_cases hya : y ∈ S.alive
      · rw [h4 y hya] at e
        have : (y.val : ℤ) < n := by exact_mod_cast y.isLt
        have : (2 : ℤ) ≤ S.alive.card := by exact_mod_cast hcard2
        rw [hr] at e; linarith
      · have := h5 y hya
        rw [hr] at e; linarith
    intro x y hxy
    show x = y
    by_cases hx : x = z
    · by_cases hy : y = z
      · rw [hx, hy]
      · subst hx
        simp only [Function.update_self, Function.update_of_ne hy] at hxy
        exact absurd hxy.symm (hfresh y hy)
    · by_cases hy : y = z
      · subst hy
        simp only [Function.update_self, Function.update_of_ne hx] at hxy
        exact absurd hxy (hfresh x hx)
      · simp only [Function.update_of_ne hx, Function.update_of_ne hy] at hxy
        exact h6 hxy
  · intro x
    obtain ⟨a', ha', hax⟩ := h7 x
    by_cases haz : a' = z
    · refine ⟨w, Finset.mem_erase.2 ⟨fun e => hzw e.symm, hw⟩, ?_⟩
      show S.comp w = S.comp x
      rw [hcz, ← haz, hax]
    · exact ⟨a', Finset.mem_erase.2 ⟨haz, ha'⟩, hax⟩
  · simp only [PMState.pot]
    rw [hcardE]
    linarith

/-- Every adversary move keeps the invariant and lowers the potential by at most one. -/
theorem pm_step_inv {n : ℕ} (S : PMState n) (a b : Fin n) (hI : S.Inv) :
    (S.step a b).2.Inv ∧ S.pot ≤ (S.step a b).2.pot + 1 := by
  unfold PMState.step
  by_cases hab : a = b
  · subst hab; rw [if_pos rfl]; exact pm_inv_same S hI a
  rw [if_neg hab]
  by_cases hcomp : S.comp a ≠ S.comp b
  · rw [if_pos hcomp]; exact pm_inv_merge S hI a b hcomp
  rw [if_neg hcomp]
  have hcomp' : S.comp a = S.comp b := not_not.1 hcomp
  by_cases hcol : S.col a ≠ S.col b
  · rw [if_pos hcol]; exact pm_inv_diffcol S hI a b hcomp' hcol
  rw [if_neg hcol]
  have hcol' : S.col a = S.col b := not_not.1 hcol
  by_cases hal : a ∈ S.alive ∧ b ∈ S.alive
  · rw [if_pos hal]
    have h4 := hI.2.2.2.1
    have hcard : (1 : ℤ) ≤ S.alive.card := by
      have : 0 < S.alive.card := Finset.card_pos.2 ⟨a, hal.1⟩
      exact_mod_cast this
    by_cases hv : a.val < b.val
    · rw [if_pos hv]
      apply pm_inv_kill S hI b a hal.2 hal.1 (fun e => hab e.symm) hcomp'
      · show (pmFam S.col (Function.update S.rk b ((n : ℤ) + S.alive.card - 1))).ans a b
          = PMAns.lt
        rw [pm_ans_fam, Function.update_of_ne hab, Function.update_self, h4 a hal.1]
        have : (a.val : ℤ) < n := by exact_mod_cast a.isLt
        rw [if_pos ⟨hcol', by linarith⟩]
      · exact hcomp'
      · exact Or.inr rfl
    · rw [if_neg hv]
      have hv' : b.val < a.val := by
        rcases Nat.lt_or_ge b.val a.val with h | h
        · exact h
        · exact absurd (Fin.ext (le_antisymm (not_lt.1 hv) h)).symm hab
      apply pm_inv_kill S hI a b hal.1 hal.2 hab hcomp'.symm
      · show (pmFam S.col (Function.update S.rk a ((n : ℤ) + S.alive.card - 1))).ans a b
          = PMAns.gt
        rw [pm_ans_fam, Function.update_of_ne (fun e => hab e.symm), Function.update_self,
          h4 b hal.2]
        have : (b.val : ℤ) < n := by exact_mod_cast b.isLt
        rw [if_neg (fun h => by linarith [h.2]), if_pos ⟨hcol'.symm, by linarith⟩]
      · exact hcomp'
      · exact Or.inl rfl
  · rw [if_neg hal]; exact pm_inv_dead S hI a b hcomp' hal

/-- At a leaf with positive potential, two realisations consistent with all answers have
different sets of minimal elements (so no output can be correct for both). -/
theorem pm_leaf {n : ℕ} (S : PMState n) (hI : S.Inv) (hpos : 0 < S.pot) :
    ∃ P₁ P₂ : PMPoset n, P₁.Width2 ∧ P₂.Width2 ∧ PMSat P₁ S.facts ∧ PMSat P₂ S.facts ∧
      P₁.minSet ≠ P₂.minSet := by
  have hI' := hI
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hI
  -- a "bad pair" of alive elements that can be put in the same chain
  have hbad : ∃ a ∈ S.alive, ∃ b ∈ S.alive, a ≠ b ∧ (S.comp a = S.comp b → S.col a = S.col b) := by
    by_contra hno
    push Not at hno
    have hA : S.alive.card ≤ 2 := by
      by_contra hc
      obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 (by omega : 2 < S.alive.card)
      have e1 := (hno x hx y hy hxy).2
      have e2 := (hno x hx z hz hxz).2
      have e3 := (hno y hy z hz hyz).2
      cases hcx : S.col x <;> cases hcy : S.col y <;> cases hcz : S.col z <;> simp_all
    have hC : (univ.image S.comp).card ≤ 1 := by
      apply Finset.card_le_one.2
      intro u hu v hv
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨a, ha, hax⟩ := h7 x
      obtain ⟨b, hb, hby⟩ := h7 y
      rw [← hax, ← hby]
      by_cases hab : a = b
      · rw [hab]
      · exact (hno a ha b hb hab).1
    simp only [PMState.pot] at hpos
    have : ((univ.image S.comp).card : ℤ) ≤ 1 := by exact_mod_cast hC
    have : (S.alive.card : ℤ) ≤ 2 := by exact_mod_cast hA
    linarith
  obtain ⟨a, ha, b, hb, hab, hcab⟩ := hbad
  set c' : Fin n → Bool := fun x => if S.comp x = S.comp b then
      (if S.col a = S.col b then S.col x else !S.col x) else S.col x with hc'
  have hceq : ∀ f ∈ S.facts, (c' f.1 = c' f.2.1 ↔ S.col f.1 = S.col f.2.1) := by
    intro f hf
    have hxy := h1 f hf
    simp only [hc', hxy]
    split_ifs <;> simp
  have hca : c' a = S.col a := by
    simp only [hc']
    by_cases h : S.comp a = S.comp b
    · rw [if_pos h, if_pos (hcab h)]
    · rw [if_neg h]
  have hcb : c' b = S.col a := by
    simp only [hc']
    cases hx : S.col a <;> cases hy : S.col b <;> simp
  have hsame : c' a = c' b := by rw [hca, hcb]
  have hnn : ∀ x, (0 : ℤ) ≤ S.rk x := by
    intro x
    by_cases hx : x ∈ S.alive
    · rw [h4 x hx]; exact Int.natCast_nonneg _
    · have := h5 x hx
      have : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg _
      have : (0 : ℤ) ≤ (S.alive.card : ℤ) := Int.natCast_nonneg _
      linarith
  have hneg : (-1 : ℤ) < (n : ℤ) + S.alive.card := by
    have : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg _
    have : (0 : ℤ) ≤ (S.alive.card : ℤ) := Int.natCast_nonneg _
    linarith
  have hinj : ∀ z, Function.Injective (Function.update S.rk z (-1)) := by
    intro z x y hxy
    by_cases hx : x = z
    · by_cases hy : y = z
      · rw [hx, hy]
      · subst hx
        simp only [Function.update_self, Function.update_of_ne hy] at hxy
        have := hnn y; linarith
    · by_cases hy : y = z
      · subst hy
        simp only [Function.update_self, Function.update_of_ne hx] at hxy
        have := hnn x; linarith
      · simp only [Function.update_of_ne hx, Function.update_of_ne hy] at hxy
        exact h6 hxy
  have hsat : ∀ z ∈ S.alive, PMSat (pmFam c' (Function.update S.rk z (-1))) S.facts := by
    intro z hz f hf
    rw [pm_rerank S hI' c' hceq z hz (-1) hneg f hf,
      pm_recolor S.facts S.col c' S.rk (fun g hg => hceq g hg) f hf]
    exact h2 f hf
  refine ⟨pmFam c' (Function.update S.rk a (-1)), pmFam c' (Function.update S.rk b (-1)),
    pm_fam_width2 _ _ (hinj a), pm_fam_width2 _ _ (hinj b), hsat a ha, hsat b hb, ?_⟩
  intro heq
  have hb1 : b ∉ (pmFam c' (Function.update S.rk a (-1))).minSet := by
    simp only [PMPoset.minSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall]
    refine ⟨a, ?_⟩
    simp only [pmFam, Function.update_self, Function.update_of_ne (fun e => hab e.symm)]
    have := hnn b
    simp only [hsame, true_and, Bool.not_eq_false, decide_eq_true_eq]
    linarith
  have hb2 : b ∈ (pmFam c' (Function.update S.rk b (-1))).minSet := by
    simp only [PMPoset.minSet, Finset.mem_filter, Finset.mem_univ, true_and]
    intro y
    simp only [pmFam, Function.update_self, decide_eq_false_iff_not, not_and, not_lt]
    intro _
    by_cases hy : y = b
    · rw [hy, Function.update_self]
    · rw [Function.update_of_ne hy]; have := hnn y; linarith
  rw [heq] at hb1
  exact hb1 hb2

/-- Main adversary lemma: against any decision tree that is correct on all width-2 posets
consistent with the answers so far, the adversary forces at least `pot` further queries. -/
theorem pm_main {n : ℕ} (T : PMTree n) : ∀ S : PMState n, S.Inv →
    (∀ P : PMPoset n, P.Width2 → PMSat P S.facts → T.run P = P.minSet) →
    ∃ P : PMPoset n, P.Width2 ∧ PMSat P S.facts ∧ S.pot ≤ (T.cost P : ℤ) := by
  induction T with
  | leaf s =>
    intro S hI hC
    by_cases hp : S.pot ≤ 0
    · refine ⟨pmFam S.col S.rk, pm_fam_width2 _ _ hI.2.2.2.2.2.1, hI.2.1, ?_⟩
      simp only [PMTree.cost, Nat.cast_zero]; exact hp
    · obtain ⟨P₁, P₂, hw1, hw2, hs1, hs2, hne⟩ := pm_leaf S hI (by linarith)
      have e1 := hC P₁ hw1 hs1
      have e2 := hC P₂ hw2 hs2
      simp only [PMTree.run] at e1 e2
      exact absurd (e1.symm.trans e2) hne
  | node a b k ih =>
    intro S hI hC
    obtain ⟨hI', hpot⟩ := pm_step_inv S a b hI
    have hF : (S.step a b).2.facts = (a, b, (S.step a b).1) :: S.facts := pm_step_facts S a b
    have hans : ∀ P : PMPoset n, PMSat P (S.step a b).2.facts → P.ans a b = (S.step a b).1 := by
      intro P hP
      have := hP _ (by rw [hF]; exact List.mem_cons.2 (Or.inl rfl))
      simpa using this
    have hold : ∀ P : PMPoset n, PMSat P (S.step a b).2.facts → PMSat P S.facts := by
      intro P hP f hf
      exact hP f (by rw [hF]; exact List.mem_cons.2 (Or.inr hf))
    have hC' : ∀ P : PMPoset n, P.Width2 → PMSat P (S.step a b).2.facts →
        (k (S.step a b).1).run P = P.minSet := by
      intro P hP hS
      have := hC P hP (hold P hS)
      simp only [PMTree.run, hans P hS] at this
      exact this
    obtain ⟨P, hP, hS, hcost⟩ := ih (S.step a b).1 (S.step a b).2 hI' hC'
    refine ⟨P, hP, hold P hS, ?_⟩
    simp only [PMTree.cost, hans P hS]
    push_cast
    linarith

/-- The adversary's initial state: every element is its own component and alive. -/
def pmInit (n : ℕ) : PMState n where
  col := fun _ => false
  rk := fun x => (x.val : ℤ)
  comp := id
  alive := univ
  facts := []

theorem pm_init_inv (n : ℕ) : (pmInit n).Inv := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf; simp [pmInit] at hf
  · intro f hf; simp [pmInit] at hf
  · intro f hf; simp [pmInit] at hf
  · intro x _; rfl
  · intro x hx; simp [pmInit] at hx
  · intro x y h; exact Fin.ext (by simpa [pmInit] using h)
  · intro x; exact ⟨x, Finset.mem_univ _, rfl⟩

theorem pm_init_pot (n : ℕ) : (pmInit n).pot = 2 * (n : ℤ) - 3 := by
  simp only [PMState.pot, pmInit, Finset.image_id, Finset.card_univ, Fintype.card_fin]
  ring

/-- **Deterministic lower bound for 1-selection at width 2.**  Every deterministic
comparison algorithm that finds the set of minimal elements of every poset of width at
most `2` on `n` elements makes at least `2n − 3` queries on some such poset.
(arXiv 0707.1532 proves `(w+1)n/2 − w = 3n/2 − 2` for `w = 2`.) -/
theorem pm_lower_bound {n : ℕ} (T : PMTree n) (hT : T.Correct2) :
    ∃ P : PMPoset n, P.Width2 ∧ 2 * (n : ℤ) - 3 ≤ T.cost P := by
  obtain ⟨P, hP, _, h⟩ := pm_main T (pmInit n) (pm_init_inv n)
    (fun P hP _ => hT P hP)
  exact ⟨P, hP, by rw [← pm_init_pot]; exact h⟩

/-- **The conjecture of arXiv 0707.1532 (Section 4) that the deterministic lower bound
`(w+1)n/2 − w` for finding the minimal elements is tight fails already for `w = 2`:**
there is no constant `C` such that for every `n` some correct deterministic algorithm uses
at most `(w+1)n/2 − w + C = 3n/2 − 2 + C` queries on every width-2 poset. -/
theorem pm_conjecture_false :
    ¬ ∃ C : ℕ, ∀ n : ℕ, ∃ T : PMTree n, T.Correct2 ∧
      ∀ P : PMPoset n, P.Width2 → 2 * (T.cost P : ℤ) ≤ 3 * (n : ℤ) - 4 + 2 * C := by
  rintro ⟨C, hC⟩
  obtain ⟨T, hT, hle⟩ := hC (2 * C + 3)
  obtain ⟨P, hP, hlow⟩ := pm_lower_bound T hT
  have := hle P hP
  push_cast at hlow this
  linarith

/-- `a ≺ b` excludes `b ≺ a`. -/
theorem pm_asymm {n : ℕ} (P : PMPoset n) (a b : Fin n) (h : P.lt a b = true) :
    P.lt b a = false := by
  cases h' : P.lt b a
  · rfl
  · have := P.trans a b a h h'
    rw [P.irrefl] at this
    exact absurd this (by simp)

theorem pm_ans_lt {n : ℕ} (P : PMPoset n) (a b : Fin n) (h : P.ans a b = PMAns.lt) :
    P.lt a b = true ∧ P.lt b a = false := by
  unfold PMPoset.ans at h
  have hasym := pm_asymm P a b
  cases h1 : P.lt a b <;> cases h2 : P.lt b a <;> simp_all

theorem pm_ans_gt {n : ℕ} (P : PMPoset n) (a b : Fin n) (h : P.ans a b = PMAns.gt) :
    P.lt a b = false ∧ P.lt b a = true := by
  unfold PMPoset.ans at h
  cases h1 : P.lt a b <;> cases h2 : P.lt b a <;> simp_all

theorem pm_ans_inc {n : ℕ} (P : PMPoset n) (a b : Fin n) (h : P.ans a b = PMAns.inc) :
    P.lt a b = false ∧ P.lt b a = false := by
  unfold PMPoset.ans at h
  cases h1 : P.lt a b <;> cases h2 : P.lt b a <;> simp_all

/-- Minimal elements of the prefix `{0, …, k−1}`. -/
def pmMinPre {n : ℕ} (P : PMPoset n) (k : ℕ) : Finset (Fin n) :=
  univ.filter (fun a => a.val < k ∧ ∀ b : Fin n, b.val < k → P.lt b a = false)

theorem pm_minPre_n {n : ℕ} (P : PMPoset n) : pmMinPre P n = P.minSet := by
  ext a
  simp [pmMinPre, PMPoset.minSet]

/-- Every element of a prefix lies above (or is) a minimal element of that prefix. -/
theorem pm_exists_min_below {n : ℕ} (P : PMPoset n) (k : ℕ) (b : Fin n) (hb : b.val < k) :
    ∃ t ∈ pmMinPre P k, t = b ∨ P.lt t b = true := by
  set D : Finset (Fin n) := univ.filter (fun c => c.val < k ∧ (c = b ∨ P.lt c b = true))
    with hD
  have hbD : b ∈ D := by simp [hD, hb]
  obtain ⟨c, hcD, hcmin⟩ := Finset.exists_min_image D
    (fun c => (univ.filter (fun d => P.lt d c = true)).card) ⟨b, hbD⟩
  simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and] at hcD
  refine ⟨c, ?_, hcD.2⟩
  simp only [pmMinPre, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hcD.1, fun d hd => ?_⟩
  by_contra hdc
  have hdc' : P.lt d c = true := by simpa using hdc
  have hdD : d ∈ D := by
    simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hd, Or.inr ?_⟩
    rcases hcD.2 with e | e
    · rw [← e]; exact hdc'
    · exact P.trans d c b hdc' e
  have hle := hcmin d hdD
  have hsub : univ.filter (fun e => P.lt e d = true) ⊂ univ.filter (fun e => P.lt e c = true) := by
    refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨d, ?_, ?_⟩
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact P.trans e d c he hdc'
    · simp [hdc']
    · simp [P.irrefl]
  have := Finset.card_lt_card hsub
  omega

theorem pm_minPre_succ {n : ℕ} (P : PMPoset n) (k : ℕ) (hk : k < n) (a : Fin n) :
    a ∈ pmMinPre P (k + 1) ↔
      (a ∈ pmMinPre P k ∧ P.lt ⟨k, hk⟩ a = false) ∨
      (a = ⟨k, hk⟩ ∧ ∀ t ∈ pmMinPre P k, P.lt t ⟨k, hk⟩ = false) := by
  simp only [pmMinPre, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨ha, hmin⟩
    by_cases hak : a.val < k
    · left
      exact ⟨⟨hak, fun b hb => hmin b (by omega)⟩, hmin _ (by simp)⟩
    · right
      have hax : a = ⟨k, hk⟩ := Fin.ext (by simp; omega)
      refine ⟨hax, fun t ht => ?_⟩
      rw [← hax]; exact hmin t (by omega)
  · rintro (⟨⟨hak, hmin⟩, hx⟩ | ⟨hax, hmin⟩)
    · refine ⟨by omega, fun b hb => ?_⟩
      by_cases hbk : b.val < k
      · exact hmin b hbk
      · have : b = ⟨k, hk⟩ := Fin.ext (by simp; omega)
        rw [this]; exact hx
    · subst hax
      refine ⟨by simp, fun b hb => ?_⟩
      by_cases hbk : b.val < k
      · by_contra hbx
        have hbx' : P.lt b ⟨k, hk⟩ = true := by simpa using hbx
        obtain ⟨t, ht, htb⟩ := pm_exists_min_below P k b hbk
        have : P.lt t ⟨k, hk⟩ = true := by
          rcases htb with e | e
          · rw [e]; exact hbx'
          · exact P.trans _ _ _ e hbx'
        rw [hmin t (by simpa [pmMinPre] using ht)] at this
        exact absurd this (by simp)
      · have : b = ⟨k, hk⟩ := Fin.ext (by simp; omega)
        rw [this]; exact P.irrefl _

/-- The candidate-list algorithm (Theorem 11 of arXiv 0707.1532, for width 2): scan the
elements in order, keeping the (at most two) minimal elements of the prefix; a new element is
compared with the candidates one by one. `m` is the number of elements still to scan. -/
def pmAlg {n : ℕ} : ℕ → ℕ → List (Fin n) → PMTree n := fun
  | 0, _, cs => PMTree.leaf cs.toFinset
  | m + 1, k, cs =>
    if h : k < n then
      match cs with
      | [] => pmAlg m (k + 1) [⟨k, h⟩]
      | [t] => PMTree.node ⟨k, h⟩ t (fun r => match r with
          | PMAns.lt => pmAlg m (k + 1) [⟨k, h⟩]
          | PMAns.gt => pmAlg m (k + 1) [t]
          | PMAns.inc => pmAlg m (k + 1) [t, ⟨k, h⟩])
      | [t1, t2] => PMTree.node ⟨k, h⟩ t1 (fun r => match r with
          | PMAns.gt => pmAlg m (k + 1) [t1, t2]
          | PMAns.lt => PMTree.node ⟨k, h⟩ t2 (fun r2 => match r2 with
              | PMAns.lt => pmAlg m (k + 1) [⟨k, h⟩]
              | PMAns.gt => pmAlg m (k + 1) [t1, t2]
              | PMAns.inc => pmAlg m (k + 1) [t2, ⟨k, h⟩])
          | PMAns.inc => PMTree.node ⟨k, h⟩ t2 (fun r2 => match r2 with
              | PMAns.gt => pmAlg m (k + 1) [t1, t2]
              | PMAns.lt => pmAlg m (k + 1) [t1, ⟨k, h⟩]
              | PMAns.inc => pmAlg m (k + 1) [t1, t2]))
      | _ => PMTree.leaf ∅
    else PMTree.leaf cs.toFinset

/-- Cost bound: at most two queries per element, one for the second element, none for the
first. -/
theorem pm_alg_cost {n : ℕ} (P : PMPoset n) : ∀ (m k : ℕ) (cs : List (Fin n)),
    cs.length ≤ 2 →
    ((pmAlg m k cs).cost P : ℤ) ≤ max 0 (2 * (m : ℤ) -
      (if cs.length = 0 then 3 else if cs.length = 1 then 1 else 0)) := by
  intro m
  induction m with
  | zero =>
    intro k cs _
    simp [pmAlg, PMTree.cost]
  | succ m ih =>
    intro k cs hlen
    by_cases hk : k < n
    · rcases cs with _ | ⟨t, _ | ⟨t2, _ | ⟨t3, rest⟩⟩⟩
      · have := ih (k + 1) [⟨k, hk⟩] (by simp)
        simp only [pmAlg, dif_pos hk]
        simp at this ⊢
        omega
      · have h1 := ih (k + 1) [⟨k, hk⟩] (by simp)
        have h2 := ih (k + 1) [t] (by simp)
        have h3 := ih (k + 1) [t, ⟨k, hk⟩] (by simp)
        simp only [pmAlg, dif_pos hk, PMTree.cost]
        simp at h1 h2 h3 ⊢
        cases P.ans ⟨k, hk⟩ t <;> simp <;> push_cast <;> omega
      · have h1 := ih (k + 1) [⟨k, hk⟩] (by simp)
        have h2 := ih (k + 1) [t, t2] (by simp)
        have h3 := ih (k + 1) [t2, ⟨k, hk⟩] (by simp)
        have h4 := ih (k + 1) [t, ⟨k, hk⟩] (by simp)
        simp only [pmAlg, dif_pos hk, PMTree.cost]
        simp at h1 h2 h3 h4 ⊢
        cases P.ans ⟨k, hk⟩ t <;> (try simp [PMTree.cost]) <;>
          cases P.ans ⟨k, hk⟩ t2 <;> (try simp) <;> push_cast <;> omega
      · simp at hlen
    · simp only [pmAlg, dif_neg hk, PMTree.cost]
      simp

theorem pm_step_eq {n : ℕ} (P : PMPoset n) (k : ℕ) (hk : k < n) (old new : List (Fin n))
    (hold : old.toFinset = pmMinPre P k)
    (h : ∀ a, a ∈ new ↔ (a ∈ old ∧ P.lt ⟨k, hk⟩ a = false) ∨
      (a = ⟨k, hk⟩ ∧ ∀ t ∈ old, P.lt t ⟨k, hk⟩ = false)) :
    new.toFinset = pmMinPre P (k + 1) := by
  ext a
  rw [List.mem_toFinset, h a, pm_minPre_succ P k hk, ← hold]
  simp only [List.mem_toFinset]

theorem pm_mem_minPre {n : ℕ} (P : PMPoset n) (k : ℕ) (t : Fin n) (ht : t ∈ pmMinPre P k) :
    t.val < k ∧ ∀ b : Fin n, b.val < k → P.lt b t = false := by
  simpa [pmMinPre] using ht

/-- Correctness of the candidate-list algorithm on width-2 posets. -/
theorem pm_alg_run {n : ℕ} (P : PMPoset n) (hP : P.Width2) : ∀ (m k : ℕ) (cs : List (Fin n)),
    k + m = n → cs.length ≤ 2 → cs.Nodup → cs.toFinset = pmMinPre P k →
    (pmAlg m k cs).run P = pmMinPre P n := by
  intro m
  induction m with
  | zero =>
    intro k cs hkm _ _ hcs
    simp only [Nat.add_zero] at hkm
    subst hkm
    simp only [pmAlg, PMTree.run]
    exact hcs
  | succ m ih =>
    intro k cs hkm hlen hnd hcs
    have hk : k < n := by omega
    set x : Fin n := ⟨k, hk⟩ with hx
    rcases cs with _ | ⟨t, _ | ⟨t2, _ | ⟨t3, rest⟩⟩⟩
    · simp only [pmAlg, dif_pos hk]
      refine ih (k + 1) [x] (by omega) (by simp) (by simp)
        (pm_step_eq P k hk [] [x] hcs (fun a => ?_))
      simp [hx]
    · have ht := pm_mem_minPre P k t (by rw [← hcs]; simp)
      have hxt : x ≠ t := fun e => by rw [← e, hx] at ht; simp at ht
      simp only [pmAlg, dif_pos hk, PMTree.run]
      cases hr : P.ans x t
      · obtain ⟨f1, f2⟩ := pm_ans_lt P x t hr
        refine ih (k + 1) [x] (by omega) (by simp) (by simp)
          (pm_step_eq P k hk [t] [x] hcs (fun a => ?_))
        clear ih hcs hP
        rw [← hx]
        by_cases e1 : a = x <;> by_cases e2 : a = t <;> simp_all
      · obtain ⟨f1, f2⟩ := pm_ans_gt P x t hr
        refine ih (k + 1) [t] (by omega) (by simp) (by simp)
          (pm_step_eq P k hk [t] [t] hcs (fun a => ?_))
        clear ih hcs hP
        rw [← hx]
        by_cases e1 : a = x <;> by_cases e2 : a = t <;> simp_all
      · obtain ⟨f1, f2⟩ := pm_ans_inc P x t hr
        refine ih (k + 1) [t, x] (by omega) (by simp) (by simp [Ne.symm hxt])
          (pm_step_eq P k hk [t] [t, x] hcs (fun a => ?_))
        clear ih hcs hP
        rw [← hx]
        by_cases e1 : a = x <;> by_cases e2 : a = t <;> simp_all
    · have ht := pm_mem_minPre P k t (by rw [← hcs]; simp)
      have ht2 := pm_mem_minPre P k t2 (by rw [← hcs]; simp)
      have hxt : x ≠ t := fun e => by rw [← e, hx] at ht; simp at ht
      have hxt2 : x ≠ t2 := fun e => by rw [← e, hx] at ht2; simp at ht2
      have h12 : t ≠ t2 := by simpa using hnd
      have l12 : P.lt t t2 = false := ht2.2 t ht.1
      have l21 : P.lt t2 t = false := ht.2 t2 ht2.1
      simp only [pmAlg, dif_pos hk, PMTree.run]
      cases hr : P.ans x t
      · -- x ≺ t
        obtain ⟨f1, f2⟩ := pm_ans_lt P x t hr
        simp only [PMTree.run]
        cases hr2 : P.ans x t2
        · obtain ⟨g1, g2⟩ := pm_ans_lt P x t2 hr2
          refine ih (k + 1) [x] (by omega) (by simp) (by simp)
            (pm_step_eq P k hk [t, t2] [x] hcs (fun a => ?_))
          clear ih hcs hP
          rw [← hx]
          by_cases e1 : a = x <;> by_cases e2 : a = t <;> by_cases e3 : a = t2 <;> simp_all
        · obtain ⟨g1, g2⟩ := pm_ans_gt P x t2 hr2
          have := P.trans _ _ _ g2 f1
          rw [l21] at this
          exact absurd this (by simp)
        · obtain ⟨g1, g2⟩ := pm_ans_inc P x t2 hr2
          refine ih (k + 1) [t2, x] (by omega) (by simp) (by simp [Ne.symm hxt2])
            (pm_step_eq P k hk [t, t2] [t2, x] hcs (fun a => ?_))
          clear ih hcs hP
          rw [← hx]
          by_cases e1 : a = x <;> by_cases e2 : a = t <;> by_cases e3 : a = t2 <;> simp_all
      · -- t ≺ x
        obtain ⟨f1, f2⟩ := pm_ans_gt P x t hr
        have g1 : P.lt x t2 = false := by
          cases h : P.lt x t2
          · rfl
          · have := P.trans _ _ _ f2 h
            rw [l12] at this
            exact absurd this (by simp)
        refine ih (k + 1) [t, t2] (by omega) (by simp) (by simp [h12])
          (pm_step_eq P k hk [t, t2] [t, t2] hcs (fun a => ?_))
        clear ih hcs hP
        rw [← hx]
        by_cases e1 : a = x <;> by_cases e2 : a = t <;> by_cases e3 : a = t2 <;> simp_all
      · -- x ∥ t
        obtain ⟨f1, f2⟩ := pm_ans_inc P x t hr
        simp only [PMTree.run]
        cases hr2 : P.ans x t2
        · obtain ⟨g1, g2⟩ := pm_ans_lt P x t2 hr2
          refine ih (k + 1) [t, x] (by omega) (by simp) (by simp [Ne.symm hxt])
            (pm_step_eq P k hk [t, t2] [t, x] hcs (fun a => ?_))
          clear ih hcs hP
          rw [← hx]
          by_cases e1 : a = x <;> by_cases e2 : a = t <;> by_cases e3 : a = t2 <;> simp_all
        · obtain ⟨g1, g2⟩ := pm_ans_gt P x t2 hr2
          refine ih (k + 1) [t, t2] (by omega) (by simp) (by simp [h12])
            (pm_step_eq P k hk [t, t2] [t, t2] hcs (fun a => ?_))
          clear ih hcs hP
          rw [← hx]
          by_cases e1 : a = x <;> by_cases e2 : a = t <;> by_cases e3 : a = t2 <;> simp_all
        · obtain ⟨g1, g2⟩ := pm_ans_inc P x t2 hr2
          exfalso
          rcases hP x t t2 hxt h12 hxt2 with h | h | h | h | h | h <;> simp_all
    · simp at hlen

/-- The algorithm is correct on every width-2 poset. -/
theorem pm_alg_correct (n : ℕ) : (pmAlg (n := n) n 0 []).Correct2 := by
  intro P hP
  rw [← pm_minPre_n]
  exact pm_alg_run P hP n 0 [] (by omega) (by simp) (by simp)
    (by ext a; simp [pmMinPre])

/-- The algorithm makes at most `2n − 3` queries (for `n ≥ 2`). -/
theorem pm_alg_cost_le (n : ℕ) (hn : 2 ≤ n) (P : PMPoset n) :
    ((pmAlg (n := n) n 0 []).cost P : ℤ) ≤ 2 * (n : ℤ) - 3 := by
  have := pm_alg_cost P n 0 [] (by simp)
  simp at this
  have h2 : (2 : ℤ) ≤ n := by exact_mod_cast hn
  rcases this with h | h
  · rw [h]; push_cast; omega
  · exact h

/-- **Exact deterministic complexity at width 2.**  For every `n ≥ 2`, the worst-case number
of comparison queries needed by a deterministic algorithm to find all minimal elements of an
`n`-element poset of width at most `2` is exactly `2n − 3`: the candidate-list algorithm
achieves it, and no correct algorithm does better. -/
theorem pm_exact_complexity (n : ℕ) (hn : 2 ≤ n) :
    (∃ T : PMTree n, T.Correct2 ∧ ∀ P : PMPoset n, P.Width2 → (T.cost P : ℤ) ≤ 2 * (n : ℤ) - 3)
    ∧ (∀ T : PMTree n, T.Correct2 → ∃ P : PMPoset n, P.Width2 ∧ 2 * (n : ℤ) - 3 ≤ T.cost P) :=
  ⟨⟨pmAlg n 0 [], pm_alg_correct n, fun P _ => pm_alg_cost_le n hn P⟩,
    fun T hT => pm_lower_bound T hT⟩

#print axioms pm_lower_bound
#print axioms pm_conjecture_false
#print axioms pm_exact_complexity
