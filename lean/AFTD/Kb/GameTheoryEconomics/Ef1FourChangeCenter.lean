import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# ef1_four_change_center

Topic: fair_division   Node: 20fa591dc7c5

Provenance: helper lemma. IN-3261, OP-4560, Section 8 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Six-axis support reduction in state/campaigns/ef1_arbitrary_valuations_four_agents/change-center.md.

Consider the parity sums of one function on all products of pairs of destinations for six distinguishable items. Mark any individual item and destination incidences low. Suppose on every nonzero product with all pairs sharing a center, each leaf is used at least twice. If used exactly twice, its two incidences must be high and there must be some low endpoint. Then every product has zero parity, including products without a common center.
-/

namespace EfChangeCenter

open Finset

/- The axis type can be Fin 6 or the subtype of holes of a fixed board. -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- With all other pairs fixed, a product is nonzero precisely when the
two endpoints of this pair have different slice parities. -/
def Cuts (f : (ι → Fin 4) → (ι → Fin 4) → Prop) : Prop :=
  ∀ (i : ι) (c x : ι → Fin 4), ∃ q : Fin 4 → ZMod 2,
    ∀ d y : ι → Fin 4, (∀ j, j ≠ i → d j = c j ∧ y j = x j) →
      (f d y ↔ q (d i) ≠ q (y i))

def hits (x : ι → Fin 4) (a : Fin 4) : Finset ι :=
  univ.filter (fun i => x i = a)

/-- Consequences of a supported triple omitting each noncentral label
when all four starting bases are low. The last witness only needs one
low endpoint. Its location relative to the two hits is immaterial. -/
def Supports (f : (ι → Fin 4) → (ι → Fin 4) → Prop)
    (low : ι → Fin 4 → Prop) : Prop :=
  ∀ (p : Fin 4) (x : ι → Fin 4), f (fun _ => p) x →
    ∀ a : Fin 4, a ≠ p → 2 ≤ (hits x a).card ∧
      ((hits x a).card = 2 →
        (∀ i, x i = a → ¬ low i a) ∧ (∃ i, low i p ∨ low i (x i)))

variable {f : (ι → Fin 4) → (ι → Fin 4) → Prop} {low : ι → Fin 4 → Prop}

omit [DecidableEq ι] in
lemma paired (size : Fintype.card ι = 6) (supp : Supports f low)
    {p : Fin 4} {x : ι → Fin 4} (nz : f (fun _ => p) x)
    {a : Fin 4} (ha : a ≠ p) : (hits x a).card = 2 := by
  let t := (univ : Finset (Fin 4)).erase p
  have ht : t.card = 3 := by
    simp [t, card_erase_of_mem (mem_univ p)]
  have total : (∑ b ∈ t, (hits x b).card) ≤ 6 := by
    unfold hits
    rw [sum_card_fiberwise_eq_card_filter]
    exact (card_filter_le _ _).trans (by rw [card_univ, size])
  have lb (b) (hb : b ∈ t) : 2 ≤ (hits x b).card :=
    (supp p x nz b (mem_erase.mp hb).1).1
  have mem : a ∈ t := mem_erase.mpr ⟨ha, mem_univ _⟩
  by_contra bad
  have gt : (∑ _b ∈ t, (2 : ℕ)) < ∑ b ∈ t, (hits x b).card :=
    sum_lt_sum lb ⟨a, mem, lt_of_le_of_ne (lb a mem) (Ne.symm bad)⟩
  have six : (∑ _b ∈ t, (2 : ℕ)) = 6 := by simp [ht]
  rw [six] at gt
  exact (not_lt_of_ge total) gt

/-- Switch the center on S. A pair with leaf a reverses orientation. -/
def centers (p a : Fin 4) (S : Finset ι) : ι → Fin 4 :=
  fun i => if i ∈ S then a else p

def leaves (p a : Fin 4) (S : Finset ι) (x : ι → Fin 4) : ι → Fin 4 :=
  fun i => if i ∈ S ∧ x i = a then p else x i

/-- The induction covers all vectors with at least two a's. An extra
term with a third a can therefore be pulled back through prior switches
to a constant-center product, where it vanishes by counting. -/
lemma switch (size : Fintype.card ι = 6) (cuts : Cuts f) (supp : Supports f low)
    {p a : Fin 4} (ha : a ≠ p) (S : Finset ι) :
    ∀ x : ι → Fin 4, 2 ≤ (hits x a).card →
      (f (centers p a S) (leaves p a S x) ↔ f (fun _ => p) x) := by
  induction S using Finset.induction_on with
  | empty =>
    intro x _
    have h : centers p a (∅ : Finset ι) = fun _ => p := by funext i; simp [centers]
    have g : leaves p a ∅ x = x := by funext i; simp [leaves]
    rw [h,g]
  | @insert i S hi ih =>
    intro x hx
    obtain ⟨q, hq⟩ := cuts i (centers p a S) (leaves p a S x)
    have old : f (centers p a S) (leaves p a S x) ↔ q p ≠ q (x i) := by
      simpa [centers, leaves, hi] using
        hq (centers p a S) (leaves p a S x) (fun _ _ => ⟨rfl, rfl⟩)
    have step : f (centers p a (insert i S)) (leaves p a (insert i S) x) ↔
        q a ≠ q (if x i = a then p else x i) := by
      have h := hq (centers p a (insert i S)) (leaves p a (insert i S) x)
        (fun j hj => by simp [centers, leaves, hj])
      simpa [centers, leaves] using h
    refine step.trans (Iff.trans ?_ (old.symm.trans (ih x hx)))
    by_cases e : x i = a
    · rw [if_pos e, e]
      exact ne_comm
    let y := Function.update x i a
    have more : (hits x a).card < (hits y a).card := by
      have sub : hits x a ⊆ hits y a := by
        intro j hj
        by_cases h : j = i
        · subst j
          simp [hits, y]
        simpa [hits, y, h] using hj
      exact card_lt_card ((ssubset_iff_of_subset sub).mpr
        ⟨i, by simp [hits, y], by simp [hits, e]⟩)
    have extra : f (centers p a S) (leaves p a S y) ↔ q p ≠ q a := by
      have h := hq (centers p a S) (leaves p a S y)
        (fun j hj => by simp [leaves, y, hj])
      simpa [centers, leaves, hi, y] using h
    have eq : q p = q a := by
      by_contra ne
      have nz := (ih y (hx.trans more.le)).mp (extra.mpr ne)
      exact (ne_of_lt (lt_of_le_of_lt hx more)) (paired size supp nz ha).symm
    rw [if_neg e, eq]

/-- A common nonzero star cannot satisfy the all-low triple conditions. -/
theorem impossible (size : Fintype.card ι = 6) (cuts : Cuts f) (supp : Supports f low)
    (p : Fin 4) (x : ι → Fin 4) : ¬ f (fun _ => p) x := by
  intro nz
  have off (i : ι) : x i ≠ p := by
    obtain ⟨q, hq⟩ := cuts i (fun _ => p) x
    have ne : q p ≠ q (x i) := (hq (fun _ => p) x (fun _ _ => ⟨rfl, rfl⟩)).mp nz
    exact fun eq => ne (congrArg q eq.symm)
  have highLeaf (i : ι) : ¬ low i (x i) :=
    ((supp p x nz (x i) (off i)).2 (paired size supp nz (off i))).1 i rfl
  have highCenter (i : ι) : ¬ low i p := by
    let a := x i
    let y := fun j => if x j = a then p else x j
    have ha : a ≠ p := off i
    have live : f (fun _ => a) y := by
      have h : centers p a (univ : Finset ι) = fun _ => a := by funext j; simp [centers]
      have g : leaves p a univ x = y := by funext j; simp [leaves,y]
      rw [← h,← g]
      exact (switch size cuts supp ha univ x (supp p x nz a ha).1).mpr nz
    exact ((supp a y live p ha.symm).2 (paired size supp live ha.symm)).1 i
      (by simp [y, a])
  obtain ⟨a, ha⟩ := exists_ne p
  obtain ⟨i, h⟩ := ((supp p x nz a ha).2 (paired size supp nz ha)).2
  exact h.elim (highCenter i) (highLeaf i)

end EfChangeCenter

namespace EfChangeCenter

open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nonzero mixed difference of a fixed function on assignments. -/
def active (g : (ι → Fin 4) → ZMod 2) (c x : ι → Fin 4) : Prop :=
  (∑ S ∈ (univ : Finset ι).powerset, g (fun j => if j ∈ S then x j else c j)) ≠ 0

lemma activeCuts (g : (ι → Fin 4) → ZMod 2) : Cuts (active g) := by
  intro i c x
  let q : Fin 4 → ZMod 2 := fun b =>
    ∑ S ∈ (univ.erase i).powerset,
      g (fun j => if j = i then b else if j ∈ S then x j else c j)
  refine ⟨q, ?_⟩
  intro d y agree
  have split :
      (∑ S ∈ (univ : Finset ι).powerset, g (fun j => if j ∈ S then y j else d j))
        = q (d i) + q (y i) := by
    rw [← insert_erase (mem_univ i), sum_powerset_insert (notMem_erase i univ)]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine sum_congr rfl fun S hS => congrArg g ?_
      funext j
      by_cases hj : j = i
      · subst j
        have out : i ∉ S := fun h => notMem_erase i univ (mem_powerset.mp hS h)
        simp [out]
      simp [hj, (agree j hj).1, (agree j hj).2]
    · refine sum_congr rfl fun S _ => congrArg g ?_
      funext j
      by_cases hj : j = i
      · subst j
        simp
      simp [hj, (agree j hj).1, (agree j hj).2]
  have twice (z : ZMod 2) : z + z = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  unfold active
  rw [split]
  constructor
  · intro nz e
    exact nz (by rw [e, twice])
  · intro ne zero
    exact ne (add_right_cancel (zero.trans (twice _).symm))

/-- Vanishing on every star at one center implies vanishing everywhere. -/
lemma extend {f : (ι → Fin 4) → (ι → Fin 4) → Prop} (cuts : Cuts f)
    {p : Fin 4} (zero : ∀ x, ¬ f (fun _ => p) x) (c x : ι → Fin 4) : ¬ f c x := by
  have all (S : Finset ι) : ∀ y, ¬ f (fun j => if j ∈ S then c j else p) y := by
    induction S using Finset.induction_on with
    | empty => simpa using zero
    | @insert i S _ ih =>
      intro y nz
      let d := fun j => if j ∈ S then c j else p
      obtain ⟨q, hq⟩ := cuts i d y
      have eq (b : Fin 4) : q (d i) = q b := by
        by_contra ne
        have h := hq d (Function.update y i b) (fun j hj => by simp [hj])
        exact ih _ (h.mpr (by simpa using ne))
      have h := hq (fun j => if j ∈ insert i S then c j else p) y
        (fun j hj => by simp [d, hj])
      exact h.mp nz ((eq _).symm.trans (eq _))
  simpa using all univ x

end EfChangeCenter

open EfChangeCenter in
theorem ef1_four_change_center {ι : Type*} [Fintype ι] [DecidableEq ι]
    (size : Fintype.card ι = 6) (g : (ι → Fin 4) → ZMod 2)
    (low : ι → Fin 4 → Prop) (supp : Supports (active g) low)
    (c x : ι → Fin 4) : ¬ active g c x :=
  EfChangeCenter.extend (activeCuts g) (impossible size (activeCuts g) supp 0) c x
