import AFTD.Prelude

/-!
# st_donor_obstruction

Topic: graphs   Node: 21994e6a43d6

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. Experiments 103287 and 103289 on concentration of row exchanges.

Given rows R of natural positions and a set I of internal positions, suppose m middle rows and n donor rows satisfy STDonors.Pattern R I middle donor. If n < m then there is no relation F, omission set O and selected contact family D satisfying STDonors.Choice R I F O D.
-/

namespace STDonors
variable {α : Type*} {m n : ℕ}

def Eligible (R : α → Finset ℕ) (p : ℕ) (t : α) : Prop :=
  0 < p ∧ p-1 ∈ R t ∧ p+1 ∈ R t

def Near (i p : ℕ) : Prop := i ≤ p+1 ∧ p ≤ i+1

def Sole (R : α → Finset ℕ) (i : ℕ) (t : α) : Prop :=
  ∀ u, i ∈ R u ↔ u = t

-- I contains the internal positions where parity must be supplied.
-- Each middle row has odd size. Each of its positions i is private,
-- and the two flanks are private to a common donor. No other possible
-- switch block intersects the three positions around i.
structure Pattern (R : α → Finset ℕ) (I : Set ℕ)
    (middle : Fin m → α) (donor : Fin n → α) : Prop where
  distinct : Function.Injective middle
  odd : ∀ j, Odd (R (middle j)).card
  inside : ∀ j, ∀ i ∈ R (middle j), 0 < i ∧ i-1 ∈ I ∧ i ∈ I ∧ i+1 ∈ I
  own : ∀ j, ∀ i ∈ R (middle j), Sole R i (middle j)
  sides : ∀ j, ∀ i ∈ R (middle j), ∃ d,
    Sole R (i-1) (donor d) ∧ Sole R (i+1) (donor d)
  separate : ∀ j, ∀ i ∈ R (middle j), ∀ p t, Eligible R p t →
    i ≤ p+2 → p ≤ i+2 → p = i

-- Necessary conditions only. F records switches, O omissions, and D
-- the retained contacts. At an ordinary mandatory position it suffices
-- to ask for one contact. The cut condition is used only for a single
-- omission whose two flanks would be joined through one retained row.
structure Choice (R : α → Finset ℕ) (I : Set ℕ)
    (F : ℕ → α → Prop) (O : Set ℕ) (D : α → Finset ℕ) : Prop where
  legal : ∀ p t, F p t → Eligible R p t
  once : ∀ p q t, F p t → F q t → p = q
  sub : ∀ t, D t ⊆ R t
  parity : ∀ t, (∀ p, ¬ F p t) → Even (D t).card
  mandatory : ∀ i ∈ I, i ∉ O → (∀ p t, F p t → ¬ Near i p) → ∃ t, i ∈ D t
  apart : ∀ i ∈ O, i+1 ∉ O
  noLoop : ∀ i ∈ O, ∀ t, i-1 ∈ D t → i+1 ∈ D t → False

variable {R : α → Finset ℕ} {I : Set ℕ}
  {middle : Fin m → α} {donor : Fin n → α}
  {F : ℕ → α → Prop} {O : Set ℕ} {D : α → Finset ℕ}

private lemma needs_donor (g : Pattern R I middle donor) (c : Choice R I F O D)
    (j : Fin m) : ∃ d : Fin n, ∃ i ∈ R (middle j), F i (donor d) := by
  by_contra missing
  have clearBlock (i : ℕ) (hi : i ∈ R (middle j)) (p : ℕ) (t : α)
      (use : F p t) (ip : i ≤ p+2) (pi : p ≤ i+2) : False := by
    have eligible := c.legal p t use
    have eq := g.separate j i hi p t eligible ip pi
    subst p
    obtain ⟨d,left,_⟩ := g.sides j i hi
    have row : t = donor d := (left t).mp eligible.2.1
    exact missing ⟨d,i,hi,row ▸ use⟩
  have keep (i : ℕ) (hi : i ∈ R (middle j)) (v : ℕ) (hv : v ∈ I)
      (near : Near v i) (no : v ∉ O) (t : α) (sole : Sole R v t) : v ∈ D t := by
    have safe : ∀ p u, F p u → ¬ Near v p := by
      intro p u use adj
      unfold Near at near adj
      exact clearBlock i hi p u use (by omega) (by omega)
    obtain ⟨u,hu⟩ := c.mandatory v hv no safe
    have eq : u = t := (sole u).mp (c.sub u hu)
    exact eq ▸ hu
  have full : R (middle j) ⊆ D (middle j) := by
    intro i hi
    obtain ⟨pos,hl,hc,hr⟩ := g.inside j i hi
    have no : i ∉ O := by
      intro omitted
      have nl : i-1 ∉ O := by
        intro h
        exact c.apart _ h (by rwa [show i-1+1 = i by omega])
      have nr := c.apart i omitted
      obtain ⟨d,left,right⟩ := g.sides j i hi
      exact c.noLoop i omitted (donor d)
        (keep i hi (i-1) hl (by unfold Near; omega) nl _ left)
        (keep i hi (i+1) hr (by unfold Near; omega) nr _ right)
    exact keep i hi i hc (by unfold Near; omega) no _ (g.own j i hi)
  have unused : ∀ p, ¬ F p (middle j) := by
    intro p use
    have hp := (c.legal p _ use).2.1
    exact clearBlock (p-1) hp p (middle j) use (by omega) (by omega)
  have even := c.parity (middle j) unused
  have eq : R (middle j) = D (middle j) := Finset.Subset.antisymm full (c.sub _)
  rw [← eq] at even
  exact (Nat.not_even_iff_odd.mpr (g.odd j)) even

end STDonors

theorem st_donor_obstruction {α : Type*} {m n : ℕ}
    (R : α → Finset ℕ) (I : Set ℕ) (middle : Fin m → α) (donor : Fin n → α)
    (g : STDonors.Pattern R I middle donor) (gap : n < m) :
    ¬ ∃ (F : ℕ → α → Prop) (O : Set ℕ) (D : α → Finset ℕ),
      STDonors.Choice R I F O D := by
  rintro ⟨F,O,D,c⟩
  choose d i hi hf using STDonors.needs_donor g c
  have inj : Function.Injective d := by
    intro j k eq
    have use := hf j
    rw [eq] at use
    have same := c.once _ _ _ use (hf k)
    have mem := hi j
    rw [same] at mem
    exact g.distinct ((g.own k _ (hi k) (middle j)).mp mem)
  have le := Fintype.card_le_of_injective d inj
  rw [Fintype.card_fin,Fintype.card_fin] at le
  exact gap.not_ge le
