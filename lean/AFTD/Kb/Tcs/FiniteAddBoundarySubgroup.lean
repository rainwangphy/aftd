import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# finite_add_boundary_subgroup

Topic: combinatorics   Node: 4247c7bf2359

Provenance: helper lemma. OP-1987, IN-3655. Projective three-cubes in arXiv:1810.01225, Conjecture 5.1, and arXiv:2611.23559, Proposition 2. Classical isoperimetric 1-atom argument, see https://doi.org/10.5802/aif.2404. Self-contained proof for the difference set application.

If U is nonempty in a finite abelian group G and U−U is proper, some subgroup H has H+U proper and |H+U|−|H| ≤ |U−U|−|U|.
-/

open Finset
open scoped Pointwise Classical

theorem finite_add_boundary_subgroup {G : Type} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (U : Finset G) (hu : U.Nonempty) (hlt : (U - U).card < Fintype.card G) :
    ∃ H : AddSubgroup G, (H.carrier.toFinset + U).card < Fintype.card G ∧
      (H.carrier.toFinset + U).card + U.card ≤ (U - U).card + H.carrier.toFinset.card := by
  -- Minimize expansion, breaking ties by cardinality, then translate to contain zero.
  have hneg : -U + U = U - U := by rw [add_comm, sub_eq_add_neg]
  have hatom : ∃ X : Finset G, 0 ∈ X ∧ (X + U).card < Fintype.card G ∧
      ∀ Y : Finset G, Y.Nonempty → (Y + U).card < Fintype.card G →
        (X + U).card + Y.card ≤ (Y + U).card + X.card ∧
        ((Y + U).card + X.card ≤ (X + U).card + Y.card → X.card ≤ Y.card) := by
    let family := univ.filter fun Y : Finset G => Y.Nonempty ∧ (Y + U).card < Fintype.card G
    let f (Y : Finset G) : ℤ := ((Y + U).card : ℤ) - Y.card
    have hfamily : family.Nonempty := by
      refine ⟨-U, mem_filter.mpr ⟨mem_univ _, hu.neg, ?_⟩⟩
      rwa [hneg]
    obtain ⟨M, hM, hm⟩ := exists_min_image family f hfamily
    obtain ⟨A, hA, ha⟩ := exists_min_image (family.filter fun Y => f Y = f M) card
      ⟨M, mem_filter.mpr ⟨hM, rfl⟩⟩
    obtain ⟨hAf, hAM⟩ := mem_filter.mp hA
    obtain ⟨⟨a, hza⟩, hltA⟩ := (mem_filter.mp hAf).2
    refine ⟨{-a} + A, mem_add.mpr ⟨-a, mem_singleton_self _, a, hza, neg_add_cancel _⟩, ?_, ?_⟩
    · rwa [add_assoc, card_singleton_add]
    intro Y hY hltY
    have hyf : Y ∈ family := mem_filter.mpr ⟨mem_univ _, hY, hltY⟩
    have hle : f A ≤ f Y := hAM.le.trans (hm Y hyf)
    dsimp [f] at hle
    rw [add_assoc, card_singleton_add, card_singleton_add]
    refine ⟨by omega, fun he => ha Y (mem_filter.mpr ⟨hyf, ?_⟩)⟩
    rw [← hAM]
    dsimp [f]
    omega
  obtain ⟨X, hz, hx, hmin⟩ := hatom
  -- The negative complement of the sumset has no larger expansion.
  have hsize : X.card + (X + U).card ≤ Fintype.card G := by
    let Y := -(X + U)ᶜ
    have hc : Y.card + (X + U).card = Fintype.card G := by
      dsimp [Y]
      rw [card_neg, card_compl]
      omega
    have hsub : Y + U ⊆ (-X)ᶜ := by
      intro z hz'
      obtain ⟨y, hy, u, hu', rfl⟩ := mem_add.mp hz'
      apply mem_compl.mpr
      intro h
      have hno : -y ∉ X + U := mem_compl.mp (mem_neg'.mp hy)
      apply hno
      exact mem_add.mpr ⟨-(y + u), mem_neg'.mp h, u, hu', by abel⟩
    have hcard := card_le_card hsub
    rw [card_compl, card_neg] at hcard
    have hpos := card_pos.mpr (show X.Nonempty from ⟨0, hz⟩)
    have hXsize := card_le_univ X
    have hY := (hmin Y (card_pos.mp (by omega)) (by omega)).2 (by omega)
    omega
  -- Intersecting translates coincide by submodularity and minimal cardinality.
  have hfix (a : G) (ha : a ∈ X) : ({a} : Finset G) + X = X := by
    let K := ({a} : Finset G) + X
    have hK : K.card = X.card := card_singleton_add _ _
    have hKU : (K + U).card = (X + U).card := by
      dsimp [K]
      rw [add_assoc, card_singleton_add]
    have hi : (X ∩ K).Nonempty :=
      ⟨a, mem_inter.mpr ⟨ha, mem_add.mpr ⟨a, mem_singleton_self _, 0, hz, add_zero _⟩⟩⟩
    have hiu : ((X ∩ K) + U).card < Fintype.card G :=
      lt_of_le_of_lt (card_le_card (add_subset_add_right inter_subset_left)) hx
    have hsubmod : ((X ∪ K) + U).card + ((X ∩ K) + U).card ≤ (X + U).card + (K + U).card := by
      rw [union_add, ← card_union_add_card_inter (X + U) (K + U)]
      exact Nat.add_le_add_left (card_le_card inter_add_subset) _
    have hcount := card_union_add_card_inter X K
    have hbound : (X + U).card + (X ∪ K).card ≤ ((X ∪ K) + U).card + X.card := by
      by_cases hfull : ((X ∪ K) + U).card < Fintype.card G
      · exact (hmin _ ⟨0, mem_union_left _ hz⟩ hfull).1
      · omega
    have hc := (hmin _ hi hiu).2 (by omega)
    have heq : X ∩ K = K := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact heq.symm.trans (eq_of_subset_of_card_le inter_subset_left hc)
  let H : AddSubgroup G := {
    carrier := X
    zero_mem' := hz
    add_mem' := by
      intro x y hx hy
      change x + y ∈ X
      have hxy : x + y ∈ ({x} : Finset G) + X := add_mem_add (mem_singleton_self x) hy
      rwa [hfix x hx] at hxy
    neg_mem' := by
      intro x hx
      have hh : (0 : G) ∈ ({x} : Finset G) + X := by rw [hfix x hx]; exact hz
      obtain ⟨x', hx', y, hy, he⟩ := mem_add.mp hh
      obtain rfl := mem_singleton.mp hx'
      rwa [eq_neg_of_add_eq_zero_right he] at hy
  }
  have heq : ∀ x, x ∈ H ↔ x ∈ X := fun _ => Iff.rfl
  clear_value H
  have hset : H.carrier.toFinset = X := by
    ext x
    rw [Set.mem_toFinset]
    exact heq x
  refine ⟨H, ?_⟩
  rw [hset]
  refine ⟨hx, ?_⟩
  have hc := (hmin (-U) hu.neg (by rwa [hneg])).1
  rwa [hneg, card_neg] at hc
