import AFTD.Prelude

/-!
# matching_retention_uniform_cycle_masks

Topic: combinatorics   Node: fca802ffe632

Provenance: helper lemma. OP-4566. Coupling of adjacent block masks for the proposed odd cycles of witnesses in the study of matching_retention_pivot_budget.

On a block of 2d+2 points with d at least four there is a nonempty finite sample of cycles of length 2d+1 of nested masks H ⊆ Z. Adjacent Z masks are disjoint. At each slot, Z is uniform among masks of size at most d+1, and H is uniform among masks of size at most d.
-/

namespace Retain.Masks

noncomputable section
open Finset

set_option maxHeartbeats 800000

/- The block has 2d+2 items. The guard slots form a cycle of length 2d+1. -/

abbrev Slot (d : ℕ) := ZMod (2 * d + 1)
abbrev Item (d : ℕ) := Option (Slot d)

def evenSlots (d : ℕ) : Finset (Slot d) :=
  (range d).image fun j => ((2 * j : ℕ) : Slot d)

def guards {d : ℕ} (i : Slot d) : Finset (Slot d) :=
  (evenSlots d).image fun a => i + a

def caps {d : ℕ} (i : Slot d) : Finset (Item d) :=
  if i ∈ evenSlots d then insert none ((guards i).image some) else (guards i).image some

lemma slot_card (d : ℕ) : Fintype.card (Slot d) = 2 * d + 1 :=
  ZMod.card _

lemma item_card (d : ℕ) : Fintype.card (Item d) = 2 * d + 2 := by
  change Fintype.card (Option (Slot d)) = _
  rw [Fintype.card_option, slot_card]

lemma evenSlots_card (d : ℕ) : (evenSlots d).card = d := by
  unfold evenSlots
  refine Eq.trans ?_ (card_range d)
  apply card_image_of_injOn
  intro a ha b hb hab
  have ha' := mem_range.mp ha
  have hb' := mem_range.mp hb
  have he : ZMod.val ((2 * a : ℕ) : Slot d) = ZMod.val ((2 * b : ℕ) : Slot d) :=
    congrArg ZMod.val hab
  rw [ZMod.val_natCast_of_lt (show 2 * a < 2 * d + 1 by omega),
      ZMod.val_natCast_of_lt (show 2 * b < 2 * d + 1 by omega)] at he
  omega

lemma no_adjacent {d : ℕ} {i : Slot d} (hi : i ∈ evenSlots d) :
    i + 1 ∉ evenSlots d := by
  intro hj
  unfold evenSlots at hi hj
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
  obtain ⟨b, hb, he⟩ := mem_image.mp hj
  have ha' := mem_range.mp ha
  have hb' := mem_range.mp hb
  have hc : ((2 * b : ℕ) : Slot d) = ((2 * a + 1 : ℕ) : Slot d) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact he
  have hv := congrArg ZMod.val hc
  rw [ZMod.val_natCast_of_lt (show 2 * b < 2 * d + 1 by omega),
      ZMod.val_natCast_of_lt (show 2 * a + 1 < 2 * d + 1 by omega)] at hv
  omega

lemma guards_card {d : ℕ} (i : Slot d) : (guards i).card = d := by
  unfold guards
  rw [card_image_of_injective _ (show Function.Injective (fun a : Slot d => i + a) from
    fun _ _ h => add_left_cancel h), evenSlots_card]

lemma guards_disjoint {d : ℕ} (i : Slot d) : Disjoint (guards i) (guards (i + 1)) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  unfold guards at hx hy
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, he⟩ := mem_image.mp hy
  have h : b + 1 = a := add_left_cancel (show i + (b + 1) = i + a by
    rw [add_comm b (1 : Slot d), ← add_assoc]
    exact he)
  exact no_adjacent hb (by rw [h]; exact ha)

lemma caps_card {d : ℕ} (i : Slot d) :
    (caps i).card = if i ∈ evenSlots d then d + 1 else d := by
  have hn : none ∉ (guards i).image some := by simp
  have hs : Function.Injective (@some (Slot d)) := fun _ _ h => Option.some.inj h
  by_cases h : i ∈ evenSlots d
  · rw [caps, if_pos h, if_pos h, card_insert_of_notMem hn,
        card_image_of_injective _ hs, guards_card]
  · rw [caps, if_neg h, if_neg h, card_image_of_injective _ hs, guards_card]

lemma caps_disjoint {d : ℕ} (i : Slot d) : Disjoint (caps i) (caps (i + 1)) := by
  have hs : Function.Injective (@some (Slot d)) := fun _ _ h => Option.some.inj h
  have hd := (Finset.disjoint_image hs).mpr (guards_disjoint i)
  by_cases hi : i ∈ evenSlots d
  · rw [caps, if_pos hi, caps, if_neg (no_adjacent hi), disjoint_insert_left]
    exact ⟨by simp, hd⟩
  · by_cases hj : i + 1 ∈ evenSlots d
    · rw [caps, if_neg hi, caps, if_pos hj, disjoint_insert_right]
      exact ⟨by simp, hd⟩
    · rw [caps, if_neg hi, caps, if_neg hj]
      exact hd

/-- Each rotation and each relabelling gives adjacent disjoint caps.
Exactly d rotations at any given slot have a cap of size d+1. -/
theorem rotated_caps {d : ℕ} (σ : Equiv.Perm (Item d)) (i : Slot d) :
    (∀ r : Slot d, Disjoint ((caps (r+i)).image σ) ((caps (r+(i+1))).image σ)) ∧
    (∀ r : Slot d, (((caps (r+i)).image σ).card = d ∨
                    ((caps (r+i)).image σ).card = d+1)) ∧
    ((univ : Finset (Slot d)).filter (fun r =>
      ((caps (r+i)).image σ).card = d+1)).card = d := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    rw [← add_assoc, Finset.disjoint_image σ.injective]
    exact caps_disjoint _
  · intro r
    rw [card_image_of_injective _ σ.injective, caps_card]
    split <;> simp
  · refine Eq.trans ?_ (evenSlots_card d)
    refine Finset.card_equiv (Equiv.addRight i) ?_
    intro r
    change _ ↔ r + i ∈ evenSlots d
    rw [mem_filter, card_image_of_injective _ σ.injective, caps_card]
    by_cases h : r + i ∈ evenSlots d <;> simp [h]

/- Equal-cardinality masks have the same multiplicity under uniform relabelling. -/

lemma relabel_eq {U V : Type} [DecidableEq U] [DecidableEq V]
    (σ : U ≃ V) (A : Finset U) (X : Finset V) :
    A.image σ = X ↔ A = X.image σ.symm := by
  constructor
  · intro he
    rw [← he, image_image]
    simp [Function.comp_def]
  · intro he
    rw [he, image_image]
    simp [Function.comp_def]

section Relabel
variable {V : Type} [Fintype V] [DecidableEq V]

lemma perm_between {A B : Finset V} (h : A.card = B.card) :
    ∃ σ : Equiv.Perm V, A.image σ = B := by
  let f : {x // x ∈ A} ≃ {x // x ∈ B} := Finset.equivOfCardEq h
  have hc : Fintype.card {x // x ∉ A} = Fintype.card {x // x ∉ B} := by
    rw [Fintype.card_subtype_compl (fun x => x ∈ A),
        Fintype.card_subtype_compl (fun x => x ∈ B)]
    exact congrArg (fun n => Fintype.card V - n) (Fintype.card_congr f)
  let g : {x // x ∉ A} ≃ {x // x ∉ B} := Fintype.equivOfCardEq hc
  let σ : Equiv.Perm V := ((Equiv.sumCompl (fun x => x ∈ A)).symm.trans
    (Equiv.sumCongr f g)).trans (Equiv.sumCompl (fun x => x ∈ B))
  refine ⟨σ, eq_of_subset_of_card_le ?_ ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    change Equiv.sumCompl (fun x => x ∈ B)
      ((Equiv.sumCongr f g) ((Equiv.sumCompl (fun x => x ∈ A)).symm x)) ∈ B
    rw [Equiv.sumCompl_symm_apply_of_pos hx]
    exact (f ⟨x,hx⟩).property
  · rw [card_image_of_injective _ σ.injective, h]

def hits (A X : Finset V) : ℕ :=
  ((univ : Finset (Equiv.Perm V)).filter fun σ : Equiv.Perm V => A.image σ = X).card

lemma hits_eq {A B : Finset V} (h : A.card = B.card) (X : Finset V) :
    hits A X = hits B X := by
  obtain ⟨τ, ht⟩ := perm_between h.symm
  unfold hits
  refine Finset.card_equiv (Equiv.mulRight τ) ?_
  intro σ
  simp only [mem_filter, mem_univ, true_and]
  rw [← ht, image_image] <;> rfl

lemma hits_zero {A X : Finset V} (h : A.card ≠ X.card) : hits A X = 0 := by
  unfold hits
  refine card_filter_eq_zero_iff.mpr ?_
  intro σ _ he
  exact h ((card_image_of_injective A σ.injective).symm.trans (congrArg Finset.card he))

lemma hits_sum (F : Finset (Finset V)) (X : Finset V)
    (hf : ∀ σ : Equiv.Perm V, X.image σ ∈ F ↔ X ∈ F) :
    ∑ A ∈ F, hits A X = if X ∈ F then Fintype.card (Equiv.Perm V) else 0 := by
  simp only [hits, card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _σ : Equiv.Perm V, if X ∈ F then (1 : ℕ) else 0 := by
      refine sum_congr rfl ?_
      intro σ _
      simp only [relabel_eq σ, sum_ite_eq', hf]
    _ = _ := by by_cases hx : X ∈ F <;> simp [hx]

end Relabel

/- The number of ties is small enough to retain only some of the large caps. -/

def weak (d : ℕ) : Finset (Finset (Item d)) :=
  (univ : Finset (Item d)).powerset.filter (fun X => X.card ≤ d)

def ties (d : ℕ) : Finset (Finset (Item d)) :=
  (univ : Finset (Item d)).powersetCard (d+1)

lemma mem_weak {d : ℕ} {X : Finset (Item d)} : X ∈ weak d ↔ X.card ≤ d := by
  simp [weak]

lemma mem_ties {d : ℕ} {X : Finset (Item d)} : X ∈ ties d ↔ X.card = d+1 := by
  simp [ties]

lemma tie_budget {d : ℕ} (hd : 4 ≤ d) :
    (2*d+1) * (ties d).card ≤ d * ((weak d).card + (ties d).card) := by
  let n := 2*d+2
  let A := (univ : Finset (Item d)).powersetCard d
  let B := (univ : Finset (Item d)).powersetCard (d-1)
  have hadd : n.choose d + n.choose (d-1) ≤ (weak d).card := by
    have hsub : A ∪ B ⊆ weak d := by
      intro X hX
      apply mem_weak.mpr
      rcases mem_union.mp hX with h | h
      · exact (mem_powersetCard.mp h).2.le
      · exact (mem_powersetCard.mp h).2.le.trans (Nat.sub_le _ _)
    have hab : Disjoint A B := by
      refine disjoint_left.mpr ?_
      intro X hx hy
      have hx' := (mem_powersetCard.mp hx).2
      have hy' := (mem_powersetCard.mp hy).2
      omega
    have h := card_le_card hsub
    rw [card_union_of_disjoint hab] at h
    simpa only [A, B, card_powersetCard, card_univ, item_card, n] using h
  have h₁ := Nat.choose_succ_right_eq n d
  have h₂ := Nat.choose_succ_right_eq n (d-1)
  rw [show n - d = d+2 by dsimp [n]; omega] at h₁
  rw [show d-1+1 = d by omega, show n - (d-1) = d+3 by dsimp [n]; omega] at h₂
  have h₃ : 2 * n.choose d ≤ d * n.choose (d-1) := by
    have hk : 2*(d+3) ≤ d*d :=
      (show 2*(d+3) ≤ 4*d by omega).trans (Nat.mul_le_mul_right d hd)
    have hm := Nat.mul_le_mul_left (n.choose (d-1)) hk
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < d by omega)
    calc
      2 * n.choose d * d = 2 * (n.choose d * d) := by ring
      _ = 2 * (n.choose (d-1) * (d+3)) := by rw [h₂]
      _ = n.choose (d-1) * (2*(d+3)) := by ring
      _ ≤ n.choose (d-1) * (d*d) := hm
      _ = d * n.choose (d-1) * d := by ring
  have ht : (ties d).card = n.choose (d+1) := by
    rw [ties, card_powersetCard, card_univ, item_card]
  rw [ht]
  calc
    (2*d+1) * n.choose (d+1) = d * n.choose (d+1) + n.choose (d+1) * (d+1) := by ring
    _ = d * n.choose (d+1) + n.choose d * (d+2) := by rw [h₁]
    _ = d * n.choose (d+1) + (d * n.choose d + 2 * n.choose d) := by ring
    _ ≤ d * n.choose (d+1) + (d * n.choose d + d * n.choose (d-1)) :=
      Nat.add_le_add (le_refl _) (Nat.add_le_add (le_refl _) h₃)
    _ = d * n.choose (d+1) + d * (n.choose d + n.choose (d-1)) := by ring
    _ ≤ d * n.choose (d+1) + d * (weak d).card :=
      Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left d hadd)
    _ = d * ((weak d).card + n.choose (d+1)) := by ring

/- Use a common finite sample space. A pair (r,j) rotates the caps and selects
which large caps to keep. The weak mask specifies a size. The last permutation
randomizes every physical label simultaneously in all slots. -/

abbrev Ticket (d : ℕ) := Slot d × ℕ
abbrev Seed (d : ℕ) := Ticket d × Finset (Item d) × Equiv.Perm (Item d)

def tickets (d : ℕ) : Finset (Ticket d) :=
  (univ : Finset (Slot d)) ×ˢ range ((weak d).card + (ties d).card)

def seeds (d : ℕ) : Finset (Seed d) :=
  tickets d ×ˢ (weak d ×ˢ (univ : Finset (Equiv.Perm (Item d))))

lemma tickets_card (d : ℕ) :
    (tickets d).card = (2*d+1) * ((weak d).card + (ties d).card) := by
  rw [tickets, card_product, card_univ, slot_card, card_range]

lemma seeds_card (d : ℕ) :
    (seeds d).card = (tickets d).card * ((weak d).card * Fintype.card (Equiv.Perm (Item d))) := by
  rw [seeds, card_product, card_product, card_univ]

lemma seeds_nonempty (d : ℕ) : (seeds d).Nonempty := by
  have hw : (∅ : Finset (Item d)) ∈ weak d := mem_weak.mpr (by simp)
  have hp := card_pos.mpr (show (weak d).Nonempty from ⟨_,hw⟩)
  apply card_pos.mp
  rw [seeds_card, tickets_card]
  have hu : 0 < Fintype.card (Equiv.Perm (Item d)) := Fintype.card_pos
  positivity

lemma select_large {d : ℕ} (hd : 4 ≤ d) :
    ∃ G : Slot d → Finset (Ticket d), ∀ i,
      G i ⊆ tickets d ∧ (G i).card = (2*d+1)*(ties d).card ∧
      ∀ p ∈ G i, (caps (p.1 + i)).card = d+1 := by
  let E := evenSlots d ×ˢ range ((weak d).card + (ties d).card)
  have hb : (2*d+1)*(ties d).card ≤ E.card := by
    unfold E
    rw [card_product, evenSlots_card, card_range]
    exact tie_budget hd
  obtain ⟨S, hS, hsize⟩ := exists_subset_card_eq hb
  let move (i : Slot d) (p : Ticket d) : Ticket d := (p.1 - i, p.2)
  refine ⟨fun i => S.image (move i), ?_⟩
  intro i
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_univ _, (mem_product.mp (hS ha)).2⟩
  · have hmove : Function.Injective (move i) := by
      intro a b he
      have h1 : a.1 - i = b.1 - i := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      have h3 := congrArg (fun x => x + i) h1
      simp only [sub_add_cancel] at h3
      exact Prod.ext h3 h2
    rw [card_image_of_injective _ hmove, hsize]
  · intro p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    change (caps (a.1 - i + i)).card = _
    rw [sub_add_cancel, caps_card, if_pos (mem_product.mp (hS ha)).1]

def trim {V : Type} (A : Finset V) (j : ℕ) : Finset V :=
  Classical.choose (exists_subset_card_eq (show min j A.card ≤ A.card from min_le_right _ _))

lemma trim_subset {V : Type} (A : Finset V) (j : ℕ) : trim A j ⊆ A :=
  (Classical.choose_spec
    (exists_subset_card_eq (show min j A.card ≤ A.card from min_le_right _ _))).1

lemma trim_card {V : Type} (A : Finset V) {j : ℕ} (h : j ≤ A.card) : (trim A j).card = j :=
  (Classical.choose_spec
    (exists_subset_card_eq (show min j A.card ≤ A.card from min_le_right _ _))).2.trans
    (min_eq_left h)

def base {d : ℕ} (i : Slot d) (p : Ticket d) (w : Finset (Item d)) : Finset (Item d) :=
  trim (caps (p.1 + i)) w.card

def enlarged {d : ℕ} (G : Slot d → Finset (Ticket d))
    (i : Slot d) (p : Ticket d) (w : Finset (Item d)) : Finset (Item d) :=
  if p ∈ G i then caps (p.1+i) else base i p w

lemma base_card {d : ℕ} (i : Slot d) (p : Ticket d) {w : Finset (Item d)} (hw : w ∈ weak d) :
    (base i p w).card = w.card := by
  apply trim_card
  refine (mem_weak.mp hw).trans ?_
  rw [caps_card]
  split <;> omega

lemma base_subset {d : ℕ} (G : Slot d → Finset (Ticket d)) (i : Slot d)
    (p : Ticket d) (w : Finset (Item d)) : base i p w ⊆ enlarged G i p w := by
  unfold enlarged
  split
  · exact trim_subset _ _
  · exact Subset.refl _

lemma enlarged_subset {d : ℕ} (G : Slot d → Finset (Ticket d)) (i : Slot d)
    (p : Ticket d) (w : Finset (Item d)) : enlarged G i p w ⊆ caps (p.1+i) := by
  unfold enlarged
  split
  · exact Subset.refl _
  · exact trim_subset _ _

def draw {d : ℕ} (f : Slot d → Ticket d → Finset (Item d) → Finset (Item d))
    (ω : Seed d) (i : Slot d) : Finset (Item d) :=
  (f i ω.1 ω.2.1).image ω.2.2

lemma draw_count {d : ℕ} (f : Slot d → Ticket d → Finset (Item d) → Finset (Item d))
    (i : Slot d) (X : Finset (Item d)) :
    ((seeds d).filter fun ω => draw f ω i = X).card =
      ∑ p ∈ tickets d, ∑ w ∈ weak d, hits (f i p w) X := by
  unfold seeds draw hits
  simp only [card_filter, sum_product]

lemma base_hits {d : ℕ} (i : Slot d) (p : Ticket d) (X : Finset (Item d)) :
    ∑ w ∈ weak d, hits (base i p w) X =
    if X ∈ weak d then Fintype.card (Equiv.Perm (Item d)) else 0 := by
  calc
    _ = ∑ w ∈ weak d, hits w X := by
      exact sum_congr rfl (fun w hw => hits_eq (base_card i p hw) X)
    _ = _ := by
      refine hits_sum _ _ ?_
      intro σ
      rw [mem_weak, mem_weak, card_image_of_injective _ σ.injective]

lemma tie_hits {d : ℕ} {X : Finset (Item d)} (hx : X ∈ ties d) :
    (ties d).card * hits X X = Fintype.card (Equiv.Perm (Item d)) := by
  have h := hits_sum (ties d) X (by
    intro σ
    rw [mem_ties, mem_ties, card_image_of_injective _ σ.injective])
  rw [if_pos hx] at h
  refine Eq.trans ?_ h
  symm
  apply sum_const_nat
  intro A ha
  exact hits_eq ((mem_ties.mp ha).trans (mem_ties.mp hx).symm) X

lemma base_count {d : ℕ} (i : Slot d) {X : Finset (Item d)} (hx : X.card ≤ d) :
    ((seeds d).filter fun ω => draw base ω i = X).card =
      (tickets d).card * Fintype.card (Equiv.Perm (Item d)) := by
  rw [draw_count]
  apply sum_const_nat
  intro p _
  rw [base_hits, if_pos (mem_weak.mpr hx)]

lemma enlarged_count {d : ℕ} {G : Slot d → Finset (Ticket d)} (i : Slot d)
    (hg : G i ⊆ tickets d) (hc : (G i).card = (2*d+1)*(ties d).card)
    (hb : ∀ p ∈ G i, (caps (p.1+i)).card = d+1)
    {X : Finset (Item d)} (hx : X.card ≤ d+1) :
    ((seeds d).filter fun ω => draw (enlarged G) ω i = X).card =
      (2*d+1) * (weak d).card * Fintype.card (Equiv.Perm (Item d)) := by
  let f (p : Ticket d) := ∑ w ∈ weak d, hits (enlarged G i p w) X
  have hr : (tickets d \ G i).card = (2*d+1) * (weak d).card := by
    rw [card_sdiff_of_subset hg, tickets_card, hc, Nat.mul_add, Nat.add_sub_cancel]
  have hlo : ∑ p ∈ tickets d \ G i, f p =
      (tickets d \ G i).card *
        (if X ∈ weak d then Fintype.card (Equiv.Perm (Item d)) else 0) := by
    apply sum_const_nat
    intro p hp
    have hn := (mem_sdiff.mp hp).2
    simp only [f, enlarged, if_neg hn, base_hits]
  rw [draw_count]
  change (∑ p ∈ tickets d, f p) = _
  rw [← sum_sdiff hg, hlo, hr]
  by_cases hweak : X ∈ weak d
  · have hs : ∑ p ∈ G i, f p = 0 := by
      apply sum_eq_zero
      intro p hp
      unfold f
      apply sum_eq_zero
      intro w _
      apply hits_zero
      rw [enlarged, if_pos hp, hb p hp]
      have := mem_weak.mp hweak
      omega
    rw [if_pos hweak, hs, add_zero]
  · have ht : X ∈ ties d := by
      rw [mem_weak] at hweak
      exact mem_ties.mpr (by omega)
    have hs : ∑ p ∈ G i, f p = (G i).card * ((weak d).card * hits X X) := by
      apply sum_const_nat
      intro p hp
      unfold f
      apply sum_const_nat
      intro w _
      rw [enlarged, if_pos hp]
      exact hits_eq ((hb p hp).trans (mem_ties.mp ht).symm) X
    rw [if_neg hweak, mul_zero, zero_add, hs, hc]
    calc
      _ = (2*d+1) * (weak d).card * ((ties d).card * hits X X) := by ring
      _ = _ := by rw [tie_hits ht]

/-- A simultaneous finite coupling on the odd cycle. Under a uniform seed, at
each slot Z is uniform on masks of size at most d+1, H is uniform on masks of
size at most d, and H is a subset of Z. Adjacent Z masks are disjoint for
every seed. The two exact multiplicities avoid any use of division. -/
theorem cycle_masks {d : ℕ} (hd : 4 ≤ d) :
    ∃ Z H : Seed d → Slot d → Finset (Item d),
      (∀ ω ∈ seeds d, ∀ i, H ω i ⊆ Z ω i ∧ (H ω i).card ≤ d ∧
        (Z ω i).card ≤ d+1 ∧ Disjoint (Z ω i) (Z ω (i+1))) ∧
      (∀ (i : Slot d) (X : Finset (Item d)), X.card ≤ d+1 →
        ((seeds d).filter fun ω => Z ω i = X).card =
          (2*d+1) * (weak d).card * Fintype.card (Equiv.Perm (Item d))) ∧
      (∀ (i : Slot d) (X : Finset (Item d)), X.card ≤ d →
        ((seeds d).filter fun ω => H ω i = X).card =
          (tickets d).card * Fintype.card (Equiv.Perm (Item d))) := by
  obtain ⟨G,hG⟩ := select_large hd
  refine ⟨draw (enlarged G), draw base, ?_, ?_, ?_⟩
  · intro ω hω i
    have hw : ω.2.1 ∈ weak d := (mem_product.mp (mem_product.mp hω).2).1
    unfold draw
    refine ⟨image_subset_image (base_subset _ _ _ _), ?_, ?_, ?_⟩
    · rw [card_image_of_injective _ ω.2.2.injective, base_card _ _ hw]
      exact mem_weak.mp hw
    · rw [card_image_of_injective _ ω.2.2.injective]
      refine (card_le_card (enlarged_subset _ _ _ _)).trans ?_
      rw [caps_card]
      split <;> omega
    · rw [Finset.disjoint_image ω.2.2.injective]
      have hdis : Disjoint (caps (ω.1.1+i)) (caps (ω.1.1+(i+1))) := by
        rw [← add_assoc]
        exact caps_disjoint _
      exact hdis.mono (enlarged_subset _ _ _ _) (enlarged_subset _ _ _ _)
  · intro i X hx
    exact enlarged_count i (hG i).1 (hG i).2.1 (hG i).2.2 hx
  · intro i X hx
    exact base_count i hx

end
end Retain.Masks

open Finset Retain.Masks in
theorem matching_retention_uniform_cycle_masks {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (hd : 4 ≤ d) (hc : Fintype.card V = 2*d+2) :
    ∃ (Ω : Type) (S : Finset Ω) (Z H : Ω → ZMod (2*d+1) → Finset V),
      S.Nonempty ∧
      (∀ ω ∈ S, ∀ i, H ω i ⊆ Z ω i ∧ (H ω i).card ≤ d ∧
        (Z ω i).card ≤ d+1 ∧ Disjoint (Z ω i) (Z ω (i+1))) ∧
      (∀ i (X Y : Finset V), X.card ≤ d+1 → Y.card ≤ d+1 →
        (S.filter fun ω => Z ω i = X).card = (S.filter fun ω => Z ω i = Y).card) ∧
      (∀ i (X Y : Finset V), X.card ≤ d → Y.card ≤ d →
        (S.filter fun ω => H ω i = X).card = (S.filter fun ω => H ω i = Y).card) := by
  obtain ⟨Z,H,hrow,hz,hh⟩ := cycle_masks hd
  let e : Item d ≃ V := Fintype.equivOfCardEq ((item_card d).trans hc.symm)
  refine ⟨Seed d, seeds d, (fun ω i => (Z ω i).image e), (fun ω i => (H ω i).image e),
    seeds_nonempty d, ?_, ?_, ?_⟩
  · intro ω hω i
    obtain ⟨hs,h₁,h₂,hdis⟩ := hrow ω hω i
    exact ⟨image_subset_image hs,
      (card_image_of_injective _ e.injective).le.trans h₁,
      (card_image_of_injective _ e.injective).le.trans h₂,
      (Finset.disjoint_image e.injective).mpr hdis⟩
  · intro i X Y hx hy
    simp only [relabel_eq e]
    exact (hz i _ ((card_image_of_injective X e.symm.injective).le.trans hx)).trans
      (hz i _ ((card_image_of_injective Y e.symm.injective).le.trans hy)).symm
  · intro i X Y hx hy
    simp only [relabel_eq e]
    exact (hh i _ ((card_image_of_injective X e.symm.injective).le.trans hx)).trans
      (hh i _ ((card_image_of_injective Y e.symm.injective).le.trans hy)).symm
