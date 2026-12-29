import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_frozen_high_shortfall

Topic: social_choice   Node: ea10fd2d0633

Provenance: original. Related work: OP-22, IN-3090. Experiments 90400, 90412, 90463. At b/a=3 the budget in ejr_high_after_early_jr is exactly the truncated score test here. The proposed marking rule from ejr_pair_preservation_window buys one early and three total choices per disjoint level-four group. Its rounding argument spends credit without necessarily advancing each remaining voter. This instance blocks that extension to the stronger reserve invariant, even when each new seat earns credit in any order. Compare the pooled prices in arXiv:2302.01989 Proposition 7 and the fixed-history obstructions ejr_pooled_reserve_trap and ejr_replica_deadline_cost. This is not a counterexample to EJR rankings.

There is an approval election on 75000 voters and 518 candidates and nested candidate sets U ⊆ V of sizes 22 and 54. Call a set affordable if 3000 times its size is at most the sum, over voters, of the number of its members they approve truncated at three. Both U and V are affordable. U satisfies the representation demands of levels one and two at size 25. At size 75 no level above four occurs. Each member of V outside U has at least 3537 supporters who approve exactly three members of V. Every level-four cohesive group at size 75 has a voter approving at least three members of V. Some affordable superset of U of size at most 57 gives every such group a voter approving at least four of its members. No affordable superset of V does so.
-/

namespace EJRLast
set_option synthInstance.maxSize 512
open scoped Classical
open Finset
private abbrev P := Fin 8 × Fin 2
private abbrev J := P × Fin 3 × Fin 2
private abbrev C := Fin 518
private abbrev N := Fin 75000

private def gb (l : P → ℕ) (a : Fin 8) := ∑ b : Fin 2, l (a,b)
private def gs (s : J → ℕ) (b : Fin 2) := ∑ i : P, ∑ u : Fin 3, s (i,u,b)
private def gi (s : J → ℕ) (i : P) (u : Fin 3) := ∑ b : Fin 2, s (i,u,b)
private def gain (l : P → ℕ) (s : J → ℕ) :=
  463 * (∑ a, min 1 (gb l a)) + 460 * (∑ b, min 1 (gs s b)) + 3539 * min 2 (∑ j, s j)
end EJRLast

namespace EJRLast
set_option synthInstance.maxSize 512
open scoped Classical
open Finset
private abbrev Init := ((Fin 2 × Fin 2) ⊕ Fin 2) ⊕ (P × Fin 3)
private abbrev Extra := P ⊕ (P × Fin 4) ⊕ (J × Fin 4)
private abbrev Code := Init ⊕ Extra
private def move (x : Extra) := (Sum.inr x : Code)
private def pv (i : P) := move (.inl i)
private def lg (i : P) (r : Fin 4) := move (.inr (.inl (i,r)))
private def sm (j : J) (r : Fin 4) := move (.inr (.inr (j,r)))
private def seed (a b : Fin 2) : Code := .inl (.inl (.inl (a,b)))
private def jr (b : Fin 2) : Code := .inl (.inl (.inr b))
private def mk (i : P) (r : Fin 3) : Code := .inl (.inr (i,r))
private def pnum (W : Finset Code) (i : P) := if pv i ∈ W then 1 else (0:ℕ)
private def lnum (W : Finset Code) (i : P) := ∑ r, if lg i r ∈ W then 1 else (0:ℕ)
private def snum (W : Finset Code) (j : J) := ∑ r, if sm j r ∈ W then 1 else (0:ℕ)
private def start : Finset Code := univ.image (Sum.inl : Init → Code)
private noncomputable def earlySet : Finset Code := start.filter fun c =>
  match c with
  | .inl (.inr (_,r)) => r = 0
  | _ => True
end EJRLast
namespace EJRLast
set_option synthInstance.maxSize 512
open scoped Classical
open Finset
noncomputable section
private abbrev Seeded := (P × Fin 460) ⊕ (Fin 8 × Fin 463) ⊕ (Fin 2 × Fin 460) ⊕ Fin 16
private abbrev Plain := Fin 3539 ⊕ Fin 2461
private abbrev Row := (P × Fin 3537) ⊕ (P × Fin 3) ⊕ Seeded ⊕ Plain ⊕ Fin 360
private def bulk (i : P) (t : Fin 3537) : Row := .inl (i,t)
private def frag (i : P) (t : Fin 3) : Row := .inr (.inl (i,t))
private def paid (z : Seeded) : Row := .inr (.inr (.inl z))
private def pre (i : P) (t : Fin 460) := paid (.inl (i,t))
private def col (a : Fin 8) (t : Fin 463) := paid (.inr (.inl (a,t)))
private def endCol (b : Fin 2) (t : Fin 460) := paid (.inr (.inr (.inl (b,t))))
private def pad (t : Fin 16) := paid (.inr (.inr (.inr t)))
private def plain (z : Plain) : Row := .inr (.inr (.inr (.inl z)))
private def shared (t : Fin 3539) := plain (.inl t)
private def filler (t : Fin 2461) := plain (.inr t)
private def blank (t : Fin 360) : Row := .inr (.inr (.inr (.inr t)))
end
end EJRLast

namespace EJRLast
set_option synthInstance.maxSize 512
open scoped Classical
open Finset
private noncomputable def sharedSet (A : Row → Finset Code) (G : Finset Row) :=
  univ.filter fun c => ∀ i ∈ G, c ∈ A i

private lemma cmem (A : Row → Finset Code) (G : Finset Row) (c : Code) :
    c ∈ sharedSet A G ↔ ∀ i ∈ G, c ∈ A i := by simp only [sharedSet,mem_filter,mem_univ,true_and]

private def meets (A : Row → Finset Code) (k r : ℕ) (W : Finset Code) :=
  ∀ G : Finset Row, r * 75000 ≤ G.card * k →
    r ≤ (sharedSet A G).card →
    ∃ i ∈ G, r ≤ (A i ∩ W).card
private def limited (A : Row → Finset Code) :=
  ∀ r : ℕ, ∀ G : Finset Row, r * 75000 ≤ G.card * 75 →
    r ≤ (sharedSet A G).card → r ≤ 4
end EJRLast


namespace EJRLast
set_option synthInstance.maxSize 512
open Finset

set_option maxHeartbeats 800000 in
private lemma gap (p l : P → ℕ) (s : J → ℕ)
    (big : ∀ i : P, 1 ≤ p i + l i ∨ 2 ≤ gb l i.1)
    (tiny : ∀ (i : P) (u : Fin 3) (b : Fin 2),
      1 ≤ p i + gi s i u ∨ 3 ≤ ∑ j, s j ∨ 2 ≤ gs s b) :
    45280 + gain l s < 3000 * ((∑ i, p i) + (∑ i, l i) + (∑ j, s j)) := by
  unfold gain
  by_cases h : 3 ≤ ∑ j, s j
  · have hp : 16 ≤ (∑ i, p i) + ∑ i, l i := by
      rw [← sum_add_distrib, Fintype.sum_prod_type]
      calc
        16 = ∑ _ : Fin 8, (2 : ℕ) := by simp
        _ ≤ _ := by
          refine sum_le_sum fun a _ => ?_
          by_cases ha : 2 ≤ gb l a
          · exact ha.trans (sum_le_sum fun b _ => Nat.le_add_left _ _)
          calc
            2 = ∑ _ : Fin 2, (1 : ℕ) := by simp
            _ ≤ _ := sum_le_sum fun b _ => (big (a,b)).resolve_right ha
    have hl : (∑ a, min 1 (gb l a)) ≤ 8 := calc
      _ ≤ ∑ _ : Fin 8, (1 : ℕ) := sum_le_sum fun a _ => min_le_left _ _
      _ = 8 := by simp
    have hs : (∑ b, min 1 (gs s b)) ≤ 2 := calc
      _ ≤ ∑ _ : Fin 2, (1 : ℕ) := sum_le_sum fun b _ => min_le_left _ _
      _ = 2 := by simp
    omega
  · have hi : (∑ i, ∑ u, gi s i u) = ∑ j, s j := by
      rw [Fintype.sum_prod_type s]
      refine sum_congr rfl fun i _ => ?_
      exact (Fintype.sum_prod_type (fun z : Fin 3 × Fin 2 => s (i,z))).symm
    have hb : (∑ b, gs s b) = ∑ j, s j := by
      rw [← hi]
      unfold gs gi
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    obtain ⟨b, hb'⟩ : ∃ b, ¬ 2 ≤ gs s b := by
      by_contra! hn
      have : 4 ≤ ∑ b, gs s b := calc
        4 = ∑ _ : Fin 2, (2 : ℕ) := by simp
        _ ≤ _ := sum_le_sum fun b _ => hn b
      exact h (le_trans (by decide : 3 ≤ 4) (this.trans_eq hb))
    have hp : 16 ≤ ∑ i, p i := by
      have one (i : P) : 1 ≤ p i := by
        by_cases e : p i = 0
        · exfalso
          apply h
          calc
            3 = ∑ _ : Fin 3, (1 : ℕ) := by simp
            _ ≤ ∑ u, gi s i u := by
              refine sum_le_sum fun u _ => ?_
              have t := (tiny i u b).resolve_right (not_or.mpr ⟨h,hb'⟩)
              rwa [e,zero_add] at t
            _ ≤ ∑ k, ∑ u, gi s k u :=
              single_le_sum (f := fun k => ∑ u, gi s k u) (fun _ _ => Nat.zero_le _) (mem_univ i)
            _ = _ := hi
        exact Nat.one_le_iff_ne_zero.mpr e
      calc
        16 = ∑ _ : P, (1 : ℕ) := by
          rw [sum_const,smul_eq_mul,mul_one,card_univ,Fintype.card_prod,
            Fintype.card_fin,Fintype.card_fin]
        _ ≤ _ := sum_le_sum fun i _ => one i
    have hl : (∑ a, min 1 (gb l a)) ≤ ∑ i, l i := calc
      _ ≤ ∑ a, gb l a := sum_le_sum fun a _ => min_le_right _ _
      _ = _ := (Fintype.sum_prod_type l).symm
    have hs : (∑ b, min 1 (gs s b)) ≤ ∑ j, s j := calc
      _ ≤ ∑ b, gs s b := sum_le_sum fun b _ => min_le_right _ _
      _ = _ := hb
    omega

end EJRLast

namespace EJRLast
set_option synthInstance.maxSize 512
open Finset

private lemma initSize : Fintype.card Init = 54 := by
  norm_num [Init, P, Fintype.card_sum, Fintype.card_prod]

private lemma startSize : start.card = 54 := by
  rw [start, card_image_of_injective _ Sum.inl_injective, card_univ, initSize]

open scoped Classical in
set_option maxHeartbeats 500000 in
private lemma earlySize : earlySet.card = 22 := by
  let E := ((Fin 2 × Fin 2) ⊕ Fin 2) ⊕ P
  let f : E → Code := Sum.elim (fun x => .inl (.inl x)) (fun i => .inl (.inr (i,0)))
  have inj : Function.Injective f := by
    rintro (x|i) (y|j) h <;> simp [f] at h <;> simp [h]
  have eq : earlySet = univ.image f := by
    ext c
    unfold earlySet
    rw [mem_filter]
    constructor
    · rintro ⟨hs,he⟩
      obtain ⟨z,_,rfl⟩ := mem_image.mp hs
      rcases z with x | ⟨i,r⟩
      · exact mem_image.mpr ⟨.inl x,mem_univ _,rfl⟩
      · change r = 0 at he
        subst r
        exact mem_image.mpr ⟨.inr i,mem_univ _,rfl⟩
    · intro hc
      obtain ⟨z,_,rfl⟩ := mem_image.mp hc
      rcases z with x | i
      · exact ⟨mem_image.mpr ⟨.inl x,mem_univ _,rfl⟩,True.intro⟩
      · exact ⟨mem_image.mpr ⟨.inr (i,0),mem_univ _,rfl⟩,rfl⟩
  rw [eq,card_image_of_injective _ inj,card_univ]
  norm_num [E, P, Fintype.card_sum, Fintype.card_prod]

open scoped Classical in
private lemma earlySub : earlySet ⊆ start := filter_subset _ _

private lemma seatSum (f : Code → ℕ) :
    (∑ c, f c) = (∑ x : Init, f (.inl x)) + (∑ i, f (pv i)) +
      (∑ i, ∑ r, f (lg i r)) + ∑ j, ∑ r, f (sm j r) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, pv, lg, sm, move, add_assoc]

private lemma countSeats (W : Finset Code) (sub : start ⊆ W) :
    W.card = 54 + (∑ i, pnum W i) + (∑ i, lnum W i) + ∑ j, snum W j := by
  have eq : W.card = ∑ c : Code, if c ∈ W then 1 else (0 : ℕ) := by
    rw [← card_filter]
    apply congrArg Finset.card
    ext c
    simp only [mem_filter,mem_univ,true_and]
  have full (x : Init) : Sum.inl x ∈ W :=
    sub (mem_image.mpr ⟨x, mem_univ _, rfl⟩)
  rw [eq, seatSum]
  simp only [full, if_true, sum_const, card_univ, initSize, smul_eq_mul, mul_one,
    pnum, lnum, snum]

private lemma hitSum (W : Finset Code) (H : Code → Prop) [DecidablePred H] :
    ((univ.filter H) ∩ W).card =
      (∑ x : Init, if H (.inl x) ∧ Sum.inl x ∈ W then 1 else 0) +
      (∑ i, if H (pv i) then pnum W i else 0) +
      (∑ i, ∑ r, if H (lg i r) ∧ lg i r ∈ W then 1 else 0) +
      (∑ j, ∑ r, if H (sm j r) ∧ sm j r ∈ W then 1 else 0) := by
  have eq : ((univ.filter H) ∩ W).card =
      ∑ c : Code, if H c ∧ c ∈ W then 1 else (0 : ℕ) := by
    rw [← card_filter]
    apply congrArg Finset.card
    ext c
    simp only [mem_filter,mem_inter,mem_univ,true_and]
  have col (i : P) : (if H (pv i) ∧ pv i ∈ W then 1 else (0 : ℕ)) =
      if H (pv i) then pnum W i else 0 := by
    by_cases h : H (pv i) <;> simp [h, pnum]
  rw [eq, seatSum]
  simp_rw [col]

end EJRLast


namespace EJRLast
set_option synthInstance.maxSize 512
open Finset

private lemma credit (h : Row → ℕ) (l : P → ℕ) (s : J → ℕ)
    (hc : ∀ a t, h (col a t) ≤ 2 + gb l a)
    (he : ∀ b t, h (endCol b t) ≤ 2 + gs s b)
    (hp : ∀ t, h (pad t) ≤ 2)
    (hs : ∀ t, h (shared t) ≤ 1 + ∑ j, s j)
    (hf : ∀ t, h (filler t) ≤ 1)
    (hz : ∀ t, h (blank t) = 0) :
    (∑ v, min 3 (h v)) ≤ 207280 + gain l s := by
  let paidCap : Seeded → ℕ := Sum.elim (fun _ => 3)
    (Sum.elim (fun z : Fin 8 × Fin 463 => 2 + min 1 (gb l z.1))
      (Sum.elim (fun z : Fin 2 × Fin 460 => 2 + min 1 (gs s z.1)) (fun _ => 2)))
  let plainCap : Plain → ℕ := Sum.elim (fun _ => 1 + min 2 (∑ j, s j)) (fun _ => 1)
  let cap : Row → ℕ := Sum.elim (fun _ => 3) (Sum.elim (fun _ => 3)
    (Sum.elim paidCap (Sum.elim plainCap (fun _ => 0))))
  calc
    _ ≤ ∑ v, cap v := by
      refine sum_le_sum fun v _ => ?_
      rcases v with z | z | (z | ⟨a,t⟩ | ⟨b,t⟩ | t) | (t | t) | t
      · exact min_le_left _ _
      · exact min_le_left _ _
      · exact min_le_left _ _
      · change min 3 (h (col a t)) ≤ 2 + min 1 (gb l a)
        have := hc a t
        omega
      · change min 3 (h (endCol b t)) ≤ 2 + min 1 (gs s b)
        have := he b t
        omega
      · exact (min_le_right _ _).trans (hp t)
      · change min 3 (h (shared t)) ≤ 1 + min 2 (∑ j, s j)
        have := hs t
        omega
      · exact (min_le_right _ _).trans (hf t)
      · exact (min_le_right _ _).trans (hz t).le
    _ = _ := by
      simp only [cap, paidCap, plainCap, gain, Row, Seeded, Plain, P,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type,
        sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul,
        ← mul_sum, sum_add_distrib]
      omega

end EJRLast


namespace EJRLast
set_option synthInstance.maxSize 512
open scoped Classical
open Finset
noncomputable section

private def toRow : N ≃ Row :=
  (Fintype.equivFinOfCardEq (α := Row) (n := 75000) (by
    norm_num [Row, Seeded, Plain, P, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin])).symm

private def toCode : C ≃ Code :=
  (Fintype.equivFinOfCardEq (α := Code) (n := 518) (by
    norm_num [Code, Init, Extra, P, J, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin])).symm

private def liftA (A : Row → Finset Code) (i : N) := (A (toRow i)).image toCode.symm
private def liftW (W : Finset Code) := W.image toCode.symm

private lemma liftHit (A : Row → Finset Code) (i : N) (W : Finset Code) :
    (liftA A i ∩ liftW W).card = (A (toRow i) ∩ W).card := by
  unfold liftA liftW
  rw [← image_inter _ _ toCode.symm.injective, card_image_of_injective _ toCode.symm.injective]

private lemma liftMeets (A : Row → Finset Code) (k r : ℕ) (W : Finset Code) :
    meets A k r W ↔ ∀ G, is_ejr_cohesive_group (liftA A) k r G →
      ∃ i ∈ G, r ≤ (liftA A i ∩ liftW W).card := by
  have coh (G : Finset N) : is_ejr_cohesive_group (liftA A) k r G ↔
      r * 75000 ≤ (G.image toRow).card * k ∧
      r ≤ (univ.filter fun c => ∀ i ∈ G.image toRow, c ∈ A i).card := by
    have common : (univ.filter fun c => ∀ i ∈ G, c ∈ liftA A i).card =
        (univ.filter fun c => ∀ i ∈ G.image toRow, c ∈ A i).card := by
      apply card_equiv toCode
      intro c
      simp only [mem_filter, mem_univ, true_and, forall_mem_image]
      simp only [liftA, mem_image, Equiv.symm_apply_eq, exists_eq_right]
    unfold is_ejr_cohesive_group
    rw [card_image_of_injective _ toRow.injective, common]
  constructor
  · intro h G hg
    obtain ⟨hs,hc⟩ := (coh G).mp hg
    obtain ⟨v,hv,hit⟩ := h (G.image toRow) hs hc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact ⟨i,hi,by rw [liftHit]; exact hit⟩
  · intro h G hs hc
    let H := G.image toRow.symm
    have eq : H.image toRow = G := by
      unfold H
      rw [image_image, Equiv.self_comp_symm, image_id]
    have good : is_ejr_cohesive_group (liftA A) k r H := by
      rw [coh, eq]
      exact ⟨hs,hc⟩
    obtain ⟨i,hi,hit⟩ := h H good
    rw [liftHit] at hit
    refine ⟨toRow i,?_,hit⟩
    rw [← eq]
    exact mem_image_of_mem _ hi

private lemma liftLimited (A : Row → Finset Code) (lim : limited A) :
    ∀ r G, is_ejr_cohesive_group (liftA A) 75 r G → r ≤ 4 := by
  rintro r G ⟨hs,hc⟩
  apply lim r (G.image toRow)
  · rw [card_image_of_injective _ toRow.injective]
    exact hs
  · unfold sharedSet
    refine hc.trans_eq (card_equiv toCode ?_)
    intro c
    simp only [mem_filter, mem_univ, true_and, forall_mem_image]
    simp only [liftA, mem_image, Equiv.symm_apply_eq, exists_eq_right]

private lemma liftScore (A : Row → Finset Code) (W : Finset Code) :
    (∑ i, min 3 (liftA A i ∩ liftW W).card) = ∑ v, min 3 (A v ∩ W).card := by
  simp_rw [liftHit]
  exact Equiv.sum_comp toRow (fun v => min 3 (A v ∩ W).card)

end
end EJRLast

namespace EJRLast
set_option synthInstance.maxSize 512
open Finset
noncomputable section

private def bigGroup (i : P) : Finset Row :=
  univ.image (bulk i) ∪ univ.image (col i.1)

private def tinyGroup (j : J) : Finset Row :=
  insert (frag j.1 j.2.1) (univ.image shared ∪ univ.image (endCol j.2.2))

private def markGroup (i : P) : Finset Row :=
  (univ.image (bulk i) ∪ univ.image (frag i)) ∪ univ.image (pre i)

private def joint : Finset Row := univ.image paid

private def plainPair : Plain ≃ Fin 2 × Fin 3000 :=
  Fintype.equivOfCardEq (by norm_num [Plain, Fintype.card_sum, Fintype.card_prod])

private def extraRow (b : Fin 2) : Finset Row :=
  univ.image (fun t : Fin 3000 => plain (plainPair.symm (b,t)))

private lemma groupSep {α β : Type} [Fintype α] [Fintype β]
    (f : α → Row) (g : β → Row) (h : ∀ x y, f x ≠ g y) :
    Disjoint (univ.image f) (univ.image g) := by
  apply disjoint_left.mpr
  intro z hz hw
  obtain ⟨x, _, hx⟩ := mem_image.mp hz
  obtain ⟨y, _, hy⟩ := mem_image.mp hw
  exact h x y (hx.trans hy.symm)

private lemma bigSize (i : P) : (bigGroup i).card = 4000 := by
  have sep := groupSep (bulk i) (col i.1) (by intro x y; simp [bulk, col, paid])
  have a : Function.Injective (bulk i) := by intro x y; simp [bulk]
  have b : Function.Injective (col i.1) := by intro x y; simp [col, paid]
  rw [bigGroup, card_union_of_disjoint sep, card_image_of_injective _ a,
    card_image_of_injective _ b]
  norm_num

private lemma tinySize (j : J) : (tinyGroup j).card = 4000 := by
  have sep := groupSep shared (endCol j.2.2)
    (by intro x y; simp [shared, plain, endCol, paid])
  have fresh : frag j.1 j.2.1 ∉ univ.image shared ∪ univ.image (endCol j.2.2) := by
    simp [mem_image, frag, shared, plain, endCol, paid]
  have a : Function.Injective shared := by intro x y; simp [shared, plain]
  have b : Function.Injective (endCol j.2.2) := by intro x y; simp [endCol, paid]
  rw [tinyGroup, card_insert_of_notMem fresh, card_union_of_disjoint sep,
    card_image_of_injective _ a, card_image_of_injective _ b]
  norm_num

private lemma markSize (i : P) : (markGroup i).card = 4000 := by
  have ab := groupSep (bulk i) (frag i) (by intro x y; simp [bulk, frag])
  have ac := groupSep (bulk i) (pre i) (by intro x y; simp [bulk, pre, paid])
  have bc := groupSep (frag i) (pre i) (by intro x y; simp [frag, pre, paid])
  have a : Function.Injective (bulk i) := by intro x y; simp [bulk]
  have b : Function.Injective (frag i) := by intro x y; simp [frag]
  have c : Function.Injective (pre i) := by intro x y; simp [pre, paid]
  rw [markGroup, card_union_of_disjoint (disjoint_union_left.mpr ⟨ac, bc⟩),
    card_union_of_disjoint ab, card_image_of_injective _ a,
    card_image_of_injective _ b, card_image_of_injective _ c]
  norm_num

private lemma jointSize : joint.card = 12000 := by
  have a : Function.Injective paid := by intro x y; simp [paid]
  rw [joint, card_image_of_injective _ a, card_univ]
  norm_num [Seeded, P, Fintype.card_sum, Fintype.card_prod]

private lemma extraSize (b : Fin 2) : (extraRow b).card = 3000 := by
  have a : Function.Injective (fun t : Fin 3000 => plain (plainPair.symm (b,t))) := by
    intro x y h
    have e : plainPair.symm (b,x) = plainPair.symm (b,y) := by simpa [plain] using h
    exact congrArg Prod.snd (plainPair.symm.injective e)
  rw [extraRow, card_image_of_injective _ a, card_univ, Fintype.card_fin]

end
end EJRLast

namespace EJRLast
set_option synthInstance.maxSize 512
open scoped Classical
open Finset
noncomputable section

private def seatPair : Seeded ≃ Fin 2 × Fin 6000 :=
  Fintype.equivOfCardEq (by
    norm_num [P, Seeded, Fintype.card_sum, Fintype.card_prod])
private def seedGroup (a : Fin 2) := univ.image (fun t : Fin 6000 => paid (seatPair.symm (a,t)))
private lemma seedSize (a : Fin 2) : (seedGroup a).card = 6000 := by
  have inj : Function.Injective (fun t : Fin 6000 => paid (seatPair.symm (a,t))) := by
    intro x y
    simp [paid]
  rw [seedGroup,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
private def support : Code → Finset Row
  | .inl (.inl (.inl (a,_))) => seedGroup a
  | .inl (.inl (.inr b)) => extraRow b
  | .inl (.inr (i,_)) => markGroup i
  | .inr (.inl i) => markGroup i
  | .inr (.inr (.inl (i,_))) => bigGroup i
  | .inr (.inr (.inr (j,_))) => tinyGroup j
private def votes (v : Row) := univ.filter (fun c => v ∈ support c)

private lemma app (v : Row) (c : Code) : c ∈ votes v ↔ v ∈ support c :=
  by simp [votes]

private def marked (v : Row) := ∑ i : P, if v ∈ markGroup i then 1 else (0 : ℕ)
private def seeded (v : Row) := ∑ a, if v ∈ seedGroup a then 1 else (0 : ℕ)
private def once (v : Row) := ∑ b, if v ∈ extraRow b then 1 else (0 : ℕ)
private def hit (W : Finset Code) (v : Row) := (votes v ∩ W).card

private lemma bySupport (W : Finset Code) (sub : start ⊆ W) (v : Row) :
    hit W v = 2 * seeded v + once v + 3 * marked v +
      (∑ i, if v ∈ markGroup i then pnum W i else 0) +
      (∑ i, if v ∈ bigGroup i then lnum W i else 0) +
      (∑ j, if v ∈ tinyGroup j then snum W j else 0) := by
  have full (x : Init) : Sum.inl x ∈ W :=
    sub (mem_image.mpr ⟨x,mem_univ _,rfl⟩)
  have a (i : P) :
      (∑ r, if v ∈ support (lg i r) ∧ lg i r ∈ W then 1 else (0:ℕ)) =
        if v ∈ bigGroup i then lnum W i else 0 := by
    have g (r) : support (lg i r) = bigGroup i := rfl
    by_cases m : v ∈ bigGroup i <;> simp only [g,m,lnum,true_and,false_and,if_true,if_false,sum_const_zero]
  have b (j : J) :
      (∑ r, if v ∈ support (sm j r) ∧ sm j r ∈ W then 1 else (0:ℕ)) =
        if v ∈ tinyGroup j then snum W j else 0 := by
    have g (r) : support (sm j r) = tinyGroup j := rfl
    by_cases m : v ∈ tinyGroup j <;> simp only [g,m,snum,true_and,false_and,if_true,if_false,sum_const_zero]
  unfold hit votes
  rw [hitSum]
  simp only [full,and_true,a,b]
  have v0 (i) : support (pv i) = markGroup i := rfl
  simp only [v0]
  refine congrArg₂ (· + ·) ?_ rfl
  refine congrArg₂ (· + ·) ?_ rfl
  refine congrArg₂ (· + ·) ?_ rfl
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [support, marked, seeded, once, mul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine sum_congr rfl fun i _ => ?_
    by_cases h : v ∈ seedGroup i <;> simp [h]
  · refine sum_congr rfl fun i _ => ?_
    by_cases h : v ∈ extraRow i <;> simp [h]
  · refine sum_congr rfl fun i _ => ?_
    by_cases h : v ∈ markGroup i <;> simp [h]

private lemma earlyHit (v : Row) :
    hit earlySet v = 2 * seeded v + once v + marked v := by
  have h₀ (x : Extra) : Sum.inr x ∉ earlySet := by simp [earlySet,start]
  have h₁ (x : (Fin 2 × Fin 2) ⊕ Fin 2) : Sum.inl (.inl x) ∈ earlySet :=
    by simp [earlySet,start]
  have h₂ (i : P) (r : Fin 3) : Sum.inl (.inr (i,r)) ∈ earlySet ↔ r = 0 :=
    by simp [earlySet,start]
  unfold hit votes
  rw [hitSum]
  simp only [pnum, pv, move, lg, sm, h₀, and_false, ite_false, ite_self, sum_const_zero,
    add_zero]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [support,h₁,h₂,and_true,marked,seeded,once,mul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine sum_congr rfl fun i _ => ?_
    by_cases h : v ∈ seedGroup i <;> simp [h]
  · refine sum_congr rfl fun i _ => ?_
    by_cases h : v ∈ extraRow i <;> simp [h]
  · refine sum_congr rfl fun i _ => ?_
    by_cases h : v ∈ markGroup i <;> simp [h]
end
end EJRLast


namespace EJRLast
set_option synthInstance.maxSize 512
open scoped Classical
open Finset
noncomputable section
private lemma sp (z : Seeded) (a : Fin 2) : paid z ∈ seedGroup a ↔ a = (seatPair z).1 := by
  simp [seedGroup,paid,Equiv.symm_apply_eq,Prod.ext_iff]
private lemma xp (z : Plain) (a : Fin 2) : plain z ∈ extraRow a ↔ a = (plainPair z).1 := by
  simp [extraRow,plain,Equiv.symm_apply_eq,Prod.ext_iff]
private lemma fullSeed (z : Seeded) : seeded (paid z) = 1 := by simp [seeded,sp]
private lemma fullPlain (z : Plain) : once (plain z) = 1 := by simp [once,xp]

private lemma baseTag (i : P) (t : Fin 3537) : marked (bulk i t) = 1 := by
  simp [marked,markGroup,bulk,frag,pre,paid]
private lemma fragTag (i : P) (t : Fin 3) : marked (frag i t) = 1 := by
  simp [marked,markGroup,bulk,frag,pre,paid]
private lemma preTag (i : P) (t : Fin 460) : marked (pre i t) = 1 := by
  simp [marked,markGroup,bulk,frag,pre,paid]

private lemma initial (i : P) (v : Row) (hv : v ∈ markGroup i) :
    3 ≤ hit start v := by
  have k : 1 ≤ marked v := by
    calc
      1 = (if v ∈ markGroup i then 1 else (0:ℕ)) := by rw [if_pos hv]
      _ ≤ marked v := by
        unfold marked
        exact single_le_sum (f := fun j => if v ∈ markGroup j then 1 else (0:ℕ))
          (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [bySupport start (Subset.refl _)]
  omega

private lemma bulkHit (W : Finset Code) (sub : start ⊆ W) (i : P) (t : Fin 3537) :
    hit W (bulk i t) = 3 + pnum W i + lnum W i := by
  rw [bySupport W sub,baseTag]
  simp [seeded,once,seedGroup,extraRow,markGroup,bigGroup,tinyGroup,
    bulk,frag,pre,col,paid,shared,plain,endCol]
private lemma fragHit (W : Finset Code) (sub : start ⊆ W) (i : P) (u : Fin 3) :
    hit W (frag i u) = 3 + pnum W i + gi (snum W) i u := by
  rw [bySupport W sub,fragTag]
  have t : (∑ j, if frag i u ∈ tinyGroup j then snum W j else 0) = gi (snum W) i u := by
    rw [Fintype.sum_prod_type]
    simp [Fintype.sum_prod_type,tinyGroup,frag,shared,plain,endCol,paid,gi,ite_and,
      sum_ite_irrel,sum_add_distrib]
  rw [t]
  simp [seeded,once,seedGroup,extraRow,markGroup,bigGroup,
    bulk,frag,pre,col,paid,plain]

private lemma colHit (W : Finset Code) (sub : start ⊆ W) (a : Fin 8) (t : Fin 463) :
    hit W (col a t) = 2 + gb (lnum W) a := by
  rw [bySupport W sub,show seeded (col a t) = 1 from fullSeed _]
  have k : (∑ i, if col a t ∈ bigGroup i then lnum W i else 0) = gb (lnum W) a := by
    rw [Fintype.sum_prod_type]
    simp [bigGroup,col,bulk,paid,gb,sum_ite_irrel]
  rw [k]
  simp [once,extraRow,markGroup,tinyGroup,marked,bulk,frag,pre,col,paid,plain,shared,endCol]

private lemma endHit (W : Finset Code) (sub : start ⊆ W) (b : Fin 2) (t : Fin 460) :
    hit W (endCol b t) = 2 + gs (snum W) b := by
  rw [bySupport W sub,show seeded (endCol b t) = 1 from fullSeed _]
  have k : (∑ j, if endCol b t ∈ tinyGroup j then snum W j else 0) = gs (snum W) b := by
    simp [Fintype.sum_prod_type,tinyGroup,frag,shared,plain,endCol,paid,gs]
  rw [k]
  simp [once,extraRow,markGroup,bigGroup,marked,bulk,frag,pre,col,paid,plain,endCol]
private lemma sharedHit (W : Finset Code) (sub : start ⊆ W) (t : Fin 3539) :
    hit W (shared t) = 1 + ∑ j, snum W j := by
  rw [bySupport W sub,show once (shared t) = 1 from fullPlain _]
  simp [seeded,seedGroup,markGroup,bigGroup,tinyGroup,marked,bulk,frag,pre,col,paid,
    plain,shared,endCol]
private lemma restPad (W : Finset Code) (sub : start ⊆ W) (t : Fin 16) :
    hit W (pad t) = 2 := by
  rw [bySupport W sub,show seeded (pad t) = 1 from fullSeed _]
  simp [once,extraRow,markGroup,bigGroup,tinyGroup,marked,bulk,frag,pre,col,paid,
    plain,pad,shared,endCol]
private lemma restFiller (W : Finset Code) (sub : start ⊆ W) (t : Fin 2461) :
    hit W (filler t) = 1 := by
  rw [bySupport W sub,show once (filler t) = 1 from fullPlain _]
  simp [seeded,seedGroup,markGroup,bigGroup,tinyGroup,marked,bulk,frag,pre,col,paid,
    plain,filler,shared,endCol]
private lemma restBlank (W : Finset Code) (sub : start ⊆ W) (t : Fin 360) :
    hit W (blank t) = 0 := by
  rw [bySupport W sub]
  simp [once,extraRow,seeded,seedGroup,markGroup,bigGroup,tinyGroup,marked,bulk,frag,pre,col,paid,
    plain,blank,shared,endCol]
end
end EJRLast


namespace EJRLast
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section
attribute [local irreducible] votes sharedSet
private lemma supportForm (c : Code) :
    (∃ a b, c = seed a b) ∨ (∃ b, c = jr b) ∨
    (∃ i, support c = markGroup i) ∨ (∃ i, support c = bigGroup i) ∨
    (∃ j, support c = tinyGroup j) := by
  rcases c with (((⟨a,b⟩ | b) | ⟨i,t⟩) | (i | ⟨i,t⟩ | ⟨j,t⟩))
  · exact .inl ⟨a,b,rfl⟩
  · exact .inr (.inl ⟨b,rfl⟩)
  · exact .inr (.inr (.inl ⟨i,rfl⟩))
  · exact .inr (.inr (.inl ⟨i,rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨i,rfl⟩)))
  · exact .inr (.inr (.inr (.inr ⟨j,rfl⟩)))

private lemma enoughEarly (v : Row) (c : Code) (h : c ∈ votes v) :
    1 ≤ hit earlySet v := by
  rw [earlyHit]
  have hv := (app v c).mp h
  rcases v with ⟨i,t⟩ | ⟨i,t⟩ | z | z | t
  · have q := baseTag i t
    unfold bulk at q
    omega
  · have q := fragTag i t
    unfold frag at q
    omega
  · have q := fullSeed z
    unfold paid at q
    omega
  · have q := fullPlain z
    unfold plain at q
    omega
  · rcases supportForm c with ⟨a,b,rfl⟩|⟨b,rfl⟩|⟨i,e⟩|⟨i,e⟩|⟨j,e⟩
    all_goals
      first | rw [e] at hv | skip
      simp [seed,jr,support,seedGroup,extraRow,markGroup,bigGroup,tinyGroup,
        bulk,frag,pre,paid,col,plain,shared,endCol] at hv

private lemma earlyGood (r : ℕ) (hr : 1 ≤ r) (u : r ≤ 2) :
    meets votes 25 r earlySet := by
  intro G size common
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < G.card by omega)
  obtain ⟨c,hc⟩ := card_pos.mp (hr.trans common)
  have ok : ∀ w ∈ G, c ∈ votes w := (cmem votes G c).mp hc
  refine ⟨v,hv,?_⟩
  by_cases e : r = 1
  · rw [e]
    exact enoughEarly v c (ok v hv)
  have sub : G ⊆ support c := fun w hw => (app w c).mp (ok w hw)
  have sz := card_le_card sub
  rcases supportForm c with ⟨a,b,rfl⟩|⟨b,rfl⟩|⟨i,h⟩|⟨i,h⟩|⟨j,h⟩
  · obtain ⟨t,_,rfl⟩ := mem_image.mp (show v ∈ seedGroup a from sub hv)
    change r ≤ hit earlySet (paid (seatPair.symm (a,t)))
    rw [earlyHit,fullSeed]
    omega
  · change G.card ≤ (extraRow b).card at sz
    rw [extraSize] at sz
    omega
  · rw [h,markSize] at sz
    omega
  · rw [h,bigSize] at sz
    omega
  · rw [h,tinySize] at sz
    omega

private lemma classHigh (G : Finset Row) (size : 4000 ≤ G.card)
    (common : 4 ≤ (sharedSet votes G).card) :
    (∃ i, G = markGroup i) ∨ (∃ i, G = bigGroup i) ∨ (∃ j, G = tinyGroup j) := by
  let H := sharedSet votes G
  have ok : ∀ c ∈ H, ∀ i ∈ G, c ∈ votes i := by
    intro c hc
    unfold H at hc
    exact (cmem votes G c).mp hc
  have alt : ∃ c ∈ H, ¬ ∃ a b, c = seed a b := by
    by_contra! bad
    obtain ⟨c,hc⟩ := card_pos.mp (show 0 < H.card from lt_of_lt_of_le (by decide : 0 < 4) common)
    obtain ⟨a,b,rfl⟩ := bad c hc
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < G.card by omega)
    obtain ⟨t,_,rfl⟩ := mem_image.mp (show v ∈ seedGroup a from
      (app v (seed a b)).mp (ok _ hc v hv))
    have sub : H ⊆ univ.image (seed a) := by
      intro x hx
      obtain ⟨d,e,rfl⟩ := bad x hx
      have he : paid (seatPair.symm (a,t)) ∈ seedGroup d :=
        (app _ (seed d e)).mp (ok _ hx _ hv)
      rw [sp,Equiv.apply_symm_apply] at he
      exact mem_image.mpr ⟨e,mem_univ _,by rw [he]⟩
    have lim := (card_le_card sub).trans card_image_le
    rw [card_univ,Fintype.card_fin] at lim
    exact (by decide : ¬ 4 ≤ 2) (common.trans lim)
  obtain ⟨c,hc,other⟩ := alt
  have sub : G ⊆ support c := fun w hw => (app w c).mp (ok c hc w hw)
  rcases supportForm c with h|⟨b,rfl⟩|⟨i,e⟩|⟨i,e⟩|⟨j,e⟩
  · exact (other h).elim
  · have low := card_le_card (show G ⊆ extraRow b from sub)
    rw [extraSize] at low
    omega
  · rw [e] at sub
    exact .inl ⟨i,eq_of_subset_of_card_le sub ((markSize i).le.trans size)⟩
  · rw [e] at sub
    exact .inr (.inl ⟨i,eq_of_subset_of_card_le sub ((bigSize i).le.trans size)⟩)
  · rw [e] at sub
    exact .inr (.inr ⟨j,eq_of_subset_of_card_le sub ((tinySize j).le.trans size)⟩)

private lemma lowTop : limited votes := by
  intro r G h c
  by_contra! big
  have sz : G.card = 4000 := by
    rcases classHigh G (by omega) (by omega) with ⟨i,rfl⟩|⟨i,rfl⟩|⟨j,rfl⟩
    · exact markSize i
    · exact bigSize i
    · exact tinySize j
  omega

private lemma byClass (W : Finset Code) (r : ℕ)
    (one : ∀ i, ∃ v ∈ markGroup i, r ≤ hit W v)
    (two : ∀ i, ∃ v ∈ bigGroup i, r ≤ hit W v)
    (three : ∀ j, ∃ v ∈ tinyGroup j, r ≤ hit W v)
    (G : Finset Row) (h : 4 * 75000 ≤ G.card * 75)
    (c : 4 ≤ (sharedSet votes G).card) :
    ∃ v ∈ G, r ≤ hit W v := by
  rcases classHigh G (by omega) c with ⟨i,rfl⟩|⟨i,rfl⟩|⟨j,rfl⟩
  · exact one i
  · exact two i
  · exact three j

private lemma almost (G : Finset Row) (h : 4 * 75000 ≤ G.card * 75)
    (c : 4 ≤ (sharedSet votes G).card) :
    ∃ v ∈ G, 3 ≤ hit start v := by
  refine byClass start 3 ?_ ?_ ?_ G h c
  · intro i
    have m : bulk i 0 ∈ markGroup i :=
      mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
    exact ⟨_,m,initial i _ m⟩
  · intro i
    have m : bulk i 0 ∈ markGroup i :=
      mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
    exact ⟨bulk i 0,mem_union_left _ (mem_image_of_mem _ (mem_univ _)),initial i _ m⟩
  · intro j
    have m : frag j.1 j.2.1 ∈ markGroup j.1 :=
      mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
    exact ⟨_,mem_insert_self _ _,initial j.1 _ m⟩

end
end EJRLast



namespace EJRLast
set_option synthInstance.maxSize 512
open scoped Classical
open Finset
noncomputable section
attribute [local irreducible] votes

private def altSet : Finset Code :=
  earlySet ∪ univ.image (fun i : P => mk i 1) ∪ univ.image (fun i : P => lg i 0) ∪
    univ.image (fun r : Fin 3 => sm ((0,0),0,0) r.castSucc)

private lemma altSub : earlySet ⊆ altSet :=
  fun _ hc => mem_union_left _ (mem_union_left _ (mem_union_left _ hc))

private lemma altSize : altSet.card ≤ 57 := by
  have join {α : Type} [Fintype α] (A : Finset Code) (f : α → Code) {n : ℕ}
      (ha : A.card ≤ n) : (A ∪ univ.image f).card ≤ n + Fintype.card α :=
    (card_union_le _ _).trans (Nat.add_le_add ha (card_image_le.trans_eq card_univ))
  calc
    _ ≤ 22 + Fintype.card P + Fintype.card P + Fintype.card (Fin 3) := by
      unfold altSet
      apply join
      apply join
      apply join
      exact earlySize.le
    _ = 57 := by norm_num [P, Fintype.card_prod]

private lemma altSeed (z : Seeded) (r : Fin 2) :
    seed (seatPair z).1 r ∈ votes (paid z) ∩ altSet := by
  refine mem_inter.mpr ⟨(app _ _).mpr ?_, altSub (by simp [seed, earlySet, start])⟩
  change paid z ∈ seedGroup (seatPair z).1
  exact mem_image.mpr ⟨(seatPair z).2, mem_univ _, by simp⟩

private lemma altMk (i : P) (v : Row) (hv : v ∈ markGroup i) :
    mk i 0 ∈ votes v ∩ altSet ∧ mk i 1 ∈ votes v ∩ altSet := by
  refine ⟨mem_inter.mpr ⟨(app _ _).mpr hv, altSub (by simp [mk, earlySet, start])⟩,
    mem_inter.mpr ⟨(app _ _).mpr hv, ?_⟩⟩
  exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))

private lemma altLg (i : P) (v : Row) (hv : v ∈ bigGroup i) :
    lg i 0 ∈ votes v ∩ altSet :=
  mem_inter.mpr ⟨(app _ _).mpr hv,
    mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))⟩

private lemma altMark (i : P) (t : Fin 460) : 4 ≤ hit altSet (pre i t) := by
  let z : Seeded := .inl (i,t)
  let a := (seatPair z).1
  rw [show 4 = ({seed a 0, seed a 1, mk i 0, mk i 1} : Finset Code).card by
    simp [card_insert_of_notMem, seed, mk]]
  apply card_le_card
  simp only [insert_subset_iff, singleton_subset_iff]
  exact ⟨altSeed z 0, altSeed z 1,
    altMk i _ (mem_union_right _ (mem_image_of_mem _ (mem_univ t)))⟩

private lemma altCol (a : Fin 8) (t : Fin 463) : 4 ≤ hit altSet (col a t) := by
  let z : Seeded := .inr (.inl (a,t))
  let b := (seatPair z).1
  have h (r : Fin 2) := altLg (a,r) (col a t)
    (mem_union_right _ (mem_image_of_mem _ (mem_univ t)))
  rw [show 4 = ({seed b 0, seed b 1, lg (a,0) 0, lg (a,1) 0} : Finset Code).card by
    simp [card_insert_of_notMem, seed, lg, move]]
  apply card_le_card
  simp only [insert_subset_iff, singleton_subset_iff]
  exact ⟨altSeed z 0, altSeed z 1, h 0, h 1⟩

private lemma altX (t : Fin 3539) : 4 ≤ hit altSet (shared t) := by
  let z : Plain := .inl t
  let b := (plainPair z).1
  let j : J := ((0,0),0,0)
  have hj : jr b ∈ votes (shared t) ∩ altSet := by
    refine mem_inter.mpr ⟨(app _ _).mpr ?_, altSub (by simp [jr, earlySet, start])⟩
    change plain z ∈ extraRow (plainPair z).1
    exact mem_image.mpr ⟨(plainPair z).2, mem_univ _, by simp⟩
  have h (r : Fin 3) : sm j r.castSucc ∈ votes (shared t) ∩ altSet := by
    refine mem_inter.mpr ⟨(app _ _).mpr ?_,
      mem_union_right _ (mem_image_of_mem _ (mem_univ r))⟩
    change shared t ∈ tinyGroup j
    exact mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ t)))
  rw [show 4 = ({jr b, sm j 0, sm j 1, sm j 2} : Finset Code).card by
    simp [card_insert_of_notMem, jr, sm, move,
      show (0 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 2 by decide]]
  apply card_le_card
  simp only [insert_subset_iff, singleton_subset_iff]
  exact ⟨hj, h 0, h 1, h 2⟩

private lemma altBulk (i : P) (t : Fin 3537) : 3 ≤ hit altSet (bulk i t) := by
  have hm := altMk i (bulk i t)
    (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ t))))
  rw [show 3 = ({mk i 0, mk i 1, lg i 0} : Finset Code).card by
    simp [card_insert_of_notMem, mk, lg, move]]
  apply card_le_card
  simp only [insert_subset_iff, singleton_subset_iff]
  exact ⟨hm.1, hm.2, altLg i _ (mem_union_left _ (mem_image_of_mem _ (mem_univ t)))⟩

end
end EJRLast

namespace EJRLast
set_option synthInstance.maxSize 512
open scoped Classical
open Finset
noncomputable section
attribute [local irreducible] votes sharedSet

private lemma badLate (W : Finset Code) (sub : start ⊆ W) (honest : meets votes 75 4 W) :
    (∑ v, min 3 (hit W v)) < 3000 * W.card := by
  have allFour (G : Finset Row) (sz : G.card = 4000) (f : Fin 4 → Code)
      (inj : Function.Injective f) (atG : ∀ r, support (f r) = G) :
      ∃ v ∈ G, 4 ≤ hit W v := by
    refine honest G (by rw [sz]) ?_
    have hi : univ.image f ⊆ sharedSet votes G := by
      intro c hc
      obtain ⟨r,_,rfl⟩ := mem_image.mp hc
      exact (cmem votes G (f r)).mpr fun i hi => (app i (f r)).mpr (by rw [atG r]; exact hi)
    have q := card_le_card hi
    rwa [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at q
  have upper := credit (hit W) (lnum W) (snum W)
    (fun a t => (colHit W sub a t).le) (fun b t => (endHit W sub b t).le)
    (fun t => (restPad W sub t).le) (fun t => (sharedHit W sub t).le)
    (fun t => (restFiller W sub t).le) (restBlank W sub)
  have big (i : P) : 1 ≤ pnum W i + lnum W i ∨ 2 ≤ gb (lnum W) i.1 := by
    obtain ⟨v,hv,x⟩ := allFour _ (bigSize i) (lg i) (by intro r s; simp [lg,move]) (fun _ => rfl)
    rcases mem_union.mp hv with h|h
    · obtain ⟨t,_,rfl⟩ := mem_image.mp h
      rw [bulkHit W sub] at x
      omega
    · obtain ⟨t,_,rfl⟩ := mem_image.mp h
      rw [colHit W sub] at x
      omega
  have tiny (i : P) (u : Fin 3) (b : Fin 2) :
      1 ≤ pnum W i + gi (snum W) i u ∨ 3 ≤ ∑ j, snum W j ∨ 2 ≤ gs (snum W) b := by
    obtain ⟨v,hv,x⟩ := allFour _ (tinySize (i,u,b)) (sm (i,u,b))
      (by intro r s; simp [sm,move]) (fun _ => rfl)
    rcases mem_insert.mp hv with e|h
    · subst v
      rw [fragHit W sub] at x
      change 4 ≤ 3 + pnum W i + gi (snum W) i u at x
      omega
    rcases mem_union.mp h with q|q
    · obtain ⟨t,_,rfl⟩ := mem_image.mp q
      rw [sharedHit W sub] at x
      omega
    · obtain ⟨t,_,rfl⟩ := mem_image.mp q
      rw [endHit W sub] at x
      change 4 ≤ 2 + gs (snum W) b at x
      omega
  have short := gap (pnum W) (lnum W) (snum W) big tiny
  rw [countSeats W sub]
  omega

private lemma goodLate : meets votes 75 4 altSet := by
  intro G sz co
  refine byClass altSet 4 ?_ ?_ ?_ G sz co
  · exact fun i => ⟨pre i 0,mem_union_right _ (mem_image_of_mem _ (mem_univ _)),altMark i _⟩
  · exact fun i => ⟨col i.1 0,mem_union_right _ (mem_image_of_mem _ (mem_univ _)),altCol i.1 _⟩
  · exact fun j => ⟨shared 0,mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ _))),
      altX _⟩

private lemma funded (W : Finset Code) (k : ℕ) (lim : k ≤ 3) (count : 3000 * W.card ≤ 56592 * k + 22080)
    (hb : ∀ i t, k ≤ hit W (bulk i t)) (hp : ∀ i t, 3 ≤ hit W (pre i t)) :
    3000 * W.card ≤ ∑ v, min 3 (hit W v) := by
  let piece : Seeded → ℕ := Sum.elim (fun _ => 3) (fun _ => 0)
  let f : Row → ℕ := Sum.elim (fun _ => k) (Sum.elim (fun _ => 0)
    (Sum.elim piece (fun _ => 0)))
  calc
    _ ≤ 56592 * k + 22080 := count
    _ = ∑ v, f v := by
      simp only [f,piece,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_const_zero,
        sum_const,smul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,P]
      norm_num
    _ ≤ _ := by
      refine sum_le_sum fun v _ => ?_
      rcases v with ⟨i,t⟩|y|(⟨i,t⟩|y)|y
      · exact le_min lim (hb i t)
      · exact Nat.zero_le _
      · exact le_min le_rfl (hp i t)
      · exact Nat.zero_le _
      · exact Nat.zero_le _

private lemma closeHit (G : Finset N) (h : is_ejr_cohesive_group (liftA votes) 75 4 G) :
    ∃ i ∈ G, 3 ≤ (liftA votes i ∩ liftW start).card := by
  have big : 4 * 75000 ≤ (G.image toRow).card * 75 := by
    rw [card_image_of_injective _ toRow.injective]
    exact h.1
  have cm : 4 ≤ (sharedSet votes (G.image toRow)).card := by
    unfold sharedSet
    refine h.2.trans_eq (card_equiv toCode ?_)
    intro c
    simp only [mem_filter, mem_univ, true_and, forall_mem_image]
    simp only [liftA, mem_image, Equiv.symm_apply_eq, exists_eq_right]
  obtain ⟨v,hv,hits⟩ := almost (G.image toRow) big cm
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  exact ⟨i,hi,by rw [liftHit]; exact hits⟩

private lemma lsize (W : Finset Code) : (liftW W).card = W.card :=
  card_image_of_injective _ toCode.symm.injective

private lemma lsub {U W : Finset Code} (h : U ⊆ W) : liftW U ⊆ liftW W :=
  image_mono toCode.symm h

private lemma badAll (L : Finset C) (sub : liftW start ⊆ L)
    (ok : ∀ G, is_ejr_cohesive_group (liftA votes) 75 4 G →
      ∃ i ∈ G, 4 ≤ (liftA votes i ∩ L).card) :
    (∑ i, min 3 (liftA votes i ∩ L).card) < 3000 * L.card := by
  let W := L.image toCode
  have eq : liftW W = L := by simp [W,liftW,image_image]
  have sw : start ⊆ W := by
    intro x hx
    have a := sub (show toCode.symm x ∈ liftW start from mem_image_of_mem _ hx)
    exact mem_image.mpr ⟨_,a,by simp⟩
  rw [← eq] at ok ⊢
  rw [lsize,liftScore]
  exact badLate W sw ((liftMeets votes 75 4 W).mpr ok)

end
end EJRLast


namespace EJRLast
set_option synthInstance.maxSize 512
open scoped Classical
open Finset
noncomputable section
attribute [local irreducible] votes
private lemma well (i : P) (t : Fin 3537) : hit start (bulk i t) = 3 := by
  rw [bulkHit start (Subset.refl _)]
  simp [pnum,lnum,pv,lg,move,start]

private lemma solid (c : C) (hc : c ∈ liftW start) (ne : c ∉ liftW earlySet) :
    3537 ≤ (univ.filter fun v => c ∈ liftA votes v ∧ (liftA votes v ∩ liftW start).card = 3).card := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
  obtain ⟨y,_,rfl⟩ := mem_image.mp hx
  rcases y with y|⟨i,t⟩
  · exact (ne (mem_image_of_mem _ (show Sum.inl (Sum.inl y) ∈ earlySet by
      simp [earlySet,start]))).elim
  let f : Fin 3537 → N := fun u => toRow.symm (bulk i u)
  have inj : Function.Injective f := by intro a b; simp [f,bulk]
  have sub : univ.image f ⊆ univ.filter fun v =>
      toCode.symm (mk i t) ∈ liftA votes v ∧ (liftA votes v ∩ liftW start).card = 3 := by
    intro z hz
    obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    have e : toRow (f u) = bulk i u := Equiv.apply_symm_apply _ _
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · unfold liftA
      rw [e]
      exact mem_image_of_mem _ ((app _ _).mpr
        (show bulk i u ∈ markGroup i from
          mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))))
    · rw [liftHit,e]
      exact well i u
  have q := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at q
  exact q

private lemma payEarly : 3000 * earlySet.card ≤ ∑ v, min 3 (hit earlySet v) := by
  apply funded earlySet 1 (by decide) (by rw [earlySize]; decide)
  · intro i t
    rw [earlyHit,baseTag]
    omega
  · intro i t
    rw [earlyHit,preTag,show seeded (pre i t) = 1 from fullSeed _]
    omega

private lemma payStart : 3000 * start.card ≤ ∑ v, min 3 (hit start v) := by
  refine funded start 3 le_rfl (by rw [startSize]; decide) (fun i t => (well i t).ge) ?_
  exact fun i t => initial i _ (mem_union_right _ (mem_image_of_mem _ (mem_univ t)))

private lemma payAlt : 3000 * altSet.card ≤ ∑ v, min 3 (hit altSet v) := by
  exact funded altSet 3 le_rfl (by have := altSize; omega) altBulk
    (fun i t => (show 3 ≤ 4 by decide).trans (altMark i t))

end
end EJRLast

open Finset

theorem ejr_frozen_high_shortfall :
    ∃ (A : Fin 75000 → Finset (Fin 518)) (U V : Finset (Fin 518)),
      let fit := fun W : Finset (Fin 518) =>
        3000 * W.card ≤ ∑ i, min 3 (A i ∩ W).card
      let high := fun W : Finset (Fin 518) =>
        ∀ G, is_ejr_cohesive_group A 75 4 G → ∃ i ∈ G, 4 ≤ (A i ∩ W).card
      (∀ r G, is_ejr_cohesive_group A 75 r G → r ≤ 4) ∧
      U.card = 22 ∧ V.card = 54 ∧ U ⊆ V ∧ fit U ∧ fit V ∧
      (∀ r, 1 ≤ r → r ≤ 2 → ∀ G, is_ejr_cohesive_group A 25 r G →
        ∃ i ∈ G, r ≤ (A i ∩ U).card) ∧
      (∀ c ∈ V, c ∉ U → 3537 ≤ (Finset.univ.filter fun i =>
        c ∈ A i ∧ (A i ∩ V).card = 3).card) ∧
      (∀ G, is_ejr_cohesive_group A 75 4 G → ∃ i ∈ G, 3 ≤ (A i ∩ V).card) ∧
      (∃ W, U ⊆ W ∧ W.card ≤ 57 ∧ fit W ∧ high W) ∧
      (∀ W, V ⊆ W → high W → ¬ fit W) := by
    refine ⟨EJRLast.liftA EJRLast.votes, EJRLast.liftW EJRLast.earlySet, EJRLast.liftW EJRLast.start, ?_⟩
    dsimp only
    refine ⟨EJRLast.liftLimited EJRLast.votes EJRLast.lowTop, (EJRLast.lsize _).trans EJRLast.earlySize, (EJRLast.lsize _).trans EJRLast.startSize,
      EJRLast.lsub EJRLast.earlySub, ?_, ?_, fun r hr u =>
        (EJRLast.liftMeets _ _ _ _).mp (EJRLast.earlyGood r hr u), EJRLast.solid, EJRLast.closeHit,
      ⟨EJRLast.liftW EJRLast.altSet,EJRLast.lsub EJRLast.altSub,(EJRLast.lsize _).le.trans EJRLast.altSize,?_,(EJRLast.liftMeets _ _ _ _).mp EJRLast.goodLate⟩,
      fun W sub h => not_le_of_gt (EJRLast.badAll W sub h)⟩
    · rw [EJRLast.lsize,EJRLast.liftScore]
      exact EJRLast.payEarly
    · rw [EJRLast.lsize,EJRLast.liftScore]
      exact EJRLast.payStart
    · rw [EJRLast.lsize,EJRLast.liftScore]
      exact EJRLast.payAlt
