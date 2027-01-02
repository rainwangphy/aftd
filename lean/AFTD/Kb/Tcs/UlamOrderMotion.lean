import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_order_motion

Topic: combinatorics   Node: cf6ec76a5de1

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Uses the two-color variance bound ulam_trace_isoperimetry, the path lemma ulam_cut_average and colored matching from ulam_peel_matching. See state/campaigns/ulam_anticode_conjecture/swap-4048.md

In a family A of permutations of d labels, suppose reordering any initial or final d−floor(d/3) slots by any fixed permutation sends at most D rows out of A. Then either A or its complement has at most 6D rows.
-/

set_option maxHeartbeats 1800000
open Finset UBound

namespace USwap

private lemma extend_inside {d : ℕ} (T X : Pool d) (tx : T ⊆ X)
    (f : ↥T → Fin d) (inj : Function.Injective f) (fx : ∀ i, f i ∈ X) :
    ∃ q : Word d, (∀ i ∉ X, q i = i) ∧ ∀ i : ↥T, q i.val = f i := by
  let src (i : ↥T) : ↥X := ⟨i.val,tx i.property⟩
  let tgt (i : ↥T) : ↥X := ⟨f i,fx i⟩
  have si : Function.Injective src := by
    intro i j h
    exact Subtype.ext (congrArg (fun x : ↥X => x.val) h)
  have ti : Function.Injective tgt := by
    intro i j h
    exact inj (congrArg Subtype.val h)
  obtain ⟨q,hq⟩ := Equiv.Perm.exists_extending_pair src tgt si ti
  refine ⟨Equiv.Perm.ofSubtype q,fun _ h => Equiv.Perm.ofSubtype_apply_of_not_mem q h,?_⟩
  intro i
  exact (Equiv.Perm.ofSubtype_apply_coe q (src i)).trans (congrArg Subtype.val (hq i))

end USwap

lemma ulam_end_shifts {d : ℕ} (g : Word d) :
    ∃ a b c : Word d, (∀ i : Fin d, d ≤ i.val + d/3 → a i = i) ∧
      (∀ i : Fin d, i.val < d/3 → b i = i) ∧
      (∀ i : Fin d, d ≤ i.val + d/3 → c i = i) ∧
      ∀ i, g i = a (b (c i)) := by
  let P := (univ : Pool d).filter fun i => i.val < d/3
  let S := (univ : Pool d).filter fun i => d ≤ i.val + d/3
  have ps : P ⊆ univ \ S := by
    intro i hi
    refine mem_sdiff.mpr ⟨mem_univ _,fun hs => ?_⟩
    have low := (mem_filter.mp hi).2
    have high := (mem_filter.mp hs).2
    omega
  have sp : S ⊆ univ \ P := by
    intro i hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun hp => (mem_sdiff.mp (ps hp)).2 hi⟩
  have cp : P.card ≤ d/3 := by
    rw [← card_range (d/3)]
    refine card_le_card_of_injOn (fun i : Fin d => i.val) ?_ ?_
    · exact fun i hi => mem_range.mpr (mem_filter.mp hi).2
    exact fun _ _ _ _ h => Fin.ext h
  have cs : S.card ≤ d/3 := by
    rw [← card_range (d/3)]
    refine card_le_card_of_injOn (fun i : Fin d => d-1-i.val) ?_ ?_
    · intro i hi
      have high := (mem_filter.mp hi).2
      exact mem_range.mpr (show d-1-i.val < d/3 by omega)
    intro i _ j _ h
    change d-1-i.val = d-1-j.val at h
    exact Fin.ext (by omega)
  -- Leave the image of the prefix disjoint from both suffixes.
  let T := univ \ (S ∪ S.image g)
  have room : Fintype.card ↥P ≤ T.card := by
    have bound := card_union_le S (S.image g)
    rw [card_image_of_injective _ g.injective] at bound
    unfold T
    rw [Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨f,hf⟩ := Function.Embedding.exists_of_card_le_finset room
  have ft (i : ↥P) : f i ∈ T := hf ⟨i,rfl⟩
  obtain ⟨a,af,ap⟩ := USwap.extend_inside P (univ \ S) ps f f.injective
    (fun i => mem_sdiff.mpr ⟨mem_univ _,fun h =>
      (mem_sdiff.mp (ft i)).2 (mem_union_left _ h)⟩)
  let k (i : ↥S) := a.symm (g i.val)
  have ki : Function.Injective k := fun _ _ h =>
    Subtype.ext (g.injective (a.symm.injective h))
  have out (i : ↥S) : k i ∈ univ \ P := by
    refine mem_sdiff.mpr ⟨mem_univ _,fun hp => ?_⟩
    let j : ↥P := ⟨k i,hp⟩
    have eq : f j = g i.val := (ap j).symm.trans (a.apply_symm_apply _)
    exact (mem_sdiff.mp (ft j)).2 (mem_union_right _
      (mem_image.mpr ⟨i.val,i.property,eq.symm⟩))
  obtain ⟨b,bf,bs⟩ := USwap.extend_inside S (univ \ P) sp k ki out
  refine ⟨a,b,(g.trans a.symm).trans b.symm,?_,?_,?_,?_⟩
  · intro i hi
    exact af i (fun h => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,hi⟩))
  · intro i hi
    exact bf i (fun h => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,hi⟩))
  · intro i hi
    have eq : b i = a.symm (g i) := bs ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    change b.symm (a.symm (g i)) = i
    rw [← eq,b.symm_apply_apply]
  intro i
  change g i = a (b (b.symm (a.symm (g i))))
  rw [b.apply_symm_apply,a.apply_symm_apply]

open Finset UBound

theorem ulam_order_motion {d D : ℕ} (A : Fam d)
    (lo : ∀ g : Word d, (∀ i : Fin d, d ≤ i.val + d/3 → g i = i) →
      (A.filter fun a => g.trans a ∉ A).card ≤ D)
    (hi : ∀ g : Word d, (∀ i : Fin d, i.val < d/3 → g i = i) →
      (A.filter fun a => g.trans a ∉ A).card ≤ D) :
    A.card ≤ 6*D ∨ d.factorial ≤ A.card + 6*D := by
  let bad (g : Word d) := A.filter fun a => g.trans a ∉ A
  have step (g h : Word d) :
      (bad (g.trans h)).card ≤ (bad g).card + (bad h).card := by
    have rem : (bad (g.trans h) \ bad h).card ≤ (bad g).card := by
      refine card_le_card_of_injOn (fun a : Word d => h.trans a) ?_ ?_
      · intro a ha
        obtain ⟨old,keep⟩ := mem_sdiff.mp ha
        obtain ⟨aa,exit⟩ := mem_filter.mp old
        have stay : h.trans a ∈ A := by
          by_contra leave
          exact keep (mem_filter.mpr ⟨aa,leave⟩)
        exact mem_filter.mpr ⟨stay,exit⟩
      intro a _ b _ eq
      apply Equiv.ext
      intro i
      obtain ⟨j,rfl⟩ := h.surjective i
      exact congrArg (fun w : Word d => w j) eq
    have count := card_sdiff_add_card_inter (bad (g.trans h)) (bad h)
    have cap : (bad (g.trans h) ∩ bad h).card ≤ (bad h).card :=
      card_le_card inter_subset_right
    omega
  have all (g : Word d) : (bad g).card ≤ 3*D := by
    obtain ⟨a,b,c,ha,hb,hc,hg⟩ := ulam_end_shifts g
    have eq : g = c.trans (b.trans a) := Equiv.ext hg
    have ca : (bad a).card ≤ D := lo a ha
    have cb : (bad b).card ≤ D := hi b hb
    have cc : (bad c).card ≤ D := lo c hc
    have left := step c (b.trans a)
    have right := step b a
    rw [eq]
    omega
  -- An ordered pair of an inside and an outside word determines its shift.
  let B := A ×ˢ (univ \ A)
  let shift (z : Word d × Word d) := z.2.trans z.1.symm
  have recover (z : Word d × Word d) : (shift z).trans z.1 = z.2 := by
    apply Equiv.ext
    intro i
    exact z.1.apply_symm_apply (z.2 i)
  have fiber (g : Word d) : (B.filter fun z => shift z = g).card ≤ 3*D := by
    refine le_trans ?_ (all g)
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro z hz
      obtain ⟨zb,eq⟩ := mem_filter.mp hz
      obtain ⟨inside,outside⟩ := mem_product.mp zb
      refine mem_filter.mpr ⟨inside,?_⟩
      rw [← eq,recover]
      exact (mem_sdiff.mp outside).2
    intro z hz w hw eq
    have sz := (mem_filter.mp hz).2
    have sw := (mem_filter.mp hw).2
    refine Prod.ext eq ?_
    rw [← recover z,← recover w,sz,sw,eq]
  have total : A.card * (d.factorial - A.card) ≤ 3*D*d.factorial := by
    have maps : Set.MapsTo shift ↑B ↑(univ : Fam d) := fun _ _ => mem_univ _
    calc
      _ = B.card := by
        unfold B
        rw [card_product,card_sdiff_of_subset (subset_univ A),card_univ,
          Fintype.card_perm,Fintype.card_fin]
      _ = ∑ g : Word d, (B.filter fun z => shift z = g).card :=
        card_eq_sum_card_fiberwise maps
      _ ≤ ∑ _g : Word d, 3*D := sum_le_sum fun g _ => fiber g
      _ = _ := by
        rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,Nat.nsmul_eq_mul,
          Nat.mul_comm d.factorial]
  have small (m n : ℕ) (mn : m ≤ n) (prod : m*n ≤ 3*D*(m+n)) : m ≤ 6*D := by
    by_cases hn : n = 0
    · omega
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hn)
    calc
      _ ≤ 3*D*(m+n) := prod
      _ ≤ 3*D*(n+n) := Nat.mul_le_mul_left _ (Nat.add_le_add_right mn n)
      _ = _ := by ring
  have cap : A.card ≤ d.factorial := by
    simpa only [Word,Fintype.card_perm,Fintype.card_fin] using card_le_univ A
  rcases le_total A.card (d.factorial - A.card) with h|h
  · left
    apply small _ _ h
    rwa [Nat.add_sub_of_le cap]
  right
  have tail := small _ _ h (by rw [Nat.mul_comm _ A.card,Nat.sub_add_cancel cap]; exact total)
  omega
