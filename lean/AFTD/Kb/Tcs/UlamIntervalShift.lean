import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTraceIsoperimetry
import AFTD.Kb.Tcs.UlamTraceBias
import AFTD.Kb.Tcs.UlamTracePhases
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders

/-!
# ulam_interval_shift

Topic: combinatorics   Node: 9684f9540278

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Uses the two-color variance bound ulam_trace_isoperimetry, the path lemma ulam_cut_average and colored matching from ulam_peel_matching. See state/campaigns/ulam_anticode_conjecture/swap-4048.md

There exists an absolute constant K for all finite permutations and all intervals of positions. Suppose H contains every permutation obtained from a row of T by changing only the interval and keeping relative order within each class of some coloring of the labels by two colors. Then any fixed permutation of these positions sends at most K times the difference in sizes of H and T out of T.
-/

set_option maxHeartbeats 1800000
set_option maxHeartbeats 900000
open Finset UBound UFans
open scoped BigOperators Classical

namespace USwap

private lemma fair_bits : UFans.Rich 2 (@Fin.val 2) := by
  refine ⟨fun b => by omega, ?_⟩
  intro i hi
  interval_cases i <;> norm_num [Fintype.expect_eq_sum_div_card, Fin.sum_univ_two]
  all_goals
    have hcard : ((univ : Finset (Fin 2)).filter (fun x => x.val = 1)).card = 1 := by decide
    rw [hcard]
    norm_num

-- A permutation of the ambient set can move out at most the smaller of
-- the mass of T and the mass of its complement.
private lemma shift_cost {ε x a h : ℝ} {L : ℕ} (ep : 0 < ε) (large : 2 / ε < (L : ℝ))
    (hp : 0 ≤ h) (hu : h ≤ 1) (loss : a + ε*h*(1-h) ≤ h)
    (left : x ≤ a) (right : x ≤ 1-a) :
    x ≤ ((L+1 : ℕ) : ℝ) * (h-a) := by
  have prod : 0 ≤ h*(1-h) := mul_nonneg hp (sub_nonneg.mpr hu)
  have fee : ε * (h*(1-h)) ≤ h-a := by linarith only [loss]
  have gap : 0 ≤ h-a := (mul_nonneg ep.le prod).trans fee
  have cost : 2 * (h*(1-h)) ≤ (L : ℝ) * (h-a) := by
    calc
      _ ≤ ((L : ℝ) * ε) * (h*(1-h)) :=
        mul_le_mul_of_nonneg_right ((div_lt_iff₀ ep).mp large).le prod
      _ = (L : ℝ) * (ε * (h*(1-h))) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left fee (Nat.cast_nonneg _)
  rw [Nat.cast_add, Nat.cast_one]
  rcases le_total h (1/2) with lo | hi
  · have p := mul_nonneg hp (sub_nonneg.mpr lo)
    linarith only [p, left, gap, cost]
  · have p := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hi)
    linarith only [p, right, cost]

end USwap

-- IN-4048, OP-4544. Any change of order in one list is paid for by
-- the difference between the source family and its two-list closure.
lemma ulam_trace_shift : ∃ K : ℕ, ∀ (m : ℕ) (T H : UBound.Fam m),
    (∀ a ∈ T, ∀ b : UBound.Word m, ∀ c : Fin m → Fin 2,
      (∀ x y, c x = c y → (UBound.pos a x < UBound.pos a y ↔
        UBound.pos b x < UBound.pos b y)) → b ∈ H) →
    ∀ e : UBound.Word m ≃ UBound.Word m,
      (T.filter (fun a => e a ∉ T)).card ≤ K * (H.card - T.card) := by
  obtain ⟨ε, ep, iso⟩ := ulam_trace_isoperimetry 2
  obtain ⟨L, large⟩ := exists_nat_gt (2 / ε)
  refine ⟨L+1, ?_⟩
  intro m T H force e
  let B := T.filter (fun a => e a ∉ T)
  have sub : T ⊆ H := fun a ha => force a ha a (fun _ => 0) (fun _ _ _ => Iff.rfl)
  have pass : UVote.density T ≤ UVote.accepted H (@Fin.val 2) := by
    rw [← UVote.average_mem]
    unfold UVote.accepted UVote.pass
    refine expect_le_expect fun a _ => le_expect univ_nonempty fun c _ => ?_
    by_cases at' : a ∈ T
    · have forced : UFans.Forced H (pos a) (fun i => (c i).val) := by
        refine ⟨fun _ _ eq => pos_inj a eq, ?_⟩
        intro b same
        exact force a at' b c (fun x y eq => (same x y (congrArg Fin.val eq)).symm)
      simp only [UFans.mark, at', forced, if_true, le_refl]
    · rw [show UFans.mark (a ∈ T) = 0 by simp [UFans.mark, at']]
      exact UFans.mark_nn _
  have loss : UVote.density T + ε * UVote.density H * (1 - UVote.density H) ≤
      UVote.density H :=
    (add_le_add pass le_rfl).trans (iso H (@Fin.val 2) USwap.fair_bits)
  have dis : Disjoint (B.image e) T := by
    refine disjoint_left.mpr ?_
    intro a h hT
    obtain ⟨b, hb, rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hb).2 hT
  have both : B.card + T.card ≤ m.factorial := by
    have le := card_le_univ (B.image e ∪ T)
    rw [card_union_of_disjoint dis, card_image_of_injective _ e.injective] at le
    simpa only [Word, Fintype.card_perm, Fintype.card_fin] using le
  have fp : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have left : UVote.density B ≤ UVote.density T := by
    unfold UVote.density
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (show B ⊆ T from filter_subset _ _))) fp.le
  have right : UVote.density B ≤ 1 - UVote.density T := by
    unfold UVote.density
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ fp, one_mul]
    exact_mod_cast both
  have hp : 0 ≤ UVote.density H := by unfold UVote.density; positivity
  have hu := (UVote.bounds H (@Fin.val 2)).2.2
  have paid := USwap.shift_cost ep large hp hu loss left right
  unfold UVote.density at paid
  rw [← sub_div, ← mul_div_assoc, div_le_div_iff_of_pos_right fp,
    ← Nat.cast_sub (card_le_card sub)] at paid
  change B.card ≤ (L+1) * (H.card - T.card)
  exact_mod_cast paid

set_option maxHeartbeats 1400000
open Finset UBound
open scoped Classical
namespace USwap
noncomputable section
variable {d : ℕ}

private def chart (I : Pool d) : Fin I.card ≃o ↥I := I.orderIsoOfFin rfl

private def extendOrder (I : Pool d) (u : Word I.card) : Word d :=
  Equiv.Perm.ofSubtype ((chart I).toEquiv.symm.trans (u.trans (chart I).toEquiv))

private def act (I : Pool d) (a : Word d) (u : Word I.card) : Word d :=
  (extendOrder I u).trans a

private lemma act_out (I : Pool d) (a : Word d) (u : Word I.card) (i : Fin d) (hi : i ∉ I) :
    act I a u i = a i := by
  unfold act extendOrder
  rw [Equiv.trans_apply, Equiv.Perm.ofSubtype_apply_of_not_mem _ hi]

private lemma act_in (I : Pool d) (a : Word d) (u : Word I.card) (i : Fin I.card) :
    act I a u (chart I i).val = a (chart I (u i)).val := by
  let v := (chart I).toEquiv.symm.trans (u.trans (chart I).toEquiv)
  change a (Equiv.Perm.ofSubtype v (chart I i).val) = _
  rw [Equiv.Perm.ofSubtype_apply_coe v (chart I i)]
  change a (chart I (u ((chart I).symm (chart I i)))).val = _
  rw [OrderIso.symm_apply_apply]

private lemma loc_in (I : Pool d) (a : Word d) (u : Word I.card) (x : Fin d)
    (hx : a.symm x ∈ I) :
    (act I a u).symm x = (chart I (u.symm ((chart I).symm ⟨a.symm x, hx⟩))).val := by
  apply (act I a u).injective
  rw [Equiv.apply_symm_apply, act_in, Equiv.apply_symm_apply, OrderIso.apply_symm_apply]
  exact (a.apply_symm_apply x).symm

private lemma loc_out (I : Pool d) (a : Word d) (u : Word I.card) (x : Fin d)
    (hx : a.symm x ∉ I) : (act I a u).symm x = a.symm x := by
  apply (act I a u).injective
  rw [Equiv.apply_symm_apply, act_out I a u _ hx, Equiv.apply_symm_apply]

private lemma sides {I : Pool d}
    (conv : ∀ i ∈ I, ∀ j ∈ I, ∀ k : Fin d, i ≤ k → k ≤ j → k ∈ I)
    {x y z : Fin d} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∉ I) :
    (x < z ↔ y < z) ∧ (z < x ↔ z < y) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact fun lt => lt_of_not_ge fun le => hz (conv x hx y hy z lt.le le)
  · exact fun lt => lt_of_not_ge fun le => hz (conv y hy x hx z lt.le le)
  · exact fun lt => lt_of_not_ge fun le => hz (conv y hy x hx z le lt.le)
  · exact fun lt => lt_of_not_ge fun le => hz (conv x hx y hy z le lt.le)

-- Extend the two-color test on the internal positions to all letters.
private lemma extend_colors (I : Pool d)
    (conv : ∀ i ∈ I, ∀ j ∈ I, ∀ k : Fin d, i ≤ k → k ≤ j → k ∈ I)
    (a : Word d) (u v : Word I.card) (c : Fin I.card → Fin 2)
    (same : ∀ x y, c x = c y → (pos u x < pos u y ↔ pos v x < pos v y)) :
    ∃ b : Fin d → Fin 2, ∀ x y, b x = b y →
      (pos (act I a u) x < pos (act I a u) y ↔ pos (act I a v) x < pos (act I a v) y) := by
  let b (x : Fin d) := if hx : a.symm x ∈ I then c ((chart I).symm ⟨a.symm x, hx⟩) else 0
  have comp (i j : Fin I.card) : (chart I i).val < (chart I j).val ↔ i < j :=
    (chart I).lt_iff_lt
  refine ⟨b, ?_⟩
  intro x y eq
  change (act I a u).symm x < (act I a u).symm y ↔
    (act I a v).symm x < (act I a v).symm y
  by_cases hx : a.symm x ∈ I
  · rw [loc_in I a u x hx, loc_in I a v x hx]
    by_cases hy : a.symm y ∈ I
    · rw [loc_in I a u y hy, loc_in I a v y hy, comp, comp]
      unfold b at eq
      rw [dif_pos hx, dif_pos hy] at eq
      exact same _ _ eq
    rw [loc_out I a u y hy, loc_out I a v y hy]
    exact (sides conv (chart I _).property (chart I _).property hy).1
  rw [loc_out I a u x hx, loc_out I a v x hx]
  by_cases hy : a.symm y ∈ I
  · rw [loc_in I a u y hy, loc_in I a v y hy]
    exact (sides conv (chart I _).property (chart I _).property hx).2
  rw [loc_out I a u y hy, loc_out I a v y hy]

-- Conjugate the external position permutation to the interval chart.
private lemma restrict_action (I : Pool d) (g : Word d) (fixed : ∀ i ∉ I, g i = i) :
    ∃ e : Word I.card ≃ Word I.card, ∀ a : Word d, ∀ u : Word I.card,
      act I a (e u) = g.trans (act I a u) := by
  have into (x : ↥I) : g x.val ∈ I := by
    by_contra miss
    have eq : g x.val = x.val := g.injective (fixed _ miss)
    exact miss (eq.symm ▸ x.property)
  let f (i : Fin I.card) := (chart I).symm ⟨g (chart I i).val, into (chart I i)⟩
  have link (i : Fin I.card) : (chart I (f i)).val = g (chart I i).val :=
    congrArg Subtype.val ((chart I).apply_symm_apply ⟨_, into (chart I i)⟩)
  have inj : Function.Injective f := by
    intro i j eq
    apply (chart I).injective
    apply Subtype.ext
    apply g.injective
    rw [← link i, ← link j, eq]
  let s : Word I.card := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨UVote.actL s, ?_⟩
  intro a u
  apply Equiv.ext
  intro j
  change act I a (s.trans u) j = act I a u (g j)
  by_cases hj : j ∈ I
  · obtain ⟨i, hi⟩ := (chart I).surjective ⟨j, hj⟩
    have e : j = (chart I i).val := congrArg Subtype.val hi.symm
    rw [e, act_in, ← link i, act_in] <;> rfl
  rw [fixed _ hj, act_out I a _ j hj, act_out I a _ j hj]

private def sectionAt (I : Pool d) (a : Word d) (T : Fam d) : Fam I.card :=
  univ.filter (fun u => act I a u ∈ T)

private lemma total_sections (I : Pool d) (T : Fam d) :
    (∑ a : Word d, (sectionAt I a T).card) = Fintype.card (Word I.card) * T.card := by
  have each (u : Word I.card) :
      (∑ a : Word d, if act I a u ∈ T then 1 else 0) = T.card := by
    calc
      _ = ∑ b : Word d, if b ∈ T then 1 else 0 :=
        Fintype.sum_equiv (UVote.actL (extendOrder I u)) _ _ (fun _ => rfl)
      _ = T.card := by rw [← card_filter, filter_mem_eq_inter, univ_inter]
  simp only [sectionAt, card_filter]
  rw [sum_comm]
  simp only [each, sum_const, card_univ, Nat.nsmul_eq_mul]

end
end USwap

open USwap

theorem ulam_interval_shift : ∃ K : ℕ, ∀ (d : ℕ) (I : Pool d) (T H : Fam d),
    (∀ a ∈ T, ∀ b : Word d, ∀ c : Fin d → Fin 2, (∀ i ∉ I, a i = b i) →
      (∀ x y, c x = c y → (pos a x < pos a y ↔ pos b x < pos b y)) → b ∈ H) →
    (∀ i ∈ I, ∀ j ∈ I, ∀ k : Fin d, i ≤ k → k ≤ j → k ∈ I) →
    ∀ g : Word d, (∀ i ∉ I, g i = i) →
      (T.filter (fun a => g.trans a ∉ T)).card ≤ K * (H.card - T.card) := by
  obtain ⟨K, rule⟩ := ulam_trace_shift
  refine ⟨K, ?_⟩
  intro d I T H force conv g fixed
  obtain ⟨e, equiv⟩ := USwap.restrict_action I g fixed
  let D := T.filter (fun a => g.trans a ∉ T)
  have one (a : Word d) :
      (sectionAt I a D).card + K * (sectionAt I a T).card ≤ K * (sectionAt I a H).card := by
    have test : ∀ u ∈ sectionAt I a T, ∀ v : Word I.card, ∀ c : Fin I.card → Fin 2,
        (∀ x y, c x = c y → (pos u x < pos u y ↔ pos v x < pos v y)) →
          v ∈ sectionAt I a H := by
      intro u hu v c same
      obtain ⟨b, colors⟩ := USwap.extend_colors I conv a u v c same
      refine mem_filter.mpr ⟨mem_univ _, force _ (mem_filter.mp hu).2 _ b ?_ colors⟩
      exact fun i hi => (USwap.act_out I a u i hi).trans (USwap.act_out I a v i hi).symm
    have eq : sectionAt I a D = (sectionAt I a T).filter (fun u => e u ∉ sectionAt I a T) := by
      ext u
      simp only [sectionAt, D, mem_filter, mem_univ, true_and, equiv]
    have pay := rule I.card _ _ test e
    rw [← eq, Nat.mul_sub] at pay
    have inc : sectionAt I a T ⊆ sectionAt I a H :=
      fun u hu => test u hu u (fun _ => 0) (fun _ _ _ => Iff.rfl)
    have le := Nat.mul_le_mul_left K (card_le_card inc)
    omega
  have sum := sum_le_sum (s := (univ : Fam d)) (fun a _ => one a)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, total_sections, total_sections, total_sections] at sum
  have main : D.card + K * T.card ≤ K * H.card := by
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := Word I.card))
    rw [Nat.mul_add, Nat.mul_left_comm _ K T.card, Nat.mul_left_comm _ K H.card]
    exact sum
  change D.card ≤ K * (H.card - T.card)
  rw [Nat.mul_sub]
  omega
