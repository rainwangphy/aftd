import AFTD.Prelude
import AFTD.Kb.Tcs.CommonComplementLayeredTours

/-!
# hamming_second_array_lift

Topic: graphs   Node: f0ebb5d82006

Provenance: helper lemma. OP-4852, IN-4003. Extends the incidence model of arXiv:2612.38329, Proposition 2.3 and Corollary 3.9. For the Hamilton case compare arXiv:2406.00401v1 Question 7.2 and the revised paper on page 13. See state/campaigns/hamming_incidence_cycle_lengths/product.md, experiments 102246 and 102899, and the OP-4398 technique of fixing both ends of each cell.

Let a and m be positive and p prime. Let the first m values of r visit every one of a rows. For any j at most (a-1)*p, there is a closed sequence of m*p^j arrays over the integers modulo p, with a rows and p columns. At a fixed phase modulo m, deleting the active row still distinguishes all visits. Across each step a common array agrees with both arrays outside their respective active rows.
-/

set_option maxHeartbeats 1500000
open Finset

theorem hamming_second_array_lift {a p m : ℕ} [Fact p.Prime] (ha : 0 < a) (hm : 0 < m)
    (r : ℕ → Fin a) (cover : ∀ u, ∃ i < m, r i = u)
    (j : ℕ) (hj : j ≤ (a-1)*p) :
    ∃ Y : ℕ → Fin a → ZMod p → ZMod p,
      Y (m*p^j) = Y 0 ∧
      (∀ i < m*p^j, ∀ l < m*p^j, i%m = l%m →
        (∀ u, u ≠ r (i%m) → Y i u = Y l u) → i = l) ∧
      (∀ i < m*p^j, ∃ z : Fin a → ZMod p → ZMod p,
        (∀ u, u ≠ r (i%m) → z u = Y i u) ∧
        (∀ u, u ≠ r ((i+1)%m) → z u = Y (i+1) u)) := by
  classical
  let R := ZMod p → ZMod p
  let put (u : Fin a) (v : R) : (Fin a → R) := fun t => if t = u then v else 0
  let H : ℕ → AddSubgroup (Fin a → R) := fun i =>
    { carrier := {w | ∀ u, u ≠ r i → w u = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := by
        intro w z hw hz u hu
        rw [Pi.add_apply,hw u hu,hz u hu,zero_add]
      neg_mem' := by
        intro w hw u hu
        rw [Pi.neg_apply,hw u hu,neg_zero] }
  -- On the common complement any single missing row is determined.
  let D : AddSubgroup (Fin a → R) :=
    { carrier := {w | ∑ u, w u = 0}
      zero_mem' := by simp
      add_mem' := by
        intro w z hw hz
        change ∑ u, w u = 0 at hw
        change ∑ u, z u = 0 at hz
        change ∑ u, (w+z) u = 0
        simp only [Pi.add_apply,sum_add_distrib,hw,hz,zero_add]
      neg_mem' := by
        intro w hw
        change ∑ u, w u = 0 at hw
        change ∑ u, (-w) u = 0
        simp only [Pi.neg_apply,sum_neg_distrib,hw,neg_zero] }
  have dis (i : ℕ) (d : D) (h : d.val ∈ H i) : d = 0 := by
    have off : ∀ u, u ≠ r i → d.val u = 0 := h
    have onrow : ∑ u, d.val u = 0 := d.property
    rw [sum_eq_single (r i) (fun u _ hu => off u hu) (by simp)] at onrow
    apply Subtype.ext
    funext u
    rcases eq_or_ne u (r i) with h|h
    · subst u
      exact onrow
    exact off u h
  have gen (U : AddSubgroup (Fin a → R)) (hU : ∀ i < m, H i ≤ U) : (⊤ : AddSubgroup (Fin a → R)) ≤ U := by
    intro w _
    have decomp : ∑ u, put u (w u) = w := by
      funext u
      simp [Finset.sum_apply,put]
    rw [← decomp]
    apply U.sum_mem
    intro u _
    obtain ⟨i,hi,rfl⟩ := cover u
    apply hU i hi
    intro t ht
    simp [put,ht]
  -- Subtracting the column sums in one row gives a representative in D.
  have norm (u : Fin a) (w : (Fin a → R)) : w - put u (∑ t, w t) ∈ D := by
    change ∑ t, (w - put u (∑ k, w k)) t = 0
    simp [Pi.sub_apply,sum_sub_distrib,put]
  have splitV (i : ℕ) (_ : i < m) (w : (Fin a → R)) (_ : w ∈ (⊤ : AddSubgroup (Fin a → R))) :
      ∃ d : D, d.val - w ∈ H i := by
    refine ⟨⟨_,norm (r i) w⟩,?_⟩
    intro t ht
    change (w - put (r i) (∑ k, w k) - w) t = 0
    simp [put,ht]
  have big : p^j ≤ Nat.card D := by
    let merge (v : D × R) : (Fin a → R) := v.1.val + put (r 0) v.2
    have onto : Function.Surjective merge := by
      intro w
      exact ⟨(⟨_,norm (r 0) w⟩,∑ t, w t),sub_add_cancel _ _⟩
    have sz := Nat.card_le_card_of_surjective merge onto
    have sizeW : Nat.card (Fin a → R) = Nat.card R ^ a := by
      rw [Nat.card_fun,Nat.card_fin]
    have sizeR : Nat.card R = p^p := by
      unfold R
      rw [Nat.card_fun,Nat.card_zmod]
    rw [sizeW,Nat.card_prod] at sz
    have low : Nat.card R ^ (a-1) ≤ Nat.card D := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := R))
      rw [← pow_succ,Nat.sub_add_cancel ha]
      exact sz
    rw [sizeR,← pow_mul,Nat.mul_comm p] at low
    exact (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hj).trans low
  have tors (w : (Fin a → R)) : p • w = 0 := by
    funext u t
    change p • w u t = (0 : ZMod p)
    simp [nsmul_eq_mul]
  obtain ⟨X,close,sep,links⟩ := common_complement_layered_tours p m hm tors D ⊤ le_top H
    (fun _ _ => le_top) gen splitV (dis 0) (fun _ => 0) (fun _ => 0)
    (fun _ _ => AddSubgroup.mem_top _) (fun _ _ => AddSubgroup.mem_top _) j big
  refine ⟨fun i => (X i).val,congrArg Subtype.val close,?_,?_⟩
  · intro i hi l hl mod_eq off
    apply sep hi hl
    apply Prod.ext mod_eq
    change X i = X l
    apply sub_eq_zero.mp
    apply dis (i%m)
    intro u hu
    change (X i).val u - (X l).val u = 0
    exact sub_eq_zero.mpr (off u hu)
  intro i hi
  obtain ⟨z,_,h₁,h₂⟩ := links i hi
  have agree (k : ℕ) (w : (Fin a → R)) (h : z + 0 - w ∈ H k) :
      ∀ u, u ≠ r k → z u = w u := by
    rw [add_zero] at h
    intro u hu
    exact sub_eq_zero.mp (show z u - w u = 0 from h u hu)
  exact ⟨z,agree _ _ h₁,agree _ _ h₂⟩
