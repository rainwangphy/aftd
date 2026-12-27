import AFTD.Prelude

/-!
# op_3013_clipped_block_obstruction

Topic: automata   Node: 70b4780abf25

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §5. Endpoint obstruction for the translated dense schedule, experiments 84075 and 84639.

At nominal positions 0 through M a translated block of W positive-width hit gates is clipped to q≤M−e. A pass there requires a hit and may wait any nonnegative number of steps. All other gates pass immediately. If 0<2e≤M, positions through e and position M have no hit, and there are fewer than W hit positions strictly below M, no translation finishes with lag e.
-/

namespace GateWidth.Clipped

/-- A translated block of W gates, clipped to nominal positions q≤M−e. -/
def active (M e W : ℕ) (s : ℤ) (q : ℕ) : Prop :=
  s ≤ q ∧ (q : ℤ) < s+W ∧ q+e ≤ M

/-- The pass from q reads position q+lag q. Even allowing arbitrary extra
waiting at active gates, a pass there requires a hit. -/
def Path (low : ℕ → Prop) (M e W : ℕ) (s : ℤ) (lag : ℕ → ℕ) : Prop :=
  Monotone lag ∧
  (∀ q ≤ M, active M e W s q → low (q+lag q)) ∧
  (¬active M e W s 0 → lag 0=0) ∧
  ∀ q < M, ¬active M e W s (q+1) → lag (q+1)=lag q

end GateWidth.Clipped

theorem op_3013_clipped_block_obstruction
    (M e W : ℕ) (low : ℕ → Prop) (A : Finset ℕ)
    (he : 0 < e) (half : 2*e ≤ M) (positive : 0 < W)
    (early : ∀ i ≤ e, ¬low i) (endMiss : ¬low M)
    (few : ∀ i < M, low i → i ∈ A) (small : A.card < W)
    (s : ℤ) (lag : ℕ → ℕ) (path : GateWidth.Clipped.Path low M e W s lag) :
    lag M ≠ e := by
  intro done
  obtain ⟨mono,hit,init,step⟩ := path
  have zero : ¬GateWidth.Clipped.active M e W s 0 := by
    intro a
    have b := hit 0 (Nat.zero_le _) a
    have c := mono (Nat.zero_le M)
    exact early _ (by omega) b
  have endTime : lag (M-e) = e := by
    have h (q : ℕ) (hq : M-e ≤ q) (qm : q ≤ M) : lag q = lag (M-e) := by
      induction q,hq using Nat.le_induction with
      | base => rfl
      | succ q hq ih =>
        exact (step q (by omega) (by unfold GateWidth.Clipped.active; omega)).trans (ih (by omega))
    exact (h M (by omega) le_rfl).symm.trans done
  have last : ¬GateWidth.Clipped.active M e W s (M-e) := by
    intro a
    have b := hit _ (by omega) a
    rw [endTime,Nat.sub_add_cancel (by omega)] at b
    exact endMiss b
  have exists_active : ∃ q ≤ M, GateWidth.Clipped.active M e W s q := by
    by_contra! none
    have all (q : ℕ) (h : q ≤ M) : lag q = 0 := by
      induction q with
      | zero => exact init zero
      | succ q ih => exact (step q (by omega) (none _ h)).trans (ih (by omega))
    have := all M le_rfl
    omega
  obtain ⟨a,_,ha⟩ := exists_active
  unfold GateWidth.Clipped.active at ha zero last
  let f (i : ℕ) := s.toNat+i+lag (s.toNat+i)
  have covers : (Finset.range W).image f ⊆ A := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    have iw := Finset.mem_range.mp hi
    have bound : s.toNat+i < M-e := by omega
    have cost := mono (show s.toNat+i ≤ M by omega)
    exact few _ (by unfold f; omega) (hit _ (by omega) (by unfold GateWidth.Clipped.active; omega))
  have inj : StrictMono f := by
    intro i j ij
    have := mono (show s.toNat+i ≤ s.toNat+j by omega)
    unfold f
    omega
  have card := Finset.card_le_card covers
  rw [Finset.card_image_of_injective _ inj.injective, Finset.card_range] at card
  omega
