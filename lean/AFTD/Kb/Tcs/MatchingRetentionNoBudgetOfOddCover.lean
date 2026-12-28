import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# matching_retention_no_budget_of_odd_cover

Topic: combinatorics   Node: a29e35327458

Provenance: helper lemma. OP-4566. Conditional obstruction to matching_retention_pivot_budget. The certificate and its counting criterion were devised for the proposed sparse block construction. This lemma does not assert that a certificate exists.

At v, call an independent set made dependent by v a trace. Suppose for each vertex the traces admit a finite certificate Retain.Guard.Cover. It samples subsets from downsets with specified multiplicities along odd closed walks. Complementary packings give extractable witnesses, and witnesses fitting adjacent slots would create p+1 disjoint edges. Under the stated frequency and gap conditions, at no vertex can one add at most half the traces while preserving the rank bound and supplying complementary p-packings for every omitted trace.
-/

open Finset

namespace Retain.Guard

/-- On each closed walk of odd length L, consecutive visits to D are
forbidden. The period may be a proper divisor of L. -/
theorem odd_cycle_bound {Ω : Type*} [Fintype Ω] (τ : Equiv.Perm Ω)
    {L : ℕ} (hL : Odd L) (hτ : τ ^ L = 1)
    (D : Finset Ω) (hD : ∀ x ∈ D, τ x ∉ D) :
    2 * L * D.card + Fintype.card Ω ≤ L * Fintype.card Ω := by
  classical
  let f (x : Ω) : ℕ := if x ∈ D then 1 else 0
  have edge (x : Ω) : f x + f (τ x) ≤ 1 := by
    by_cases hx : x ∈ D
    · simp [f, hx, hD x hx]
    · by_cases hy : τ x ∈ D <;> simp [f, hx, hy]
  let visits (x : Ω) := ∑ j ∈ range L, f ((τ ^ j) x)
  have pointwise (x : Ω) : 2 * visits x + 1 ≤ L := by
    let b (j : ℕ) := f ((τ ^ j) x)
    have closed : b L = b 0 := by simp [b, hτ]
    have shift : (∑ j ∈ range L, b (j + 1)) = ∑ j ∈ range L, b j := by
      have h := (sum_range_succ' b L).symm.trans (sum_range_succ b L)
      rw [closed] at h
      exact add_right_cancel h
    have pairs : (∑ j ∈ range L, (b j + b (j + 1))) ≤ ∑ _j ∈ range L, 1 := by
      apply sum_le_sum
      intro j _
      unfold b
      rw [pow_succ' τ, Equiv.Perm.mul_apply]
      exact edge _
    rw [sum_add_distrib, shift, sum_const, card_range, smul_eq_mul, mul_one] at pairs
    change 2 * (∑ j ∈ range L, b j) + 1 ≤ L
    obtain ⟨k, hk⟩ := hL
    omega
  have count : (∑ x, visits x) = L * D.card := by
    have column (j : ℕ) : (∑ x, f ((τ ^ j) x)) = D.card := by
      rw [Equiv.sum_comp (τ ^ j) f]
      exact (Finset.card_eq_sum_ite (Finset.subset_univ D)).symm
    unfold visits
    rw [sum_comm]
    simp_rw [column]
    rw [sum_const, card_range, smul_eq_mul]
  have total : (∑ x : Ω, (2 * visits x + 1)) ≤ ∑ _x : Ω, L :=
    sum_le_sum (fun x _ => pointwise x)
  simp only [sum_add_distrib, ← Finset.mul_sum, count, sum_const, card_univ,
    smul_eq_mul, mul_one] at total
  rw [Nat.mul_assoc 2 L, Nat.mul_comm L (Fintype.card Ω)]
  exact total

end Retain.Guard

namespace Retain.Guard

variable {V : Type} [DecidableEq V]

/-- A sample fixes some positions. The remaining positions range over a downset. -/
structure Chart (V : Type) [DecidableEq V] where
  room : Finset V
  box : Finset (Finset V)
  inside : ∀ X ∈ box, X ⊆ room
  lower : ∀ X ∈ box, ∀ Y ⊆ X, Y ∈ box
  test : Finset V → Finset V
  allowed : Finset (Finset V)

def Chart.fits (a : Chart V) (Z e : Finset V) : Prop :=
  e ∈ a.allowed ∧ e ∩ a.room ⊆ Z

def Chart.Hit (a : Chart V) (U : Finset (Finset V)) (Z : Finset V) : Prop :=
  ∃ e ∈ U, a.fits Z e

instance (a : Chart V) (U : Finset (Finset V)) : DecidablePred (a.Hit U) :=
  fun Z => by unfold Chart.Hit Chart.fits; infer_instance

/-- Move all witnesses into the masks they originally avoided, inside the same downset. -/
lemma compress (a : Chart V) (U E : Finset (Finset V)) (hE : E ⊆ a.box)
    (hw : ∀ Y ∈ E, ∃ e ∈ U, e ∈ a.allowed ∧ Disjoint (e ∩ a.room) Y ∧
      Y ∪ (e ∩ a.room) ∈ a.box) :
    E.card ≤ (a.box.filter (a.Hit U)).card := by
  let B : Finset V → Prop := fun S => a.room \ S ∈ a.box
  have hA : ∀ ⦃X Y⦄, X ⊆ Y → a.Hit U X → a.Hit U Y := by
    rintro X Y hxy ⟨e,he,ha,hs⟩
    exact ⟨e,he,ha,hs.trans hxy⟩
  have hB : ∀ ⦃X Y⦄, X ⊆ Y → B X → B Y := by
    intro X Y hxy hx
    exact a.lower _ hx _ (sdiff_subset_sdiff_right a.room hxy)
  let _ : DecidablePred B := fun X => by unfold B; infer_instance
  have h := cube a.room (a.Hit U) B hA hB
  refine le_trans ?_ (h.trans (card_le_card ?_))
  · apply card_le_card_of_injOn (fun Y => a.room \ Y)
    · intro Y hy
      have hs := a.inside _ (hE hy)
      obtain ⟨e,he,ha,hd,hb⟩ := hw Y hy
      refine mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset, e ∩ a.room,
        mem_powerset.mpr (subset_sdiff.mpr ⟨inter_subset_right,hd⟩),
        ⟨e,he,ha,Subset.refl _⟩,?_⟩
      unfold B
      have hc : (a.room \ Y) \ (e ∩ a.room) = a.room \ (Y ∪ (e ∩ a.room)) := by
        ext i
        simp only [mem_sdiff,mem_union]
        tauto
      rw [hc,Finset.sdiff_sdiff_eq_self (union_subset hs inter_subset_right)]
      exact hb
    · intro Y hy Z hz he
      have hh := congrArg (fun X => a.room \ X) he
      dsimp only at hh
      rw [Finset.sdiff_sdiff_eq_self (a.inside _ (hE hy)),
        Finset.sdiff_sdiff_eq_self (a.inside _ (hE hz))] at hh
      exact hh
  · intro X hx
    obtain ⟨hs,hh,hx⟩ := mem_filter.mp hx
    unfold B at hx
    rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hs)] at hx
    exact mem_filter.mpr ⟨hx,hh⟩

/-- Three relative errors of at most 1/(4d) leave a strict gap on a d-cycle. -/
theorem gap_of_counts {α : Type} [DecidableEq α] (C A : Finset α) (ha : A ⊆ C)
    (d N w T : ℕ) (hw : w*T < N)
    (hf : 4*d*N ≤ 4*d*w*T + N)
    (hc : 4*d*C.card ≤ 4*d*T + T)
    (hh : 4*d*T ≤ 4*d*A.card + T) :
    d*N + 2*d*w*(C \ A).card < d*w*C.card + N := by
  have h1 := Nat.mul_le_mul_left w hc
  have h2 := Nat.mul_le_mul_left w hh
  have h3 := congrArg (fun a => d*w*a) (card_sdiff_add_card_eq_card ha)
  linarith only [hw,hf,h1,h2,h3]

def traces (H : Finset (Finset V)) (R : Finset V) (v : V) :=
  R.powerset.filter fun X => ¬Pack H X 1 ∧ Pack H (insert v X) 1

/-- Uniform samples from charts, coupled around odd cycles. Two consecutive tests
cannot admit their witnesses together under the matching bound. -/
structure Cover (H : Finset (Finset V)) (R : Finset V) (p : ℕ) (v : V) where
  slots : ℕ
  rows : ℕ
  length : ℕ
  odd : Odd length
  nextSlot : Equiv.Perm (Fin slots)
  closes : nextSlot ^ length = 1
  chart : Fin rows → Chart V
  row : Fin slots → Fin rows
  mask : Fin slots → Finset V
  mult : Fin rows → ℕ
  uniform : ∀ (P : Fin rows → Finset V → Prop) [∀ i, DecidablePred (P i)],
    (univ.filter fun j => P (row j) (mask j)).card =
      ∑ i, mult i * ((chart i).box.filter (P i)).card
  heavy : Finset (Finset V)
  weight : ℕ
  frequent : ∀ X ∈ heavy, weight ≤
    (univ.filter fun j => (chart (row j)).test (mask j) = X).card
  gap : length * slots + 2 * length * weight * (traces H R v \ heavy).card <
    length * weight * (traces H R v).card + slots
  extract : ∀ i, ∀ Y ∈ (chart i).box, (chart i).test Y ∈ heavy →
    ∀ U ⊆ traces H R v, Pack (H ∪ U) (R \ (chart i).test Y) p →
    ∃ e ∈ U, e ∈ (chart i).allowed ∧ Disjoint (e ∩ (chart i).room) Y ∧
      Y ∪ (e ∩ (chart i).room) ∈ (chart i).box
  clash : ∀ j, ∀ e f, (chart (row j)).fits (mask j) e →
    (chart (row (nextSlot j))).fits (mask (nextSlot j)) f →
    Pack (insert e (insert f H)) R (p+1)

variable {H : Finset (Finset V)} {R : Finset V} {p : ℕ} {v : V}

lemma Cover.fail (c : Cover H R p v) (U : Finset (Finset V)) (hu : U ⊆ traces H R v)
    (hp : ¬Pack (H ∪ U) R (p+1))
    (ht : ∀ X ∈ traces H R v, X ∉ U → Pack (H ∪ U) (R \ X) p) :
    (traces H R v).card < 2 * U.card := by
  let E := (traces H R v \ U) ∩ c.heavy
  let test := fun j => (c.chart (c.row j)).test (c.mask j)
  let D := univ.filter fun j => (c.chart (c.row j)).Hit U (c.mask j)
  have hfreq : c.weight * E.card ≤ (univ.filter fun j => test j ∈ E).card := by
    rw [← sum_card_fiberwise_eq_card_filter univ E test]
    calc
      c.weight * E.card = ∑ _ ∈ E, c.weight := by rw [sum_const, smul_eq_mul,Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun X hX => c.frequent X (mem_inter.mp hX).2
  have hmove : (univ.filter fun j => test j ∈ E).card ≤ D.card := by
    change (univ.filter fun j => (c.chart (c.row j)).test (c.mask j) ∈ E).card ≤
      (univ.filter fun j => (c.chart (c.row j)).Hit U (c.mask j)).card
    rw [c.uniform (fun i Y => (c.chart i).test Y ∈ E),
      c.uniform (fun i => (c.chart i).Hit U)]
    apply sum_le_sum
    intro i _
    apply Nat.mul_le_mul_left
    apply compress _ _ _ (filter_subset _ _)
    intro Y hY
    obtain ⟨hY,hE⟩ := mem_filter.mp hY
    obtain ⟨hT,hH⟩ := mem_inter.mp hE
    obtain ⟨hC,hN⟩ := mem_sdiff.mp hT
    exact c.extract i Y hY hH U hu (ht _ hC hN)
  have hdis : ∀ j ∈ D, c.nextSlot j ∉ D := by
    intro j hj hj'
    obtain ⟨e,he,h₁⟩ := (mem_filter.mp hj).2
    obtain ⟨f,hf,h₂⟩ := (mem_filter.mp hj').2
    apply hp
    apply change_edges (c.clash j e f h₁ h₂)
    intro a ha _
    rcases mem_insert.mp ha with rfl | ha
    · exact mem_union_right _ he
    rcases mem_insert.mp ha with rfl | ha
    · exact mem_union_right _ hf
    · exact mem_union_left _ ha
  have hodd := odd_cycle_bound c.nextSlot c.odd c.closes D hdis
  rw [Fintype.card_fin] at hodd
  have h1 := Nat.mul_le_mul_left (2*c.length) (hfreq.trans hmove)
  have hsize : (traces H R v).card ≤ U.card + E.card + (traces H R v \ c.heavy).card := by
    refine (card_le_card ?_).trans ((card_union_le (U ∪ E) _).trans
      (Nat.add_le_add_right (card_union_le U E) _))
    intro X hx
    by_cases h : X ∈ U
    · exact mem_union_left _ (mem_union_left _ h)
    by_cases hh : X ∈ c.heavy
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hx,h⟩,hh⟩))
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hh⟩)
  by_contra! hhalf
  have h2 : (traces H R v).card ≤ 2*E.card + 2*(traces H R v \ c.heavy).card := by omega
  have h3 := Nat.mul_le_mul_left (c.length*c.weight) h2
  linarith only [h3,h1,hodd,c.gap]

end Retain.Guard

open Retain Retain.Guard in
theorem matching_retention_no_budget_of_odd_cover {V : Type} [DecidableEq V]
    (H : Finset (Finset V)) (W : Finset V) (p : ℕ)
    (covers : ∀ v ∈ W, Nonempty (Cover H (W.erase v) p v)) :
    ¬ ∃ v ∈ W,
      let C := (W.erase v).powerset.filter
        fun X => ¬ Pack H X 1 ∧ Pack H (insert v X) 1
      ∃ U ⊆ C, 2 * U.card ≤ C.card ∧ ¬ Pack (H ∪ U) (W.erase v) (p+1) ∧
        ∀ X ∈ C, X ∉ U → Pack (H ∪ U) (W.erase v \ X) p := by
  rintro ⟨v,hv,U,hu,hc,hp,ht⟩
  obtain ⟨c⟩ := covers v hv
  exact (c.fail U hu hp ht).not_ge hc
