import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# condorcet_rank_smooth_exposure

Topic: social_choice   Node: 88bdae6fdd6a

Provenance: helper lemma. OP-4157, IN-2563. Ordered response and rank tail reduction motivated by the acyclic cover formulation of Condorcet opposition. Related election question in https://hexagonmath.org/pdf/2611.00898v1. This lemma provides no election unconditionally.

If every other column either decreases in the exposed mark or varies by at most b when the mark changes, and at most C voters per column are within b of its threshold, the exposure estimate against decreasing events extends to the union of all the threshold events, with an additive cost of at most Q times C per column.
-/

open Finset
set_option maxHeartbeats 2200000

theorem condorcet_rank_smooth_exposure
    {V I : Type} [Fintype V] [DecidableEq V] {N Q b C : ℕ}
    (B : ℕ → ℕ) (hl : ∀ i j : ℕ, i ≤ j → B j ≤ B i + Q * (j-i))
    (mark : V → Fin N) (put : V → Fin N → V)
    (hmark : ∀ v i, mark (put v i) = i)
    (hi : ∀ v, put v (mark v) = v)
    (hp : ∀ v i j, put (put v i) j = put v j)
    (s : I → V → ℕ) (w : I → ℕ) (R : Finset I)
    (hw : ∀ y ∈ R, (univ.filter (fun v => w y-b ≤ s y v ∧ s y v ≤ w y+b)).card ≤ C)
    (hs : ∀ y ∈ R, (∀ v i k, i ≤ k → s y (put v k) ≤ s y (put v i)) ∨
      (∀ v i, Nat.dist (s y v) (s y (put v i)) ≤ b))
    (H U : Finset V)
    (gate : ∀ E : Finset V, (∀ v i k, i ≤ k → put v k ∈ E → put v i ∈ E) →
      Q * (H \ E).card + B (U ∩ E).card ≤ B U.card + Q*C) :
    let E := R.biUnion fun y => univ.filter (fun v => w y ≤ s y v)
    Q * (H \ E).card + B (U ∩ E).card ≤ B U.card + Q * ((R.card+1)*C) := by
  classical
  let E := R.biUnion fun y => univ.filter (fun v => w y ≤ s y v)
  let F := univ.filter (fun v => ∀ i ≤ mark v, put v i ∈ E)
  let W (y : I) := univ.filter (fun v => w y-b ≤ s y v ∧ s y v ≤ w y+b)
  have fsub : F ⊆ E := by
    intro v hv
    simpa only [hi] using (mem_filter.mp hv).2 (mark v) le_rfl
  have down : ∀ v i k, i ≤ k → put v k ∈ F → put v i ∈ F := by
    intro v i k hk hv
    have h := (mem_filter.mp hv).2
    simp only [hmark,hp] at h
    exact mem_filter.mpr ⟨mem_univ _,by
      simp only [hmark,hp]
      exact fun j hj => h j (hj.trans hk)⟩
  have sub : (U ∩ E) ⊆ (U ∩ F) ∪ R.biUnion W := by
    intro v hv
    obtain ⟨hu,he⟩ := mem_inter.mp hv
    obtain ⟨y,hy,hw'⟩ := mem_biUnion.mp he
    have high := (mem_filter.mp hw').2
    by_cases h : v ∈ W y
    · exact mem_union_right _ (mem_biUnion.mpr ⟨y,hy,h⟩)
    refine mem_union_left _ (mem_inter.mpr ⟨hu, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩)
    intro i his
    refine mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rcases hs y hy with anti|distant
    · have := anti v i _ his
      rw [hi] at this
      exact high.trans this
    · have hx := distant v i
      have hne : ¬(w y-b ≤ s y v ∧ s y v ≤ w y+b) := fun p =>
        h (mem_filter.mpr ⟨mem_univ _,p⟩)
      unfold Nat.dist at hx
      omega
  have hlim : (R.biUnion W).card ≤ R.card*C := by
    refine card_biUnion_le.trans ?_
    exact (sum_le_sum (s:=R) (fun y hy => hw y hy)).trans_eq
      (show ∑ _ ∈ R, C = R.card*C by simp)
  have he := (card_le_card sub).trans (card_union_le _ _)
  have comp := hl (U ∩ F).card (U ∩ E).card (card_le_card (inter_subset_inter (Subset.refl _) fsub))
  have hc := Nat.mul_le_mul_left Q (show (U ∩ E).card - (U ∩ F).card ≤ R.card*C by omega)
  have hle := Nat.mul_le_mul_left Q (card_le_card (show H \ E ⊆ H \ F from
    fun v hv => mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, fun h => (mem_sdiff.mp hv).2 (fsub h)⟩))
  specialize gate F down
  change Q * (H \ E).card + B (U ∩ E).card ≤ _
  rw [Nat.succ_mul,Nat.mul_add]
  omega
