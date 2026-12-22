import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankAreaMonotone

/-!
# condorcet_rank_union_by_local_exposure

Topic: social_choice   Node: 2589ce2c1f72

Provenance: helper lemma. OP-4157, IN-2563. Ordered response and rank tail reduction motivated by the acyclic cover formulation of Condorcet opposition. Related election question in https://hexagonmath.org/pdf/2611.00898v1. This lemma provides no election unconditionally.

In a finite profile of nested level sets, suppose one member of every small nonempty family at each positive height satisfies the local exposure inequality against the other members with a witness of at most k previous-level columns. Then the union at any height up through D of any at most t level sets has size bounded by Y at that height and t, provided the convex area recurrence, base and cutoff bounds hold.
-/

open Finset
set_option maxHeartbeats 2000000

theorem condorcet_rank_union_by_local_exposure
    {n m k D L Q err : ℕ} (hq : 0 < Q)
    (B : ℕ → ℕ) (hm : Monotone B)
    (hl : ∀ i j : ℕ, i ≤ j → B j ≤ B i + Q * (j-i))
    (hc : ∀ i j t : ℕ, i ≤ j → B (i+t) + B j ≤ B i + B (j+t))
    (Y : ℕ → ℕ → ℕ)
    (hbase : ∀ t : ℕ, 0 < t → n ≤ Y 0 t)
    (hlarge : ∀ j t : ℕ, L < t → n ≤ Y j t)
    (hstep : ∀ j < D, ∀ t < L,
      n ≤ Y (j+1) (t+1) ∨
      Q * Y (j+1) t + B (Y j k) + err ≤
        Q * Y (j+1) (t+1) + B (Y j k + Y (j+1) t - Y j (t+k)))
    (H : ℕ → Fin m → Finset (Fin n))
    (hnest : ∀ j < D, ∀ x, H (j+1) x ⊆ H j x)
    (hgate : ∀ j < D, ∀ W : Finset (Fin m), W.Nonempty → W.card ≤ L →
      ∃ x ∈ W, ∃ T : Finset (Fin m), T.card ≤ k ∧
        let E := (W.erase x).biUnion (H (j+1))
        let U := T.biUnion (H j)
        Q * (H (j+1) x \ E).card + B (U ∩ E).card ≤ B U.card + err) :
    ∀ j ≤ D, ∀ t : ℕ, ∀ W : Finset (Fin m), W.card ≤ t →
      (W.biUnion (H j)).card ≤ Y j t := by
  classical
  have cap (T : Finset (Fin n)) : T.card ≤ n := by
    simpa using Finset.card_le_univ T
  intro j
  induction j with
  | zero =>
    intro _ t W hW
    rcases Nat.eq_zero_or_pos t with rfl|ht
    · have : W = ∅ := Finset.card_eq_zero.mp (by omega)
      simp [this]
    exact (cap _).trans (hbase _ ht)
  | succ j ih =>
    intro hj t
    have hj' : j < D := hj
    specialize ih hj'.le
    induction t with
    | zero =>
      intro W hW
      have : W = ∅ := Finset.card_eq_zero.mp (by omega)
      simp [this]
    | succ t it =>
      intro W hW
      by_cases ht : t < L
      · rcases hstep j hj' t ht with h|h
        · exact (cap _).trans h
        rcases W.eq_empty_or_nonempty with rfl|hw
        · simp
        obtain ⟨x,hx,T,hT,hpay⟩ := hgate j hj' W hw (by omega)
        let R := W.erase x
        let E := R.biUnion (H (j+1))
        let U := T.biUnion (H j)
        have hR : R.card ≤ t := by
          rw [show R = W.erase x from rfl, Finset.card_erase_of_mem hx]
          omega
        change Q * (H (j+1) x \ E).card + B (U ∩ E).card ≤ B U.card + err at hpay
        have he : E.card ≤ Y (j+1) t := it R hR
        have hu : U.card ≤ Y j k := ih _ _ hT
        have heU : E ⊆ U ∪ E := Finset.subset_union_right
        have hsub : U ∪ E ⊆ (R ∪ T).biUnion (H j) := by
          intro v hv
          rcases Finset.mem_union.mp hv with hv|hv
          · obtain ⟨y,hy,hyv⟩ := Finset.mem_biUnion.mp hv
            exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_union_right _ hy,hyv⟩
          obtain ⟨y,hy,hyv⟩ := Finset.mem_biUnion.mp hv
          exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_union_left _ hy,hnest j hj' y hyv⟩
        have hd : (U ∪ E).card ≤ Y j (t+k) :=
          (Finset.card_le_card hsub).trans
            (ih _ _ ((Finset.card_union_le R T).trans (Nat.add_le_add hR hT)))
        have hcomp := condorcet_rank_area_monotone B Q hm hl hc he hu hd (Finset.card_le_card heU)
        rw [show U.card + E.card - (U ∪ E).card = (U ∩ E).card by
          have := Finset.card_union_add_card_inter U E
          omega] at hcomp
        have heq : (W.biUnion (H (j+1))).card = (H (j+1) x \ E).card + E.card := by
          have e : W.biUnion (H (j+1)) = H (j+1) x ∪ E := by
            simpa only [Finset.insert_erase hx] using
              (Finset.biUnion_insert (s := W.erase x) (t := H (j+1)) (a := x))
          rw [e]
          have hc₁ := Finset.card_union_add_card_inter (H (j+1) x) E
          have hc₂ := Finset.card_sdiff_add_card_inter (H (j+1) x) E
          omega
        apply Nat.le_of_mul_le_mul_left _ hq
        rw [heq,Nat.mul_add]
        omega
      exact (cap _).trans (hlarge _ _ (by omega))
