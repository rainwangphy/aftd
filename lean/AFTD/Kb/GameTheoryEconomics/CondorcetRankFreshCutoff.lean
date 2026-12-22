import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankFiberOpposite
import AFTD.Kb.GameTheoryEconomics.CondorcetRankBinAllocation
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# condorcet_rank_fresh_cutoff

Topic: social_choice   Node: 3e36e1771fbf

Provenance: helper lemma. OP-4157, IN-2563. Ordered response and rank tail reduction motivated by the acyclic cover formulation of Condorcet opposition. Related election question in https://hexagonmath.org/pdf/2611.00898v1. This lemma provides no election unconditionally.

For a bounded score independent of a uniformly resampled mark, a finite allowed set of cutoffs containing zero, and a discretely convex area B, there is an antitone cutoff policy using these cutoffs and the all-active cutoff. It attains total activation area up to rounding. On each upper tail at an allowed cutoff, activation outside an event decreasing in the mark is bounded by the area increment between its intersection and that tail.
-/

open Finset
set_option maxHeartbeats 4000000

theorem condorcet_rank_fresh_cutoff
    {V : Type} [Fintype V] [DecidableEq V] {N Q P : ℕ} (hN : 0 < N) (hQ : 0 < Q)
    (B : ℕ → ℕ) (h0 : B 0 = 0) (hm : Monotone B)
    (hl : ∀ i j : ℕ, i ≤ j → B j ≤ B i + Q * (j-i))
    (hc : ∀ i j t : ℕ, i ≤ j → B (i+t) + B j ≤ B i + B (j+t))
    (mark : V → Fin N) (put : V → Fin N → V)
    (hmark : ∀ v i, mark (put v i) = i)
    (hvol : ∀ f : V → ℕ, (∑ v, ∑ i, f (put v i)) = N * ∑ v, f v)
    (m : V → ℕ) (hub : ∀ v, m v ≤ P) (hfreeze : ∀ v i, m (put v i) = m v)
    (S : Finset ℕ) (hz : 0 ∈ S) :
    ∃ T : Fin N → ℕ, Antitone T ∧ (∀ i, T i ∈ insert (P+1) S) ∧
      let A := univ.filter (fun v => m v < T (mark v))
      N * B (Fintype.card V) ≤ N * (Q * A.card) + Q * Fintype.card V ∧
      ∀ t ∈ S, ∀ E : Finset V, (∀ v i j, i ≤ j → put v j ∈ E → put v i ∈ E) →
        let U := univ.filter (fun v => t ≤ m v)
        Q * ((U ∩ A) \ E).card + B (U ∩ E).card ≤ B U.card := by
  classical
  let R (v : V) := S.filter (fun t => t ≤ m v)
  have rn (v : V) : (R v).Nonempty := ⟨0,mem_filter.mpr ⟨hz,Nat.zero_le _⟩⟩
  let x (v : V) := (R v).max' (rn v)
  have xm (v : V) := mem_filter.mp (show x v ∈ R v from max'_mem _ (rn v))
  have cmp (t : ℕ) (ht : t ∈ S) (v : V) : t ≤ x v ↔ t ≤ m v :=
    ⟨fun h => h.trans (xm v).2,fun h => le_max' _ _ (mem_filter.mpr ⟨ht,h⟩)⟩
  obtain ⟨r,rn',anti,total,bound⟩ := condorcet_rank_bin_allocation x N hQ B h0 hm hl hc
  let F (i : Fin N) := insert (P+1) ((univ.filter fun v => r v ≤ i.val).image x)
  have fn (i) : (F i).Nonempty := ⟨P+1,mem_insert_self ..⟩
  let T (i) := (F i).min' (fn i)
  have hit (i) : T i ∈ F i := min'_mem _ _
  have rule (v : V) (i : Fin N) : m v < T i ↔ i.val < r v := by
    constructor
    · intro h
      by_contra! bad
      have le : T i ≤ x v := min'_le (F i) (x v) (mem_insert_of_mem
        (mem_image_of_mem x (mem_filter.mpr ⟨mem_univ v,bad⟩)))
      exact (not_lt_of_ge (le.trans (xm v).2)) h
    intro h
    rcases mem_insert.mp (hit i) with top|lo
    · rw [top]
      exact Nat.lt_succ_of_le (hub _)
    obtain ⟨w,hw,he⟩ := mem_image.mp lo
    rw [← he]
    by_contra! bad
    have hle := anti w v ((cmp _ (xm w).1 v).mpr bad)
    exact (not_lt_of_ge (hle.trans (mem_filter.mp hw).2)) h
  let A := univ.filter (fun v => m v < T (mark v))
  have activ (v i) : put v i ∈ A ↔ i.val < r v := by
    simp only [A,mem_filter,mem_univ,true_and,hmark,hfreeze]
    exact rule _ _
  refine ⟨T,?_,?_,?_,?_⟩
  · intro i j hij
    apply min'_le
    rcases mem_insert.mp (hit i) with h|h
    · rw [h]
      exact mem_insert_self ..
    obtain ⟨v,hv,e⟩ := mem_image.mp h
    exact mem_insert_of_mem (mem_image.mpr ⟨v,mem_filter.mpr
      ⟨mem_univ _,le_trans (mem_filter.mp hv).2 hij⟩,e⟩)
  · intro i
    rcases mem_insert.mp (hit i) with h|h
    · exact mem_insert.mpr (Or.inl h)
    obtain ⟨v,_,e⟩ := mem_image.mp h
    rw [← e]
    exact mem_insert_of_mem (xm v).1
  · have ha := hvol (fun v => if v ∈ A then Q else 0)
    have per (v : V) :
        (∑ i, if put v i ∈ A then Q else 0) = Q * r v := by
      simp only [activ, ← sum_filter, sum_const, Fin.card_filter_val_lt,
        min_eq_right (rn' v),smul_eq_mul,mul_comm]

    simp_rw [per] at ha
    rw [← sum_filter, filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_comm _ Q] at ha
    rw [ha] at total
    exact total
  · intro t ht E hE
    let U := univ.filter (fun v => t ≤ m v)
    let Z := U \ E
    let G := (U ∩ A) \ E
    have agree : (univ.filter fun v => t ≤ x v) = U := by
      ext v
      simp [U,cmp t ht]
    have sub : Z ⊆ U := sdiff_subset
    specialize bound t Z (agree.symm ▸ sub)
    rw [agree,show U.card - Z.card = (U ∩ E).card by
      have he : Z.card + (U ∩ E).card = U.card := card_sdiff_add_card_inter _ _
      omega] at bound
    have part (v : V) :
        N * (∑ i, if put v i ∈ G then Q else 0) ≤
        ∑ i, if put v i ∈ Z then Q*r (put v i) else 0 := by
      have ra (i) : r (put v i) = r v := by
        have he : x (put v i) = x v := by
          have e : R (put v i) = R v := by simp [R,hfreeze]
          unfold x
          simp only [e]
        exact le_antisymm (anti _ _ he.ge) (anti _ _ he.le)
      by_cases vt : t ≤ m v
      · let D := univ.filter (fun i => put v i ∈ E)
        let H := univ.filter (fun i : Fin N => i.val < r v)
        have dl : ∀ i ∈ D, ∀ j, j ≤ i → j ∈ D := by
          intro i hi j h
          exact mem_filter.mpr ⟨mem_univ _,hE v j i h (mem_filter.mp hi).2⟩
        have hl' : ∀ i ∈ H, ∀ j, j ≤ i → j ∈ H := by
          intro i hi j h
          exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt h (mem_filter.mp hi).2⟩
        have z := condorcet_rank_fiber_opposite H D hl' dl
        rw [show H.card = r v from Fin.card_filter_val_lt.trans (min_eq_right (rn' v))] at z
        have ge (i) : put v i ∈ G ↔ i ∈ H \ D := by
          simp [G,U,H,D,hfreeze,vt,activ]
        have ze (i) : put v i ∈ Z ↔ i ∈ univ \ D := by simp [Z,U,D,hfreeze,vt]
        simp only [ge,ze,ra,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,
          card_sdiff_of_subset (subset_univ D),card_fin]
        convert Nat.mul_le_mul_left Q z using 1 <;> ring
      · simp [Z,G,U,hfreeze,vt]
    have all := sum_le_sum (s:=univ) (fun v _ => part v)
    rw [← Finset.mul_sum,hvol (fun v => if v ∈ G then Q else 0),
        hvol (fun v => if v ∈ Z then Q*r v else 0)] at all
    simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul] at all
    have cc := Nat.le_of_mul_le_mul_left all hN
    apply Nat.le_of_mul_le_mul_left _ hN
    change N * (Q * G.card + B (U ∩ E).card) ≤ N*B U.card
    rw [Nat.mul_add,mul_comm Q]
    exact (Nat.add_le_add_right cc _).trans bound
