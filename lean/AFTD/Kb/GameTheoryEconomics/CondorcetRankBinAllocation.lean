import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankBinSlope

/-!
# condorcet_rank_bin_allocation

Topic: social_choice   Node: ac205d4ece61

Provenance: helper lemma. OP-4157, IN-2563. Ordered response and rank tail reduction motivated by the acyclic cover formulation of Condorcet opposition. Related election question in https://hexagonmath.org/pdf/2611.00898v1. This lemma provides no election unconditionally.

On a finite set with natural bins, a discretely convex area starting at zero with increments at most Q admits quotas from zero to N decreasing in the bin value. Their total weighted by Q recovers N times the area up to Q per point. On any subset of any upper tail they cost at most N times the area of a terminal interval in that tail of the same cardinality.
-/

open Finset
set_option maxHeartbeats 3500000

theorem condorcet_rank_bin_allocation
    {V : Type} [Fintype V] (x : V → ℕ)
    {Q : ℕ} (N : ℕ) (hQ : 0 < Q) (B : ℕ → ℕ) (h0 : B 0 = 0) (hm : Monotone B)
    (hl : ∀ i j : ℕ, i ≤ j → B j ≤ B i + Q * (j-i))
    (hc : ∀ i j t : ℕ, i ≤ j → B (i+t) + B j ≤ B i + B (j+t)) :
    ∃ r : V → ℕ, (∀ v, r v ≤ N) ∧
      (∀ v w, x v ≤ x w → r w ≤ r v) ∧
      N * B (Fintype.card V) ≤ (∑ v, Q * r v) + Q * Fintype.card V ∧
      ∀ (t : ℕ) (Z : Finset V), Z ⊆ univ.filter (fun v => t ≤ x v) →
         (∑ v ∈ Z, Q * r v) + N * B ((univ.filter (fun v => t ≤ x v)).card - Z.card) ≤
            N * B (univ.filter (fun v => t ≤ x v)).card := by
  classical
  let U (t : ℕ) := univ.filter (fun v => t ≤ x v)
  let D (t : ℕ) := univ.filter (fun v => t = x v)
  have split (t : ℕ) : U t = U (t+1) ∪ D t := by
    ext v
    simp [U,D]
    omega
  have disj (t : ℕ) : Disjoint (U (t+1)) (D t) := by
    apply disjoint_left.mpr
    intro v h k
    have := (mem_filter.mp h).2
    have := (mem_filter.mp k).2
    omega
  have size (t : ℕ) : (U t).card = (U (t+1)).card + (D t).card := by
    rw [split t,card_union_of_disjoint (disj t)]
  let val (t : ℕ) :=
    N * (B ((U (t+1)).card + (D t).card) - B (U (t+1)).card) / (Q*(D t).card)
  let r (v : V) := val (x v)
  have pos (v : V) : 0 < (D (x v)).card :=
    card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have info := fun t h => condorcet_rank_bin_slope (N:=N) hQ B hm hl hc
    (U (t+1)).card (D t).card h
  have each (t : ℕ) :
      N * B (U t).card ≤ (∑ v ∈ U t, Q*r v) + Q*(U t).card ∧
      ∀ Z : Finset V, Z ⊆ U t →
        (∑ v ∈ Z, Q*r v) + N*B ((U t).card - Z.card) ≤ N*B (U t).card := by
    generalize hs : U t = S
    induction S using Finset.strongInductionOn generalizing t with
    | _ S ih =>
      rcases S.eq_empty_or_nonempty with hS|hS
      · rw [hS]
        simp [h0]
      obtain ⟨v,hv,hmin⟩ := S.exists_min_image x hS
      let a := x v
      have ht : t ≤ a := (mem_filter.mp (hs.symm ▸ hv : v ∈ U t)).2
      have hS : S = U a := by
        ext w
        constructor
        · intro hw
          exact mem_filter.mpr ⟨mem_univ _,hmin w hw⟩
        intro hw
        rw [← hs]
        exact mem_filter.mpr ⟨mem_univ _,ht.trans (mem_filter.mp hw).2⟩
      have sub : U (a+1) ⊂ S := by
        rw [hS]
        refine ⟨fun w hw => mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · have := (mem_filter.mp hw).2
          omega
        intro h
        have he := (mem_filter.mp (h (hS ▸ hv : v ∈ U a))).2
        exact Nat.lt_irrefl (x v) he
      obtain ⟨old,cut⟩ := ih _ sub (a+1) rfl
      obtain ⟨_,tot,_,part⟩ := info a (pos v)
      have amount (F : Finset V) (hF : F ⊆ D a) :
          ∑ w ∈ F, Q*r w = F.card * (Q*val a) := by
        rw [← smul_eq_mul, ← sum_const]
        apply sum_congr rfl
        intro w hw
        change Q * val (x w) = _
        rw [← (mem_filter.mp (hF hw)).2]
      rw [hS, size a]
      constructor
      · rw [split a,sum_union (disj a),amount _ (Subset.refl _),Nat.mul_add Q]
        change N * B _ ≤ N * B _ + (D a).card * (Q * val a) + _ at tot
        omega
      · intro Z hZ
        let X := Z ∩ U (a+1)
        let Y := Z ∩ D a
        have dx : Disjoint X Y := (disj a).mono inter_subset_right inter_subset_right
        have zx : Z = X ∪ Y := by
          dsimp [X,Y]
          rw [← inter_union_distrib_left,← split a,inter_eq_left.mpr hZ]
        have sx : X ⊆ U (a+1) := inter_subset_right
        have sy : Y ⊆ D a := inter_subset_right
        specialize cut X sx
        specialize part Y.card (card_le_card sy)
        change Y.card * (Q*val a) + _ ≤ _ at part
        have le1 := card_le_card sx
        have le2 := card_le_card sy
        have cv := Nat.mul_le_mul_left N
          (hc ((U (a+1)).card-X.card) (U (a+1)).card ((D a).card-Y.card) (Nat.sub_le _ _))
        rw [Nat.mul_add,Nat.mul_add] at cv
        rw [zx,sum_union dx,amount Y sy,card_union_of_disjoint dx,
            show (U (a+1)).card + (D a).card - (X.card + Y.card) =
              (U (a+1)).card-X.card + ((D a).card-Y.card) by omega]
        rw [show (U (a+1)).card + (D a).card - Y.card =
             (U (a+1)).card + ((D a).card - Y.card) by omega] at part
        omega
  have total := (each 0).1
  rw [show U 0 = univ by simp [U], card_univ] at total
  refine ⟨r,fun v => (info (x v) (pos v)).1,?_,total,fun t => (each t).2⟩
  intro v w hv
  rcases hv.eq_or_lt with h|h
  · exact le_of_eq (congrArg val h.symm)
  apply (info (x v) (pos v)).2.2.1 (U (x w+1)).card _ (pos w)
  rw [← size (x w)]
  exact card_le_card (fun u hu => mem_filter.mpr ⟨mem_univ _, le_trans h (mem_filter.mp hu).2⟩)
