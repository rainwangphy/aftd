import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SumColorCost
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxReply
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxUpper
import AFTD.Kb.GameTheoryEconomics.SlowColorTwoNeighborCharge

/-!
# slow_color_two_neighbor_layer

Topic: combinatorial_games   Node: 1d771ba36e37

Provenance: original. Related work: Independent degree-two layer bound from OP-4562, Hexagon 2612.07336v1, Question 7.1. Compare arXiv:1612.04702, Lemma 2.3 and arXiv:1801.06754, Theorem 2.7.

In any induced state S of a finite simple graph, let X be an independent set in the graph and Y its intersection with S. Assume each member of Y has at most two neighbors in W = S minus X. With any sufficient recursion budgets, twice the slow-color cost of S is at most twice that of W plus twice the size of Y plus the sum of one plus the Y-degree over vertices of W with positive Y-degree.
-/

open Finset in
theorem slow_color_two_neighbor_layer {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V)
    (hx : G.IsIndepSet (X : Set V))
    (n : ℕ) (S : Finset V) (hn : S.card ≤ n)
    (hd : ∀ x ∈ S ∩ X, ((S \ X).filter fun y => G.Adj y x).card ≤ 2)
    (l : ℕ) (hl : (S \ X).card ≤ l) :
    2 * sumColorCost.aux G n S hn ≤ 2 * sumColorCost.aux G l (S \ X) hl +
      2 * (S ∩ X).card + ∑ y ∈ S \ X,
        (let r := ((S ∩ X).filter (G.Adj y)).card; if r = 0 then 0 else 1 + r) := by
  classical
  induction n generalizing S l with
  | zero =>
    rw [sumColorCost.aux.eq_1]
    simp
  | succ n ih =>
    by_cases eps : S = ∅
    · rw [sumColorCost.aux.eq_2, if_pos eps]
      simp
    obtain ⟨M,hM,hne,worst⟩ :=
      slow_color_aux_upper G S n hn (nonempty_iff_ne_empty.mpr eps)
    let B := M ∩ X
    let C := M \ X
    let Y := S ∩ X
    let H := C.filter (fun y => 2 ≤ (B.filter (G.Adj y)).card)
    let T := C.filter (fun y => (Y.filter (G.Adj y)).card ≤ 1 ∧
      ∃ x ∈ B, G.Adj y x ∧ ∃ z ∈ H, G.Adj z x)
    let U := H ∪ T
    let A := C \ U
    have CA : A ⊆ C := sdiff_subset
    have ct : C ⊆ S \ X := sdiff_subset_sdiff hM Subset.rfl
    obtain ⟨I,u,hu,hi,hei,hiind,play⟩ :=
      slow_color_aux_reply G (S \ X) A (CA.trans ct) l hl
    have ic : I ⊆ C := hi.trans CA
    have im : I ⊆ M := ic.trans sdiff_subset
    have hs : I ⊆ S := im.trans hM
    let L := B.filter fun x => ∃ y ∈ I, G.Adj y x
    let R := B \ L
    let D := I ∪ R
    have by' : B ⊆ Y := inter_subset_inter hM Subset.rfl
    have lb : L ⊆ B := filter_subset _ _
    have rb : R ⊆ B := sdiff_subset
    have rx : R ⊆ X := rb.trans inter_subset_right
    have rm : R ⊆ M := rb.trans inter_subset_left
    have dm : D ⊆ M := union_subset im rm
    have ch := slow_color_two_neighbor_charge G (S \ X) Y B C H T I L
      by' ct lb rfl rfl hi (fun _ hv => (mem_filter.mp hv).2) (fun x hb => hd x (by' hb))
    have de : D.Nonempty := by
      by_cases ine : I.Nonempty
      · exact ine.mono subset_union_left
      have ie := not_nonempty_iff_eq_empty.mp ine
      have ae := not_nonempty_iff_eq_empty.mp (mt hei ine)
      have le : L = ∅ := by simp [L,ie]
      have be : B.Nonempty := by
        by_contra eb
        have e := not_nonempty_iff_eq_empty.mp eb
        have ue : U = ∅ := by simp [U,T,H,e]
        have ce : C = ∅ := by simpa [A,ue] using ae
        have h := card_sdiff_add_card_inter M X
        change C.card + B.card = M.card at h
        rw [ce,e,card_empty,zero_add] at h
        exact hne.ne_empty (card_eq_zero.mp h.symm)
      simpa [D,R,ie,le] using be
    have no : ∀ y ∈ I, ∀ x ∈ R, ¬G.Adj y x := by
      intro y hy x hx' h
      exact (mem_sdiff.mp hx').2 (mem_filter.mpr ⟨rb hx',y,hy,h⟩)
    have di : G.IsIndepSet (D : Set V) := by
      intro a ha b hb hab
      rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
      · exact hiind ha hb hab
      · exact no a ha b hb
      · exact fun h => no b hb a ha h.symm
      · exact hx (rx ha) (rx hb) hab
    have next : (S \ D).card ≤ n := by
      have lt := card_lt_card (sdiff_ssubset (dm.trans hM) de)
      omega
    have eq : (S \ D) \ X = (S \ X) \ I := by
      ext v
      simp only [D, mem_union,mem_sdiff]
      have h : v ∈ R → v ∈ X := fun h => rx h
      tauto
    have hu' : ((S \ D) \ X).card ≤ u := by rwa [eq]
    have sub : S \ D ⊆ S := sdiff_subset
    have hd' : ∀ x ∈ (S \ D) ∩ X, (((S \ D) \ X).filter fun y => G.Adj y x).card ≤ 2 := by
      intro x h
      have sm : (S \ D) \ X ⊆ S \ X := sdiff_subset_sdiff sub Subset.rfl
      exact le_trans (card_le_card (filter_subset_filter _ sm))
        (hd x (inter_subset_inter sub Subset.rfl h))
    have rest := ih (S \ D) next hd' u hu'
    simp only [eq] at rest
    have ex : (S \ D) ∩ X = (S ∩ X) \ R := by
      ext v
      simp only [D,mem_inter,mem_union,mem_sdiff]
      have h : v ∈ I → v ∉ X := fun h => (mem_sdiff.mp (ic h)).2
      tauto
    rw [ex] at rest
    have uc : U ⊆ C := union_subset (filter_subset _ _) (filter_subset _ _)
    have count : A.card + U.card = C.card := card_sdiff_add_card_eq_card uc
    have marks : C.card + B.card = M.card := card_sdiff_add_card_inter M X
    have split : R.card + L.card = B.card := card_sdiff_add_card_eq_card lb
    have xc := card_sdiff_add_card_eq_card (show R ⊆ S ∩ X from subset_inter (rm.trans hM) rx)
    have now := worst D dm de di next
    change 2*(U.card + L.card) + (∑ y ∈ (S \ X) \ I,
        (let r := (((S ∩ X) \ R).filter (G.Adj y)).card; if r = 0 then 0 else 1 + r)) ≤
        ∑ y ∈ S \ X, (let r := ((S ∩ X).filter (G.Adj y)).card; if r = 0 then 0 else 1 + r) at ch
    dsimp only at ch ⊢
    omega
