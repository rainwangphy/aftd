import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SumColorCost
import AFTD.Kb.GameTheoryEconomics.SlowColorLayerCharge
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxUpper
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxReply
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# slow_color_independent_layer

Topic: combinatorial_games   Node: 4ef6d50b80bd

Provenance: helper lemma. Reduction for sum_color_cost_degenerate_sharp, OP-4562, Hexagon 2612.07336v1 Question 7.1.

In state S let X be independent with all its neighbors in S covered by a disjoint set P, each vertex of X having at most d neighbors in P. For positive m and any sufficient horizons the slow-color cost on S multiplied by m is bounded by m times the cost on S minus X, plus (m+d) times the size of S intersect X and (m−1)(m+d−1) times the size of S intersect P.
-/

open Finset in
theorem slow_color_independent_layer {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X P : Finset V)
    (d m : ℕ) (hm : 0 < m) (hx : G.IsIndepSet (X : Set V))
    (hp : Disjoint X P)
    (hd : ∀ x ∈ X, (P.filter fun y => G.Adj y x).card ≤ d)
    (n : ℕ) (S : Finset V) (hn : S.card ≤ n)
    (hc : ∀ x ∈ X, ∀ y ∈ S, G.Adj y x → y ∈ P)
    (l : ℕ) (hl : (S \ X).card ≤ l) :
    m * sumColorCost.aux G n S hn ≤ m * sumColorCost.aux G l (S \ X) hl +
      (m+d) * (S ∩ X).card + (m-1)*(m+d-1) * (S ∩ P).card := by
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
    let U := C.filter (fun u => m ≤ (B.filter (G.Adj u)).card)
    let A := C \ U
    have CA : A ⊆ C := sdiff_subset
    have ct : C ⊆ S \ X := sdiff_subset_sdiff hM Subset.rfl
    obtain ⟨I,u,hu,hi,hei,hiind,play⟩ :=
      slow_color_aux_reply G (S \ X) A (CA.trans ct) l hl
    have ic : I ⊆ C := hi.trans CA
    have im : I ⊆ M := ic.trans sdiff_subset
    have hs : I ⊆ S := im.trans hM
    have ub : ∀ y ∈ U, m ≤ (B.filter (G.Adj y)).card :=
      fun _ h => (mem_filter.mp h).2
    have up : U ⊆ P := by
      intro y hy
      obtain ⟨x,hx'⟩ := card_pos.mp (lt_of_lt_of_le hm (ub y hy))
      obtain ⟨hb,hyx⟩ := mem_filter.mp hx'
      exact hc x (mem_inter.mp hb).2 y (hM (mem_sdiff.mp (mem_filter.mp hy).1).1) hyx
    let J := I ∩ P
    let L := B.filter fun x => ∃ y ∈ J, G.Adj y x
    let R := B \ L
    let D := I ∪ R
    have lb : L ⊆ B := filter_subset _ _
    have rb : R ⊆ B := sdiff_subset
    have rx : R ⊆ X := rb.trans inter_subset_right
    have rm : R ⊆ M := rb.trans inter_subset_left
    have dm : D ⊆ M := union_subset im rm
    have jp : J ⊆ P := inter_subset_right
    have ji : J ⊆ I := inter_subset_left
    have ch := slow_color_layer_charge G B U J L d m hm lb
      (disjoint_left.mpr fun _ hy hj => (mem_sdiff.mp (hi (ji hj))).2 hy)
      ub (fun _ hj => lt_of_not_ge fun h =>
        (mem_sdiff.mp (hi (ji hj))).2 (mem_filter.mpr ⟨ic (ji hj),h⟩))
      (fun _ hv => (mem_filter.mp hv).2)
      (fun x hb => le_trans (card_le_card (filter_subset_filter _ (union_subset up jp)))
        (hd x (mem_inter.mp hb).2))
    have de : D.Nonempty := by
      by_cases ine : I.Nonempty
      · exact ine.mono subset_union_left
      have ie := not_nonempty_iff_eq_empty.mp ine
      have ae := not_nonempty_iff_eq_empty.mp (mt hei ine)
      have le : L = ∅ := by simp [L,J,ie]
      have be : B.Nonempty := by
        by_contra eb
        have e := not_nonempty_iff_eq_empty.mp eb
        have ue : U = ∅ := by simp [U,e,hm.ne']
        have ce : C = ∅ := by simpa [A,ue] using ae
        have h := card_sdiff_add_card_inter M X
        change C.card + B.card = M.card at h
        rw [ce,e,card_empty,zero_add] at h
        exact hne.ne_empty (card_eq_zero.mp h.symm)
      simpa [D,R,ie,le] using be
    have no : ∀ y ∈ I, ∀ x ∈ R, ¬G.Adj y x := by
      intro y hy x hx' h
      have j : y ∈ J := mem_inter.mpr ⟨hy,hc x (rx hx') y (hs hy) h⟩
      exact (mem_sdiff.mp hx').2 (mem_filter.mpr ⟨rb hx',y,j,h⟩)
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
    have rest := ih (S \ D) next
      (fun x h y hy => hc x h y (mem_sdiff.mp hy).1) u hu'
    simp only [eq] at rest
    have ex : (S \ D) ∩ X = (S ∩ X) \ R := by
      ext v
      simp only [D,mem_inter,mem_union,mem_sdiff]
      have h : v ∈ I → v ∉ X := fun h => (mem_sdiff.mp (ic h)).2
      tauto
    have ep : (S \ D) ∩ P = (S ∩ P) \ J := by
      ext v
      have h : v ∈ R → v ∉ P := fun h => disjoint_left.mp hp (rx h)
      simp only [D,J,mem_inter,mem_union,mem_sdiff]
      tauto
    rw [ex,ep] at rest
    have count : A.card + U.card = C.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    have marks : C.card + B.card = M.card := card_sdiff_add_card_inter M X
    have split : R.card + L.card = B.card := card_sdiff_add_card_eq_card lb
    have xc := card_sdiff_add_card_eq_card (show R ⊆ S ∩ X from subset_inter (rm.trans hM) rx)
    have pc := card_sdiff_add_card_eq_card (show J ⊆ S ∩ P from subset_inter (ji.trans hs) jp)
    change m * (U.card + L.card) ≤ d * R.card + _ at ch
    have tot : M.card = A.card + R.card + (U.card + L.card) := by omega
    have now := Nat.mul_le_mul_left m (worst D dm de di next)
    rw [tot] at now
    nlinarith only [rest, ch, now, Nat.mul_le_mul_left m play,
      congrArg ((m+d) * ·) xc, congrArg ((m-1)*(m+d-1) * ·) pc]
