import AFTD.Prelude

/-!
# ef1_arbitrary_four_groups_counterexamples

Topic: fair_division   Node: 394539b305b7

Provenance: formalization of a published result. Source: Envy-Freeness up to One Item under Arbitrary Valuations (https://hexagonmath.org/2612.03439v2), Theorem 2 and Table 2. Lean covers every size in the theorem, shifts the table up by five and projects to the first n+2 items. Valuation counts and level counts are not part of the conclusion.

For every pair of natural numbers n and m with n ≥ 8 and m ≥ n+2, there exist real set valuations v_i on the subsets of m items for n agents such that no complete allocation is EF1. An allocation assigns each item to exactly one agent, with A_i the set assigned to i. It is EF1 if for all agents i and j, either v_i(A_j) ≤ v_i(A_i), or there exists an item g in A_i ∪ A_j such that v_i(A_j ∖ {g}) ≤ v_i(A_i ∖ {g}).
-/

namespace Ef1FourGroups
open Finset

variable {m n : ℕ}

/-- Table 2 shifted up by five. The two item parameters are the common item
and the item distinguished by this observer. -/
private def rank (n : ℕ) (q z : Fin m) (B : Finset (Fin m)) : ℕ :=
  if q ∈ B then if B.card ≤ 2 then 4 else 6
  else if B.card = 0 then 5
  else if B.card = 1 then if z ∈ B then 3 else 1
  else if B.card = 2 then if z ∈ B then 0 else 2
  else if B.card = 3 then 3
  else if B.card < n then 4 else 6

private def Pass (n : ℕ) (q z : Fin m) (X Y : Finset (Fin m)) : Prop :=
  rank n q z Y ≤ rank n q z X ∨
  (∃ g ∈ X, rank n q z Y ≤ rank n q z (X.erase g)) ∨
  ∃ g ∈ Y, rank n q z (Y.erase g) ≤ rank n q z X

variable {q z : Fin m} {X Y : Finset (Fin m)}

private lemma obstruct (h : Pass n q z X Y) (u v : ℕ)
    (xu : rank n q z X ≤ u) (uv : u ≤ v)
    (xv : ∀ g ∈ X, rank n q z (X.erase g) ≤ v)
    (yv : v < rank n q z Y)
    (yu : ∀ g ∈ Y, u < rank n q z (Y.erase g)) : False := by
  rcases h with e | ⟨g,hg,e⟩ | ⟨g,hg,e⟩
  · omega
  · exact (not_lt_of_ge (e.trans (xv g hg))) yv
  · exact (not_lt_of_ge (e.trans xu)) (yu g hg)

private lemma noEmpty (h : Pass n q z X Y) (hx : 2 ≤ X.card)
    (hs : X.card < n) (he : Y.card = 0) (hq : q ∉ X ∨ X.card = 2) : False := by
  rw [card_eq_zero.mp he] at h
  apply obstruct h 4 4
  · rcases hq with hq|hq
    · simp only [rank, if_neg hq]
      split_ifs <;> omega
    · unfold rank
      split_ifs <;> omega
  · exact le_rfl
  · intro g hg
    have hc := card_erase_of_mem hg
    rcases hq with hq|hq
    · have ht : q ∉ X.erase g := fun e => hq (mem_of_mem_erase e)
      simp only [rank, if_neg ht]
      split_ifs <;> omega
    · unfold rank
      split_ifs <;> omega
  · simp [rank]
  · simp

private lemma smallAgainstOne (h : Pass n q z X Y) (hx : 2 ≤ X.card)
    (hs : X.card ≤ 3) (hq : q ∉ X) (hy : q ∈ Y) (hc : Y.card = 1) : False := by
  apply obstruct h 3 3
  · simp only [rank, if_neg hq]
    split_ifs <;> omega
  · exact le_rfl
  · intro g hg
    have ht : q ∉ X.erase g := fun e => hq (mem_of_mem_erase e)
    have hd := card_erase_of_mem hg
    simp only [rank, if_neg ht]
    split_ifs <;> omega
  · simp [rank,hy,hc]
  · intro g hg
    have hd := card_erase_of_mem hg
    rw [card_eq_zero.mp (by omega : (Y.erase g).card = 0)]
    simp [rank]

private lemma pairAgainstPair (h : Pass n q z X Y) (hne : z ≠ q) (hx : X.card = 2)
    (hq : q ∉ X) (hy : q ∈ Y) (hc : Y.card = 2) : z ∉ X ∧ z ∉ Y := by
  have he : ∀ g ∈ X, rank n q z (X.erase g) ≤ 3 := by
    intro g hg
    have ht : q ∉ X.erase g := fun e => hq (mem_of_mem_erase e)
    have hd : (X.erase g).card = 1 := by rw [card_erase_of_mem hg,hx]
    simp [rank,ht,hd]; split <;> decide
  have hr : 3 < rank n q z Y := by simp [rank,hy,hc]
  constructor
  · intro hz
    apply obstruct h 0 3 (by simp [rank,hq,hx,hz]) (by decide) he hr
    intro g hg
    have hd : (Y.erase g).card = 1 := by rw [card_erase_of_mem hg,hc]
    simp only [rank,hd]
    split_ifs <;> omega
  · intro hz
    apply obstruct h 2 3 (by simp [rank,hq,hx]; split <;> decide) (by decide) he hr
    intro g hg
    have hd : (Y.erase g).card = 1 := by rw [card_erase_of_mem hg,hc]
    by_cases e : q ∈ Y.erase g
    · simp [rank,e,hd]
    have heq : q = g := by by_contra a; exact e (mem_erase.mpr ⟨a,hy⟩)
    have ez : z ∈ Y.erase g := mem_erase.mpr ⟨by rw [← heq]; exact hne,hz⟩
    simp [rank,e,hd,ez]

private lemma pairAgainstMark (h : Pass n q z X Y) (hx : X.card = 2)
    (hq : q ∉ X) (hz : z ∉ X) (hy : q ∉ Y) (hm : z ∈ Y)
    (hc : Y.card = 1) : False := by
  apply obstruct h 2 2 (by simp [rank,hq,hx,hz]) le_rfl
  · intro g hg
    have ht : q ∉ X.erase g := fun e => hq (mem_of_mem_erase e)
    have hu : z ∉ X.erase g := fun e => hz (mem_of_mem_erase e)
    have hd : (X.erase g).card = 1 := by rw [card_erase_of_mem hg,hx]
    simp [rank,ht,hu,hd]
  · simp [rank,hy,hm,hc]
  · intro g hg
    have hd := card_erase_of_mem hg
    rw [card_eq_zero.mp (by omega : (Y.erase g).card = 0)]
    simp [rank]

private lemma againstLarge (h : Pass n q z X Y) (hx : X.card ≤ 1)
    (hr : rank n q z X ≤ 5) (hy : rank n q z Y = 6)
    (hf : ∀ g ∈ Y, rank n q z X < rank n q z (Y.erase g)) : False := by
  apply obstruct h _ 5 le_rfl hr _ (by omega) hf
  intro g hg
  have hd := card_erase_of_mem hg
  rw [card_eq_zero.mp (by omega : (X.erase g).card = 0)]
  simp [rank]

private lemma againstOrdinary (hn : 8 ≤ n) (h : Pass n q z X Y)
    (hx : X.card ≤ 1) (hy : q ∉ Y) (hc : n ≤ Y.card) :
    Y.card = n ∧ (X.card = 0 ∨ q ∈ X) := by
  have hr : rank n q z Y = 6 := by
    simp only [rank, if_neg hy]
    split_ifs <;> omega
  have hu : rank n q z X ≤ 5 := by unfold rank; split_ifs <;> omega
  by_contra bad
  apply againstLarge h hx hu hr
  intro g hg
  have hd := card_erase_of_mem hg
  have ht : q ∉ Y.erase g := fun e => hy (mem_of_mem_erase e)
  by_cases ee : Y.card = n
  · have e0 : X.card ≠ 0 := fun e => bad ⟨ee,.inl e⟩
    have hx1 : X.card = 1 := by omega
    have nx : q ∉ X := fun e => bad ⟨ee,.inr e⟩
    have hc3 : rank n q z X ≤ 3 := by simp [rank,nx,hx1]; split <;> decide
    apply lt_of_le_of_lt hc3
    simp only [rank, if_neg ht]
    split_ifs <;> omega
  · apply lt_of_le_of_lt hu
    simp only [rank, if_neg ht]
    split_ifs <;> omega

private lemma againstHub (hn : 8 ≤ n) (h : Pass n q z X Y)
    (hx : X.card ≤ 1) (hq : q ∉ X) (hy : q ∈ Y) (hc : 3 ≤ Y.card) :
    (Y.card ≤ 4 ∨ n + 2 ≤ Y.card) ∨ X.card = 0 := by
  have hr : rank n q z Y = 6 := by simp [rank,hy,show ¬Y.card ≤ 2 by omega]
  by_contra bad
  have hu : rank n q z X ≤ 3 := by simp only [rank,if_neg hq]; split_ifs <;> omega
  apply againstLarge h hx (by omega) hr
  intro g hg
  have hd := card_erase_of_mem hg
  apply lt_of_le_of_lt hu
  unfold rank
  split_ifs <;> omega

private lemma markNeeded (h : Pass n q z X Y)
    (hx : X.card = 1) (hq : q ∉ X) (hy : q ∈ Y)
    (hc : Y.card = 3 ∨ Y.card = 4) (hz : Y.card = 3 → z ∉ Y) :
    z ∈ X := by
  by_contra e
  have hr : rank n q z Y = 6 := by simp [rank,hy,show ¬Y.card ≤ 2 by omega]
  have hu : rank n q z X = 1 := by simp [rank,hq,hx,e]
  apply againstLarge h (by omega) (by omega) hr
  intro g hg
  rw [hu]
  have hd := card_erase_of_mem hg
  have ht : Y.card = 3 → z ∉ Y.erase g := fun u l => hz u (mem_of_mem_erase l)
  rcases hc with h3|h4
  · simp only [rank, if_neg (ht h3)]
    split_ifs <;> omega
  · unfold rank
    split_ifs <;> omega

private lemma fullHub (hn : 8 ≤ n) (h : Pass n q z X Y) (hx : X.card ≤ 1)
    (hy : q ∈ Y) (hc : n + 2 ≤ Y.card) : False := by
  have hr : rank n q z Y = 6 := by simp [rank,hy,show ¬Y.card ≤ 2 by omega]
  have hu : rank n q z X ≤ 5 := by unfold rank; split_ifs <;> omega
  apply againstLarge h hx hu hr
  intro g hg
  have hd := card_erase_of_mem hg
  have ht : rank n q z (Y.erase g) = 6 := by unfold rank; split_ifs <;> omega
  omega


private lemma twoSum (f : Fin n → ℕ) {i j : Fin n} (hne : i ≠ j) :
    (∑ k ∈ (univ.erase i).erase j, f k) + f j + f i = ∑ k, f k := by
  rw [sum_erase_add _ f (mem_erase.mpr ⟨hne.symm, mem_univ j⟩),
    sum_erase_add _ f (mem_univ i)]

private lemma pairBound (f : Fin n → ℕ) (ht : ∑ k, f k = n+2)
    {i j : Fin n} (hne : i ≠ j) : f i + f j ≤ n+2 := by
  have h := twoSum f hne
  omega

private lemma positiveBound (f : Fin n → ℕ) (ht : ∑ k, f k = n+2)
    (hp : ∀ k, 1 ≤ f k) {i j : Fin n} (hne : i ≠ j) :
    f i + f j ≤ 4 ∧ (f i + f j = 4 → ∀ k, k ≠ i → k ≠ j → f k = 1) := by
  let S := ((univ : Finset (Fin n)).erase i).erase j
  have hcard : S.card = n-1-1 := by
    dsimp [S]
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,mem_univ j⟩),
      card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  have hu : (∑ k ∈ S, f k) + f j + f i = n+2 := (twoSum f hne).trans ht
  have hlo (T : Finset (Fin n)) : T.card ≤ ∑ k ∈ T, f k := by
    simpa using (sum_le_sum (s := T) (f := fun _ => (1 : ℕ)) (g := f) (fun k _ => hp k))
  have := hlo S
  refine ⟨by omega,?_⟩
  intro h k ki kj
  have hk : k ∈ S := mem_erase.mpr ⟨kj,mem_erase.mpr ⟨ki,mem_univ k⟩⟩
  have hrem := hlo (S.erase k)
  rw [card_erase_of_mem hk] at hrem
  have := sum_erase_add S f hk
  have := hp k
  omega

private lemma largeOrdinaryImpossible (hn : 8 ≤ n) (A : Fin n → Finset (Fin m))
    (q : Fin m) (z : Fin n → Fin m) (b i : Fin n)
    (hb : q ∈ A b) (hu : ∀ j, j ≠ b → q ∉ A j)
    (ht : ∑ k, (A k).card = n+2) (hp : ∀ j k, Pass n q (z j) (A j) (A k))
    (hi : i ≠ b) (hc : n ≤ (A i).card) : False := by
  let f := fun k => (A k).card
  have hb1 : 1 ≤ f b := card_pos.mpr ⟨q,hb⟩
  have hb2 : f i + f b ≤ n+2 := pairBound f ht hi
  change n ≤ f i at hc
  have he : ∃ k, f k = 0 := by
    by_contra! h
    have := (positiveBound f ht (fun k => Nat.one_le_iff_ne_zero.mpr (h k)) hi).1
    omega
  obtain ⟨k,hk⟩ := he
  have hb3 : f b = 1 := by
    by_contra H
    exact noEmpty (hp b k) (show 2 ≤ f b by omega) (show f b < n by omega)
      hk (Or.inr (show f b = 2 by omega))
  have heq : f i = n := (againstOrdinary hn (hp b i) hb3.le (hu i hi) hc).1
  have hz : ∑ j ∈ (univ.erase i).erase b, f j = 0 := by
    apply sum_eq_zero
    intro j hj
    have jb := (mem_erase.mp hj).1
    have ji := (mem_erase.mp (mem_erase.mp hj).2).1
    have bound : f j ≤ 1 := by
      have h := twoSum f hi
      have hlo : f j ≤ ∑ l ∈ (univ.erase i).erase b, f l :=
        single_le_sum (fun _ _ => Nat.zero_le _) hj
      change ∑ l, f l = n+2 at ht
      omega
    exact (againstOrdinary hn (hp j i) bound (hu i hi) hc).2.resolve_right (hu j jb)
  have hh := twoSum f hi
  change ∑ l, f l = n+2 at ht
  omega

private lemma ordinarySmall (hn : 8 ≤ n) (A : Fin n → Finset (Fin m))
    (q : Fin m) (z : Fin n → Fin m) (b : Fin n)
    (hb : q ∈ A b) (hu : ∀ j, j ≠ b → q ∉ A j)
    (hz : ∀ i, z i ≠ q) (hm : ∀ i, ∃ k, z i ∈ A k)
    (ht : ∑ k, (A k).card = n+2) (hp : ∀ j k, Pass n q (z j) (A j) (A k)) :
    ∀ i, i ≠ b → (A i).card ≤ 1 := by
  intro i hi
  by_contra! h
  have hc : (A i).card < n := by
    by_contra! bad
    exact largeOrdinaryImpossible hn A q z b i hb hu ht hp hi bad
  have ha (k) : 1 ≤ (A k).card := by
    by_contra! hk
    exact noEmpty (hp i k) h hc (by omega) (Or.inl (hu i hi))
  obtain ⟨bound,rest⟩ := positiveBound (fun k => (A k).card) ht ha hi
  have := ha b
  by_cases one : (A b).card = 1
  · exact smallAgainstOne (hp i b) h (by omega) (hu i hi) hb one
  have h2 : (A i).card = 2 := by omega
  obtain ⟨hx,hy⟩ := pairAgainstPair (hp i b) (hz i) h2 (hu i hi) hb (by omega)
  obtain ⟨k,hk⟩ := hm i
  have ki : k ≠ i := by rintro rfl; contradiction
  have kb : k ≠ b := by rintro rfl; contradiction
  exact pairAgainstMark (hp i k) h2 (hu i hi) hx (hu k kb) hk (rest (by omega) k ki kb)


private lemma noAssignment (hn : 8 ≤ n) (S : Finset (Fin m)) (hs : S.card = n+2)
    (q : Fin m) (hq : q ∈ S) (mark : Fin 4 → Fin m) (lab : Fin n → Fin 4)
    (hinj : Function.Injective mark) (hd : ∀ t, mark t ≠ q)
    (hm : ∀ t, mark t ∈ S)
    (dup : ∀ t, ∃ i j, i ≠ j ∧ lab i = t ∧ lab j = t)
    (a : Fin m → Fin n)
    (hp : ∀ i j, Pass n q (mark (lab i)) (S.filter (fun g => a g = i))
      (S.filter (fun g => a g = j))) : False := by
  let A := fun i => S.filter (fun g => a g = i)
  let b := a q
  have ha (g) (hg : g ∈ S) : g ∈ A (a g) := mem_filter.mpr ⟨hg,rfl⟩
  have hb : q ∈ A b := ha q hq
  have hu (i) (hi : i ≠ b) : q ∉ A i := fun h => hi (mem_filter.mp h).2.symm
  have ht : ∑ i, (A i).card = n+2 := by
    simpa [A,hs] using sum_card_fiberwise_eq_card_filter S univ a
  have hsmall := ordinarySmall hn A q (fun i => mark (lab i)) b hb hu
    (fun i => hd (lab i)) (fun i => ⟨_,ha _ (hm (lab i))⟩) ht hp
  let f := fun i => (A i).card
  have hsum : (∑ i ∈ univ.erase b, f i) + (A b).card = n+2 :=
    (sum_erase_add univ f (mem_univ b)).trans ht
  have hbound (T : Finset (Fin n)) (H : b ∉ T) : (∑ i ∈ T, f i) ≤ T.card := by
    simpa using sum_le_card_nsmul T f 1 (fun i hi =>
      hsmall i (by rintro rfl; contradiction))
  have hlow : 3 ≤ (A b).card := by
    have hh := hbound (univ.erase b) (notMem_erase _ _)
    rw [card_erase_of_mem (mem_univ b),card_univ,Fintype.card_fin] at hh
    omega
  have hfull : (A b).card < n+2 := by
    obtain ⟨i,j,hij,_,_⟩ := dup (lab b)
    by_contra! hc
    by_cases e : i = b
    · exact fullHub hn (hp j b) (hsmall j (by rw [← e]; exact hij.symm)) hb hc
    · exact fullHub hn (hp i b) (hsmall i e) hb hc
  have h4 : (A b).card ≤ 4 := by
    by_contra! h5
    have hx : S ⊆ A b := by
      intro g hg
      by_cases e : a g = b
      · exact mem_filter.mpr ⟨hg,e⟩
      have al := againstHub hn (hp (a g) b) (hsmall _ e) (hu _ e) hb hlow
      have hh : 0 < (A (a g)).card := card_pos.mpr ⟨g,ha g hg⟩
      change ((A b).card ≤ 4 ∨ n+2 ≤ (A b).card) ∨ (A (a g)).card = 0 at al
      omega
    have := card_le_card hx
    omega
  have hthree : (A b).card = 3 := by
    by_contra ne
    have cover : S ⊆ A b ∪ univ.image mark := by
      intro g hg
      by_cases e : a g = b
      · exact mem_union_left _ (mem_filter.mpr ⟨hg,e⟩)
      have hgg := ha g hg
      have h1 : (A (a g)).card = 1 := le_antisymm (hsmall _ e) (card_pos.mpr ⟨g,hgg⟩)
      have h4 : (A b).card = 4 := by omega
      have hmark : mark (lab (a g)) ∈ A (a g) :=
        markNeeded (hp (a g) b) h1 (hu _ e) hb (.inr h4) (fun e3 => False.elim (ne e3))
      exact mem_union_right _ (mem_image.mpr
        ⟨lab (a g),mem_univ _,card_le_one_iff.mp h1.le hmark hgg⟩)
    have hh := (card_le_card cover).trans (card_union_le _ _)
    have hi : (univ.image mark).card ≤ 4 := by
      simpa using (card_image_le (s := (univ : Finset (Fin 4))) (f := mark))
    omega
  have hone (i) (hi : i ≠ b) : (A i).card = 1 := by
    have hh := hbound ((univ.erase b).erase i) (by simp)
    have e : i ∈ univ.erase b := mem_erase.mpr ⟨hi,mem_univ i⟩
    rw [card_erase_of_mem e,card_erase_of_mem (mem_univ b),card_univ,Fintype.card_fin] at hh
    have he := sum_erase_add _ f e
    have hl : f i ≤ 1 := hsmall i hi
    change f i = 1
    omega
  have inside : univ.image mark ⊆ insert (mark (lab b)) ((A b).erase q) := by
    intro x hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    by_cases e : t = lab b
    · simp [e]
    apply mem_insert_of_mem
    apply mem_erase.mpr
    refine ⟨hd t,?_⟩
    by_contra out
    have force (i) (hi : lab i = t) : a (mark t) = i := by
      have ib : i ≠ b := fun h => e (hi.symm.trans (congrArg lab h))
      have own : mark (lab i) ∈ A i := markNeeded (hp i b) (hone i ib) (hu i ib)
        hb (.inl hthree) (by rw [hi]; exact fun _ => out)
      rw [hi] at own
      exact (mem_filter.mp own).2
    obtain ⟨i,j,d,li,lj⟩ := dup t
    exact d ((force i li).symm.trans (force j lj))
  have hh := (card_le_card inside).trans (card_insert_le _ _)
  rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin,card_erase_of_mem hb] at hh
  omega

end Ef1FourGroups

open Finset Ef1FourGroups

/-- Four groups suffice for counterexamples to complete EF1 with arbitrary set valuations. -/
theorem ef1_arbitrary_four_groups_counterexamples (n m : ℕ) (hn : 8 ≤ n) (hm : n + 2 ≤ m) :
    ∃ v : Fin n → Finset (Fin m) → ℝ, ¬ ∃ a : Fin m → Fin n, ∀ i j : Fin n,
      let A : Fin n → Finset (Fin m) := fun k => Finset.univ.filter (fun g => a g = k)
      v i (A j) ≤ v i (A i) ∨
        ∃ g ∈ A i ∪ A j, v i ((A j).erase g) ≤ v i ((A i).erase g) := by
  let inc : Fin (n+2) → Fin m := fun x => ⟨x.val,by omega⟩
  let S := univ.image inc
  let q : Fin m := ⟨n+1,by omega⟩
  let mark : Fin 4 → Fin m := fun t => ⟨t.val,by omega⟩
  let lab : Fin n → Fin 4 := fun i => ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
  have hs : S.card = n+2 := by
    have hi : Function.Injective inc := fun x y e => Fin.ext (congrArg (fun u : Fin m => u.val) e)
    simp [S,card_image_of_injective _ hi]
  have hq : q ∈ S := mem_image.mpr ⟨⟨n+1,by omega⟩,mem_univ _,rfl⟩
  have hd (t) : mark t ≠ q := by simp [mark,q,Fin.ext_iff]; omega
  have hmark (t) : mark t ∈ S := mem_image.mpr ⟨⟨t.val,by omega⟩,mem_univ _,rfl⟩
  have hi : Function.Injective mark := fun x y e => Fin.ext (congrArg (fun u : Fin m => u.val) e)
  have dup (t) : ∃ i j, i ≠ j ∧ lab i = t ∧ lab j = t := by
    refine ⟨⟨t.val,by omega⟩,⟨t.val+4,by omega⟩,?_,?_,?_⟩
    · simp [Fin.ext_iff]
    · apply Fin.ext
      simp [lab,Nat.mod_eq_of_lt t.isLt]
    · apply Fin.ext
      simp [lab,Nat.mod_eq_of_lt t.isLt]
  refine ⟨fun i B => (rank n q (mark (lab i)) (B.filter (· ∈ S)) : ℝ), ?_⟩
  rintro ⟨a,ha⟩
  apply noAssignment hn S hs q hq mark lab hi hd hmark dup a
  let A (i) := S.filter (fun g => a g = i)
  have projection (i : Fin n) :
      (univ.filter (fun g => a g = i)).filter (· ∈ S) = A i := by
    ext g
    simp [A,and_comm]
  intro i j
  change Pass n q (mark (lab i)) (A i) (A j)
  by_cases eq : i = j
  · subst j; exact Or.inl le_rfl
  have h := ha i j
  simp only [filter_erase,projection,Nat.cast_le] at h
  rcases h with e|⟨g,_,e⟩
  · exact Or.inl e
  · by_cases x : g ∈ A i
    · have y : g ∉ A j := fun hg =>
        eq ((mem_filter.mp x).2.symm.trans (mem_filter.mp hg).2)
      rw [erase_eq_of_notMem y] at e
      exact Or.inr (Or.inl ⟨g,x,e⟩)
    · rw [erase_eq_of_notMem x] at e
      by_cases y : g ∈ A j
      · exact Or.inr (Or.inr ⟨g,y,e⟩)
      · rw [erase_eq_of_notMem y] at e
        exact Or.inl e
