import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.EjrCommonVoterOfThree

/-!
# ejr_crossing_majority_core

Topic: social_choice   Node: 880685c10e1e

Provenance: helper lemma. OP-22, arXiv:2007.01795, Q2. Crossing large cohesive groups on the nested core route after ejr_ranking_window. See the campaign blueprint for the four-size application.

Let S be a subset of a nonempty electorate. Inside S let G be cohesive for L at a positive size t and let a larger group H be cohesive for h below L at a size a at most t. Assume three times (h+1) is at least twice t and every t-cohesive group in S demanding more than h has size at most that of H and demand at most L. There are nested cores at sizes a through t within the proportional budget of H satisfying all EJR requirements of groups inside S meeting H.
-/

open Finset

theorem ejr_crossing_majority_core {n m a t h L : ℕ} (A : Fin n → Finset (Fin m))
    (S G H : Finset (Fin n)) (hn : 0 < n) (ht : 0 < t) (atop : a ≤ t)
    (hL : h < L) (large : 2*t ≤ 3*(h+1)) (gs : G ⊆ S) (hs : H ⊆ S)
    (gc : is_ejr_cohesive_group A t L G) (hc : is_ejr_cohesive_group A a h H)
    (cross : G.card < H.card)
    (bound : ∀ r, h < r → ∀ F ⊆ S, is_ejr_cohesive_group A t r F →
      r ≤ L ∧ F.card ≤ H.card) :
    ∃ U : ℕ → Finset (Fin m), Monotone U ∧ ∀ k, a ≤ k → k ≤ t →
      (U k).card * n ≤ H.card * k ∧
      ∀ r, 1 ≤ r → ∀ F ⊆ S, is_ejr_cohesive_group A k r F →
        ¬ Disjoint F H → ∃ i ∈ F, r ≤ (A i ∩ U k).card := by
  classical
  let common (D : Finset (Fin n)) := univ.filter fun x => ∀ i ∈ D, x ∈ A i
  have third {r : ℕ} {D : Finset (Fin n)} (hr : h < r)
      (size : r*n ≤ D.card*t) : 2*n ≤ 3*D.card := by
    apply Nat.le_of_mul_le_mul_right _ ht
    calc
      2*n*t = (2*t)*n := by ring
      _ ≤ 3*(h+1)*n := Nat.mul_le_mul_right n large
      _ ≤ 3*r*n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 3 hr)
      _ = 3*(r*n) := Nat.mul_assoc _ _ _
      _ ≤ 3*(D.card*t) := Nat.mul_le_mul_left 3 size
      _ = _ := (Nat.mul_assoc _ _ _).symm
  have gt : 2*n ≤ 3*G.card := third hL gc.1
  have hh : 2*n < 3*H.card := by omega
  obtain ⟨B,bH,b⟩ := exists_subset_card_eq (show h ≤ (common H).card from hc.2)
  have room : L - h ≤ (common G \ B).card := by
    have e := card_le_card_sdiff_add_card (s:=common G) (t:=B)
    have := show L ≤ (common G).card from gc.2
    omega
  obtain ⟨D,dG,d⟩ := exists_subset_card_eq room
  let q (k : ℕ) := H.card*k/n
  let V (k : ℕ) := (D.toList.take (q k - h)).toFinset
  have sub (k) : V k ⊆ common G \ B := by
    intro x hx
    exact dG (mem_toList.mp (List.mem_of_mem_take (List.mem_toFinset.mp hx)))
  let U := fun k => B ∪ V k
  have mono : Monotone U := by
    intro j k hj
    apply union_subset_union Subset.rfl
    have l : q j ≤ q k := Nat.div_le_div_right (Nat.mul_le_mul_left _ hj)
    have w := Nat.sub_le_sub_right l h
    intro x hx
    apply List.mem_toFinset.mpr
    apply List.mem_of_mem_take (i:=q j - h)
    rw [List.take_take,min_eq_left w]
    exact List.mem_toFinset.mp hx
  have ct (k : ℕ) (hk : a ≤ k) : (U k).card = min L (q k) := by
    have dis : Disjoint B (V k) := Disjoint.mono_right (sub k) disjoint_sdiff
    have nod : (D.toList.take (q k - h)).Nodup :=
      (List.take_sublist _ _).nodup D.nodup_toList
    have base : h ≤ q k := (Nat.le_div_iff_mul_le hn).mpr
      (hc.1.trans (Nat.mul_le_mul_left H.card hk))
    unfold U V
    rw [card_union_of_disjoint dis,b,List.toFinset_card_of_nodup nod,
      List.length_take,length_toList,d]
    omega
  refine ⟨U,mono,fun k hk kt => ?_⟩
  refine ⟨(Nat.le_div_iff_mul_le hn).mp (by rw [ct k hk]; exact min_le_right _ _),?_⟩
  intro r hr F fs fc meet
  have commonH (i) (hi : i ∈ H) : B ⊆ A i := fun _ hx => (mem_filter.mp (bH hx)).2 i hi
  rcases le_or_gt r h with low|high
  · obtain ⟨i,fi,hi⟩ := not_disjoint_iff.mp meet
    have e : B ⊆ A i ∩ U k := subset_inter (commonH i hi) subset_union_left
    exact ⟨i,fi,low.trans (b ▸ card_le_card e)⟩
  have ft : is_ejr_cohesive_group A t r F :=
    ⟨fc.1.trans (Nat.mul_le_mul_left _ kt),fc.2⟩
  obtain ⟨rl,bf⟩ := bound r high F fs ft
  obtain ⟨i,fi,gi,hi⟩ := ejr_common_voter_of_three F G H (third high ft.1) gt hh
  have all : U k ⊆ A i := by
    apply union_subset (commonH i hi)
    intro x hx
    exact (mem_filter.mp (mem_sdiff.mp (sub k hx)).1).2 i gi
  have qr : r ≤ q k := (Nat.le_div_iff_mul_le hn).mpr
    (fc.1.trans (Nat.mul_le_mul_right _ bf))
  refine ⟨i,fi,?_⟩
  rw [inter_eq_right.mpr all,ct k hk]
  exact le_min rl qr
