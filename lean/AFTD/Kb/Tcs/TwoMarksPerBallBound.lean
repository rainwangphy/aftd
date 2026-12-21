import AFTD.Prelude

/-!
# two_marks_per_ball_bound

Topic: graphs   Node: 763692afaac4

Provenance: original. Related work: OP-3811, arXiv:2612.24508 Lemma 3.1 and Question 5.2. The double-leg examples have four marks per 2q+1 vertices. This bounds arbitrary marked sets in arbitrary connected graphs.

Let G be a connected simple graph on a finite vertex type V with n vertices, and let q be a natural number with 2 ≤ q < n. If M is a finite set of vertices such that for every vertex x at most two y in M have graph distance from x strictly less than q, then (2q+1)|M| ≤ 4n.
-/

set_option maxHeartbeats 1200000
open SimpleGraph Finset
namespace BurningPacking

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℕ)

noncomputable def ball (x : V) := univ.filter fun y => G.dist x y < q

theorem step {u v : V} (p : G.Walk u v) (i j : ℕ) (h : i ≤ j) :
    G.dist (p.getVert i) (p.getVert j) ≤ j - i := by
  have a := SimpleGraph.dist_le ((p.drop i).take (j-i))
  rw [Walk.take_length, Walk.drop_getVert, Nat.add_sub_of_le h] at a
  exact a.trans (min_le_left _ _)

/-- If a ball has only q sites, a shortest path to the outside exhausts them.
A different center in this ball reaches all q sites and the first outside site. -/
theorem small_ball (hg : G.Connected) (hn : q < Fintype.card V) (x : V)
    (hb : (ball G q x).card ≤ q) :
    (ball G q x).card = q ∧
    ∀ y, y ≠ x → G.dist x y < q → q+1 ≤ (ball G q y).card := by
  classical
  have out : ∃ z, q ≤ G.dist x z := by
    by_contra! all
    have e : ball G q x = univ := by ext; simp [ball,all]
    rw [e,card_univ] at hb
    omega
  obtain ⟨z,hz⟩ := out
  obtain ⟨p,hp,hlen⟩ := hg.exists_path_of_dist x z
  have cnt (k : ℕ) (hk : k ≤ q+1) : ((range k).image p.getVert).card = k := by
    rw [card_image_of_injOn, card_range]
    intro i hi j hj he
    simp only [mem_coe,mem_range] at hi hj
    exact hp.getVert_injOn (show i ≤ p.length by omega) (show j ≤ p.length by omega) he
  have covers : (range q).image p.getVert = ball G q x := by
    refine eq_of_subset_of_card_le ?_ (by rw [cnt q (by omega)]; exact hb)
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have h := SimpleGraph.dist_le (p.take i)
    rw [Walk.take_length] at h
    exact mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (h.trans (min_le_left _ _)) (mem_range.mp hi)⟩
  refine ⟨by rw [← covers, cnt q (by omega)], ?_⟩
  intro y hne hd
  have hmem : y ∈ ball G q x := mem_filter.mpr ⟨mem_univ _,hd⟩
  rw [← covers] at hmem
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hmem
  have inz : i ≠ 0 := by rintro rfl; simp at hne
  rw [mem_range] at hi
  refine le_trans (cnt (q+1) le_rfl).symm.le (card_le_card ?_)
  intro y hy
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  rw [mem_range] at hj
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases le_total i j with he|he
  · exact lt_of_le_of_lt (step G p i j he) (by omega)
  · rw [SimpleGraph.dist_comm]
    exact lt_of_le_of_lt (step G p j i he) (by omega)

end BurningPacking

theorem two_marks_per_ball_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hg : G.Connected) (q : ℕ) (hq : 2 ≤ q) (hn : q < Fintype.card V)
    (M : Finset V) (hM : ∀ x, (M.filter fun y => G.dist x y < q).card ≤ 2) :
    (2*q+1)*M.card ≤ 4 * Fintype.card V := by
  classical
  let B (x : V) := (BurningPacking.ball G q x).card
  let N (x : V) := M.filter fun y => G.dist x y < q
  have self (x : V) (hx : x ∈ M) : x ∈ N x := mem_filter.mpr ⟨hx, by rw [SimpleGraph.dist_self]; omega⟩
  let P (x : V) := (N x).erase x
  have unique (x : V) (hx : x ∈ M) : (P x).card ≤ 1 := by
    have h2 : (N x).card ≤ 2 := hM x
    dsimp only [P]
    rw [card_erase_of_mem (self x hx)]
    omega
  let f (x : V) := if h : (P x).Nonempty then h.choose else x
  have swap (x y : V) (hx : x ∈ M) (hy : y ∈ P x) : f x = y := by
    have h : (P x).Nonempty := ⟨y,hy⟩
    dsimp only [f]
    rw [dif_pos h]
    exact card_le_one.mp (unique x hx) _ h.choose_spec _ hy
  have spec (x : V) : f x = x ∨ f x ∈ P x := by
    dsimp only [f]
    split
    · next h => exact Or.inr h.choose_spec
    · exact Or.inl rfl
  have fm (x : V) (hx : x ∈ M) : f x ∈ M := by
    rcases spec x with h|h
    · rwa [h]
    · exact (mem_filter.mp (mem_erase.mp h).2).1
  have inv (x : V) (hx : x ∈ M) : f (f x) = x := by
    rcases spec x with h|h
    · rw [h,h]
    obtain ⟨ne,mem⟩ := mem_erase.mp h
    exact swap _ _ (fm x hx) (mem_erase.mpr ⟨ne.symm,mem_filter.mpr
      ⟨hx,by rw [SimpleGraph.dist_comm]; exact (mem_filter.mp mem).2⟩⟩)
  have low (x : V) : q ≤ B x := by
    by_cases h : B x ≤ q
    · exact (BurningPacking.small_ball G q hg hn x h).1.ge
    · omega
  have localBound (x : V) (hx : x ∈ M) :
      2*q+1 ≤ B x + B (f x) + (2 - (N x).card) := by
    have l := low x
    have m := low (f x)
    by_cases e : f x = x
    · have ne : (N x).card ≤ 1 := by
        refine le_trans (card_le_card (t := {x}) ?_) (by simp)
        intro y hy
        by_contra hn'
        have hs := swap x y hx (mem_erase.mpr ⟨by simpa using hn',hy⟩)
        exact hn' (mem_singleton.mpr (hs.symm.trans e))
      omega
    · by_cases h : B x ≤ q
      · have hmem := (mem_erase.mp ((spec x).resolve_left e)).2
        have hh : q+1 ≤ B (f x) :=
          (BurningPacking.small_ball G q hg hn x h).2 _ e (mem_filter.mp hmem).2
        omega
      · omega
  have pairing : (∑ x ∈ M, B (f x)) = ∑ x ∈ M, B x :=
    sum_nbij' f f fm fm inv inv (fun _ _ => rfl)
  have incidence : (∑ x ∈ M, B x) = ∑ x, (N x).card := by
    simp only [B, BurningPacking.ball, N, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [SimpleGraph.dist_comm]
  have s := sum_le_sum localBound
  rw [sum_const,smul_eq_mul,Nat.mul_comm, sum_add_distrib, sum_add_distrib,
    pairing,incidence] at s
  have extend : (∑ x ∈ M, (2 - (N x).card)) ≤ ∑ x, (2 - (N x).card) :=
    sum_le_sum_of_subset (subset_univ _)
  have upper : ∑ x, ((N x).card + (N x).card + (2 - (N x).card)) ≤
      ∑ _ : V, (4 : ℕ) := by
    apply sum_le_sum
    intro x _
    have : (N x).card ≤ 2 := hM x
    omega
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,smul_eq_mul,Nat.mul_comm] at upper
  omega
