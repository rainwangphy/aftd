import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# balanced_chain_trial_windows

Topic: combinatorics   Node: 363902cf1758

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

For two lists of families at times 0 through d, assume the products of the two widths are positive and sum to at most dD. When d is at least 64NL with N and L positive, find N ordered nonoverlapping windows with lengths in [L,32L]. At their endpoints the same side has squared width at most 16D and the other width is at most 16D.
-/

open Finset in
set_option maxHeartbeats 1000000 in
theorem balanced_chain_trial_windows {α : Type} (A B : ℕ → Finset (Finset α))
    {d D L N : ℕ} (hL : 0 < L) (hN : 0 < N) (hd : 64*N*L ≤ d)
    (pos : ∀ i ≤ d, 0 < (A i).card * (B i).card)
    (cost : ∑ i ∈ range (d+1), (A i).card * (B i).card ≤ d*D) :
    ∃ a b : Fin N → ℕ, (∀ i, a i + L ≤ b i ∧ b i ≤ a i + 32*L ∧ b i ≤ d) ∧
      (∀ i j, i < j → b i ≤ a j) ∧
      ∃ U V, ((U=A ∧ V=B) ∨ (U=B ∧ V=A)) ∧
        ∀ i, ∀ k ∈ ({a i,b i} : Finset ℕ),
          (U k).card * (U k).card ≤ 16*D ∧ (V k).card ≤ 16*D := by
  classical
  let c (i : ℕ) := (A i).card * (B i).card
  let R := range (d-2*L)
  have hshift (a : ℕ) (ha : a ≤ 2*L) : ∑ i ∈ R, c (i+a) ≤ d*D := by
    have inj : Set.InjOn (fun i : ℕ => i+a) ↑R :=
      fun _ _ _ _ e => Nat.add_right_cancel e
    have sub : R.image (fun i => i+a) ⊆ range (d+1) := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      have := mem_range.mp hi
      exact mem_range.mpr (by omega)
    rw [← sum_image (f := c) inj]
    exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans cost
  let v (i : ℕ) := c i + c (i+L) + c (i+2*L)
  have total : ∑ i ∈ R, v i ≤ 3*(d*D) := by
    have z := hshift 0 (by omega)
    simp only [Nat.add_zero] at z
    have l := hshift L (by omega)
    have t := hshift (2*L) le_rfl
    dsimp only [v]
    rw [sum_add_distrib,sum_add_distrib]
    omega
  let T := R.filter (fun i => v i ≤ 16*D)
  let W := R.filter (fun i => ¬ v i ≤ 16*D)
  have bound : 16 * W.card ≤ 3*d := by
    have h : W.card * (16*D+1) ≤ 3*(d*D) := by
      calc
        _ = ∑ _i ∈ W, (16*D+1) := by rw [sum_const,smul_eq_mul]
        _ ≤ ∑ i ∈ W, v i := by
          apply sum_le_sum
          intro i hi
          exact Nat.lt_of_not_ge (mem_filter.mp hi).2
        _ ≤ ∑ i ∈ R, v i :=
          sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.zero_le _)
        _ ≤ _ := total
    by_contra! bad
    have m := Nat.mul_le_mul_right D bad.le
    have w : 0 < W.card := by omega
    nlinarith only [h,m,w]
  have size : 2*((2*L)*N) < T.card := by
    have parts : T.card + W.card = d-2*L :=
      (card_filter_add_card_filter_not (s := R) (fun i => v i ≤ 16*D)).trans (card_range _)
    have l : L ≤ L*N := Nat.le_mul_of_pos_right _ hN
    have d' : 64*(L*N) ≤ d := by
      rw [show 64*(L*N) = 64*N*L by ring]
      exact hd
    rw [show 2*(2*L*N) = 4*(L*N) by ring]
    omega
  let narrow (U V : ℕ → Finset (Finset α)) (k : ℕ) :=
    (U k).card * (U k).card ≤ 16*D ∧ (V k).card ≤ 16*D
  let window (U V : ℕ → Finset (Finset α)) (s : ℕ) :=
    ∃ a b : ℕ, s ≤ a ∧ a+L ≤ b ∧ b ≤ s+2*L ∧ narrow U V a ∧ narrow U V b
  have side (i : ℕ) (hi : i ≤ d) (h : c i ≤ 16*D) :
      narrow A B i ∨ narrow B A i := by
    have pi := pos i hi
    have pa : 0 < (A i).card := Nat.pos_of_ne_zero (fun z => by simp [z] at pi)
    have pb : 0 < (B i).card := Nat.pos_of_ne_zero (fun z => by simp [z] at pi)
    change (A i).card * (B i).card ≤ 16*D at h
    rcases le_total (A i).card (B i).card with ab|ba
    · exact Or.inl ⟨(Nat.mul_le_mul_left _ ab).trans h, (Nat.le_mul_of_pos_left _ pa).trans h⟩
    · exact Or.inr ⟨(Nat.mul_le_mul_right _ ba).trans h, (Nat.le_mul_of_pos_right _ pb).trans h⟩
  have pair (s : ℕ) (hs : s ∈ T) : window A B s ∨ window B A s := by
    obtain ⟨mem,small⟩ := mem_filter.mp hs
    have endpt : s+2*L ≤ d := by have := mem_range.mp mem; omega
    change c s + c (s+L) + c (s+2*L) ≤ 16*D at small
    have p := side s (by omega) (by omega)
    have q := side (s+L) (by omega) (by omega)
    have r := side (s+2*L) endpt (by omega)
    rcases p with p|p <;> rcases q with q|q
    · exact Or.inl ⟨s,s+L,le_rfl,le_rfl,by omega,p,q⟩
    · rcases r with r|r
      · exact Or.inl ⟨s,s+2*L,le_rfl,by omega,le_rfl,p,r⟩
      · exact Or.inr ⟨s+L,s+2*L,by omega,by omega,le_rfl,q,r⟩
    · rcases r with r|r
      · exact Or.inl ⟨s+L,s+2*L,by omega,by omega,le_rfl,q,r⟩
      · exact Or.inr ⟨s,s+2*L,le_rfl,by omega,le_rfl,p,r⟩
    · exact Or.inr ⟨s,s+L,le_rfl,le_rfl,by omega,p,q⟩
  have many : ∃ U V, ((U=A ∧ V=B) ∨ (U=B ∧ V=A)) ∧
      (2*L)*N < (T.filter (window U V)).card := by
    by_cases h : (2*L)*N < (T.filter (window A B)).card
    · exact ⟨A,B,Or.inl ⟨rfl,rfl⟩,h⟩
    have sub : (T.filter (fun s => ¬ window A B s)) ⊆ T.filter (window B A) := by
      intro s hs
      obtain ⟨mem,no⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨mem,(pair s mem).resolve_left no⟩
    have parts := card_filter_add_card_filter_not (s := T) (window A B)
    have le := card_le_card sub
    exact ⟨B,A,Or.inr ⟨rfl,rfl⟩,by omega⟩
  obtain ⟨U,V,uv,count⟩ := many
  let F := T.filter (window U V)
  have maps : ∀ i ∈ F, i % (2*L) ∈ range (2*L) :=
    fun i _ => mem_range.mpr (Nat.mod_lt _ (by omega))
  obtain ⟨r,_,hr⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun i : ℕ => i % (2*L)) (n := N) maps (by rw [card_range]; exact count)
  let H := F.filter (fun i => i % (2*L) = r)
  have hn : N ≤ H.card := hr.le
  let g := H.orderEmbOfCardLe hn
  have mem (i : Fin N) : g i ∈ H := H.orderEmbOfCardLe_mem hn i
  have separated (i j : Fin N) (ij : i < j) : g i + 2*L ≤ g j := by
    have first := (mem_filter.mp (mem i)).2
    have second := (mem_filter.mp (mem j)).2
    have lt : g i < g j := g.strictMono ij
    have u := Nat.mod_add_div (g i) (2*L)
    have w := Nat.mod_add_div (g j) (2*L)
    have qr : g i / (2*L) + 1 ≤ g j / (2*L) := by
      by_contra! h
      have z := Nat.mul_le_mul_left (2*L) (show g j / (2*L) ≤ g i / (2*L) by omega)
      omega
    have z := Nat.mul_le_mul_left (2*L) qr
    rw [mul_add,mul_one] at z
    omega
  have good (i : Fin N) : window U V (g i) :=
    (mem_filter.mp (mem_filter.mp (mem i)).1).2
  unfold window at good
  choose a b h using good
  refine ⟨a,b,?_,?_,U,V,uv,?_⟩
  · intro i
    obtain ⟨lo,mid,hi,_⟩ := h i
    have m : g i ∈ T := (mem_filter.mp (mem_filter.mp (mem i)).1).1
    have idx : g i < d - 2*L := mem_range.mp (mem_filter.mp m).1
    omega
  · intro i j ij
    exact (h i).2.2.1.trans ((separated i j ij).trans (h j).1)
  · intro i k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact (h i).2.2.2.1
    · exact (h i).2.2.2.2
