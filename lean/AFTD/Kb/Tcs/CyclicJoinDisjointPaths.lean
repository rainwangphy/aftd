import AFTD.Prelude

/-!
# cyclic_join_disjoint_paths

Topic: graphs   Node: 5b3f1da4120c

Provenance: helper lemma. OP-4398, assembly of paths with prescribed opposite endpoints for extension fields.

Suppose m positive pairs of word and line sequences each have a positive specified size. Each side is injective across all sequences. At each index the word has relation E to its line, as does the next word, with the first word of the next sequence used at the end and cyclic indexing. Then there is one cyclic sequence with these properties of size the sum of the sizes.
-/

theorem cyclic_join_disjoint_paths {W : Type*} (E : W → W → Prop) (m : ℕ) (hm : 0 < m)
    (k : ℕ → ℕ) (hk : ∀ i < m, 0 < k i) (x y : ℕ → ℕ → W)
    (hx : ∀ i < m, ∀ j < m, ∀ a < k i, ∀ b < k j, x i a = x j b → i = j ∧ a = b)
    (hy : ∀ i < m, ∀ j < m, ∀ a < k i, ∀ b < k j, y i a = y j b → i = j ∧ a = b)
    (inside : ∀ i < m, ∀ a < k i, E (x i a) (y i a))
    (step : ∀ i < m, ∀ a, a+1 < k i → E (x i (a+1)) (y i a))
    (link : ∀ i < m, E (x ((i+1)%m) 0) (y i (k i-1))) :
    let L := ∑ i ∈ Finset.range m, k i
    ∃ X Y : ℕ → W, X L = X 0 ∧ Set.InjOn X (Set.Iio L) ∧ Set.InjOn Y (Set.Iio L) ∧
      ∀ i < L, E (X i) (Y i) ∧ E (X (i+1)) (Y i) := by
  classical
  intro L
  let off (i : ℕ) := ∑ j ∈ Finset.range i, k j
  have oz : off 0 = 0 := by simp [off]
  have om : off m = L := rfl
  have os (i : ℕ) : off (i+1) = off i + k i := Finset.sum_range_succ _ _
  have mono : Monotone off := by
    apply monotone_nat_of_le_succ
    intro i
    rw [os]
    exact Nat.le_add_right _ _
  have bound (i j : ℕ) (hij : i < j) : off i + k i ≤ off j :=
    (os i).symm.trans_le (mono (show i+1 ≤ j from hij))
  have cover (n r : ℕ) (h : n < off r) : ∃ i < r, ∃ a < k i, off i + a = n := by
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases e : n < off r
      · obtain ⟨i,hi,a,ha,he⟩ := ih e
        exact ⟨i,by omega,a,ha,he⟩
      · rw [os] at h
        exact ⟨r,by omega,n-off r,by omega,by omega⟩
  have uniq (i j a b : ℕ) (ha : a < k i) (hb : b < k j) (e : off i+a = off j+b) :
      (i,a) = (j,b) := by
    rcases lt_trichotomy i j with lt | eq | gt
    · have := bound i j lt
      omega
    · subst j
      exact Prod.ext rfl (Nat.add_left_cancel e)
    · have := bound j i gt
      omega
  have idx (n : ℕ) : ∃ z : ℕ × ℕ, z.1 < m ∧ z.2 < k z.1 ∧
      off z.1 + z.2 = if n < L then n else 0 := by
    by_cases hn : n < L
    · obtain ⟨i,hi,a,ha,he⟩ := cover n m hn
      exact ⟨(i,a),hi,ha,he.trans (if_pos hn).symm⟩
    · exact ⟨(0,0),hm,hk 0 hm,by simp [hn,oz]⟩
  choose pos hpos using idx
  have coord (n : ℕ) (hn : n < L) : off (pos n).1 + (pos n).2 = n :=
    (hpos n).2.2.trans (if_pos hn)
  have whereAt (i : ℕ) (hi : i < m) (a : ℕ) (ha : a < k i) :
      pos (off i + a) = (i,a) := by
    have lt : off i + a < L := (Nat.add_lt_add_left ha _).trans_le ((bound i m hi).trans_eq om)
    exact uniq _ _ _ _ (hpos (off i+a)).2.1 ha (coord _ lt)
  have last : pos L = (0,0) := by
    apply uniq _ _ _ _ (hpos L).2.1 (hk 0 hm)
    rw [(hpos L).2.2, if_neg (lt_irrefl L), oz, zero_add]
  let f (z : ℕ → ℕ → W) (n : ℕ) := z (pos n).1 (pos n).2
  have readAt (z : ℕ → ℕ → W) (i : ℕ) (hi : i < m) (a : ℕ) (ha : a < k i) :
      f z (off i+a) = z i a := by
    simp only [f, whereAt i hi a ha]
  have inj (z : ℕ → ℕ → W)
      (hz : ∀ i < m, ∀ j < m, ∀ a < k i, ∀ b < k j, z i a = z j b → i = j ∧ a = b) :
      Set.InjOn (f z) (Set.Iio L) := by
    intro r hr s hs e
    obtain ⟨hi,ha⟩ := hz _ (hpos r).1 _ (hpos s).1 _ (hpos r).2.1 _ (hpos s).2.1 e
    have h := coord r hr
    rw [hi,ha,coord s hs] at h
    exact h.symm
  refine ⟨f x, f y, ?_, inj x hx, inj y hy, ?_⟩
  · have first : pos 0 = (0,0) := by simpa only [oz,zero_add] using whereAt 0 hm 0 (hk 0 hm)
    simp only [f,last,first]
  · intro n hn
    obtain ⟨i,hi,a,ha,rfl⟩ := cover n m hn
    rw [readAt x i hi a ha, readAt y i hi a ha]
    refine ⟨inside i hi a ha, ?_⟩
    by_cases h : a+1 < k i
    · rw [Nat.add_assoc, readAt x i hi (a+1) h]
      exact step i hi a h
    · have seam : off i+a+1 = off (i+1) := by rw [os]; omega
      have e := link i hi
      rw [show k i-1 = a by omega] at e
      rw [seam]
      by_cases j : i+1 < m
      · rw [Nat.mod_eq_of_lt j] at e
        have h0 : f x (off (i+1)) = x (i+1) 0 := by
          simpa only [Nat.add_zero] using readAt x (i+1) j 0 (hk _ j)
        rwa [h0]
      · have he : i+1 = m := by omega
        rw [he, Nat.mod_self] at e
        rw [he,om]
        simpa only [f,last] using e
