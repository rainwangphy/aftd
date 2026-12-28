import AFTD.Prelude

/-!
# subsidy_two_token_selection

Topic: fair_division   Node: 7ea5c98a7754

Provenance: helper lemma. OP-4525, IN-3117. Directed distance selection for subsidy_two_token_extension. See experiments 85094, 85099 and 85101.

Let n≥2 and let d be a nonnegative real function on ordered pairs of vertices in Bool × Fin n, satisfying the triangle inequality. Its dependence on the first vertex is through the position in Fin n alone. Let δ(Y) be the minimum over X of d(X,Y). There are two vertices X,Y of different colors and different positions such that neither orientation (A,B) of this pair has both d(A,B)<d(A,A)−δ(A) and d(B,A)>d(B,B)+δ(A).
-/

set_option maxHeartbeats 1000000

theorem subsidy_two_token_selection {n : ℕ} (hn : 2 ≤ n)
    (d : (Bool × Fin n) → (Bool × Fin n) → ℝ)
    (hbase : ∀ X Y Z, X.2 = Y.2 → d X Z = d Y Z)
    (hnn : ∀ X Y, 0 ≤ d X Y) (htri : ∀ X Y Z, d X Z ≤ d X Y + d Y Z)
    (δ : (Bool × Fin n) → ℝ)
    (hmin : ∀ Y, (∀ X, δ Y ≤ d X Y) ∧ ∃ X, δ Y = d X Y) :
    ∃ X Y, X.1 ≠ Y.1 ∧ X.2 ≠ Y.2 ∧
      ¬ (d X Y < d X X - δ X ∧ d Y X > d Y Y + δ X) ∧
      ¬ (d Y X < d Y Y - δ Y ∧ d X Y > d X X + δ Y) := by
  classical
  by_contra bad
  let E := fun X Y : Bool × Fin n =>
    d X Y < d X X - δ X ∧ d Y X > d Y Y + δ X
  have orient (X Y : Bool × Fin n) (hc : X.1 ≠ Y.1) (hi : X.2 ≠ Y.2) :
      E X Y ∨ E Y X := by
    by_cases hx : E X Y
    · exact Or.inl hx
    exact Or.inr (by by_contra hy; exact bad ⟨X,Y,hc,hi,hx,hy⟩)
  have dp (X : Bool × Fin n) : 0 ≤ δ X := by
    obtain ⟨Z,hZ⟩ := (hmin X).2
    rw [hZ]
    exact hnn Z X
  have act {X Y : Bool × Fin n} (h : E X Y) : δ X < d X X := by
    linarith only [h.1, hnn X Y]
  let A := Finset.univ.filter (fun X : Bool × Fin n => δ X < d X X)
  have ha : A.Nonempty := by
    let X : Bool × Fin n := (false,⟨0,by omega⟩)
    let Y : Bool × Fin n := (true,⟨1,by omega⟩)
    have hxy : X.2 ≠ Y.2 := fun h => by
      have he : (0 : ℕ) = 1 := congrArg Fin.val h
      omega
    rcases orient X Y (by simp [X,Y]) hxy with h|h
    · exact ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _,act h⟩⟩
    · exact ⟨Y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,act h⟩⟩
  have parent (Y : Bool × Fin n) (hY : Y ∈ A) :
      ∃ X ∈ A, X.1 ≠ Y.1 ∧ E X Y ∧ d X Y = δ Y := by
    have hy : δ Y < d Y Y := (Finset.mem_filter.mp hY).2
    obtain ⟨Z,hZ⟩ := (hmin Y).2
    let X : Bool × Fin n := (!Y.1,Z.2)
    have hc : X.1 ≠ Y.1 := by simp [X]
    have hx : d X Y = δ Y := (hbase X Z Y rfl).trans hZ.symm
    have hi : X.2 ≠ Y.2 := by
      intro h
      exact hy.ne (hx.symm.trans (hbase X Y Y h))
    rcases orient X Y hc hi with h|h
    · exact ⟨X,Finset.mem_filter.mpr ⟨Finset.mem_univ _,act h⟩,hc,h,hx⟩
    · exfalso
      linarith only [hx, h.2, hnn X X]
  let lower := fun X : Bool × Fin n => Finset.univ.filter (fun Z => δ Z < δ X)
  let B := Fintype.card (Bool × Fin n) + 1
  let w := fun X => B ^ (lower X).card
  have hw (X : Bool × Fin n) : (∑ Z ∈ lower X, w Z) < w X := by
    have hB : 0 < B := Nat.succ_pos _
    have ww : 0 < w X := pow_pos hB _
    have hs (Z : Bool × Fin n) (hZ : Z ∈ lower X) : B * w Z ≤ w X := by
      have hz : δ Z < δ X := (Finset.mem_filter.mp hZ).2
      have hsub : lower Z ⊆ lower X := by
        intro T hT
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_trans (Finset.mem_filter.mp hT).2 hz⟩
      have hss : lower Z ⊂ lower X :=
        (Finset.ssubset_iff_of_subset hsub).mpr
          ⟨Z,hZ,fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
      have hc : (lower Z).card + 1 ≤ (lower X).card := Finset.card_lt_card hss
      change B * B ^ (lower Z).card ≤ B ^ (lower X).card
      rw [mul_comm, ← pow_succ]
      exact Nat.pow_le_pow_right hB hc
    have hc : (lower X).card < B := Nat.lt_succ_of_le (Finset.card_le_univ _)
    have ht : B * (∑ Z ∈ lower X, w Z) < B * w X := by
      calc
        _ = ∑ Z ∈ lower X, B * w Z := Finset.mul_sum _ _ _
        _ ≤ ∑ _Z ∈ lower X, w X := Finset.sum_le_sum hs
        _ = (lower X).card * w X := by simp
        _ < B * w X := Nat.mul_lt_mul_of_pos_right hc ww
    exact Nat.lt_of_mul_lt_mul_left ht
  let I := fun Y : Bool × Fin n =>
    Finset.univ.filter (fun Z : Bool × Fin n => Z.1 ≠ Y.1 ∧ E Z Y)
  obtain ⟨Y,hY,hopt⟩ := Finset.exists_min_image A (fun T => ∑ Z ∈ I T, w Z) ha
  obtain ⟨X,hX,hxy,exy,dxy⟩ := parent Y hY
  obtain ⟨W,hW,hwx,ewx,dwx⟩ := parent X hX
  have sub : I W \ I Y ⊆ lower X := by
    intro Z hz
    obtain ⟨hzw,hzy⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨czw,ezw⟩ := (Finset.mem_filter.mp hzw).2
    have cwy : W.1 = Y.1 := by
      revert hwx hxy
      cases W.1 <;> cases X.1 <;> cases Y.1 <;> simp
    have czy : Z.1 ≠ Y.1 := cwy ▸ czw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    by_contra! he
    apply hzy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,czy,?_⟩
    have dzx : d Z X < d Z Z - δ Z + δ X := by
      linarith only [htri Z W X, ezw.1, dwx]
    by_cases hi : Z.2 = Y.2
    · have dt := hbase Z Y X hi
      have dz := hbase Z Y Y hi
      have dy := hbase Z Y Z hi
      constructor <;> linarith only [dt,dz,dy,dzx,exy.2]
    rcases orient Z Y czy hi with h|h
    · exact h
    · exfalso
      linarith only [htri Z X Y,dzx,he,dxy,h.2]
  have xny : X ∈ I Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxy,exy⟩
  have xnw : X ∉ I W := by
    intro h
    have e : E X W := (Finset.mem_filter.mp h).2.2
    linarith only [e.1,ewx.2,dp X,dp W]
  have hu : insert X (I W ∩ I Y) ⊆ I Y :=
    Finset.insert_subset xny Finset.inter_subset_right
  have hne : X ∉ I W ∩ I Y := fun h => xnw (Finset.mem_inter.mp h).1
  have h1 := Finset.sum_le_sum_of_subset (f := w) hu
  rw [Finset.sum_insert hne] at h1
  have h2 := (Finset.sum_le_sum_of_subset (f := w) sub).trans_lt (hw X)
  have h3 := Finset.sum_inter_add_sum_sdiff (I W) (I Y) w
  have h4 : (∑ Z ∈ I Y, w Z) ≤ ∑ Z ∈ I W, w Z := hopt W hW
  omega
