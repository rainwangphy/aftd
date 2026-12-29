import AFTD.Prelude

/-!
# parallel_double_switch_orbit

Topic: graphs   Node: c4f270915371

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1. The final two translates in the prime-field boundary lift.

Let a permutation preserve the fibres of a map into a field of odd prime order and act transitively on each fibre. Given two disjoint lists u,v of marked points indexed by field elements, u at its own index and v one fibre ahead, simultaneously replace the images in each list by the original images of their successors. The resulting function has one orbit, in the sense that every point can be reached from every point by a nonnegative number of iterations.
-/

open Function

theorem parallel_double_switch_orbit {F V : Type*} [Field F] [Fintype F] [Finite V]
    (p : ℕ) [CharP F p] (hp : p.Prime) (ho : Odd p) (hq : Fintype.card F = p)
    (σ : Equiv.Perm V) (π : V → F)
    (hs : ∀ x, π (σ x) = π x)
    (hc : ∀ x y, π x = π y → ∃ k : ℕ, σ^[k] x = y)
    (u v : F → V) (hu : ∀ i, π (u i) = i) (hv : ∀ i, π (v i) = i+1)
    (hd : ∀ i j, u i ≠ v j)
    (τ : V → V) (htu : ∀ i, τ (u i) = σ (u (i+1)))
    (htv : ∀ i, τ (v i) = σ (v (i+1)))
    (ht : ∀ x, (∀ i, x ≠ u i) → (∀ i, x ≠ v i) → τ x = σ x) :
    ∀ x y, ∃ k : ℕ, τ^[k] x = y := by
  classical
  intro x
  let P := fun y => ∃ k : ℕ, τ^[k] x = y
  have step {y} (h : P y) : P (τ y) := by
    obtain ⟨k,rfl⟩ := h
    exact ⟨k+1,iterate_succ_apply' _ _ _⟩
  have carry {i : F} {a b : V} (ha : a = u i ∨ a = v (i-1))
      (hb : b = u i ∨ b = v (i-1)) (hab : a ≠ b) (h : P (σ a)) : P b := by
    have alt {y} (hy : π y = i) (hya : y ≠ a) (hyb : y ≠ b) : τ y = σ y := by
      apply ht
      · rintro j rfl
        rw [hu] at hy
        subst j
        rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> contradiction
      · rintro j rfl
        rw [hv] at hy
        have hj : j = i-1 := by linear_combination hy
        subst j
        rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> contradiction
    have hit (k : ℕ) (y : V) (hy : π y = i) (hpy : P y) (e : σ^[k] y = b) : P b := by
      induction k generalizing y with
      | zero => exact e ▸ hpy
      | succ k ih =>
        by_cases ey : y=b
        · rwa [← ey]
        rw [iterate_succ_apply] at e
        refine ih (σ y) ((hs y).trans hy) ?_ e
        by_cases ez : y=a
        · rwa [ez]
        · rw [← alt hy ez ey]
          exact step hpy
    have pa : π (σ a) = i := by rw [hs]; rcases ha with rfl|rfl <;> simp [hu,hv]
    have pb : π b = i := by rcases hb with rfl|rfl <;> simp [hu,hv]
    obtain ⟨k,hk⟩ := hc (σ a) b (pa.trans pb.symm)
    exact hit k _ pa h hk
  have uv (i : F) (h : P (u i)) : P (v i) := by
    have hh := step h
    rw [htu] at hh
    exact carry (i:=i+1) (.inl rfl) (.inr (by simp)) (hd _ _) hh
  have vu (i : F) (h : P (v i)) : P (u (i+1+1)) := by
    have hh := step h
    rw [htv] at hh
    exact carry (i:=i+1+1) (.inr (by simp)) (.inl rfl) (Ne.symm (hd _ _)) hh
  have seed : ∃ i : F, P (u i) := by
    have hit (k : ℕ) (z : V) (hz : P z) (e : σ^[k] z = u (π x)) : ∃ i, P (u i) := by
      induction k generalizing z with
      | zero => change z = u (π x) at e; exact ⟨π x,e ▸ hz⟩
      | succ k ih =>
        by_cases hu' : ∃ i, z = u i
        · obtain ⟨i,rfl⟩ := hu'
          exact ⟨i,hz⟩
        by_cases hv' : ∃ i, z = v i
        · obtain ⟨i,rfl⟩ := hv'
          exact ⟨_,vu i hz⟩
        push Not at hu' hv'
        rw [iterate_succ_apply] at e
        exact ih _ (by rw [← ht _ hu' hv']; exact step hz) e
    obtain ⟨k,hk⟩ := hc x (u (π x)) (hu _).symm
    exact hit k _ ⟨0,rfl⟩ hk
  obtain ⟨i,hi⟩ := seed
  have htwo : (2 : F) ≠ 0 := by
    have hp3 : 2 < p := by have := hp.two_le; obtain ⟨j,hj⟩ := ho; omega
    have he : (↑(2:ℕ) : F) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff F p]
      exact fun hdv => (not_le.mpr hp3) (Nat.le_of_dvd (by decide) hdv)
    simpa using he
  have pu (j : F) : P (u j) := by
    let f := fun l : Fin p => i + (l.val : F)*2
    have hin : Injective f := by
      intro l m he
      exact Fin.ext (CharP.natCast_injOn_Iio F p l.isLt m.isLt
        (mul_right_cancel₀ htwo (add_left_cancel he)))
    obtain ⟨l,hl⟩ := (Fintype.bijective_iff_injective_and_card f).2
      ⟨hin,by simp [hq]⟩ |>.surjective j
    have every (k : ℕ) : P (u (i + (k:F)*2)) := by
      induction k with
      | zero => simpa using hi
      | succ k ih =>
        rw [show i+((k+1:ℕ):F)*2 = i+(k:F)*2+1+1 by push_cast; ring]
        exact vu _ (uv _ ih)
    rw [← hl]
    exact every _
  have closed (z : V) (hz : P z) : P (σ z) := by
    by_cases h1 : ∃ i, z = u i
    · obtain ⟨j,rfl⟩ := h1
      simpa [htu] using step (pu (j-1))
    by_cases h2 : ∃ i, z = v i
    · obtain ⟨j,rfl⟩ := h2
      simpa [htv] using step (uv (j-1) (pu _))
    push Not at h1 h2
    rw [← ht _ h1 h2]
    exact step hz
  intro y
  obtain ⟨k,hk⟩ := hc (u (π y)) y (hu _)
  have all (l : ℕ) : P (σ^[l] (u (π y))) := by
    induction l with
    | zero => exact pu _
    | succ l ih => rw [iterate_succ_apply']; exact closed _ ih
  exact hk ▸ all k
