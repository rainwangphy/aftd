import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PositionCoeffSum
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# position_coeff_sum_le

Topic: equilibria   Node: 0fbb1911a0fc

Provenance: formalization of a published result. Source: scout/2612-13182-the-price-of-anarchy-in-scheduling-games-under-mixed-spt-lp.md:345

For any natural numbers h, m, and q with 1 ≤ h, h ≤ m, and 1 ≤ q, the position-coefficient sums satisfy h * position_coeff_sum h q ≤ m * position_coeff_sum m q.
-/

lemma position_coeff_sum_le_fsum (r q : ℕ) : position_coeff_sum r q = ∑ s ∈ Finset.range q, (s + r) / r := by
  unfold position_coeff_sum
  rw [show Finset.Icc 1 q = Finset.Ico 1 (q + 1) from by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
  rw [Finset.sum_Ico_eq_sum_range]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [Finset.mem_range] at hx
  congr 1
  omega

lemma position_coeff_sum_le_term (r s : ℕ) (hr : 1 ≤ r) : r * ((s + r)/r) + s % r = s + r := by
  have hb : s % r < r := Nat.mod_lt _ hr
  have hsr : s % r + (s / r + 1) * r = s + r := by
    rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, Nat.mul_comm (s / r) r, Nat.add_comm (s % r), Nat.div_add_mod]
  have key : (s + r)/r = s / r + 1 := by
    rw [← hsr, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hb, Nat.zero_add]
  rw [key, Nat.mul_add, Nat.mul_one, Nat.add_right_comm, Nat.div_add_mod]

lemma position_coeff_sum_le_identity (r q : ℕ) (hr : 1 ≤ r) :
    r * position_coeff_sum r q + (∑ s ∈ Finset.range q, s % r)
      = q * (q - 1) / 2 + q * r := by
  rw [position_coeff_sum_le_fsum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [show (∑ s ∈ Finset.range q, (r * ((s + r) / r) + s % r))
        = ∑ s ∈ Finset.range q, (s + r) from by
        apply Finset.sum_congr rfl; intro s _; exact position_coeff_sum_le_term r s hr]
  rw [Finset.sum_add_distrib, Finset.sum_range_id]
  simp

lemma position_coeff_sum_le_cast_identity (r q : ℕ) (hr : 1 ≤ r) :
    ((r:ℕ):ℤ) * (position_coeff_sum r q : ℤ) + ∑ s ∈ Finset.range q, ((s % r : ℕ) : ℤ)
      = ((q * (q - 1) / 2 : ℕ) : ℤ) + (q:ℤ) * ((r:ℕ):ℤ) := by
  have h := position_coeff_sum_le_identity r q hr
  have h' : ((r * position_coeff_sum r q + ∑ s ∈ Finset.range q, s % r : ℕ) : ℤ)
      = ((q * (q - 1) / 2 + q * r : ℕ) : ℤ) := by rw [h]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_add, Nat.cast_mul] at h'
  exact h'

lemma position_coeff_sum_le_distinct_sum (S : Finset ℕ) :
    (S.card : ℤ) * (S.card - 1) ≤ 2 * (S.sum (fun x => (x:ℤ))) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have ha_notin : a ∉ s := by intro h; exact absurd (ha a h) (lt_irrefl a)
    rw [Finset.card_insert_of_notMem ha_notin, Finset.sum_insert ha_notin]
    push_cast
    have hcard : (s.card : ℤ) ≤ (a:ℤ) := by
      have hsub : s ⊆ Finset.range a := by intro x hx; simp only [Finset.mem_range]; exact ha x hx
      have h := Finset.card_le_card hsub
      rw [Finset.card_range] at h
      exact_mod_cast h
    nlinarith [ih]

def position_coeff_sum_le_pG (r s : ℕ) : ℤ := ((s % (r+1) : ℕ):ℤ) - ((s % r : ℕ):ℤ) - 1

lemma position_coeff_sum_le_pG_shift (r k s : ℕ) (hs : s < r+1) :
    position_coeff_sum_le_pG r (s + k*(r+1)) = (s:ℤ) - (((k+s)%r:ℕ):ℤ) - 1 := by
  unfold position_coeff_sum_le_pG
  have h1 : (s + k*(r+1)) % (r+1) = s := by
    rw [Nat.mul_comm k (r+1), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
  have h2 : (s + k*(r+1)) % r = (k+s) % r := by
    have hh : s + k*(r+1) = (k+s) + k*r := by ring
    rw [hh, Nat.mul_comm k r, Nat.add_mul_mod_self_left]
  rw [h1, h2]

lemma position_coeff_sum_le_residue_sum (r i B : ℕ) (hr : 1 ≤ r) (hB : B ≤ r) :
    (∑ j ∈ Finset.range B, (j:ℤ)) ≤ ∑ j ∈ Finset.range B, (((i+j)%r : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos B with hB0 | hBpos
  · subst hB0; simp
  set g : ℕ → ℕ := fun j => (i+j)%r with hg
  have hinj : Set.InjOn g (↑(Finset.range B) : Set ℕ) := by
    intro j1 hj1 j2 hj2 heq
    simp only [Finset.coe_range, Set.mem_Iio] at hj1 hj2
    have hj1r : j1 < r := lt_of_lt_of_le hj1 hB
    have hj2r : j2 < r := lt_of_lt_of_le hj2 hB
    have h1 : (i + j1) ≡ (i + j2) [MOD r] := heq
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' i h1) hj1r hj2r
  have hcard : (Finset.image g (Finset.range B)).card = B := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsum : (Finset.image g (Finset.range B)).sum (fun x => (x:ℤ))
      = ∑ j ∈ Finset.range B, (g j : ℤ) := by
    rw [Finset.sum_image hinj]
  have hkey := position_coeff_sum_le_distinct_sum (Finset.image g (Finset.range B))
  rw [hcard, hsum] at hkey
  have h2 : (∑ j ∈ Finset.range B, (j:ℤ)) * 2 = (B:ℤ)*((B:ℤ)-1) := by
    have hc := congrArg (fun n:ℕ => (n:ℤ)) (Finset.sum_range_id_mul_two B)
    push_cast at hc
    rwa [Nat.cast_pred hBpos] at hc
  nlinarith [hkey, h2]

lemma position_coeff_sum_le_partial_block (r k B : ℕ) (hr : 1 ≤ r) (hB : B ≤ r) :
    (∑ s ∈ Finset.range B, ((s:ℤ) - (((k+s)%r : ℕ):ℤ) - 1)) ≤ 0 := by
  have hres := position_coeff_sum_le_residue_sum r k B hr hB
  have hsplit : (∑ s ∈ Finset.range B, ((s:ℤ) - (((k+s)%r : ℕ):ℤ) - 1))
      = (∑ s ∈ Finset.range B, (s:ℤ)) - (∑ s ∈ Finset.range B, (((k+s)%r : ℕ):ℤ)) - (B:ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    simp [Finset.sum_const, Finset.card_range]
  rw [hsplit]
  linarith [hres]

lemma position_coeff_sum_le_perm_sum (r k : ℕ) (hr : 1 ≤ r) :
    (∑ s ∈ Finset.range r, ((k+s)%r : ℕ)) = ∑ s ∈ Finset.range r, s := by
  have hinj : Set.InjOn (fun s => (k+s)%r) (↑(Finset.range r) : Set ℕ) := by
    intro s1 h1 s2 h2 heq
    simp only [Finset.coe_range, Set.mem_Iio] at h1 h2
    have hc : (k + s1) ≡ (k + s2) [MOD r] := heq
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' k hc) h1 h2
  have himg : Finset.image (fun s => (k+s)%r) (Finset.range r) = Finset.range r := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_range] at hs ⊢
      exact Nat.mod_lt _ hr
    · rw [Finset.card_image_of_injOn hinj]
  calc (∑ s ∈ Finset.range r, ((k+s)%r : ℕ))
      = (Finset.image (fun s => (k+s)%r) (Finset.range r)).sum (fun x => x) := by
        rw [Finset.sum_image hinj]
    _ = (Finset.range r).sum (fun x => x) := by rw [himg]

lemma position_coeff_sum_le_full_block (r k : ℕ) (hr : 1 ≤ r) :
    (∑ s ∈ Finset.range (r+1), ((s:ℤ) - (((k+s)%r : ℕ):ℤ) - 1)) ≤ 0 := by
  have hpermℕ := position_coeff_sum_le_perm_sum r k hr
  have hperm : (∑ s ∈ Finset.range r, (((k+s)%r : ℕ):ℤ)) = ∑ s ∈ Finset.range r, (s:ℤ) := by
    have h2 := congrArg (fun n : ℕ => (n:ℤ)) hpermℕ
    push_cast at h2
    exact h2
  rw [Finset.sum_range_succ]
  have hsplit : (∑ s ∈ Finset.range r, ((s:ℤ) - (((k+s)%r : ℕ):ℤ) - 1))
      = (∑ s ∈ Finset.range r, (s:ℤ)) - (∑ s ∈ Finset.range r, (((k+s)%r : ℕ):ℤ)) - (r:ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    simp [Finset.sum_const, Finset.card_range]
  rw [hsplit]
  linarith [hperm]

lemma position_coeff_sum_le_block (r : ℕ) (hr : 1 ≤ r) :
    ∀ A B : ℕ, B ≤ r →
      (∑ s ∈ Finset.range (A*(r+1) + B), position_coeff_sum_le_pG r s) ≤ 0 := by
  intro A
  induction A with
  | zero =>
    intro B hB
    rw [Nat.zero_mul, Nat.zero_add]
    have hcongr : (∑ s ∈ Finset.range B, position_coeff_sum_le_pG r s)
        = ∑ s ∈ Finset.range B, ((s:ℤ) - (((0+s)%r:ℕ):ℤ) - 1) := by
      apply Finset.sum_congr rfl
      intro s hs
      simp only [Finset.mem_range] at hs
      have hs' : s < r+1 := by omega
      have := position_coeff_sum_le_pG_shift r 0 s hs'
      simpa using this
    rw [hcongr]
    exact position_coeff_sum_le_partial_block r 0 B hr hB
  | succ A ih =>
    intro B hB
    rw [show (A+1)*(r+1) + B = A*(r+1) + ((r+1)+B) from by ring]
    rw [Finset.sum_range_add]
    rw [Finset.sum_range_add]
    have hfull_eq : (∑ s ∈ Finset.range (r+1), position_coeff_sum_le_pG r (A*(r+1) + s))
        = ∑ s ∈ Finset.range (r+1), ((s:ℤ) - (((A+s)%r : ℕ):ℤ) - 1) := by
      apply Finset.sum_congr rfl
      intro s hs
      simp only [Finset.mem_range] at hs
      rw [Nat.add_comm (A*(r+1)) s]
      exact position_coeff_sum_le_pG_shift r A s hs
    have hpartial_eq : (∑ s ∈ Finset.range B, position_coeff_sum_le_pG r (A*(r+1) + ((r+1)+s)))
        = ∑ s ∈ Finset.range B, ((s:ℤ) - (((A+1+s)%r : ℕ):ℤ) - 1) := by
      apply Finset.sum_congr rfl
      intro s hs
      simp only [Finset.mem_range] at hs
      have hs' : s < r+1 := by omega
      have harg : A*(r+1) + ((r+1)+s) = s + (A+1)*(r+1) := by ring
      rw [harg]
      exact position_coeff_sum_le_pG_shift r (A+1) s hs'
    rw [hfull_eq, hpartial_eq]
    have h1 : (∑ s ∈ Finset.range (A*(r+1)), position_coeff_sum_le_pG r s) ≤ 0 := by
      have := ih 0 (by omega); simpa using this
    have h2 := position_coeff_sum_le_full_block r A hr
    have h3 := position_coeff_sum_le_partial_block r (A+1) B hr hB
    linarith

lemma position_coeff_sum_le_step (r q : ℕ) (hr : 1 ≤ r) :
    ((r:ℕ):ℤ) * (position_coeff_sum r q : ℤ) ≤ ((r+1:ℕ):ℤ) * (position_coeff_sum (r+1) q : ℤ) := by
  have h1 := position_coeff_sum_le_cast_identity r q hr
  have h2 := position_coeff_sum_le_cast_identity (r+1) q (by omega)
  have hmod : q % (r+1) ≤ r := by have := Nat.mod_lt q (by omega : 0 < r+1); omega
  have hb := position_coeff_sum_le_block r hr (q / (r+1)) (q % (r+1)) hmod
  have hN : q / (r+1) * (r+1) + q % (r+1) = q := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod q (r+1)
  rw [hN] at hb
  have hb' : (∑ s ∈ Finset.range q, (((s % (r+1) : ℕ):ℤ))) - (∑ s ∈ Finset.range q, (((s % r : ℕ):ℤ))) - (q:ℤ) ≤ 0 := by
    have hsplit : (∑ s ∈ Finset.range q, position_coeff_sum_le_pG r s)
        = (∑ s ∈ Finset.range q, (((s % (r+1) : ℕ):ℤ))) - (∑ s ∈ Finset.range q, (((s % r : ℕ):ℤ))) - (q:ℤ) := by
      unfold position_coeff_sum_le_pG
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      simp [Finset.sum_const, Finset.card_range]
    rwa [hsplit] at hb
  have hq1 : (q:ℤ) * ((r+1:ℕ):ℤ) = (q:ℤ) * (r:ℤ) + (q:ℤ) := by push_cast; ring
  linarith [h1, h2, hb']

/-- Lemma 3 of arXiv:2612.13182: h * G_h(q) ≤ m * G_m(q) for 1 ≤ h ≤ m and 1 ≤ q. -/
theorem position_coeff_sum_le (h m q : ℕ) (hh : 1 ≤ h) (hhm : h ≤ m) (hq : 1 ≤ q) :
    h * position_coeff_sum h q ≤ m * position_coeff_sum m q := by
  have key : ∀ n : ℕ, h ≤ n → ((h:ℕ):ℤ) * (position_coeff_sum h q : ℤ)
      ≤ ((n:ℕ):ℤ) * (position_coeff_sum n q : ℤ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have hstep := position_coeff_sum_le_step n q (by omega)
      exact le_trans ih hstep
  have := key m hhm
  exact_mod_cast this
