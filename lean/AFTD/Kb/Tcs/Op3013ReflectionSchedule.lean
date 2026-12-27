import AFTD.Prelude

/-!
# op_3013_reflection_schedule

Topic: automata   Node: 8955e9b10079

Provenance: helper lemma. Helper for OP-3013. The first midpoint tree failed on a cyclic pattern in experiment 81803. The modular construction in 81813 uses reflection about residues reached by the binary digits of D.

For each positive modulus D and residue v<D one can preselect at most the binary digit count of D pairs of a center and radius. For every natural-valued coloring with different colors at v and zero, one pair has center below D, positive radius at most half D, and both neighbors at that cyclic distance colored differently from the center.
-/

namespace GateWidth

private def phaseSeparated (D : ℕ) (f : ℕ → ℕ) (u : ℕ × ℕ) : Prop :=
  u.1 < D ∧ 0 < u.2 ∧ 2*u.2 ≤ D ∧
    f u.1 ≠ f ((u.1+u.2)%D) ∧ f u.1 ≠ f ((u.1+D-u.2)%D)

/-- Write a reflection about y using the shorter of the two circular distances. -/
private lemma phase_radius (D y a b : ℕ) (hy : y < D) (ha : a < D) (hb : b < D)
    (h : a+b ≡ y+y [MOD D]) :
    ∃ z : ℕ, ∀ f : ℕ → ℕ, f y ≠ f a → f y ≠ f b → phaseSeparated D f (y,z) := by
  let e := if y ≤ a then a-y else a+D-y
  have he : e < D := by unfold e; split <;> omega
  have hp : y+e ≡ a [MOD D] := by
    unfold e
    split
    · unfold Nat.ModEq
      rw [show y + (a-y) = a by omega]
    · unfold Nat.ModEq
      rw [show y + (a+D-y) = a+D by omega, Nat.add_mod_right]
  have hm : y+D-e ≡ b [MOD D] := by
    apply hp.add_left_cancel
    rw [show y+e+(y+D-e) = y+y+D by omega]
    have hh : y+y+D ≡ y+y [MOD D] := Nat.add_mod_right _ _
    exact hh.trans h.symm
  unfold Nat.ModEq at hp hm
  rw [Nat.mod_eq_of_lt ha] at hp
  rw [Nat.mod_eq_of_lt hb] at hm
  by_cases hs : 2*e ≤ D
  · refine ⟨e, ?_⟩
    intro f hya hyb
    have hpos : 0 < e := by
      by_contra! hz
      rw [show e = 0 by omega, Nat.add_zero, Nat.mod_eq_of_lt hy] at hp
      exact hya (congrArg f hp)
    change y < D ∧ 0 < e ∧ 2*e ≤ D ∧
      f y ≠ f ((y+e)%D) ∧ f y ≠ f ((y+D-e)%D)
    rw [hp, hm]
    exact ⟨hy, hpos, hs, hya, hyb⟩
  · refine ⟨D-e, ?_⟩
    intro f hya hyb
    have ep : (y+(D-e))%D = b := by rw [show y+(D-e) = y+D-e by omega, hm]
    have em : (y+D-(D-e))%D = a := by rw [show y+D-(D-e) = y+e by omega, hp]
    change y < D ∧ 0 < D-e ∧ 2*(D-e) ≤ D ∧
      f y ≠ f ((y+(D-e))%D) ∧ f y ≠ f ((y+D-(D-e))%D)
    rw [ep, em]
    exact ⟨hy, by omega, by omega, hyb, hya⟩

/-- Build the multiplier i from its binary digits. If the color at its half
differs from the common color of 0 and −v, reflecting across that half
either separates a triple or preserves the color at the new multiplier. -/
private lemma phase_schedule_aux (D v : ℕ) (hd : 0 < D) (hv : v < D)
    (hp : 0 < v) (i : ℕ) (hi : 0 < i) :
    ∃ P : Finset (ℕ × ℕ), P.card ≤ Nat.log 2 i ∧
      ∀ f : ℕ → ℕ, f v ≠ f 0 → f (D-v) = f 0 →
        (∃ p ∈ P, phaseSeparated D f p) ∨ f ((i*v)%D) = f v := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi1 : i = 1
    · subst i
      refine ⟨∅, by simp, ?_⟩
      intro f _ _
      exact Or.inr (by rw [one_mul, Nat.mod_eq_of_lt hv])
    let j := i/2
    have hj : j < i := by unfold j; omega
    have hj0 : 0 < j := by unfold j; omega
    obtain ⟨P, hc, hind⟩ := ih j hj hj0
    let y := (j*v)%D
    let a := if i = j+j then 0 else D-v
    let b := (i*v)%D
    have ha : a < D := by unfold a; split <;> omega
    have hh : a + i*v ≡ j*v + j*v [MOD D] := by
      by_cases hev : i = j+j
      · have hmul : i*v = j*v + j*v := by
          calc
            i*v = (j+j)*v := congrArg (fun t : ℕ => t*v) hev
            _ = _ := Nat.add_mul _ _ _
        unfold Nat.ModEq
        rw [show a = 0 from if_pos hev, zero_add, hmul]
      · have ho : i = j+j+1 := by unfold j at hev ⊢; omega
        have hmul : i*v = j*v + j*v + v := by
          calc
            i*v = (j+j+1)*v := congrArg (fun t : ℕ => t*v) ho
            _ = _ := by ring
        unfold Nat.ModEq
        rw [show a = D-v from if_neg hev, hmul,
          show D-v+(j*v+j*v+v) = j*v+j*v+D by omega, Nat.add_mod_right]
    have hy : y ≡ j*v [MOD D] := Nat.mod_modEq _ _
    have hb : b ≡ i*v [MOD D] := Nat.mod_modEq _ _
    have hmod : a+b ≡ y+y [MOD D] :=
      (hb.add_left a).trans (hh.trans (hy.add hy).symm)
    obtain ⟨z, hz⟩ := phase_radius D y a b (Nat.mod_lt _ hd) ha (Nat.mod_lt _ hd) hmod
    refine ⟨insert (y,z) P, ?_, ?_⟩
    · rw [Nat.log_of_one_lt_of_le Nat.one_lt_two (show 2 ≤ i by omega)]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hc 1)
    · intro f hdiff hneg
      rcases hind f hdiff hneg with ⟨p, hmem, hsep⟩ | hcol
      · exact Or.inl ⟨p, Finset.mem_insert_of_mem hmem, hsep⟩
      have hya : f a = f 0 := by
        unfold a
        split
        · rfl
        · exact hneg
      have hyv : f y = f v := hcol
      by_cases hbv : f b = f v
      · exact Or.inr hbv
      have hne : f y ≠ f a := by rw [hyv, hya]; exact hdiff
      have hne' : f y ≠ f b := by rw [hyv]; exact Ne.symm hbv
      exact Or.inl ⟨(y,z), Finset.mem_insert_self _ _, hz f hne hne'⟩

end GateWidth

theorem op_3013_reflection_schedule (D v : ℕ) (hd : 0 < D) (hv : v < D) :
    ∃ E : Finset (ℕ × ℕ), E.card ≤ Nat.log 2 D + 1 ∧
      ∀ f : ℕ → ℕ, f v ≠ f 0 →
        ∃ u ∈ E, u.1 < D ∧ 0 < u.2 ∧ 2*u.2 ≤ D ∧
          f u.1 ≠ f ((u.1+u.2)%D) ∧ f u.1 ≠ f ((u.1+D-u.2)%D) := by
  by_cases hv0 : v = 0
  · subst v
    exact ⟨∅, by simp, fun f h => (h rfl).elim⟩
  have hp : 0 < v := by omega
  have hm : v+(D-v) ≡ 0+0 [MOD D] := by
    unfold Nat.ModEq
    rw [show v+(D-v) = D by omega]
    simp
  obtain ⟨z, hz⟩ := GateWidth.phase_radius D 0 v (D-v) hd hv (by omega) hm
  obtain ⟨P, hc, hind⟩ := GateWidth.phase_schedule_aux D v hd hv hp D hd
  refine ⟨insert (0,z) P, (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hc 1), ?_⟩
  intro f hdiff
  by_cases he : f (D-v) = f 0
  · rcases hind f hdiff he with ⟨p, hmem, hsep⟩ | hcol
    · exact ⟨p, Finset.mem_insert_of_mem hmem, hsep⟩
    · rw [Nat.mul_mod_right] at hcol
      exact (hdiff hcol.symm).elim
  · exact ⟨(0,z), Finset.mem_insert_self _ _, hz f (Ne.symm hdiff) (Ne.symm he)⟩
