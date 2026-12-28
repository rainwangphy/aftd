import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013LateMarkerReduction

/-!
# op_3013_fold_positions

Topic: automata   Node: 121f8e999b5e

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. IN-3245, experiments 87672 and 87684, three timer construction for op_3013_late_marker_cover.

Folding the first 3t phases into three alternating branches gives a bijective position map on 3m slots with adjacent layouts differing by at most 20 slots per label. The induced phase maps have controlled cyclic distances during that displacement. At the full fold each third of the input phases selects the hot slot in exactly one of three variants.
-/

/-!
# Positions in the three-lane fold

In the intermediate layouts the first `9*t` labels run across the first
`3*t` phases three times. The middle branch runs in descending order.
Slots are numbered so that the hot slot has residue one modulo three.
-/

namespace GateWidth.Fold

def phase (t z : ℕ) : ℕ :=
  if z < 3*t then z else if z < 6*t then 6*t-1-z else if z < 9*t then z-6*t else z/3

def branch (t z : ℕ) : ℕ :=
  if z < 3*t then 0 else if z < 6*t then 1 else 2

def pos (m h t z : ℕ) : ℕ :=
  if z < 9*t ∧ z < 3*m then
    3*phase t z + (branch t z + 1 + 3 - h) % 3
  else z

def circ (m x y : ℕ) : ℕ :=
  min (Nat.dist x y) (m - Nat.dist x y)

variable {m h t z w : ℕ}

lemma pos_zero (m h z : ℕ) : pos m h 0 z = z := by
  simp [pos]

lemma phase_lt (hz : z < 9*t) : phase t z < 3*t := by
  unfold phase
  split_ifs <;> omega

lemma phase_tail (hz : 9*t ≤ z) : phase t z = z/3 := by
  unfold phase
  split_ifs <;> omega

lemma branch_lt (t z : ℕ) : branch t z < 3 := by
  unfold branch
  split_ifs <;> omega

lemma pos_core (ht : 3*t ≤ m) (hz : z < 9*t) :
    pos m h t z = 3*phase t z + (branch t z + 1 + 3 - h) % 3 := by
  exact if_pos ⟨hz,by omega⟩

lemma pos_tail (hz : 9*t ≤ z) : pos m h t z = z := by
  exact if_neg (fun c => (not_lt_of_ge hz) c.1)

lemma pos_phase (ht : 3*t ≤ m) (h z : ℕ) : pos m h t z / 3 = phase t z := by
  by_cases hz : z < 9*t
  · rw [pos_core ht hz]
    omega
  rw [pos_tail (le_of_not_gt hz), phase_tail (le_of_not_gt hz)]

lemma pos_core_lt (ht : 3*t ≤ m) (hz : z < 9*t) : pos m h t z < 9*t := by
  have := phase_lt hz
  rw [pos_core ht hz]
  omega

lemma pos_lt_iff (ht : 3*t ≤ m) : pos m h t z < 3*m ↔ z < 3*m := by
  by_cases hz : z < 9*t
  · have := pos_core_lt (h := h) ht hz
    omega
  rw [pos_tail (le_of_not_gt hz)]

lemma branch_inj (hz : z < 9*t) (hw : w < 9*t)
    (hb : branch t z = branch t w) (hp : phase t z = phase t w) : z = w := by
  unfold branch at hb
  unfold phase at hp
  split_ifs at hb hp <;> omega

lemma branch_onto (k a : ℕ) (hk : k < 3*t) (ha : a < 3) :
    ∃ z, z < 9*t ∧ phase t z = k ∧ branch t z = a := by
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · refine ⟨k, by omega, ?_⟩
    simp only [phase,branch,if_pos hk, and_self]
  · refine ⟨6*t-1-k, by omega, ?_⟩
    unfold phase branch
    split_ifs <;> omega
  · refine ⟨6*t+k, by omega, ?_⟩
    unfold phase branch
    split_ifs <;> omega

lemma pos_inj (ht : 3*t ≤ m) (hh : h < 3) : Function.Injective (pos m h t) := by
  intro z w eq
  by_cases hz : z < 9*t
  · have hw : w < 9*t := by
      by_contra! ge
      rw [pos_tail ge] at eq
      have := pos_core_lt (h := h) ht hz
      omega
    have hp : phase t z = phase t w := by
      rw [← pos_phase ht h z, ← pos_phase ht h w, eq]
    apply branch_inj hz hw _ hp
    rw [pos_core ht hz,pos_core ht hw] at eq
    have := branch_lt t z
    have := branch_lt t w
    omega
  rw [pos_tail (le_of_not_gt hz)] at eq
  by_cases hw : w < 9*t
  · have := pos_core_lt (h := h) ht hw
    omega
  rwa [pos_tail (le_of_not_gt hw)] at eq

lemma pos_surj (ht : 3*t ≤ m) (hh : h < 3) : Function.Surjective (pos m h t) := by
  intro w
  by_cases hw : w < 9*t
  · obtain ⟨z,hz,hp,hb⟩ := branch_onto (t := t) (w/3) ((w%3+2+h)%3) (by omega) (by omega)
    refine ⟨z,?_⟩
    rw [pos_core ht hz, hp, hb]
    omega
  exact ⟨w,pos_tail (le_of_not_gt hw)⟩

lemma pos_bijective (ht : 3*t ≤ m) (hh : h < 3) : Function.Bijective (pos m h t) :=
  ⟨pos_inj ht hh, pos_surj ht hh⟩

lemma pos_bijOn (ht : 3*t ≤ m) (hh : h < 3) :
    Set.BijOn (pos m h t) (Set.Iio (3*m)) (Set.Iio (3*m)) := by
  refine ⟨fun _ hz => (pos_lt_iff ht).mpr hz, ?_, ?_⟩
  · intro z _ w _ eq
    exact pos_inj ht hh eq
  intro w hw
  obtain ⟨z, rfl⟩ := pos_surj ht hh w
  exact ⟨z,(pos_lt_iff ht).mp hw,rfl⟩

lemma phase_move (t z : ℕ) : Nat.dist (phase (t+1) z) (phase t z) ≤ 6 := by
  unfold Nat.dist phase
  split_ifs <;> omega

lemma pos_move (ht : 3*(t+1) ≤ m) (h z : ℕ) :
    Nat.dist (pos m h t z) (pos m h (t+1) z) ≤ 20 := by
  have cur := pos_phase (t := t) (m := m) (by omega) h z
  have nxt := pos_phase ht h z
  have step := phase_move t z
  unfold Nat.dist at *
  omega

lemma phase_lip (t z w : ℕ) : Nat.dist (phase t z) (phase t w) ≤ Nat.dist z w := by
  unfold Nat.dist phase
  split_ifs <;> omega

lemma phase_end (ht : 3*t ≤ m) (hz : z < 3*m) :
    phase t z ≤ z ∧ m - phase t z ≤ 3*m - z := by
  unfold phase
  split_ifs <;> omega

lemma phase_circ (ht : 3*t ≤ m) (hz : z < 3*m) (hw : w < 3*m) :
    circ m (phase t z) (phase t w) ≤ circ (3*m) z w := by
  have hz' := phase_end ht hz
  have hw' := phase_end ht hw
  have h := phase_lip t z w
  unfold circ
  refine le_min (le_trans (min_le_left _ _) h) ?_
  unfold Nat.dist
  omega

lemma hot_iff (hm : 3 ∣ m) (hh : h < 3) (hz : z < 3*m) :
    pos m h (m/3) z % 3 = 1 ↔
      h * (m/3) ≤ z/3 ∧ z/3 < (h+1) * (m/3) := by
  have ht : 3*(m/3) ≤ m := by omega
  rw [pos_core ht (show z < 9*(m/3) by omega)]
  unfold branch
  rcases (show h=0 ∨ h=1 ∨ h=2 by omega) with rfl | rfl | rfl <;>
    split_ifs <;> omega

lemma circ_flat (m z w : ℕ) :
    circ (3*m) z w ≤ 3 * circ m (z/3) (w/3) + 2 := by
  have hh : Nat.dist z w ≤ 3 * Nat.dist (z/3) (w/3) + 2 ∧
      3 * Nat.dist (z/3) (w/3) ≤ Nat.dist z w + 2 := by
    unfold Nat.dist
    omega
  unfold circ
  omega

lemma circ_perturb {u v k : ℕ} (m : ℕ)
    (hu : Nat.dist u z ≤ k) (hv : Nat.dist v w ≤ k) :
    circ m u v ≤ circ m z w + 2*k := by
  have hh : Nat.dist u v ≤ Nat.dist z w + 2*k ∧
      Nat.dist z w ≤ Nat.dist u v + 2*k := by
    unfold Nat.dist at *
    omega
  unfold circ
  omega

lemma near_phase {u : ℕ} (ht : 3*t ≤ m) (hu : Nat.dist u (pos m h t z) ≤ 20) :
    Nat.dist (u/3) (phase t z) ≤ 7 := by
  rw [← pos_phase ht h z]
  unfold Nat.dist at *
  omega

/-- The two positions can be intermediate sorting slots in different clocks. -/
lemma near_circ {u v i : ℕ} (ht : 3*t ≤ m) (hz : z < 3*m) (hw : w < 3*m)
    (hu : Nat.dist u (pos m h t z) ≤ 20)
    (hv : Nat.dist v (pos m i t w) ≤ 20) :
    circ m (u/3) (v/3) ≤ 3 * circ m (z/3) (w/3) + 16 := by
  have a := circ_perturb m (near_phase ht hu) (near_phase ht hv)
  have b := phase_circ ht hz hw
  have c := circ_flat m z w
  omega

lemma circ_add (mp : 0 < m) (hz : z < m) (hw : w < m) (g : ℕ) :
    circ m ((z+g)%m) ((w+g)%m) = circ m z w := by
  have aux (a : ℕ) (ha : a < m) :
      (a+g)%m = if a + g%m < m then a + g%m else a + g%m - m := by
    have hg := Nat.mod_lt g mp
    rw [Nat.add_mod, Nat.mod_eq_of_lt ha]
    split
    · exact Nat.mod_eq_of_lt (by omega)
    rw [Nat.mod_eq_sub_mod (by omega : m ≤ a+g%m), Nat.mod_eq_of_lt (by omega)]
  rw [aux z hz, aux w hw]
  unfold circ Nat.dist
  split_ifs <;> omega

lemma near_circ_input {u v i g s r : ℕ} (ht : 3*t ≤ m)
    (hz : z < 3*m) (hw : w < 3*m)
    (hu : u < 3*m) (hv : v < 3*m)
    (hs : s/3 = (u/3+g)%m) (hr : r/3 = (v/3+g)%m)
    (h₁ : Nat.dist s (pos m h t z) ≤ 20)
    (h₂ : Nat.dist r (pos m i t w) ≤ 20) :
    circ m (u/3) (v/3) ≤ 3 * circ m (z/3) (w/3) + 16 := by
  have h' := near_circ ht hz hw h₁ h₂
  rw [hs, hr, circ_add (by omega) (by omega) (by omega)] at h'
  exact h'

/-- At the last layout, three close labels cannot all select a hot slot. -/
lemma some_cold {a b c : ℕ} (hm : 3 ∣ m) (ha : a < 3*m) (hb : b < 3*m)
    (hc : c < 3*m) (ab : circ m (a/3) (b/3) < m/3)
    (bc : circ m (b/3) (c/3) < m/3) (ca : circ m (c/3) (a/3) < m/3) :
    pos m 0 (m/3) a % 3 ≠ 1 ∨ pos m 1 (m/3) b % 3 ≠ 1 ∨
      pos m 2 (m/3) c % 3 ≠ 1 := by
  by_contra! bad
  have x := (hot_iff hm (by decide : 0 < (3:ℕ)) ha).mp bad.1
  have y := (hot_iff hm (by decide : 1 < (3:ℕ)) hb).mp bad.2.1
  have z' := (hot_iff hm (by decide : 2 < (3:ℕ)) hc).mp bad.2.2
  unfold circ Nat.dist at ab bc ca
  omega

end GateWidth.Fold

open GateWidth.Fold in

theorem op_3013_fold_positions (m h t : ℕ) (hm : 3 ∣ m) (hh : h < 3)
    (ht : 3*t ≤ m) :
    (∀ z, pos m h 0 z = z) ∧
    (∀ z, pos m h t z < 3*m ↔ z < 3*m) ∧
    Function.Bijective (pos m h t) ∧
    Set.BijOn (pos m h t) (Set.Iio (3*m)) (Set.Iio (3*m)) ∧
    (3*(t+1) ≤ m → ∀ z, Nat.dist (pos m h t z) (pos m h (t+1) z) ≤ 20) ∧
    (∀ z w, z < 3*m → w < 3*m →
      circ m (pos m h t z / 3) (pos m h t w / 3) ≤ circ (3*m) z w) ∧
    (∀ i z w u v, z < 3*m → w < 3*m →
      Nat.dist u (pos m h t z) ≤ 20 → Nat.dist v (pos m i t w) ≤ 20 →
      circ m (u/3) (v/3) ≤ 3 * circ m (z/3) (w/3) + 16) ∧
    (∀ z, z < 3*m → (pos m h (m/3) z % 3 = 1 ↔
      h * (m/3) ≤ z/3 ∧ z/3 < (h+1) * (m/3))) := by
  refine ⟨pos_zero m h, fun _ => pos_lt_iff ht, pos_bijective ht hh, pos_bijOn ht hh,
    fun hn => pos_move hn h, ?_, fun _ _ _ _ _ hz hw => near_circ ht hz hw,
    fun _ hz => hot_iff hm hh hz⟩
  intro z w hz hw
  rw [pos_phase ht, pos_phase ht]
  exact phase_circ ht hz hw
