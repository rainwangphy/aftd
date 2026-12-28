import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013FoldPositions
import AFTD.Kb.Tcs.Op3013BoundedAdjacentSort
import AFTD.Kb.Tcs.Op3013TimerRealization

/-!
# op_3013_fold_schedule

Topic: automata   Node: 3cefe1555a48

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. IN-3245, experiment 87684, connecting op_3013_fold_positions and op_3013_bounded_adjacent_sort to op_3013_timer_realization.

For positive m divisible by three and 30m⁴≤G there are three synchronized schedules. Their table changes only on departing tracks, is the identity when 3g<G, is within 20 slots of a common stage of the fold in each clock, and reaches the full fold once g+m≥G.
-/

namespace GateWidth.Fold

def Program (m G : ℕ) (P : ℕ → ℕ → ℕ → ℕ) :=
    (∀ h < 3, Schedule m G (P h)) ∧
    (∀ h < 3, ∀ g z, z < 3*m → 3*g < G → P h g z=z) ∧
    (∀ g, ∃ t, 3*t ≤ m ∧ ∀ h < 3, ∀ z < 3*m, Nat.dist (P h g z) (pos m h t z) ≤ 20) ∧
    (∀ h < 3, ∀ g z, z < 3*m → G ≤ g+m → P h g z=pos m h (m/3) z)

structure Trio (m G C : ℕ) (σ : ℕ → ℕ → Bool → ℕ) : Prop where
  hot : ∀ h < 3, ∀ j < m, σ h j false=(j+1)%m
  wait : ∀ h < 3, ∀ z < 3*m, σ h (m+z) false=m+z
  bound : ∀ h < 3, ∀ g z, z < 3*m → afterLabel m (σ h) g z < C*m
  last : ∀ h < 3, ∀ g u, G ≤ g → u < m → afterLabel m (σ h) g (3*u+1)=(u+g)%m
  back : ∀ (g k : ℕ) (z : ℕ → ℕ),
    (∀ h < 3, z h < 3*m) →
    (∀ h < 3, ∀ l < 3, circ m (z h/3) (z l/3) + 8 ≤ 8*3^k) →
    8*3^k < m/3 →
    ∃ x : ℕ → ℕ, (∀ h < 3, x h < 3*m) ∧
      (∀ h < 3, σ h (afterLabel m (σ h) g (x h)) true=σ h (m+z h) true) ∧
      (∀ h < 3, ∀ l < 3, circ m (x h/3) (x l/3) + 8 ≤ 8*3^(k+if 3*g<G then 0 else 1)) ∧
      (∃ h < 3, ∀ i < g, m ≤ afterLabel m (σ h) i (x h))

end GateWidth.Fold



namespace GateWidth.Fold

/-- Every block of length M contains a representative of residue r. -/
private lemma nextResidue {M r : ℕ} (hr : r < M) (s : ℕ) :
    ∃ l, s ≤ r + l*M ∧ r + l*M < s+M := by
  have eq := Nat.mod_add_div s M
  have bound := Nat.mod_lt s (show 0 < M by omega)
  rw [Nat.mul_comm M] at eq
  by_cases h : s%M ≤ r
  · exact ⟨s/M, by omega, by omega⟩
  refine ⟨s/M+1, ?_⟩
  rw [Nat.succ_mul]
  omega

private lemma headValues {j m : ℕ} (jl : j < m) (a : ℕ) :
    headH m (j + a*m) = 3*j+1 ∧ headC m (j + a*m) = 3*j+2*(a%2) := by
  unfold headH headC
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt jl,
    Nat.add_mul_div_right _ _ (show 0 < m by omega), Nat.div_eq_of_lt jl, zero_add]
  exact ⟨rfl, rfl⟩

/-- In each cycle a pair inside cell j is available at j or j+m.
The last slot of cell j and first slot of cell j+1 are available at j+m. -/
private lemma adjacentHeads {m k : ℕ} (hk : k+1 < 3*m) (s : ℕ) :
    ∃ g, s ≤ g ∧ g < s + 2*m ∧ AtHead m g k ∧ AtHead m g (k+1) := by
  let j := k/3
  have jl : j < m := by unfold j; omega
  have lo : 3*j ≤ k := by unfold j; omega
  have hi : k ≤ 3*j+2 := by unfold j; omega
  by_cases fst : k = 3*j
  · obtain ⟨l, ge, lt⟩ := nextResidue (show j < 2*m by omega) s
    rw [show j+l*(2*m) = j+(2*l)*m by ring] at ge lt
    obtain ⟨hot, cold⟩ := headValues jl (2*l)
    exact ⟨_, ge, lt, Or.inr (Or.inl (by omega)), Or.inl (by omega)⟩
  obtain ⟨l, ge, lt⟩ := nextResidue (show j+m < 2*m by omega) s
  rw [show j+m+l*(2*m) = j+(2*l+1)*m by ring] at ge lt
  obtain ⟨hot, cold⟩ := headValues jl (2*l+1)
  refine ⟨_, ge, lt, ?_⟩
  by_cases mid : k = 3*j+1
  · exact ⟨Or.inl (by omega), Or.inr (Or.inl (by omega))⟩
  have jl' : j+1 < m := by omega
  have last := (headValues jl' (2*l+2)).2
  refine ⟨Or.inr (Or.inl (by omega)), Or.inr (Or.inr ?_)⟩
  rw [show j+(2*l+1)*m+m+1 = j+1+(2*l+2)*m by ring, last]
  omega

private lemma timeMove {m : ℕ} (mp : 0 < m) (s : ℕ) {p q : ℕ → ℕ}
    (move : q = p ∨ ∃ k, k+1 < 3*m ∧ q = Equiv.swap k (k+1) ∘ p) :
    ∃ g, s ≤ g ∧ g < s + 2*m ∧ ∀ z, ¬AtHead m g (p z) → q z = p z := by
  rcases move with rfl | ⟨k, hk, rfl⟩
  · exact ⟨s, le_rfl, by omega, fun _ _ => rfl⟩
  obtain ⟨g, lo, hi, left, right⟩ := adjacentHeads hk s
  refine ⟨g, lo, hi, ?_⟩
  intro z off
  exact Equiv.swap_apply_of_ne_of_ne (fun e => off (e.symm ▸ left))
    (fun e => off (e.symm ▸ right))

/-- The two local conditions for a schedule, with no deadline yet. -/
private def Wired (m : ℕ) (P : ℕ → ℕ → ℕ) : Prop :=
  ∀ g, Set.BijOn (P g) (Set.Iio (3*m)) (Set.Iio (3*m)) ∧
    ∀ z, z < 3*m → ¬AtHead m g (P g z) → P (g+1) z = P g z

private lemma spliceWired {m s : ℕ} {P Q : ℕ → ℕ → ℕ}
    (hp : Wired m P) (hq : Wired m Q)
    (link : ∀ z, z < 3*m → ¬AtHead m s (P s z) → Q (s+1) z = P s z) :
    Wired m (fun g => if g ≤ s then P g else Q g) := by
  intro g
  dsimp only
  rcases lt_trichotomy g s with lt | rfl | gt
  · rw [if_pos lt.le, if_pos (show g+1 ≤ s from lt)]
    exact hp g
  · rw [if_pos le_rfl, if_neg (show ¬g+1 ≤ g by omega)]
    exact ⟨(hp g).1, link⟩
  · rw [if_neg gt.not_ge, if_neg (show ¬g+1 ≤ s by omega)]
    exact hq g

/-- Give each sort step its own 2m time slots. After the last step,
the wiring stays constant. -/
private lemma timeSort {m n : ℕ} (mp : 0 < m) (s : ℕ) (F : ℕ → ℕ → ℕ) (q : ℕ → ℕ)
    (good : ∀ i, i ≤ n → Set.BijOn (F i) (Set.Iio (3*m)) (Set.Iio (3*m)) ∧
      ∀ z, z < 3*m → Nat.dist (F i z) (q z) ≤ 20)
    (move : ∀ i, i < n → F (i+1) = F i ∨
      ∃ k, k+1 < 3*m ∧ F (i+1) = Equiv.swap k (k+1) ∘ F i) :
    ∃ W, Wired m W ∧ (∀ g, g ≤ s → W g = F 0) ∧
      (∀ g, s+2*m*n ≤ g → W g = F n) ∧
      (∀ g z, z < 3*m → Nat.dist (W g z) (q z) ≤ 20) := by
  induction n with
  | zero =>
    exact ⟨fun _ => F 0, fun _ => ⟨(good 0 le_rfl).1, fun _ _ _ => rfl⟩,
      fun _ _ => rfl, fun _ _ => rfl, fun _ => (good 0 le_rfl).2⟩
  | succ n ih =>
    obtain ⟨W, hw, first, last, near⟩ :=
      ih (fun i hi => good i (by omega)) (fun i hi => move i (by omega))
    obtain ⟨b, lo, hi, step⟩ := timeMove mp (s+2*m*n) (move n (Nat.lt_succ_self n))
    have stop : Wired m (fun _ => F (n+1)) :=
      fun _ => ⟨(good (n+1) le_rfl).1, fun _ _ _ => rfl⟩
    refine ⟨fun g => if g ≤ b then W g else F (n+1), ?_, ?_, ?_, ?_⟩
    · apply spliceWired (s := b) hw stop
      rw [last b lo]
      exact fun z _ => step z
    · intro g hg
      simp only [if_pos (show g ≤ b by omega), first g hg]
    · intro g hg
      rw [Nat.mul_succ] at hg
      exact if_neg (by omega)
    · intro g z hz
      dsimp only
      split
      · exact near g z hz
      · exact (good (n+1) le_rfl).2 z hz

private lemma layoutBij {m t h : ℕ} (ht : 3*t ≤ m) (hh : h < 3) :
    Set.BijOn (pos m h t) (Set.Iio (3*m)) (Set.Iio (3*m)) := by
  refine ⟨fun z hz => (pos_lt_iff ht).mpr hz, (pos_inj ht hh).injOn, ?_⟩
  intro w hw
  obtain ⟨z, rfl⟩ := pos_surj ht hh w
  exact ⟨z, (pos_lt_iff ht).mp hw, rfl⟩

private lemma layoutStage {m t : ℕ} (mp : 0 < m) (ht : 3*(t+1) ≤ m)
    (s h : ℕ) (hh : h < 3) :
    ∃ W, Wired m W ∧ (∀ g, g ≤ s → W g = pos m h t) ∧
      (∀ g z, z < 3*m → s+18*m^3 ≤ g → W g z = pos m h (t+1) z) ∧
      (∀ g z, z < 3*m → Nat.dist (W g z) (pos m h (t+1) z) ≤ 20) := by
  obtain ⟨F, start, finish, good, moves⟩ :=
    op_3013_bounded_adjacent_sort (3*m) (pos m h t) (pos m h (t+1))
      (layoutBij (by omega) hh) (layoutBij ht hh)
      (fun z _ => pos_move ht h z)
  obtain ⟨W, hw, first, last, near⟩ := timeSort mp s F (pos m h (t+1)) good moves
  refine ⟨W, hw, fun g ge => (first g ge).trans start, ?_, near⟩
  intro g z hz hg
  rw [show 18*m^3 = 2*m*(3*m*(3*m)) by ring] at hg
  rw [last g hg, finish z hz]

/-- Stage boundaries are common to all three clocks. In the new interval
all three clocks use the next layout as the witness for closeness. -/
private lemma layoutStages {m : ℕ} (mp : 0 < m) (s t : ℕ) (ht : 3*t ≤ m) :
    ∃ P : ℕ → ℕ → ℕ → ℕ, (∀ h < 3, Wired m (P h)) ∧
      (∀ h < 3, ∀ g z, z < 3*m → g ≤ s → P h g z = z) ∧
      (∀ g, ∃ u, 3*u ≤ m ∧ ∀ h < 3, ∀ z < 3*m, Nat.dist (P h g z) (pos m h u z) ≤ 20) ∧
      (∀ h < 3, ∀ g z, z < 3*m → s+18*m^3*t ≤ g → P h g z = pos m h t z) := by
  induction t with
  | zero =>
    refine ⟨fun _ _ => id, fun _ _ _ => ⟨Set.bijOn_id _, fun _ _ _ => rfl⟩,
      fun _ _ _ _ _ _ => rfl, ?_, fun h _ _ z _ _ => (pos_zero m h z).symm⟩
    intro g
    refine ⟨0, ht, ?_⟩
    intro h _ z _
    simp [pos_zero, Nat.dist]
  | succ t ih =>
    obtain ⟨P, hp, first, near, last⟩ := ih (by omega)
    let b := s+18*m^3*t
    have sb : s ≤ b := Nat.le_add_right _ _
    choose! W hw start finish close using layoutStage mp ht b
    refine ⟨fun h g => if g ≤ b then P h g else W h g, ?_, ?_, ?_, ?_⟩
    · intro h hh
      apply spliceWired (s := b) (hp h hh) (hw h hh)
      intro z hz off
      have link : W h b z = P h b z := by
        rw [start h hh b le_rfl, last h hh b z hz le_rfl]
      rw [← link] at off ⊢
      exact (hw h hh b).2 z hz off
    · intro h hh g z hz hg
      simp only [if_pos (hg.trans sb), first h hh g z hz hg]
    · intro g
      by_cases hg : g ≤ b
      · obtain ⟨u, hu, close'⟩ := near g
        refine ⟨u, hu, fun h hh z hz => ?_⟩
        simp only [if_pos hg]
        exact close' h hh z hz
      · refine ⟨t+1, ht, fun h hh z hz => ?_⟩
        simp only [if_neg hg]
        exact close h hh g z hz
    · intro h hh g z hz hg
      rw [Nat.mul_succ, ← Nat.add_assoc] at hg
      change b+18*m^3 ≤ g at hg
      have length : 0 < 18*m^3 := by positivity
      simp only [if_neg (show ¬g ≤ b by omega)]
      exact finish h hh g z hz hg

end GateWidth.Fold

open GateWidth.Fold in

theorem op_3013_fold_schedule (m G : ℕ) (mp : 0 < m) (md : 3 ∣ m)
    (gl : 30*m^4 ≤ G) : ∃ P, Program m G P := by
  have div : 3*(m/3) = m := Nat.mul_div_cancel' md
  have cost : 18*m^3*(m/3) = 6*m^4 := by
    calc
      _ = 6*m^3*(3*(m/3)) := by ring
      _ = 6*m^4 := by rw [div]; ring
  obtain ⟨P, hp, first, near, last⟩ := layoutStages mp (G/3) (m/3) div.le
  have mm : m ≤ m^4 := Nat.le_self_pow (by decide) _
  have finish (h : ℕ) (hh : h < 3) (g z : ℕ) (hz : z < 3*m) (hg : G ≤ g+m) :
      P h g z = pos m h (m/3) z :=
    last h hh g z hz (by omega)
  refine ⟨P, ?_, fun h hh g z hz hg => first h hh g z hz (by omega), near, finish⟩
  intro h hh
  refine ⟨fun g => (hp h hh g).1, fun g => (hp h hh g).2, ?_⟩
  intro g z hz hg
  rw [finish h hh g z hz (by omega), finish h hh G z hz (by omega)]
