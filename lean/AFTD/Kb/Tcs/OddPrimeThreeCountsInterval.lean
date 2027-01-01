import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeOfThreeFreshCounts
import AFTD.Kb.Tcs.FiniteMatchingForceSlots

/-!
# odd_prime_three_counts_interval

Topic: graphs   Node: 40bc2c8a0ba9

Provenance: original. Related work: OP-4714, arXiv:2612.45069 §1. Test of the five-cofactor extension with simultaneous tight thresholds beyond the bound 50 of arXiv:2208.08488 Theorem 26. Experiments 98807 and 98812.

For every natural n from 61 through 70 and simple graph on Fin n admitting a permutation of Fin n with coprime labels f(i)+1 at each edge, there is a permutation of Fin n giving coprime labels 2g(i)+1 at each edge.
-/

theorem odd_prime_three_counts_interval {n : ℕ} (lo : 61 ≤ n) (hi : n ≤ 70)
    (G : SimpleGraph (Fin n))
    (h : ∃ f : Equiv.Perm (Fin n), ∀ i j, G.Adj i j →
      Nat.Coprime ((f i).val + 1) ((f j).val + 1)) :
    ∃ g : Equiv.Perm (Fin n), ∀ i j, G.Adj i j →
      Nat.Coprime (2 * (g i).val + 1) (2 * (g j).val + 1) := by
  let b := fun r : ℕ => if r ≤ 5 then 2 else 3
  let Q : Finset ℕ := {5,7,11,13,17,19,23,29,31}
  have hq : ∀ q ∈ Q, q.Prime ∧ 3 < q := by
    dsimp [Q]
    decide +kernel
  have hp : ∀ r : ℕ, r.Prime → 11*r < 2*n → (b r).Prime := by
    intro r _ _
    dsimp [b]
    split <;> decide
  refine odd_prime_of_three_fresh_counts (by omega : 56 ≤ n) b hp rfl rfl rfl ?_ Q ?_ ?_ G h
  · let Y (i : ℕ) := 98090570918706299675328980998676186245141091770163809084445876728958836127505321759359521578760941617405636248234899655222254725656239046459648 / 128^i % 128
    let Z (j : ℕ) := 48701033909459008456042249399450844225922409181779182699956894580960715001747640609504897011880237251520238138682101836260398529295433728 / 128^j % 128
    have hYZ : ∀ i : Fin 70,
        (Y i.val ≠ 0 → Z (Y i.val) = i.val ∧ Y i.val ≤ max 61 (i.val+1)) ∧
        ((3 ∣ 2*i.val+1 ∨ 5 ∣ 2*i.val+1) → Y i.val ≠ 0 ∧ 2 ∣ Y i.val) ∧
        ((7 ∣ 2*i.val+1 ∨ 11 ∣ 2*i.val+1) → Y i.val ≠ 0 ∧ 3 ∣ Y i.val) := by
      dsimp only [Y, Z]
      decide +kernel
    let F := fun i j : Fin n => Y i.val = j.val+1
    have hy (i : Fin n) := hYZ ⟨i.val, by omega⟩
    have uniq : ∀ i j y, F i y → F j y → i = j := by
      intro i j y hi' hj'
      change Y i.val = y.val+1 at hi'
      change Y j.val = y.val+1 at hj'
      have h1 : Z (Y i.val) = i.val := ((hy i).1 (by change Y i.val ≠ 0; omega)).1
      have h2 : Z (Y j.val) = j.val := ((hy j).1 (by change Y j.val ≠ 0; omega)).1
      rw [hi'] at h1
      rw [hj'] at h2
      exact Fin.ext (h1.symm.trans h2)
    obtain ⟨e, -, he⟩ := finite_matching_force_slots (fun _ _ => True) F uniq
      (by intros; exact ⟨trivial,trivial⟩) ⟨Equiv.refl _, by simp⟩
    refine ⟨e, ?_⟩
    intro i r hr hr' hd
    have small : ∀ z : Fin 13, z.val.Prime → z.val = 2 ∨ z.val = 3 ∨
        z.val = 5 ∨ z.val = 7 ∨ z.val = 11 := by decide +kernel
    have hd' : Y i.val ≠ 0 ∧ b r ∣ Y i.val := by
      have hh : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 11 :=
        small ⟨r, by omega⟩ hr
      rcases hh with rfl | rfl | rfl | rfl | rfl
      · omega
      · exact (hy i).2.1 (Or.inl hd)
      · exact (hy i).2.1 (Or.inr hd)
      · exact (hy i).2.2 (Or.inl hd)
      · exact (hy i).2.2 (Or.inr hd)
    have hl : Y i.val ≤ max 61 (i.val+1) := ((hy i).1 hd'.1).2
    have hf : ∃ j : Fin n, F i j := by
      refine ⟨⟨Y i.val - 1, by omega⟩, ?_⟩
      change Y i.val = Y i.val - 1 + 1
      omega
    have heq : Y i.val = (e i).val+1 := he i hf
    rw [← heq]
    exact hd'.2
  · intro q hq'
    obtain ⟨hq1,hq2⟩ := hq q hq'
    exact ⟨hq1, hq2, fun r _ _ => by dsimp [b]; split <;> omega⟩
  · dsimp only [Q]
    interval_cases n <;> decide +kernel
