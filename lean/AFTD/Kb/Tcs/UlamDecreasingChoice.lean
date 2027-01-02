import AFTD.Prelude

/-!
# ulam_decreasing_choice

Topic: combinatorics   Node: 9b416aceca29

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Use the gap matching of ulam_anchor_gap_coupling and the count of ulam_projected_expansion. See state/campaigns/ulam_anticode_conjecture/peel-4048.md

For distinct natural targets f(i) assigned to a finite set of natural sources K, each with a color c(i), suppose validity of two same-color assignments in strictly increasing order implies validity after exchanging their targets. If an assignment exists, one exists with all targets strictly decreasing within each color.
-/

set_option maxHeartbeats 1400000
open Finset

-- IN-4048, OP-4544. See the gap assignment in
-- state/campaigns/ulam_anticode_conjecture/peel-4048.md.

theorem ulam_decreasing_choice (K : Finset ℕ) (R : ℕ → ℕ → ℕ → Prop) (f c : ℕ → ℕ)
    (inj : Set.InjOn f ↑K) (ok : ∀ i ∈ K, R i (f i) (c i))
    (swap : ∀ i ∈ K, ∀ j ∈ K, i < j → ∀ x y h : ℕ, x < y → R i x h → R j y h →
      R i y h ∧ R j x h) :
    ∃ g : ℕ → ℕ, Set.InjOn g ↑K ∧ (∀ i ∈ K, R i (g i) (c i)) ∧
      ∀ i ∈ K, ∀ j ∈ K, i < j → c i = c j → g j < g i := by
  classical
  let score (u : ℕ → ℕ) := ∑ k ∈ K, k * u k
  have ex : ∃ s : ℕ, ∃ u : ℕ → ℕ, Set.InjOn u ↑K ∧
      (∀ k ∈ K, R k (u k) (c k)) ∧ score u = s :=
    ⟨score f, f, inj, ok, rfl⟩
  obtain ⟨g, gin, gok, gs⟩ := Nat.find_spec ex
  refine ⟨g, gin, gok, ?_⟩
  intro i hi j hj hij hc
  by_contra h
  have asc : g i < g j :=
    lt_of_le_of_ne (le_of_not_gt h) (fun eq => hij.ne (gin hi hj eq))
  have cross := swap i hi j hj hij (g i) (g j) (c i) asc (gok i hi)
    (by rw [hc]; exact gok j hj)
  let p := Equiv.swap i j
  have pi : p i = j := Equiv.swap_apply_left i j
  have pj : p j = i := Equiv.swap_apply_right i j
  have other (k : ℕ) (ki : k ≠ i) (kj : k ≠ j) : p k = k :=
    Equiv.swap_apply_of_ne_of_ne ki kj
  have pmem (k : ℕ) (hk : k ∈ K) : p k ∈ K := by
    by_cases ki : k = i
    · rwa [ki, pi]
    by_cases kj : k = j
    · rwa [kj, pj]
    rwa [other k ki kj]
  let u : ℕ → ℕ := fun k => g (p k)
  have uin : Set.InjOn u ↑K := by
    intro a ha b hb eq
    exact p.injective (gin (pmem a ha) (pmem b hb) eq)
  have ui : u i = g j := congrArg g pi
  have uj : u j = g i := congrArg g pj
  have uok (k : ℕ) (hk : k ∈ K) : R k (u k) (c k) := by
    by_cases ki : k = i
    · rw [ki, ui]
      exact cross.1
    by_cases kj : k = j
    · rw [kj, uj, ← hc]
      exact cross.2
    rw [show u k = g k from congrArg g (other k ki kj)]
    exact gok k hk
  have minimal : Nat.find ex ≤ score u := Nat.find_min' ex ⟨u, uin, uok, rfl⟩
  have hj' : j ∈ K.erase i := mem_erase.mpr ⟨hij.ne', hj⟩
  have split_score (v : ℕ → ℕ) :
      score v = (∑ k ∈ (K.erase i).erase j, k * v k) + j * v j + i * v i := by
    unfold score
    rw [← sum_erase_add K (fun k => k * v k) hi,
      ← sum_erase_add (K.erase i) (fun k => k * v k) hj']
  have rest : (∑ k ∈ (K.erase i).erase j, k * u k) =
      ∑ k ∈ (K.erase i).erase j, k * g k := by
    apply sum_congr rfl
    intro k hk
    obtain ⟨kj, hk'⟩ := mem_erase.mp hk
    rw [show u k = g k from congrArg g (other k (mem_erase.mp hk').1 kj)]
  rw [← gs, split_score g, split_score u, rest, ui, uj] at minimal
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le asc.le
  have pos : 0 < b := by omega
  have lt := Nat.mul_lt_mul_of_pos_right hij pos
  rw [hb, Nat.mul_add, Nat.mul_add] at minimal
  omega
