import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeMassStop
import AFTD.Kb.GameTheoryEconomics.CakePieceValue
import AFTD.Kb.GameTheoryEconomics.BoundedEnvyFreeTwoIntervalsThree
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.Tcs.Order
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cake_mass_stop_of_aligned_leaf

Topic: fair_division   Node: cae6eb3283dd

Provenance: helper lemma. OP-4379, auxiliary step for cake_cut_minimax_threshold. Uses the mass game and the finite table method of cake_finite_query_game_criterion.

On a strictly increasing grid carrying observed cell values, a complete capped allocation of error at most ε whose endpoints are all on that grid witnesses the mass stop at ε, even if output marks repeat.
-/

namespace CakeLowerLeaf
open MeasureTheory Finset
open TwoIntervals (val splitval)
variable {m k n : ℕ}

lemma makeBlocks (r : ℕ → ℕ) (z : r 0 = 0) (last : r k = m)
    (mr : MonotoneOn r (Set.Iic k)) :
    ∃ g : Fin m → Fin k, Monotone g ∧
      ∀ q ≤ k, ∀ l : Fin m, (g l).val < q ↔ l.val < r q := by
  have ex (l : Fin m) : ∃ q, l.val < r q := ⟨k,last.symm ▸ l.isLt⟩
  have pos (l : Fin m) : 0 < Nat.find (ex l) := by
    have lt := Nat.find_spec (ex l)
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,z] at lt
    omega
  have bd (l : Fin m) : Nat.find (ex l) ≤ k :=
    Nat.find_min' (ex l) (by rw [last]; exact l.isLt)
  let g : Fin m → Fin k := fun l => ⟨Nat.find (ex l) - 1, by
    have := bd l
    have := pos l
    omega⟩
  refine ⟨g,?_,?_⟩
  · intro a b hab
    change Nat.find (ex a) - 1 ≤ Nat.find (ex b) - 1
    exact Nat.sub_le_sub_right (Nat.find_min' (ex a)
      (lt_of_le_of_lt (show a.val ≤ b.val from hab) (Nat.find_spec (ex b)))) 1
  intro q hq l
  change Nat.find (ex l) - 1 < q ↔ _
  have := pos l
  constructor
  · intro h
    exact lt_of_lt_of_le (Nat.find_spec (ex l))
      (mr (bd l) hq (show Nat.find (ex l) ≤ q by omega))
  intro h
  have := Nat.find_min' (ex l) h
  omega

lemma sumBefore (f : ℕ → ℝ) (r : ℕ) (hr : r ≤ m) :
    (∑ l : Fin m, if l.val < r then f l.val else 0) = ∑ l ∈ range r, f l := by
  rw [Fin.sum_univ_eq_sum_range (fun l => if l < r then f l else 0)]
  calc
    _ = ∑ l ∈ range r, if l < r then f l else 0 := by
      symm
      apply sum_subset (range_mono hr)
      intro j _ h
      exact if_neg (fun e => h (mem_range.mpr e))
    _ = _ := sum_congr rfl (fun _ h => if_pos (mem_range.mp h))

lemma prefixVal {μ : Fin n → Measure ℝ} {t : ℕ → ℝ} (hm : is_cake_profile μ)
    (mt : StrictMonoOn t (Set.Iic m)) (i : Fin n) (a : ℕ) (ha : a ≤ m) :
    val μ i (t 0,t a) = ∑ l ∈ range a, val μ i (t l,t (l+1)) := by
  induction a with
  | zero =>
    obtain ⟨ha,hb,_⟩ := hm i
    simp [TwoIntervals.val,Measure.real]
  | succ a ih =>
    have h : a ≤ m := by omega
    rw [sum_range_succ,←ih h]
    exact (splitval hm i (mt.monotoneOn (Nat.zero_le m) h (Nat.zero_le a))
      (mt.monotoneOn h ha (Nat.le_succ a))).symm

lemma bundle {μ : Fin n → Measure ℝ} {s : List (Fin n → ℝ)} {t u : ℕ → ℝ}
    (hm : is_cake_profile μ) (mt : StrictMonoOn t (Set.Iic s.length))
    (mass : ∀ l : Fin s.length, ∀ i, (μ i).real (Set.Icc (t l.val) (t (l.val+1))) = s.get l i)
    (ord : MonotoneOn u (Set.Iic k)) (o : Fin k → Fin n)
    (r : ℕ → ℕ) (hr : ∀ q ≤ k, r q ≤ s.length) (eq : ∀ q ≤ k, t (r q) = u q)
    (g : Fin s.length → Fin k)
    (cut : ∀ q ≤ k, ∀ l : Fin s.length, (g l).val < q ↔ l.val < r q) (i j : Fin n) :
    cake_piece_value μ k u o i j =
      ∑ l : Fin s.length, if o (g l) = j then s.get l i else 0 := by
  have pref (q : ℕ) (hq : q ≤ k) :
      val μ i (t 0,u q) = ∑ l : Fin s.length, if (g l).val < q then s.get l i else 0 := by
    rw [←eq q hq,prefixVal hm mt _ _ (hr q hq),←sumBefore _ _ (hr q hq)]
    apply sum_congr rfl
    intro l _
    simp only [cut q hq,←mass l i]
    rfl
  have block (a : Fin k) : val μ i (u a,u (a.val+1)) =
      ∑ l : Fin s.length, if g l = a then s.get l i else 0 := by
    have h := splitval hm i (show t 0 ≤ u a by
      rw [←eq a.val a.isLt.le]
      exact mt.monotoneOn (Nat.zero_le _) (hr _ a.isLt.le) (Nat.zero_le _))
      (ord a.isLt.le a.isLt (Nat.le_succ a.val))
    rw [eq_sub_of_add_eq' h,pref _ a.isLt,pref _ a.isLt.le,←sum_sub_distrib]
    apply sum_congr rfl
    intro l _
    rcases lt_trichotomy (g l) a with e|e|e
    · simp [show (g l).val < a.val from e,show (g l).val < a.val+1 by omega,e.ne]
    · simp [e]
    · simp [show ¬(g l).val < a.val by omega,show ¬(g l).val < a.val+1 by omega,e.ne']
  rw [cake_piece_value,←sum_fiberwise Finset.univ g (fun l => if o (g l) = j then s.get l i else 0)]
  apply sum_congr rfl
  intro a _
  change (if o a = j then val μ i (u a,u (a.val+1)) else 0) = _
  rw [block,←sum_filter]
  split_ifs with h
  · apply sum_congr rfl
    intro l hl
    rw [(mem_filter.mp hl).2,h,if_pos rfl]
  · symm
    apply sum_eq_zero
    intro l hl
    rw [(mem_filter.mp hl).2,if_neg h]

end CakeLowerLeaf

theorem cake_mass_stop_of_aligned_leaf {n k : ℕ} {ε : ℝ} {C : WithTop ℕ}
    (μ : Fin n → MeasureTheory.Measure ℝ) (hm : is_cake_profile μ)
    (s : List (Fin n → ℝ)) (t : ℕ → ℝ) (z : t 0 = 0) (one : t s.length = 1)
    (mt : StrictMonoOn t (Set.Iic s.length))
    (mass : ∀ l : Fin s.length, ∀ i, (μ i).real (Set.Icc (t l.val) (t (l.val+1))) = s.get l i)
    (u : ℕ → ℝ) (o : Fin k → Fin n) (start : u 0 = 0) (last : u k = 1)
    (ord : ∀ j < k, u j ≤ u (j+1))
    (cap : ∀ i, ((Finset.univ.filter fun r => o r = i).card : WithTop ℕ) ≤ C)
    (envy : ∀ i j, cake_piece_value μ k u o i j ≤ cake_piece_value μ k u o i i + ε)
    (aligned : ∀ j ≤ k, ∃ r ≤ s.length, t r = u j) : cake_mass_stop ε C s := by
  choose! r hr eq using aligned
  have mo : MonotoneOn u (Set.Iic k) := by
    apply monotoneOn_of_le_succ Set.ordConnected_Iic
    intro a _ _ h
    exact ord a h
  have mr : MonotoneOn r (Set.Iic k) := by
    intro a ha b hb e
    apply (mt.le_iff_le (hr a ha) (hr b hb)).mp
    rw [eq a ha,eq b hb]
    exact mo ha hb e
  have rz : r 0 = 0 := mt.injOn (hr 0 (Nat.zero_le _)) (Nat.zero_le _)
    (by rw [eq 0 (Nat.zero_le _),start,z])
  have re : r k = s.length := mt.injOn (hr k le_rfl) (Nat.le_refl s.length) (by rw [eq k le_rfl,last,one])
  obtain ⟨g,hg,cut⟩ := CakeLowerLeaf.makeBlocks r rz re mr
  refine ⟨k,g,o,hg,cap,fun i j => ?_⟩
  have b := CakeLowerLeaf.bundle hm mt mass mo o r hr eq g cut
  rw [←b i j,←b i i]
  exact envy i j
