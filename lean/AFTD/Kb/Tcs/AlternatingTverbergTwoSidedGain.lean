import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.Tcs.OrderTypeHomogeneousSmoothing
import AFTD.Kb.Tcs.OrderTypeHomogeneousEvenCycle
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# alternating_tverberg_two_sided_gain

Topic: combinatorics   Node: 5f9aece3048a

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Counting two-sided runs on a cycle of complete rounds.

In even dimension, suppose a strict separation on a whole number of rounds has a row passing a run of s+1 cyclic colors containing its assigned position. Then there is a failure longer by s+1 labels.
-/

open scoped Fin.CommRing
set_option maxHeartbeats 3000000

/-- In even dimension, suppose a strict separation on a whole number of rounds has a row passing a run of s+1 cyclic colors containing its assigned position. Then there is a failure longer by s+1 labels. -/
theorem alternating_tverberg_two_sided_gain {d n r s : ℕ} [NeZero r] [NeZero n]
    (heven : Even d) (hd : d+1 ≤ n) (hdv : r ∣ n)
    (p : Fin n → Fin d → ℝ) (hp : is_order_type_homogeneous d n p)
    (L : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (b : Fin r → ℝ)
    (he : ∀ x, ∃ i, L i x ≤ b i)
    (hg : ∀ j : Fin n, b (j.val : Fin r) < L (j.val : Fin r) (p j))
    (j : Fin n) (u : ℕ) (hu : u ≤ s)
    (hpass : ∀ a : ℕ, a ≤ s → ∀ i : Fin r, i + u = (j.val : Fin r) + a →
      b i < L i (p j)) :
    ¬ alternating_tverberg_tolerant d r 0 (n+s+1) := by
  classical
  have hn : 0 < n := NeZero.pos _
  let π (l : Fin (n+s+1)) : Fin n :=
    ⟨min l.val (max j.val (l.val-(s+1))),by omega⟩
  have hπ : Monotone π := by
    intro l k hl
    change (π l).val ≤ (π k).val
    dsimp [π]
    omega
  have hπ' : Function.Surjective π := by
    intro l
    by_cases hl : l.val ≤ j.val
    · refine ⟨⟨l.val,by omega⟩,Fin.ext ?_⟩
      dsimp [π]; omega
    · refine ⟨⟨l.val+s+1,by omega⟩,Fin.ext ?_⟩
      dsimp [π]; omega
  let H (i : Fin r) := {x : Fin d → ℝ | b i < L i x}
  let U (l : Fin (n+s+1)) := ⋂ i : Fin r, if p (π l) ∈ H i then H i else Set.univ
  have ho : ∀ l, IsOpen (U l) := by
    intro l
    apply isOpen_iInter_of_finite
    intro i
    split
    · exact isOpen_lt continuous_const (L i).continuous
    · exact isOpen_univ
  have hv (l) : p (π l) ∈ U l := by
    apply Set.mem_iInter.mpr
    intro i
    split
    · assumption
    · trivial
  obtain ⟨q,hq,hU⟩ := order_type_homogeneous_smoothing hd p hp π hπ hπ' U ho hv
  let k : Fin (n+s+1) := ⟨j.val+s+1-u,by omega⟩
  let g := finCycle k
  intro ht
  obtain ⟨x,hx⟩ := ht _ (order_type_homogeneous_even_cycle heven q hq k) ∅ (by simp)
  obtain ⟨i,hi⟩ := he x
  have hc : Convex ℝ (H i) := convex_halfSpace_gt (L i).toLinearMap.isLinear (b i)
  apply not_lt.mpr hi
  refine convexHull_min ?_ hc (Set.mem_iInter.mp hx (i+u-(j.val:Fin r)))
  rintro _ ⟨l,⟨hl,_⟩,rfl⟩
  have hcol : i + u = (j.val:Fin r) + l.val := by
    have eq : (l.val : Fin r) = i+u-(j.val:Fin r) := Fin.ext hl
    rw [eq]; abel
  have gg : (g l).val = (l.val + (j.val+s+1-u))%(n+s+1) := rfl
  have nn : (n : Fin r) = 0 := Fin.natCast_eq_zero.mpr hdv
  have good (t : Fin n) (a : t.val + u = j.val + l.val ∨
      t.val + u + n = j.val + l.val) : p t ∈ H i := by
    have e : (t.val:Fin r) + u = i + u := by
      rw [hcol,← Nat.cast_add,← Nat.cast_add]
      rcases a with a|a
      · rw [a]
      · rw [← a,Nat.cast_add _ n,nn,add_zero]
    rw [← add_right_cancel e]
    exact hg t
  have hm : p (π (g l)) ∈ H i := by
    by_cases h : l.val+j.val < n+u
    · rw [Nat.mod_eq_of_lt (by omega)] at gg
      by_cases z : l.val ≤ u
      · rw [show π (g l) = j by apply Fin.ext; dsimp [π]; omega]
        exact hpass l.val (by omega) i hcol
      · apply good
        left; dsimp [π]; omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at gg
      by_cases z : l.val < n+u
      · apply good
        right; dsimp [π]; omega
      · rw [show π (g l) = j by apply Fin.ext; dsimp [π]; omega]
        apply hpass (l.val-n) (by omega)
        rw [hcol,show (l.val:Fin r) = ((l.val-n:ℕ):Fin r) from by
          conv => lhs; rw [← Nat.sub_add_cancel (show n ≤ l.val by omega),Nat.cast_add,nn,add_zero]]
  have mem := Set.mem_iInter.mp (hU (g l)) i
  rw [if_pos hm] at mem
  exact mem
