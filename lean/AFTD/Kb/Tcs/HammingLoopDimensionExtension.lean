import AFTD.Prelude
import AFTD.Kb.Tcs.WengerCycleLengthLowerBound
import AFTD.Kb.Tcs.HammingGridLinePaths
import AFTD.Kb.Tcs.HammingGridPlanePath

/-!
# hamming_loop_dimension_extension

Topic: graphs   Node: eb3034dcefec

Provenance: helper lemma. OP-4852, IN-4003. Extends the incidence model of arXiv:2612.38329, Proposition 2.3 and Corollary 3.9. For the Hamilton case compare arXiv:2406.00401v1 Question 7.2 and the revised paper on page 13. See state/campaigns/hamming_incidence_cycle_lengths/product.md, experiments 102246 and 102899, and the OP-4398 technique of fixing both ends of each cell.

Suppose an alphabet has size q at least three, and dimension q admits line-rainbow cycles of all lengths from four to q^q except five. Then for each d at least q there are line-rainbow cycles of all lengths from four to q^d except five.
-/

set_option maxHeartbeats 1500000
open Finset
open WGS

lemma hamming_loop_relabel {F G : Type*} {d k : ℕ} (e : F ≃ G)
    (h : WGS.Loop F d k) : WGS.Loop G d k := by
  obtain ⟨x,t,close,hx,r⟩ := h
  refine ⟨fun i l => e (x i l), t, ?_, ?_, ⟨?_,?_⟩⟩
  · exact funext fun l => congrArg e (congrFun close l)
  · intro i hi j hj eq
    exact hx hi hj (funext fun l => e.injective (congrFun eq l))
  · intro i hi l ne
    exact congrArg e (r.step i hi l ne)
  · intro i hi j hj dir loc
    exact r.lines i hi j hj dir (fun l ne => e.injective (loc l ne))

private lemma hamming_map_values {F : Type*} [Fintype F]
    (a b c d : F) (diff : a ≠ b ↔ c ≠ d) :
    ∃ σ : Equiv.Perm F, σ a = c ∧ σ b = d := by
  classical
  by_cases eq : a=b
  · have eq' : c=d := by by_contra ne; exact diff.mpr ne eq
    exact ⟨Equiv.swap a c, by simp, by rw [← eq,← eq']; simp⟩
  have eq' := diff.mp eq
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun z : Bool => if z then a else b) (fun z => if z then c else d)
    (by intro i j; cases i <;> cases j <;> simp [eq,Ne.symm eq])
    (by intro i j; cases i <;> cases j <;> simp [eq',eq'.symm])
  exact ⟨σ,hσ true,hσ false⟩

private lemma hamming_line_path_of_loop {F : Type*} [Fintype F] {d m : ℕ}
    (hm : 0 < m) (h : WGS.Loop F d (m+1))
    (a b : Word d F) (j : Fin d) (ne : a ≠ b) (col : same a b j) :
    Path a b m := by
  obtain ⟨x,t,close,hx,r⟩ := h
  have off : same (x 0) (x m) (t m) := by
    have step := r.step m (by omega)
    rw [close] at step
    exact WGS.flip step
  have nd : x 0 ≠ x m := fun he =>
    hm.ne (hx (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) he)
  let π := Equiv.swap (t m) j
  have here : π (t m) = j := Equiv.swap_apply_left _ _
  apply WGS.permute π
  have agree (l : Fin d) : x 0 l ≠ x m l ↔ a (π l) ≠ b (π l) := by
    by_cases hl : l = t m
    · subst l
      rw [here]
      apply iff_of_true
      · intro eq
        exact nd (funext fun z => if h : z = t m then by rw [h]; exact eq else off z h)
      · intro eq
        exact ne (funext fun z => if h : z = j then by rw [h]; exact eq else col z h)
    · exact iff_of_false (fun h => h (off l hl))
        (fun h => h (col _ (fun eq => hl (π.injective (eq.trans here.symm)))))
  choose σ h0 hm' using fun l => hamming_map_values _ _ _ _ (agree l)
  refine ⟨fun i l => σ l (x i l),t,funext h0,funext hm',?_,⟨?_,?_⟩⟩
  · intro i hi u hu eq
    apply hx (Set.mem_Iio.mpr (Nat.lt_succ_of_le (Set.mem_Iic.mp hi)))
      (Set.mem_Iio.mpr (Nat.lt_succ_of_le (Set.mem_Iic.mp hu)))
    exact funext fun l => (σ l).injective (congrFun eq l)
  · intro i hi l hne
    exact congrArg (σ l) (r.step i (by omega) l hne)
  · intro i hi u hu dir loc
    exact r.lines i (by omega) u (by omega) dir (fun l hn => (σ l).injective (loc l hn))

theorem hamming_loop_dimension_extension (F : Type*) [Fintype F] (hq : 3 ≤ Fintype.card F)
    (base : ∀ k : ℕ, 4 ≤ k → k ≤ Fintype.card F ^ Fintype.card F → k ≠ 5 →
      WGS.Loop F (Fintype.card F) k)
    (d : ℕ) (hd : Fintype.card F ≤ d) (k : ℕ) (lo : 4 ≤ k)
    (hi : k ≤ Fintype.card F ^ d) (hne : k ≠ 5) : WGS.Loop F d k := by
  let _ : Nontrivial F := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let q := Fintype.card F
  have big (s : ℕ) (hs : q ≤ s) : 9 ≤ q ^ s := by
    have h3 : 3 ≤ q := hq
    exact (Nat.pow_le_pow_left h3 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have root : Rich F q (q^q - 1) := by
    intro a b j diff col m ok
    rcases ok with rfl | ⟨lower,upper⟩
    · exact WGS.edge diff col
    by_cases four : m = 4
    · subst m
      have h3 : 3 ≤ q := hq
      have short := hamming_grid_line_paths hq (q-2)
      rw [Nat.sub_add_cancel (by omega : 2 ≤ q)] at short
      have lb := Nat.mul_le_mul_left (2*Fintype.card F+1)
        (Nat.one_le_pow (q-2) (Fintype.card F) (by omega))
      rw [mul_one] at lb
      exact short a b j diff col 4 (.inr ⟨by decide, by omega⟩)
    exact hamming_line_path_of_loop (by omega)
      (base (m+1) (by omega) (by change m+1 ≤ q^q; omega) (by omega)) a b j diff col
  have rich (s : ℕ) (hs : q ≤ s) : Rich F s (q^s-1) := by
    induction s, hs using Nat.le_induction with
    | base => exact root
    | succ s hs ih =>
      have bs := big s hs
      have step := WGS.nextRich hq (by omega) (by omega) ih
      rw [Nat.sub_add_cancel (by omega : 1 ≤ q^s)] at step
      rw [pow_succ']
      exact step
  change q ≤ d at hd
  rcases hd.eq_or_lt with e | lt
  · subst d
    exact base k lo hi hne
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hs : q ≤ s := by omega
  have bs := big s hs
  refine WGS.loop hq (by omega) (by omega) (rich s hs) k lo ?_ hne
  rw [Nat.sub_add_cancel (by omega : 1 ≤ q^s)]
  rw [pow_succ'] at hi
  exact hi
