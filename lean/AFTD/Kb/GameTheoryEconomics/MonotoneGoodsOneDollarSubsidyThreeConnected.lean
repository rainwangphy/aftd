import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsidyThreeTriangleGrid
import AFTD.Kb.GameTheoryEconomics.SubsidyThreeDuplicateOfFailure
import AFTD.Kb.GameTheoryEconomics.SubsidyThreeTriangleNoCycle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsEnvyFreeWithSubsidy
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# monotone_goods_one_dollar_subsidy_three_connected

Topic: fair_division   Node: 87b00cf54174

Provenance: original. Related work: OP-4525, IN-2862. Three-agent case of the one-dollar question in arXiv:2612.40813, Section 6, with prescribed-order contiguity.

For any natural number m, including zero, the goods are the ordered set Fin m. Each of three agents has a real valuation of finite subsets of goods, monotone under inclusion, zero on the empty set, with every single insertion gain at most one. There exist an assignment σ from all goods to the three agents and payments p to the agents, such that the payments are nonnegative, every agent weakly prefers their own assigned bundle plus payment to any other assigned bundle plus its payment, every payment is at most one, and each fiber of σ is an interval. Precisely, for all goods x ≤ y ≤ z with σ(x) = σ(z), one has σ(x) = σ(y). Agents may appear in any order and may have empty bundles.
-/

set_option maxHeartbeats 1600000
namespace SubsidyLine
open Finset

variable {m : ℕ}
def cut (x y : ℕ) (e : Fin m) : Fin 3 :=
  if e.val < x then 0 else if e.val < y then 1 else 2

lemma interval (x y : ℕ) (a b c : Fin m) (hab : a ≤ b) (hbc : b ≤ c)
    (h : cut x y a = cut x y c) : cut x y a = cut x y b := by
  unfold cut at *
  split_ifs at * <;> omega

lemma piece (x y : ℕ) (π : Equiv.Perm (Fin 3)) (i : Fin 3) :
    bundle_of (fun e : Fin m => π.symm (cut x y e)) i =
      bundle_of (cut x y : Fin m → Fin 3) (π i) := by
  ext e
  simp [bundle_of, Equiv.symm_apply_eq]

lemma gain (v : Finset (Fin m) → ℝ)
    (hv : is_monotone_valuation v ∧ v ∅ = 0 ∧
      ∀ S e, v (insert e S) - v S ≤ 1)
    (σ τ : Fin m → Fin 3) (e : Fin m)
    (same : ∀ a, a ≠ e → σ a = τ a) (j : Fin 3) :
    v (bundle_of τ j) - v (bundle_of σ j) ≤ (if j = τ e then (1:ℝ) else 0) := by
  have sub (a : Fin m) (ha : a ∈ bundle_of τ j) (hne : a ≠ e) : a ∈ bundle_of σ j := by
    have ht : τ a = j := (mem_filter.mp ha).2
    exact mem_filter.mpr ⟨mem_univ _, (same _ hne).trans ht⟩
  split
  · have h : bundle_of τ j ⊆ insert e (bundle_of σ j) := by
      intro a ha
      by_cases he : a = e
      · exact mem_insert.mpr (Or.inl he)
      · exact mem_insert.mpr (Or.inr (sub a ha he))
    linarith only [hv.1.2 _ _ h, hv.2.2 (bundle_of σ j) e]
  · rename_i h
    apply sub_nonpos.mpr
    apply hv.1.2
    intro a ha
    apply sub a ha
    intro h'
    subst a
    exact h (mem_filter.mp ha).2.symm

def Step (v : Fin 3 → Finset (Fin m) → ℝ) (σ τ : Fin m → Fin 3) (l : Fin 2) :=
  ∀ i j, (if j = l.succ then (-1:ℝ) else 0) ≤ v i (bundle_of τ j) - v i (bundle_of σ j) ∧
    v i (bundle_of τ j) - v i (bundle_of σ j) ≤ (if j = l.castSucc then (1:ℝ) else 0)

variable {v : Fin 3 → Finset (Fin m) → ℝ}
variable (hv : ∀ i, is_monotone_valuation (v i) ∧ v i ∅ = 0 ∧
      ∀ (S : Finset (Fin m)) (e : Fin m), v i (insert e S) - v i S ≤ 1)
include hv

lemma step (σ τ : Fin m → Fin 3) (e : Fin m) (l : Fin 2) (before : σ e = l.succ)
    (after : τ e = l.castSucc) (same : ∀ a, a ≠ e → σ a = τ a) : Step v σ τ l := by
  intro i j
  have lo := gain _ (hv i) τ σ e (fun a ha => (same _ ha).symm) j
  have hi := gain _ (hv i) σ τ e same j
  rw [before] at lo
  rw [after] at hi
  refine ⟨?_,hi⟩
  split_ifs at * <;> linarith

lemma first {a b : ℕ} (ha : a < b) (hb : b ≤ m) :
    Step v (cut a b) (cut (a+1) b) 0 := by
  refine step hv _ _ ⟨a,by omega⟩ 0 ?_ ?_ ?_
  · simp [cut,ha]
  · simp [cut]
  · intro e he
    have hx : e.val ≠ a := fun h => he (Fin.ext h)
    unfold cut
    split_ifs <;> omega

lemma second {a b : ℕ} (ha : a ≤ b) (hb : b < m) :
    Step v (cut a b) (cut a (b+1)) 1 := by
  refine step hv _ _ ⟨b,hb⟩ 1 ?_ ?_ ?_
  · simp [cut,show ¬ b < a by omega]
  · simp [cut,show ¬ b < a by omega]
  · intro e he
    have hx : e.val ≠ b := fun h => he (Fin.ext h)
    unfold cut
    split_ifs <;> omega

omit hv in
lemma moveNeutral : ∀ (k : Fin 3) (d : Fin 3 → Fin 3),
    (univ.filter fun i => d i = k).card = 2 →
      ∃ a b : Fin 3, ∀ i, d i ≠ k → Equiv.swap a b i = d i := by
  decide

lemma needed (σ : Fin m → Fin 3) (k : Fin 3) (d : Fin 3 → Fin 3)
    (hd : (univ.filter fun i => d i = k).card = 2)
    (hw : ∀ π : Equiv.Perm (Fin 3), (∑ i, v i (bundle_of σ (π i))) + 1 <
      ∑ i, v i (bundle_of σ (d i))) : ∃ e, σ e = k := by
  by_contra! h
  have empty : bundle_of σ k = ∅ := by ext e; simp [bundle_of,h]
  obtain ⟨a,b,hs⟩ := moveNeutral k d hd
  have sub : (∑ i, v i (bundle_of σ (d i))) ≤ ∑ i, v i (bundle_of σ (Equiv.swap a b i)) := by
    refine sum_le_sum ?_
    intro i _
    by_cases he : d i = k
    · rw [he,empty]
      exact (hv i).1.2 _ _ (empty_subset _)
    · rw [hs i he]
  linarith only [sub,hw (Equiv.swap a b)]
end SubsidyLine

theorem monotone_goods_one_dollar_subsidy_three_connected {m : ℕ}
    (v : Fin 3 → Finset (Fin m) → ℝ)
    (hv : ∀ i, is_monotone_valuation (v i) ∧ v i ∅ = 0 ∧
      ∀ (S : Finset (Fin m)) (e : Fin m), v i (insert e S) - v i S ≤ 1) :
    ∃ (σ : Fin m → Fin 3) (p : Fin 3 → ℝ),
      is_envy_free_with_subsidy v σ p ∧ (∀ i, p i ≤ 1) ∧
      ∀ x y z : Fin m, x ≤ y → y ≤ z → σ x = σ z → σ x = σ y := by
  classical
  by_contra bad
  let w (a b : ℕ) (i j : Fin 3) := v i (bundle_of (SubsidyLine.cut a b : Fin m → Fin 3) j)
  have fail (a b : ℕ) : ¬ ∃ (π : Equiv.Perm (Fin 3)) (p : Fin 3 → ℝ),
      (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧ ∀ i j, w a b i (π j) + p j ≤ w a b i (π i) + p i := by
    rintro ⟨π,p,hp,he⟩
    apply bad
    refine ⟨fun e => π.symm (SubsidyLine.cut a b e),p,⟨fun i => (hp i).1,?_⟩,fun i => (hp i).2,?_⟩
    · intro i j
      rw [SubsidyLine.piece,SubsidyLine.piece]
      exact he i j
    · intro x y z hxy hyz hxz
      exact congrArg π.symm (SubsidyLine.interval a b x y z hxy hyz (π.symm.injective hxz))
  choose k d hd hw using fun a b => subsidy_three_duplicate_of_failure (w a b) (fail a b)
  have need (a b : ℕ) := SubsidyLine.needed hv (SubsidyLine.cut a b) (k a b) (d a b)
    (hd a b) (hw a b)
  have left (b : ℕ) (_ : b ≤ m) : k 0 b ≠ 0 := by
    obtain ⟨e,he⟩ := need 0 b
    rw [← he]
    unfold SubsidyLine.cut
    split_ifs <;> omega
  have diag (a : ℕ) (_ : a ≤ m) : k a a ≠ 1 := by
    obtain ⟨e,he⟩ := need a a
    rw [← he]
    unfold SubsidyLine.cut
    split_ifs <;> omega
  have top (a : ℕ) (_ : a ≤ m) : k a m ≠ 2 := by
    obtain ⟨e,he⟩ := need a m
    rw [← he]
    unfold SubsidyLine.cut
    split_ifs <;> omega
  obtain ⟨a,b,ha,hb,H⟩ := subsidy_three_triangle_grid m k left diag top
  rcases H with h|⟨hlt,h⟩
  · apply subsidy_three_triangle_no_cycle
      ![w a b,w a (b+1),w (a+1) (b+1)] 1 0 (by decide)
      (SubsidyLine.second hv ha hb) (SubsidyLine.first hv (Nat.lt_succ_of_le ha) hb) _ h
      ![d a b,d a (b+1),d (a+1) (b+1)]
    · intro t
      fin_cases t
      · exact hd a b
      · exact hd a (b+1)
      · exact hd (a+1) (b+1)
    · intro t
      fin_cases t
      · exact hw a b
      · exact hw a (b+1)
      · exact hw (a+1) (b+1)
  · apply subsidy_three_triangle_no_cycle
      ![w a b,w (a+1) b,w (a+1) (b+1)] 0 1 (by decide)
      (SubsidyLine.first hv hlt hb.le) (SubsidyLine.second hv hlt hb) _ h
      ![d a b,d (a+1) b,d (a+1) (b+1)]
    · intro t
      fin_cases t
      · exact hd a b
      · exact hd (a+1) b
      · exact hd (a+1) (b+1)
    · intro t
      fin_cases t
      · exact hw a b
      · exact hw (a+1) b
      · exact hw (a+1) (b+1)
