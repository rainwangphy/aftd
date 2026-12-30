import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.FairEf1NecklaceOfConvexScore
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsFairNecklaceSplitting
import AFTD.Kb.GameTheoryEconomics.IsEf1NecklaceSplitting
import AFTD.Kb.GameTheoryEconomics.OpenNecklaceCuts

/-!
# fair_ef1_necklace_of_forest_score

Topic: fair_division   Node: a60c87252d24

Provenance: helper lemma. OP-3243, arXiv:2612.09956 Conjecture 1.2 and Section 6.2. A step in the investigation of quota rounding for common valuations.

Let n,t,k,m,L be natural numbers with n=t m and m positive. Fix any coloring of the n ordered beads by k colors and one shared nonnegative real valuation. Assume that for every continuous real function f of an n-dimensional real vector, there exist a nonnegative real t by n matrix x and a map g from beads to beads with the following properties. Every row sum is m, every column sum is one, the sum in each color is the same for every row, and f takes the same value on all rows. The color of b equals the color of g(b). Join row i to block a if some b with g(b)=a has x(i,b)>0. This bipartite graph is a forest, in the sense that every nonempty set of edges has an edge with an endpoint on no other edge of that set. Every fair assignment choosing for each bead b a row i with x(i,b)>0 has at most L transitions between adjacent beads. Then there exists an assignment of the beads to the t recipients using at most L transitions on the open line, fair (equal counts per color) and EF1 (for each ordered pair i,j the load of i is at least the load of j after removing at most one bead of j).
-/

set_option maxHeartbeats 700000
set_option maxRecDepth 4000

namespace NecklaceForest
open Finset
variable {n t k : ℕ}

/-- Incidences with positive support form a bipartite forest, expressed by
the existence of a leaf in every nonempty set of edges. -/
def sparse (x : Fin t → Fin n → ℝ) (g : Fin n → Fin n) : Prop :=
  ∀ D : Finset (Fin t × Fin n), D.Nonempty →
    (∀ e ∈ D, ∃ b, g b = e.2 ∧ 0 < x e.1 b) →
    ∃ e ∈ D, (∀ z ∈ D, z.1 = e.1 → z = e) ∨ (∀ z ∈ D, z.2 = e.2 → z = e)

lemma flow (x : Fin t → Fin n → ℝ) (g : Fin n → Fin n)
    (h : sparse x g)
    (d : Fin t → Fin n → ℝ) (hr : ∀ i, ∑ a, d i a = 0)
    (hc : ∀ a, ∑ i, d i a = 0)
    (hd : ∀ i a, d i a ≠ 0 → ∃ b, g b = a ∧ 0 < x i b) :
    ∀ i a, d i a = 0 := by
  classical
  let D := univ.filter fun z : Fin t × Fin n => d z.1 z.2 ≠ 0
  have mem (i : Fin t) (a : Fin n) : (i,a) ∈ D ↔ d i a ≠ 0 := by simp [D]
  intro i a
  by_contra he
  obtain ⟨⟨j,c⟩,hj,hl⟩ := h D ⟨(i,a),(mem i a).2 he⟩
    (fun e he => hd _ _ ((mem _ _).1 he))
  apply (mem j c).1 hj
  rcases hl with l|l
  · rw [← hr j, sum_eq_single c]
    · intro b _ hbc
      by_contra hn
      exact hbc (congrArg Prod.snd (l (j,b) ((mem j b).2 hn) rfl))
    · simp
  · rw [← hc c, sum_eq_single j]
    · intro b _ hbj
      by_contra hn
      exact hbj (congrArg Prod.fst (l (b,c) ((mem b c).2 hn) rfl))
    · simp

lemma group_sum (g : Fin n → Fin n) (y : Fin n → ℝ) :
    ∑ a, (∑ b, if g b = a then y b else 0) = ∑ b, y b := by
  rw [sum_comm]
  simp

lemma balance {m : ℕ} (x : Fin t → Fin n → ℝ) (g : Fin n → Fin n)
    (h : sparse x g) (hx : ∀ i b, 0 ≤ x i b)
    (hr : ∀ i, ∑ b, x i b = m) (hc : ∀ b, ∑ i, x i b = 1)
    (σ : Fin n → Fin t) (hp : ∀ b, 0 < x (σ b) b)
    (hm : ∀ i, (bundle_of σ i).card = m) :
    ∀ i a, (∑ b, if g b = a then (if σ b = i then (1:ℝ) else 0) else 0) =
      ∑ b, if g b = a then x i b else 0 := by
  classical
  let y : Fin t → Fin n → ℝ := fun i b => if σ b = i then 1 else 0
  let d : Fin t → Fin n → ℝ := fun i a => ∑ b, if g b = a then y i b - x i b else 0
  have rd (i) : ∑ a, d i a = 0 := by
    have e : ∑ b, y i b = m := by
      simpa [y,bundle_of] using congrArg (Nat.cast : ℕ → ℝ) (hm i)
    dsimp [d]
    rw [group_sum, sum_sub_distrib,e,hr,sub_self]
  have cd (a) : ∑ i, d i a = 0 := by
    dsimp [d]
    rw [sum_comm]
    apply sum_eq_zero
    intro b _
    by_cases e : g b = a
    · simp only [e,if_true,sum_sub_distrib,hc]
      simp [y]
    · simp [e]
  have hd : ∀ i a, d i a ≠ 0 → ∃ b, g b = a ∧ 0 < x i b := by
    intro i a he
    by_contra! hh
    apply he
    apply sum_eq_zero
    intro b _
    by_cases e : g b = a
    · have h0 := (hh b e).antisymm (hx i b)
      have hne : σ b ≠ i := fun he => (hp b).ne' (he.symm ▸ h0)
      simp [e,y,h0,hne]
    · simp [e]
  intro i a
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  refine Eq.trans ?_ (flow x g h d rd cd hd i a)
  apply sum_congr rfl
  intro b _
  by_cases e : g b = a <;> simp [e,y]

lemma aggregate (g : Fin n → Fin n) (color : Fin n → Fin k)
    (hg : ∀ b, color b = color (g b)) (c : Fin k) (y : Fin n → ℝ) :
    ∑ b, (if color b = c then y b else 0) =
    ∑ a, (if color a = c then ∑ b, (if g b = a then y b else 0) else 0) := by
  have aux (a : Fin n) :
      (if color a = c then ∑ b, (if g b = a then y b else 0) else 0) =
      ∑ b, (if color a = c then (if g b = a then y b else 0) else 0) := by
    by_cases e : color a = c <;> simp [e]
  simp only [aux]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_eq_single (g b)]
  · rw [hg b, if_pos rfl]
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

end NecklaceForest

open Finset in
theorem fair_ef1_necklace_of_forest_score {n t k m L : ℕ} (hn : n = t * m) (hm : 0 < m)
    (color : Fin n → Fin k) (v : Fin n → ℝ) (hv : ∀ j, 0 ≤ v j)
    (split : ∀ f : (Fin n → ℝ) → ℝ, Continuous f →
      ∃ (x : Fin t → Fin n → ℝ) (g : Fin n → Fin n), (∀ i j, 0 ≤ x i j) ∧
        (∀ i, ∑ j, x i j = m) ∧ (∀ j, ∑ i, x i j = 1) ∧
        (∀ i j c, ∑ b, (if color b = c then x i b else 0) =
                    ∑ b, (if color b = c then x j b else 0)) ∧
        (∀ i j, f (x i) = f (x j)) ∧ (∀ b, color b = color (g b)) ∧
        (∀ D : Finset (Fin t × Fin n), D.Nonempty →
          (∀ e ∈ D, ∃ b, g b = e.2 ∧ 0 < x e.1 b) →
          ∃ e ∈ D, (∀ z ∈ D, z.1 = e.1 → z = e) ∨ (∀ z ∈ D, z.2 = e.2 → z = e)) ∧
        ∀ σ : Fin n → Fin t, (∀ j, 0 < x (σ j) j) →
          is_fair_necklace_splitting color σ → open_necklace_cuts σ ≤ L) :
    ∃ σ : Fin n → Fin t, open_necklace_cuts σ ≤ L ∧
      is_fair_necklace_splitting color σ ∧ is_ef1_necklace_splitting v σ := by
  obtain ⟨ε,he,f,cf,round⟩ := necklace_continuous_rounding hn hm v hv
  obtain ⟨x,g,hx,r,c,q,e,hg,forest,cuts⟩ := split f cf
  obtain ⟨σ,use,all⟩ := round x hx r c
  have hp : ∀ b, 0 < x (σ b) b := fun b => he.trans (use b)
  have h := NecklaceForest.balance x g forest hx r c σ hp (fun i => (all i).1)
  have fair : is_fair_necklace_splitting color σ := by
    intro i j a
    have E (u : Fin t) :
        (((bundle_of σ u).filter (fun b => color b = a)).card : ℝ) =
        ∑ b, (if color b = a then x u b else 0) := by
      let y : Fin n → ℝ := fun b => if σ b = u then 1 else 0
      have E₀ : (((bundle_of σ u).filter (fun b => color b = a)).card : ℝ) =
          ∑ b, (if color b = a then y b else 0) := by
        simp [y,bundle_of,filter_filter,← ite_and,and_comm]
      rw [E₀, NecklaceForest.aggregate g color hg a y, NecklaceForest.aggregate g color hg a (x u)]
      simp only [y, h]
    exact_mod_cast (E i).trans ((q i j a).trans (E j).symm)
  refine ⟨σ,cuts σ hp fair,fair,?_⟩
  intro i j
  obtain ⟨b,m,h⟩ := (all j).2.2
  exact Or.inr ⟨b,m,h.trans ((e j i).le.trans (all i).2.1)⟩
