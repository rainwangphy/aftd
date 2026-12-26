import AFTD.Prelude
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.ColoringProfileIndepRecurrence
import AFTD.Kb.Tcs.ColoringProfileWeightedFamily
import AFTD.Kb.Tcs.ColoringProfileDisjointMass
import AFTD.Kb.Tcs.GraphIndepPoly
import AFTD.Kb.Tcs.ColoringIsCoveredPair
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph

/-!
# graph_indep_tradeoff_radius

Topic: graphs   Node: 736702dc3932

Provenance: helper lemma. Step toward graph_indep_complement_growth_tradeoff (OP-4254), motivated by arXiv:1808.03932, §8.2 and final Problem 13.7.

For a nonempty graph with first signed independence zero r, the shifted reciprocal is nonnegative. At some positive z ≤ r the deletion recurrence has value one at the empty set, is nonnegative on all vertex subsets and vanishes on the full vertex set.
-/

namespace ComplementTrade
open Finset
variable {n : ℕ}

noncomputable def hood (G : SimpleGraph (Fin n)) (x : Fin n) : Finset (Fin n) :=
  by classical exact univ.filter fun y => x = y ∨ G.Adj x y

def Rec (G : SimpleGraph (Fin n)) (z : ℝ) (W : Finset (Fin n) → ℝ) : Prop :=
  W ∅ = 1 ∧ ∀ (T : Finset (Fin n)) (x : Fin n), x ∉ T →
    W (insert x T) = W T - z * W (T \ hood G x)

def Good (G : SimpleGraph (Fin n)) (R : ℝ) : Prop :=
  ∃ (z : ℝ) (W : Finset (Fin n) → ℝ), 0 < z ∧ z ≤ R ∧ Rec G z W ∧ W univ = 0 ∧ ∀ T, 0 ≤ W T

def Ordered (G : SimpleGraph (Fin n)) : Prop :=
  ∀ i j k : Fin n, i < j → i ≠ k → G.Adj j k → G.Adj i k
lemma cover (G : SimpleGraph (Fin n)) :
    ∃ F : Finset (Finset (Fin n)), G = coloring_profile_covered_graph F := by
  classical
  let F := univ.filter fun S : Finset (Fin n) => ∃ i j, G.Adj i j ∧ S = {i,j}
  refine ⟨F,?_⟩
  ext a b
  constructor
  · intro h
    exact ⟨h.ne,{a,b},mem_toList.mpr (mem_filter.mpr ⟨mem_univ _,a,b,h,rfl⟩),
      by simp,by simp⟩
  · rintro ⟨hne,S,hS,ha,hb⟩
    obtain ⟨i,j,hij,rfl⟩ := (mem_filter.mp (mem_toList.mp hS)).2
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
      first | exact (hne rfl).elim | exact hij | exact hij.symm

lemma rec_eq {G : SimpleGraph (Fin n)} {z : ℝ} {W V : Finset (Fin n) → ℝ}
    (h : Rec G z W) (g : Rec G z V) (T : Finset (Fin n)) : W T = V T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · rw [h.1,g.1]
    have lt := erase_ssubset hx
    have he : (T.erase x \ hood G x) ⊂ T := Finset.ssubset_of_subset_of_ssubset sdiff_subset lt
    have e := h.2 _ x (notMem_erase x T)
    rw [insert_erase hx,ih _ lt,ih _ he,← g.2 _ x (notMem_erase x T),insert_erase hx] at e
    exact e

lemma eval_rec (G : SimpleGraph (Fin n)) (z : ℝ) (W : Finset (Fin n) → ℝ)
    (hw : Rec G z W) :
    letI : DecidableRel G.Adj := Classical.decRel _
    W univ = (graph_indep_poly G).eval (-z) := by
  classical
  obtain ⟨F,rfl⟩ := cover G
  obtain ⟨V,he,h0,hv⟩ := coloring_profile_indep_recurrence F z
  refine (rec_eq hw (V := V) ⟨h0,?_⟩ univ).trans he
  intro T x hx
  rw [hv T x hx]
  congr 3
  ext y
  by_cases hy : y ∈ T
  · have hxy : x ≠ y := by rintro rfl; contradiction
    simp [hy,hood,coloring_profile_covered_graph,hxy,coloring_is_covered_pair,and_assoc]
  · simp [hy]

lemma touch (G : SimpleGraph (Fin n)) (z : ℝ) (hz : 0 < z)
    (bad : ∀ W, Rec G z W → W univ ≤ 0) : Good G z := by
  classical
  have hs (x y : Fin n) : x ∈ hood G y ↔ y ∈ hood G x := by
    simp only [hood,mem_filter,mem_univ,true_and]
    exact or_congr eq_comm (G.adj_comm y x)
  have hr (x) : x ∈ hood G x := by simp [hood]
  obtain ⟨V,he,hv⟩ := coloring_profile_weighted_family univ (hood G) (fun _ => z) hs
  have recV (s : ℝ) : Rec G (s * z) (fun A => V A s) :=
    ⟨he s,fun T x hx => hv T (subset_univ _) x (mem_univ _) hx s⟩
  have hb : V univ 1 ≤ 0 := bad _ (by simpa only [one_mul] using recV 1)
  obtain ⟨a,ha,ha0,hpos⟩ := ColoringMass.first_zero hs hr (fun _ _ => hz.le) he hv hb
  have ha' : 0 < a := by
    rcases ha.1.eq_or_lt with h|h
    · subst a
      have hv0 : ∀ T, V T 0 = 1 := by
        intro T
        induction T using Finset.induction_on with
        | empty => exact he _
        | @insert x T hx ih =>
          rw [hv T (subset_univ _) x (mem_univ _) hx, ih]; ring
      exact (one_ne_zero ((hv0 univ).symm.trans ha0)).elim
    exact h
  exact ⟨a*z,_,mul_pos ha' hz,mul_le_of_le_one_left hz.le ha.2,recV a,ha0,
    fun T => hpos a ⟨ha.1,le_rfl⟩ T (subset_univ _)⟩

lemma bounds (hn : 1 ≤ n) {G : SimpleGraph (Fin n)} {z : ℝ} {W : Finset (Fin n) → ℝ}
    (hz : 0 < z) (hw : Rec G z W) (he : W univ = 0) (hp : ∀ T, 0 ≤ W T) :
    0 ≤ z⁻¹ - 1 ∧ z⁻¹ - 1 ≤ (n : ℝ) - 1 := by
  have hu (T) : W T ≤ 1 := by
    induction T using Finset.induction_on with
    | empty => exact hw.1.le
    | @insert x T hx ih =>
      rw [hw.2 T x hx]
      exact (sub_le_self _ (mul_nonneg hz.le (hp _))).trans ih
  have hl (T : Finset (Fin n)) : 1 - (T.card : ℝ) * z ≤ W T := by
    induction T using Finset.induction_on with
    | empty => simp [hw.1]
    | @insert x T hx ih =>
      rw [hw.2 T x hx,card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
      linarith only [ih,mul_le_mul_of_nonneg_left (hu (T \ hood G x)) hz.le]
  have h := hl univ
  rw [he,card_univ,Fintype.card_fin] at h
  let x : Fin n := ⟨0,hn⟩
  have hh := hp (insert x ∅)
  rw [hw.2 _ x (notMem_empty _), empty_sdiff,hw.1] at hh
  rw [sub_nonneg,sub_le_sub_iff_right,← one_div,le_div_iff₀ hz, div_le_iff₀ hz]
  constructor <;> linarith

end ComplementTrade

open ComplementTrade in
theorem graph_indep_tradeoff_radius {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (r : ℝ) (hr : IsGraphIndepRadius G r) :
    Good G r ∧ 0 ≤ r⁻¹ - 1 := by
  have hg := touch G r hr.1 (fun W hw => ((eval_rec G r W hw).trans hr.2.1).le)
  refine ⟨hg,?_⟩
  obtain ⟨z,W,hz,hl,hw,he,hp⟩ := hg
  rcases hl.eq_or_lt with rfl|h
  · exact (bounds hn hz hw he hp).1
  · exact ((hr.2.2 z hz.le h).ne ((eval_rec G z W hw).symm.trans he).symm).elim
