import AFTD.Prelude
import AFTD.Kb.Tcs.LollipopEdgeDensityParameter
import AFTD.Kb.Tcs.SimpleWalkIndexLeSharpQuinticWithDensityPenalty
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex

/-!
# simple_walk_near_maximal_index_edge_stability

Topic: graphs   Node: dea74e4dbf5f

Provenance: helper lemma. Near-extremal graph structure for OP-2435, arXiv:2611.34295, section 3, and the fixed-size distance comparison in https://arxiv.org/html/2411.13439v1, section 4.

Any graph within the proved fourth-order lower remainder of the sharp maximum has matched clique order p within sqrt(70n) of (1+sqrt(21))n/10 and edge count within n(sqrt(70n)+1) of (11+sqrt(21))n²/100.
-/

open Finset

theorem simple_walk_near_maximal_index_edge_stability (n : ℕ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hc : G.Connected)
    (hnear : ((51:ℝ)/3125+7*Real.sqrt 21/6250)*(n:ℝ)^5-(n:ℝ)^4 ≤
      (simple_walk_hitting_time_index G : ℝ)) :
    let a := (1+Real.sqrt 21)/10
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ n ∧ p.choose 2+(n-p) ≤ G.edgeFinset.card ∧ G.edgeFinset.card ≤ p.choose 2+n ∧
      ((p:ℝ)-a*n)^2 ≤ 70*(n:ℝ) ∧
      |(G.edgeFinset.card:ℝ)-(11+Real.sqrt 21)*(n:ℝ)^2/100| ≤
        (n:ℝ)*(Real.sqrt (70*(n:ℝ))+1) := by
  let a := (1+Real.sqrt 21)/10
  let c : ℝ := 51/3125+7*Real.sqrt 21/6250
  let m := G.edgeFinset.card
  have h₀ := hc.card_vert_le_card_edgeSet_add_one
  have h₁ := G.card_edgeFinset_le_card_choose_two
  rw [Fintype.card_fin] at h₁
  have hm : n ≤ m+1 := by simpa only [m,Nat.card_eq_fintype_card,Fintype.card_fin,SimpleGraph.edgeFinset_card] using h₀
  obtain ⟨p,hp,hpn,hfit,hcap⟩ := lollipop_edge_density_parameter n m hn hm h₁
  refine ⟨p,hp,hpn,hfit,hcap,?_⟩
  have h := simple_walk_index_le_sharp_quintic_with_density_penalty n p (n-p) G hc hp (by omega) hfit hcap
  change (simple_walk_hitting_time_index G:ℝ)+(n:ℝ)^3*((p:ℝ)-a*n)^2/20 ≤ c*(n:ℝ)^5+5*(n:ℝ)^4/2 at h
  change c*(n:ℝ)^5-(n:ℝ)^4 ≤ _ at hnear
  have hN : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpN : (p:ℝ) ≤ n := by exact_mod_cast hpn
  have hadd : (n:ℝ)^3*((p:ℝ)-a*n)^2 ≤ (n:ℝ)^3*(70*n) := by linarith only [h,hnear]
  have hsq := le_of_mul_le_mul_left hadd (by positivity : 0 < (n:ℝ)^3)
  refine ⟨hsq,?_⟩
  let R := Real.sqrt (70*(n:ℝ))
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R^2=70*(n:ℝ) := Real.sq_sqrt (by positivity)
  have hap : |(p:ℝ)-a*n|≤R := by
    apply (sq_le_sq₀ (abs_nonneg _) hR).mp
    rwa [sq_abs,hR2]
  have hroot := Real.sq_sqrt (show (0:ℝ) ≤ 21 by norm_num)
  have hrootpos := Real.sqrt_nonneg (21:ℝ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by dsimp [a]; nlinarith only [hroot,hrootpos]
  have hmult : |(p:ℝ)^2-(a*n)^2|≤2*(n:ℝ)*R := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (show 0 ≤ (p:ℝ)+a*n by positivity)]
    have hu : (p:ℝ)+a*n ≤ 2*n := by
      nlinarith only [hpN,mul_nonneg (sub_nonneg.mpr ha1) hN.le]
    have hh := mul_le_mul hap hu (show 0 ≤ (p:ℝ)+a*n by positivity) hR
    linarith only [hh]
  have heup : (m:ℝ) ≤ (p.choose 2:ℝ)+n := by exact_mod_cast hcap
  have helo : (p.choose 2:ℝ) ≤ (m:ℝ) := by exact_mod_cast (show p.choose 2 ≤ m by omega)
  rw [Nat.cast_choose_two] at heup helo
  have hcoef : (a*(n:ℝ))^2/2=(11+Real.sqrt 21)*(n:ℝ)^2/100 := by
    dsimp only [a]
    linear_combination (n:ℝ)^2/200*hroot
  change |(m:ℝ)-(11+Real.sqrt 21)*(n:ℝ)^2/100| ≤ (n:ℝ)*(R+1)
  rw [← hcoef,abs_le]
  obtain ⟨hlo,hhi⟩ := abs_le.mp hmult
  constructor <;> linarith only [hlo,hhi,helo,heup,hpN,show 0 ≤ (p:ℝ) by positivity]
