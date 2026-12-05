import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkRootedSpliceAsymptoticProfile
import AFTD.Kb.Tcs.SimpleWalkMeanHitCompleteGraph
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.SimpleWalkRootedSpliceGain
import AFTD.Kb.Tcs.SimpleWalkMeanHitDirichletRec

/-!
# simple_walk_clique_pendant_splice_phase_diagram

Topic: graphs   Node: a4fb9d649223

Provenance: helper lemma. Direct sign and critical-value consequence for the clique question OP-2995 proposed by AFTD in connection with arXiv:2611.34295, Section 3.

For a fixed clique of size p at least two and arms with smaller proportion x in (0,1/2], the joined-minus-split hitting index divided by the cube of total arm length has the explicit limit (p−1)x((16+4p)x²−(24+3p)x+12)/6. At half it is (p−1)(8−p)/24. For p≤8 it is positive on the open interval. For p≥9 it has precisely one zero there and goes from positive to negative. At p=8 and equal arms, the index difference divided by squared total arm length tends to 371/4.
-/

open Finset Filter
open scoped Topology
namespace RootSpliceClique

noncomputable def coefficient (p : ℕ) (x : ℝ) : ℝ :=
  ((p:ℝ)-1)*x/6 * ((16+4*p)*x^2-(24+3*p)*x+12)

theorem small (p : ℕ) (hp : 2 ≤ p) (h8 : p ≤ 8) (x : ℝ) (hx : 0 < x) (hh : x < 1/2) :
    0 < coefficient p x := by
  have hp' : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have he : (16+4*(p:ℝ))*x^2-(24+3*p)*x+12 =
      12*(1-2*x)^2+(8-p)*x*(3*(1-2*x)+2*x) := by ring
  have hh' : 0 < 1-2*x := by linarith
  have h8' : (0:ℝ) ≤ 8-p := sub_nonneg.mpr (by exact_mod_cast h8)
  unfold coefficient
  rw [he]
  positivity

theorem phase (p : ℕ) (hp : 9 ≤ p) : ∃ l : ℝ, 0 < l ∧ l < 1/2 ∧
    coefficient p l = 0 ∧
    (∀ x : ℝ, 0 < x → x < l → 0 < coefficient p x) ∧
    (∀ x : ℝ, l < x → x ≤ 1/2 → coefficient p x < 0) := by
  let h : ℝ := p-8
  have hpos : 0 < h := by dsimp [h]; exact sub_pos.mpr (by exact_mod_cast (show 8 < p by omega))
  let s := Real.sqrt (9*h^2+96*h)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s^2 = 9*h^2+96*h := Real.sq_sqrt (by positivity)
  have hgt : 3*h < s := by
    by_contra! he
    nlinarith only [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ 3*h+s by positivity),hsq,hpos]
  let u := (3*h+s)/24
  have hu : 0 < u := by dsimp [u]; positivity
  have hlarge : 0 < 12*u-3*h := by dsimp [u]; linarith only [hgt]
  have hroot : 12*u^2-3*h*u-2*h=0 := by dsimp [u]; nlinarith only [hsq]
  let l := 1/(u+2)
  have hd : 0 < u+2 := by positivity
  have hl : 0 < l := by dsimp [l]; positivity
  have hhalf : l < 1/2 := by dsimp [l]; apply (div_lt_div_iff₀ hd (by norm_num)).mpr; linarith
  have hf (x : ℝ) : coefficient p x = (((p:ℝ)-1)*x/6) *
      (1-(u+2)*x) * (12*(1-2*x)+(12*u-3*h)*x) := by
    unfold coefficient
    have he : (p:ℝ) = h+8 := by dsimp [h]; ring
    rw [he]
    linear_combination (h+8-1)*x^3/6 * hroot
  have hfac (x : ℝ) (hx : 0 < x) (hh : x ≤ 1/2) :
      0 < 12*(1-2*x)+(12*u-3*h)*x := by
    have h' : 0 ≤ 1-2*x := by linarith
    positivity
  have hfpos (x : ℝ) (hx : 0 < x) : 0 < ((p:ℝ)-1)*x/6 := by
    have : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
    positivity
  refine ⟨l,hl,hhalf,?_,?_,?_⟩
  · rw [hf]; dsimp [l]; field_simp [hd.ne'] <;> ring
  · intro x hx hxl
    have h' : 0 < 1-(u+2)*x := by
      have := (lt_div_iff₀ hd).mp hxl
      linarith
    rw [hf]; exact mul_pos (mul_pos (hfpos _ hx) h') (hfac _ hx (hxl.trans hhalf).le)
  · intro x hlx hx
    have h' : 1-(u+2)*x < 0 := by
      have := (div_lt_iff₀ hd).mp hlx
      linarith
    rw [hf]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hfpos _ (hl.trans hlx)) h') (hfac _ (hl.trans hlx) hx)

end RootSpliceClique

theorem simple_walk_clique_pendant_splice_phase_diagram :
    (∀ (p : ℕ) (hp : 2 ≤ p) (r : Fin p),
      let F := RootSpliceClique.coefficient p
      (∀ x : ℝ, 0 < x → x ≤ 1/2 →
        Tendsto (fun t : ℕ => let a := ⌊x*(t:ℝ)⌋₊
          (simple_walk_rooted_splice_gain (⊤ : SimpleGraph (Fin p)) r a (t-a):ℝ)/(t:ℝ)^3) atTop (𝓝 (F x))) ∧
      F (1/2) = ((p:ℝ)-1)*(8-p)/24 ∧
      (p ≤ 8 → ∀ x : ℝ, 0 < x → x < 1/2 → 0 < F x) ∧
      (9 ≤ p → ∃ l : ℝ, 0 < l ∧ l < 1/2 ∧ F l = 0 ∧
        (∀ x : ℝ, 0 < x → x < l → 0 < F x) ∧ (∀ x : ℝ, l < x → x ≤ 1/2 → F x < 0))) ∧
    (∀ r : Fin 8, Tendsto (fun k : ℕ =>
      (simple_walk_rooted_splice_gain (⊤ : SimpleGraph (Fin 8)) r k k:ℝ)/(2*(k:ℝ))^2) atTop (𝓝 (371/4))) := by
  constructor
  · intro p hp r
    letI : Nonempty (Fin p) := ⟨r⟩
    let G := (⊤ : SimpleGraph (Fin p))
    have hm : (G.edgeFinset.card:ℝ) = (p:ℝ)*(p-1)/2 := by
      have he := G.sum_degrees_eq_twice_card_edges
      simp only [G,SimpleGraph.complete_graph_degree,Fintype.card_fin,sum_const,card_univ,nsmul_eq_mul] at he
      have he' : (p:ℝ)*(p-1)=2*G.edgeFinset.card := by
        have heN : p*(p-1)=2*G.edgeFinset.card := he
        have heR := congrArg (Nat.cast : ℕ → ℝ) heN
        simpa only [Nat.cast_mul,Nat.cast_sub (show 1 ≤ p by omega),Nat.cast_one,Nat.cast_ofNat] using heR
      linarith
    refine ⟨?_,by dsimp [RootSpliceClique.coefficient]; ring,RootSpliceClique.small p hp,RootSpliceClique.phase p⟩
    intro x hx hh
    have he := (simple_walk_rooted_splice_asymptotic_profile p hp G SimpleGraph.connected_top r).1 x hx hh
    dsimp only at he
    rw [hm] at he
    convert he using 2 <;> dsimp [RootSpliceClique.coefficient] <;> ring
  · intro r
    let G := (⊤ : SimpleGraph (Fin 8))
    have hm : G.edgeFinset.card = 28 := by rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]; decide
    have hg := (simple_walk_rooted_splice_asymptotic_profile 8 (by decide) G SimpleGraph.connected_top r).2
    dsimp only at hg
    rw [hm] at hg
    have hv (v : Fin 8) : ((simple_walk_mean_hit G r v + simple_walk_mean_hit G v r : ℚ):ℝ)/(28:ℝ) =
        if v=r then 0 else 1/2 := by
      by_cases he : v=r
      · subst v; simp [(simple_walk_mean_hit_dirichlet_rec G r SimpleGraph.connected_top).1]
      · rw [if_neg he,simple_walk_mean_hit_complete_graph 8 v r (Ne.symm he),simple_walk_mean_hit_complete_graph 8 r v he]
        norm_num
    have hsum : (∑ v : Fin 8, if v=r then (0:ℝ) else 1/2)=7/2 := by
      rw [← sum_erase_add univ _ (mem_univ r)]
      simp only [if_true,add_zero]
      rw [sum_congr rfl (fun v hv => if_neg (mem_erase.mp hv).1),sum_const,card_erase_of_mem (mem_univ _)]
      norm_num
    norm_num only [Nat.cast_ofNat] at hg
    simp_rw [hv] at hg
    rw [hsum] at hg
    norm_num at hg
    exact hg
