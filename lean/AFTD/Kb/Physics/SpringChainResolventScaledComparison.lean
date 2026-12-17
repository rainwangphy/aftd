import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainResolventIntervalComparability
import AFTD.Kb.Physics.SpringChainResolventCoarseDoubling
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_resolvent_scaled_comparison

Topic: classical_mechanics   Node: 5319f3c95347

Provenance: helper lemma. OP-3551, uniform component contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Cap three, the central quadratic segment and reflected polynomial comparison.

Fix C≥1. Consider two spectral grids X²,Y² in [0,10⁷] such that after scaling X,Y by one common s>0 both frequency lists start at zero and have minimum spacing 1/100, maximum shift 4 and shift cost ≤C√length on each parity of every interval. There is a constant R depending only on C giving a two-sided comparison for ordinary energies and for energies divided by squared frequency plus a, every a>0, on all half-degree polynomials. Scale the second measure by c>0 matching the products times the weights at zero.
-/

open Finset
set_option maxHeartbeats 3400000
set_option maxRecDepth 3400

namespace CradleTightCompare
open CradleWalk
variable {n : ℕ} {x y m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ} {R c : ℝ}

lemma simple (px : ∀ j, 0 ≤ x j) (hx : ∀ j, x j ≤ 10^7)
    (pw : ∀ j, 0 ≤ m j) (p : Polynomial ℝ) :
    let E := ∑ j, m j*p.eval (x j)^2
    10^7*CradleWalk.norm x m (10^7) p ≤ E ∧ E ≤ 2*10^7*CradleWalk.norm x m (10^7) p := by
  intro E
  unfold E CradleWalk.norm CradleScale.E CradleScale.ev CradleScale.wt
  constructor
  · rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have t := px j
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg (pw j) t]
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have t := px j
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (hx j) (pw j)]

lemma raise {s t a b : ℝ} (pc : 0<c) (pr : 1 ≤ R) (h : a ≤ R*(c*b) ∧ c*b ≤ R*a)
    (u : 10^7*a ≤ s ∧ s ≤ 2*10^7*a) (v : 10^7*b ≤ t ∧ t ≤ 2*10^7*b) :
    s ≤ 2*R*(c*t) ∧ c*t ≤ 2*R*s := by
  have rp : 0<R := by linarith
  constructor
  · linarith only [h.1,u.2,mul_le_mul_of_nonneg_left v.1 (show 0 ≤ R*c by positivity)]
  linarith only [h.2,mul_le_mul_of_nonneg_left v.2 pc.le,mul_le_mul_of_nonneg_left u.1 rp.le]
end CradleTightCompare

theorem spring_chain_resolvent_scaled_comparison (C : ℝ) (pc : 1 ≤ C) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {n : ℕ}, 1 ≤ n →
    ∀ {X Y m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ},
    ∀ (V : CradleCuts.Spectral (fun i => X i^2) m k)
      (W : CradleCuts.Spectral (fun i => Y i^2) M K),
    ∀ s : ℝ, 0<s →
    let u := fun i => s*X i
    let v := fun i => s*Y i
    u 0=0 → v 0=0 →
    (∀ i j : Fin (n+1), i ≤ j → ((j.val:ℝ)-i.val)/100 ≤ u j-u i) →
    (∀ i j : Fin (n+1), i ≤ j → ((j.val:ℝ)-i.val)/100 ≤ v j-v i) →
    (∀ j, |v j-u j| ≤ 4) →
    (∀ σ : ℝ, σ^2=1 → ∀ i j : Fin (n+1), i ≤ j →
      |∑ l ∈ Finset.Icc i j, (if (-1:ℝ)^l.val=σ then v l-u l else 0)| ≤
        C*Real.sqrt ((j.val:ℝ)+1-i.val)) →
    (∀ j, X j^2 ≤ 10^7) → (∀ j, Y j^2 ≤ 10^7) →
    ∀ c : ℝ, 0<c →
    c*(W.p 0*CradleWave.P (fun i => Y i^2))=V.p 0*CradleWave.P (fun i => X i^2) →
    (∀ f : Polynomial ℝ, 2*f.natDegree ≤ n →
      let U := ∑ j, V.p j*f.eval (X j^2)^2
      let Z := c*(∑ j, W.p j*f.eval (Y j^2)^2)
      U ≤ R*Z ∧ Z ≤ R*U) ∧
    (∀ a : ℝ, 0<a → ∀ f : Polynomial ℝ, 2*f.natDegree ≤ n →
      let U := ∑ j, V.p j/(X j^2+a)*f.eval (X j^2)^2
      let Z := c*(∑ j, W.p j/(Y j^2+a)*f.eval (Y j^2)^2)
      Z ≤ R*U ∧ U ≤ R*Z) := by
  obtain ⟨R,pr,h⟩ := spring_chain_resolvent_interval_comparability C pc
  refine ⟨2*R,by linarith,?_⟩
  intro n pn X Y m M k K V W s ps u v u0 v0 su sv short cost hx hy c cp scale
  have rev (σ : ℝ) (hs : σ^2=1) (l j : Fin (n+1)) (le : l ≤ j) :
      |∑ t ∈ Finset.Icc l j, (if (-1:ℝ)^t.val=σ then u t-v t else 0)| ≤
        C*Real.sqrt ((j.val:ℝ)+1-l.val) := by
    have e (t : Fin (n+1)) : (if (-1:ℝ)^t.val=σ then u t-v t else 0) =
        -(if (-1:ℝ)^t.val=σ then v t-u t else 0) := by split <;> ring
    simp_rw [e]
    rw [Finset.sum_neg_distrib,abs_neg]
    exact cost _ hs _ _ le
  have a : CradleWalk.Bound u v R := by
    intro a b d e V' W'
    exact h pn V' W' u0 v0 su sv short cost
  have b : CradleWalk.Bound v u R := by
    intro a b d e V' W'
    exact h pn V' W' v0 u0 sv su (fun j => by rw [abs_sub_comm];exact short j) rev
  have fwd := CradleWalk.stretch (u:=X) (v:=Y) s ps a V W c cp scale
  have back := CradleWalk.stretch (u:=Y) (v:=X) s ps b W V c⁻¹ (inv_pos.mpr cp)
    (by rw [←scale,inv_mul_cancel_left₀ cp.ne'])
  have reverse (t : ℝ) (pt : 0<t) (p : Polynomial ℝ) (dp : 2*p.natDegree ≤ n) :
      (∑ j, V.p j/(X j^2+t)*p.eval (X j^2)^2) ≤
      R*(c*(∑ j, W.p j/(Y j^2+t)*p.eval (Y j^2)^2)) := by
    have l := back t pt p dp
    rw [inv_mul_le_iff₀ cp,mul_left_comm c] at l
    exact l
  constructor
  · intro p dp
    have h := CradleTightCompare.simple (fun _ => sq_nonneg _) hx (fun j => (V.pp j).le) p
    have w := CradleTightCompare.simple (fun _ => sq_nonneg _) hy (fun j => (W.pp j).le) p
    exact CradleTightCompare.raise cp pr
      ⟨reverse _ (by norm_num : (0:ℝ) < 10^7) p dp,fwd _ (by norm_num : (0:ℝ)<10^7) p dp⟩ h w
  intro t pt p dp
  have l := fwd t pt p dp
  have r := reverse t pt p dp
  exact ⟨l.trans (mul_le_mul_of_nonneg_right (by linarith)
    (sum_nonneg fun j _ => mul_nonneg (div_nonneg (V.pp j).le (by positivity)) (sq_nonneg _))),
    r.trans (mul_le_mul_of_nonneg_right (by linarith)
      (mul_nonneg cp.le (sum_nonneg fun j _ => mul_nonneg (div_nonneg (W.pp j).le (by positivity)) (sq_nonneg _))))⟩
