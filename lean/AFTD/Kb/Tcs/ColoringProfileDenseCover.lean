import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileDenseMid
import AFTD.Kb.Tcs.ColoringProfileDenseGap
import AFTD.Kb.Tcs.ColoringProfileFactorOfLimit
import AFTD.Kb.Tcs.C

/-!
# coloring_profile_dense_cover

Topic: information   Node: 4e5258c0d8cb

Provenance: helper lemma. Toward the dense factor bound for OP-3937, arXiv:2612.27023, Conjecture VII.14.

Two chains of checked rational cells certify the factor limit throughout 4/3≤M≤tR for a band of row counts with tp^(t−1)=1, p>0 and tR=t(1−p)+p+1/10000.
-/

set_option maxHeartbeats 2400000
namespace ColoringDense

def chain (accept : Cell → Bool) (l h : ℚ) : List Cell → Bool
  | [] => false
  | [c] => decide (c.m ≤ l) && accept c && decide (h ≤ c.n)
  | c::d::cs => decide (c.m ≤ l) && accept c && chain accept c.n h (d::cs)

lemma chain_member {accept : Cell → Bool} {l h : ℚ} {cs : List Cell} {x : ℝ}
    (checks : chain accept l h cs = true) (hx : (l:ℝ) ≤ x) (hx' : x ≤ h) :
    ∃ c, accept c = true ∧ (c.m:ℝ) ≤ x ∧ x ≤ c.n := by
  induction cs generalizing l with
  | nil => simp [chain] at checks
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at checks
      exact ⟨c,checks.1.2,((Rat.cast_le (K:=ℝ)).mpr checks.1.1).trans hx,
        hx'.trans ((Rat.cast_le (K:=ℝ)).mpr checks.2)⟩
    | cons d ds =>
      rw [chain] at checks
      simp only [Bool.and_eq_true,decide_eq_true_eq] at checks
      rcases le_total x (c.n:ℝ) with w|w
      · exact ⟨c,checks.1.2,((Rat.cast_le (K:=ℝ)).mpr checks.1.1).trans hx,w⟩
      exact ih checks.2 w

def covers (b : Band) (s : ℚ) (m k : List Cell) : Prop :=
  grid b ∧ chain (fun u => decide (mid b u)) (4/3) s m = true ∧
    chain (fun u => decide (gap b u)) 0 (b.h-s) k = true

instance (b : Band) (s : ℚ) (m k : List Cell) : Decidable (covers b s m k) := by
  unfold covers; infer_instance

end ColoringDense
open ColoringDense

theorem coloring_profile_dense_cover {t : ℕ} {p R M : ℝ}
    {b : Band} {s : ℚ} {m k : List Cell}
    (hp : 0 < p) (he : t*p^(t-1) = 1) (hT : t*R=t*(1-p)+p+1/10000)
    (hm : 4/3 ≤ M) (hm' : M ≤ t*R)
    (h : covers b s m k) (hnt : b.N ≤ t) (htj : t ≤ b.J) :
    coloring_profile_factor_limit t R M := by
  have hb := bound hp he hT hnt htj h.1
  rcases lt_or_ge M (s:ℝ) with hl|hl
  · obtain ⟨c,hc,hmin,hmax⟩ := chain_member h.2.1 (by push_cast; exact hm) hl.le
    exact coloring_profile_dense_mid hp he hT hb (of_decide_eq_true hc) hmin hmax
  obtain ⟨c,hc,hmin,hmax⟩ := chain_member h.2.2
    (show ((0:ℚ):ℝ) ≤ t*R-M by push_cast; linarith)
    (by push_cast; linarith only [hb.hhi,hl])
  exact coloring_profile_dense_gap hb (of_decide_eq_true hc) hmin hmax
