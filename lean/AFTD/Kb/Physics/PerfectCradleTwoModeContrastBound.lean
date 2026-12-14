import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainUniformModeSandwich
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.Physics.SpringChainContrastLeIff
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# perfect_cradle_two_mode_contrast_bound

Topic: classical_mechanics   Node: 53e2d5360b67

Provenance: helper lemma. AFTD argument for OP-3551, a question posed here on arXiv:2008.01685, Phys. Rev. E 102, 023005 (2020), Sections III–V. The paper gives the odd-gap inverse construction. OP-3551 asks for contrast control in terms of the largest allowed gap D, uniformly in length. Quantitative two-frequency estimate for the lower direction, valid throughout the range n+1 ≥ (π/2)√D.

For natural numbers n≥2 and D with π²D≤4(n+1)², every m : Fin (n+1) → ℝ and k : Fin n → ℝ satisfying is_odd_gap_symmetric_spring_chain n D m k obeys 1+π²/(8(n+1)²) ≤ spring_chain_contrast m k.
-/

namespace CradleModes

theorem ratio {n : ℕ} (hn : 2 ≤ n)
    (m : Fin (n+1) → ℝ) (k : Fin n → ℝ) (hm : ∀ i, 0 < m i) (hk : ∀ i, 0 < k i)
    (ω : Fin (n+1) → ℝ) (h0 : ω 0 = 0) (hw : StrictMono ω)
    (hd : ∀ j, (spring_chain_stiffness k - (ω j)^2 • Matrix.diagonal m).det = 0) :
    let t := Real.pi / (2*((n:ℝ)+1))
    let a := ω ⟨1,by omega⟩
    let b := ω ⟨2,by omega⟩
    b ≤ spring_chain_contrast m k * (2 * Real.cos t * a) ∧
      2 * Real.cos t * a ≤ spring_chain_contrast m k * b := by
  obtain ⟨q, pq, hs⟩ := spring_chain_uniform_mode_sandwich (by omega) m k hm hk ω h0 hw hd
  let t := Real.pi / (2*((n:ℝ)+1))
  let a := ω ⟨1,by omega⟩
  let b := ω ⟨2,by omega⟩
  let R := spring_chain_contrast m k
  have pa : 0 < a := h0 ▸ hw (show (0 : Fin (n+1)) < ⟨1,by omega⟩ from by exact Nat.zero_lt_succ _)
  have pb : 0 < b := h0 ▸ hw (show (0 : Fin (n+1)) < ⟨2,by omega⟩ from by exact Nat.zero_lt_succ _)
  have pr : 0 < R := by
    obtain ⟨e,_⟩ := (spring_chain_contrast_le_iff m k hm hk R).mp le_rfl
    exact pos_of_mul_pos_left ((hm 0).trans_le (e 0 0)) (hm 0).le
  have tlt : t < Real.pi / 2 := by
    unfold t
    have pn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  have pt : 0 < t := by unfold t; positivity
  have ct : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], tlt⟩
  let u := 2 - 2 * Real.cos (2*t)
  let B := 2 * Real.cos t
  have pB : 0 < B := by unfold B; positivity
  have h1 : q * u ≤ R * a^2 ∧ a^2 ≤ R * q * u := by
    have h := hs ⟨1,by omega⟩
    norm_num only [Nat.cast_one, one_mul] at h
    rw [show Real.pi / ((n:ℝ)+1) = 2*t by unfold t; field_simp] at h
    exact h
  have h2 : q * (B^2 * u) ≤ R * b^2 ∧ b^2 ≤ R * q * (B^2 * u) := by
    have h := hs ⟨2,by omega⟩
    have e : 2 - 2 * Real.cos (2*Real.pi/((n:ℝ)+1)) = B^2 * u := by
      unfold B u
      rw [show 2*Real.pi/((n:ℝ)+1) = 2*(2*t) by unfold t; field_simp,
        Real.cos_two_mul, Real.cos_two_mul]
      ring
    norm_num only [Nat.cast_ofNat] at h
    rw [e] at h
    exact h
  change b ≤ R * (B*a) ∧ B*a ≤ R*b
  constructor
  · apply (sq_le_sq₀ pb.le (by positivity)).mp
    exact h2.2.trans (by
      convert mul_le_mul_of_nonneg_left h1.1 (show 0 ≤ R * B^2 by positivity) using 1 <;> ring)
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      (B*a)^2 ≤ R * (q * (B^2 * u)) := by
        rw [mul_pow]
        apply (mul_le_mul_of_nonneg_left h1.2 (sq_nonneg B)).trans
        exact le_of_eq (by ring)
      R * (q * (B^2 * u)) ≤ (R * b)^2 := by
        exact (mul_le_mul_of_nonneg_left h2.1 pr.le).trans_eq (by ring)

end CradleModes

namespace CradleModes

theorem cosine_bounds {t : ℝ} (pt : 0 < t) (ht : t < Real.pi / 2) :
    2 - t^2 ≤ 2 * Real.cos t ∧ (1+t^2/2) * Real.cos t ≤ 1 := by
  have pp := Real.pi_pos
  have p : 0 < t/2 := by positivity
  have s := Real.sin_pos_of_pos_of_lt_pi p (by linarith)
  have cs : ∀ x : ℝ, 0 < x → x < Real.pi / 2 → x * Real.cos x ≤ Real.sin x := by
    intro x h h'
    have eq := Real.le_tan h.le h'
    rw [Real.tan_eq_sin_div_cos] at eq
    exact (le_div_iff₀ (Real.cos_pos_of_mem_Ioo ⟨by linarith,h'⟩)).mp eq
  have ch : Real.cos t = 1 - 2 * Real.sin (t/2)^2 := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using Real.cos_two_mul_eq_one_sub (t/2)
  have sh : Real.sin t = 2 * Real.sin (t/2) * Real.cos (t/2) := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using Real.sin_two_mul (t/2)
  constructor
  · nlinarith [(sq_le_sq₀ s.le p.le).mpr (Real.sin_le p.le)]
  · have h := mul_le_mul_of_nonneg_left (cs t pt ht) pt.le
    rw [sh] at h
    nlinarith [mul_le_mul_of_nonneg_left (cs (t/2) p (by linarith)) s.le]

theorem round {a b D : ℕ} {t R : ℝ} (pa : 0 < a) (oa : Odd a) (ob : Odd b)
    (le : a ≤ D) (pt : 0 < t) (ht : t < Real.pi/2) (small : t^2 * D ≤ 1)
    (up : (a:ℝ) + b ≤ R * (2*Real.cos t*a))
    (lo : 2 * Real.cos t * a ≤ R * ((a:ℝ) + b)) :
    1 + t^2/2 ≤ R := by
  obtain ⟨lc,uc⟩ := cosine_bounds pt ht
  have pc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht⟩
  have ap : (0:ℝ) < a := by exact_mod_cast pa
  rcases le_or_gt a b with h | h
  · apply (mul_le_mul_iff_left₀ (show 0 < 2*Real.cos t*a by positivity)).mp
    have h' : (a:ℝ) ≤ b := by exact_mod_cast h
    exact le_trans (show _ ≤ (a:ℝ) + b by
      linarith only [mul_le_mul_of_nonneg_right uc ap.le,h']) up
  · have hg : (b:ℝ)+2 ≤ a := by
      exact_mod_cast (show b+2 ≤ a by rcases oa with ⟨u,rfl⟩; rcases ob with ⟨v,rfl⟩; omega)
    have ta : t^2 * a ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast le : (a:ℝ) ≤ D) (sq_nonneg t)).trans small
    apply (mul_le_mul_iff_left₀ (show 0 < (a:ℝ)+b by positivity)).mp
    refine (le_trans ?_ lo)
    linarith only [hg, ta, mul_le_mul_of_nonneg_right lc ap.le,
      mul_le_mul_of_nonneg_left (by linarith : (b:ℝ) ≤ a) (sq_nonneg t)]

end CradleModes

theorem perfect_cradle_two_mode_contrast_bound {n D : ℕ} (hn : 2 ≤ n)
    (hD : Real.pi^2 * D ≤ 4 * ((n:ℝ)+1)^2)
    (m : Fin (n+1) → ℝ) (k : Fin n → ℝ) (h : is_odd_gap_symmetric_spring_chain n D m k) :
    1 + Real.pi^2 / (8 * ((n:ℝ)+1)^2) ≤ spring_chain_contrast m k := by
  obtain ⟨hm,hk,_,_,ω,h0,hd,g⟩ := h
  have hw : StrictMono ω := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    obtain ⟨a,oa,_,e⟩ := g j
    apply sub_pos.mp
    rw [e]
    exact_mod_cast oa.pos
  obtain ⟨a,oa,ad,e⟩ := g ⟨0,by omega⟩
  obtain ⟨b,ob,_,f⟩ := g ⟨1,by omega⟩
  change ω ⟨1,_⟩ - ω 0 = (a:ℝ) at e
  change ω ⟨2,_⟩ - ω ⟨1,_⟩ = (b:ℝ) at f
  rw [h0, sub_zero] at e
  rw [e, sub_eq_iff_eq_add, add_comm (b:ℝ) (a:ℝ)] at f
  obtain ⟨up,lo⟩ := CradleModes.ratio hn m k hm hk ω h0 hw hd
  rw [e,f] at up lo
  let t := Real.pi / (2*((n:ℝ)+1))
  have ht : t < Real.pi/2 := by
    have pn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  have st : t^2 * D ≤ 1 := by
    unfold t
    field_simp
    linarith
  rw [show Real.pi^2 / (8 * ((n:ℝ)+1)^2) = t^2/2 by unfold t; field_simp; ring]
  exact CradleModes.round oa.pos oa ob ad (by unfold t; positivity) ht st up lo
