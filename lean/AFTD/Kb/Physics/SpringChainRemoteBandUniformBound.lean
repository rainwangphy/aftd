import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainRemoteWeightRatio
import AFTD.Kb.Physics.SpringChainResolventEnergyComparison
import AFTD.Kb.Physics.SpringChainResolventZeroStability
import AFTD.Kb.Physics.SpringChainStiffnessFromMassComparison
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_remote_band_uniform_bound

Topic: classical_mechanics   Node: 56f83cdf6c2c

Provenance: helper lemma. OP-3551, uniform contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Extending the length-independent argument to gap cap three.

Given B,C≥1, assume two reflection-symmetric spectral systems with increasing frequencies from zero, spacing ≥1/100, maximum Bn, shifts ≤4 supported where both frequencies are ≥n/B, and interval shift discrepancy at most C√length on each parity. With the spectral product normalization c, the mass lists m and M/c and the spring lists k and K/c compare in both directions by a constant depending only on B,C.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

namespace CradleRemote
noncomputable section
open Finset CradleScale Polynomial
variable {n : ℕ} {u v m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ}
    {A B D c d : ℝ}

def err (B D A : ℝ) := D+4*B^4*(1+A^2)

lemma err_ge (pD : 1≤D) (B A : ℝ) : 1 ≤ err B D A := by
  unfold err
  exact pD.trans (le_add_of_nonneg_right (by positivity))

lemma term {x y u v : ℝ} (pn : 0<(n:ℝ)) (pb : 1≤B) (pd : 1≤D)
    (px : 0≤x) (py : 0≤y)
    (near : u ≤ (n:ℝ)/(2*B) → u=v ∧ (B*n)^2*|y-x| ≤ D*u^2*x)
    (far : u≠v → (n:ℝ)/B ≤ v) :
    (B*n)^2*|y/v^2-x/u^2| ≤ D*x+4*B^4*(x+y) := by
  have bp : 0<B := by linarith
  by_cases h : u ≤ (n:ℝ)/(2*B)
  · obtain ⟨rfl,lo⟩ := near h
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [←sub_div,abs_div,abs_of_nonneg (sq_nonneg u),←mul_div_assoc]
    by_cases hu : u=0
    · rw [hu];simp;positivity
    rw [div_le_iff₀ (by positivity)]
    linarith only [lo]
  have su := lt_of_not_ge h
  have sv : (n:ℝ)/(2*B) ≤ v := by
    by_cases e : u=v
    · exact e ▸ su.le
    exact (div_le_div_of_nonneg_left pn.le bp (by linarith)).trans (far e)
  have hi (w t : ℝ) (pw : 0≤w) (ht : (n:ℝ)/(2*B) ≤ t) :
      (B*n)^2*(w/t^2) ≤ 4*B^4*w := by
    have pt : 0<t := lt_of_lt_of_le (by positivity) ht
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    have d := (div_le_iff₀ (by positivity)).mp ht
    have e := pow_le_pow_left₀ pn.le d 2
    linarith only [mul_le_mul_of_nonneg_left e (show 0≤B^2*w by positivity)]
  apply le_add_of_nonneg_of_le (by positivity)
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg _)).trans ?_
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity),mul_add]
  linarith only [hi y v py sv,hi x u px su.le]

lemma energy {p q : ℝ} (pa : 1≤A) (_pc : 0<c) (_pd : 0<d)
    (_hp : 0≤p) (hq : 0≤q) (r : c ≤ A*d) (s : d ≤ A*c)
    (h : p ≤ A*(c*q) ∧ c*q ≤ A*p) :
    d*q ≤ A^2*p ∧ p ≤ A^2*(d*q) := by
  have ap : 0≤A := by linarith
  constructor
  · linarith only [mul_le_mul_of_nonneg_right s hq,mul_le_mul_of_nonneg_left h.2 ap]
  · linarith only [h.1,mul_le_mul_of_nonneg_right r (show 0≤A*q by positivity)]

def factor (B D A : ℝ) := A*(2*A^2*(1+(err B D A)^2))

lemma mass (pn : 1 ≤ n) (pa : 1≤A) (pb : 1≤B) (pd : 1≤D)
    (V : CradleCuts.Spectral (fun j => u j^2) m k)
    (W : CradleCuts.Spectral (fun j => v j^2) M K)
    (hu : u 0=0) (hv : v 0=0) (mu : StrictMono u) (mv : StrictMono v)
    (high : ∀ i, v i ≤ B*n)
    (far : ∀ j, u j≠v j → (n:ℝ)/B ≤ u j ∧ (n:ℝ)/B ≤ v j)
    (pc : 0<c) (pw : 0<d) (r : c≤A*d) (s : d≤A*c)
    (scale : d*W.p 0=V.p 0)
    (low : ∀ j, u j ≤ (n:ℝ)/(2*B) →
      (B*n)^2 * |d*W.p j-V.p j| ≤ D*u j^2*V.p j)
    (comp : ∀ f : Polynomial ℝ, 2*f.natDegree ≤ n →
      let X := ∑ j, V.p j*f.eval (u j^2)^2
      let Y := c*(∑ j, W.p j*f.eval (v j^2)^2)
      X ≤ A*Y ∧ Y ≤ A*X)
    (i : Fin (n+1)) (hi : 2*i.val ≤ n) :
    m i ≤ factor B D A*(M i/c) := by
  let x := fun j => u j^2
  let y := fun j => v j^2
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0<n from pn)
  have bp : 0<B := by linarith
  have x0 : x 0=0 := by simp [x,hu]
  have y0 : y 0=0 := by simp [y,hv]
  have pos (t : Fin (n+1) → ℝ) (h : t 0=0) (l : StrictMono t) (j) (ne : j≠0) :
      0<t j^2 := by
    have : 0<t j := h ▸ l (lt_of_le_of_ne (Fin.zero_le j) ne.symm)
    positivity
  have ub (j) : y j ≤ (B*n)^2 := by
    have j0 : 0 ≤ v j := by simpa [hv] using mv.monotone (Fin.zero_le j)
    exact pow_le_pow_left₀ j0 (high j) 2
  obtain ⟨P,dP,vP⟩ := CradleScale.rows V
  obtain ⟨Q,dQ,vQ⟩ := CradleScale.rows W
  have energies (f : ℝ[X]) (df : f.natDegree ≤ i.val) :
      d*E W.p (ev y f) ≤ A^2*E V.p (ev x f) ∧
      E V.p (ev x f) ≤ A^2*(d*E W.p (ev y f)) :=
    energy pa pc pw (ep (fun j => (V.pp j).le) _) (ep (fun j => (W.pp j).le) _)
      r s (comp f (by omega))
  have h : d/M i ≤ 2*A^2*(1+(err B D A)^2)*(1/m i) := by
    refine spring_chain_resolvent_zero_stability V W x0 y0 (pos _ hu mu) (pos _ hv mv) i
      (dP i) (vP i) (dQ i) (vQ i) pw (one_le_pow₀ pa) (err_ge pd _ _)
      (by positivity : 0<(B*n)^2) ub scale energies ?_
    intro f df
    let a := fun j => V.p j * f.eval (x j)^2
    let b := fun j => d * (W.p j * f.eval (y j)^2)
    have z (j) : (B*n)^2*|b j/v j^2-a j/u j^2| ≤ D*a j+4*B^4*(a j+b j) := by
      have wp := W.pp j
      have vp := V.pp j
      refine term p pb pd (by unfold a;positivity) (by unfold b;positivity) ?_ (fun e => (far j e).2)
      intro hj
      have e : u j=v j := by
        by_contra ne
        exact ((div_lt_div_of_pos_left p bp (by linarith)).trans_le (far j ne).1).not_ge hj
      refine ⟨e,?_⟩
      have eq : y j=x j := by simp [y,x,e]
      unfold a b
      rw [eq,←mul_assoc,←sub_mul,abs_mul,abs_of_nonneg (sq_nonneg (f.eval (x j)))]
      linarith only [mul_le_mul_of_nonneg_right (low j hj) (sq_nonneg (f.eval (x j)))]
    have sum := sum_le_sum (s:=univ) (fun j _ => z j)
    rw [←mul_sum,sum_add_distrib,←mul_sum,←mul_sum,sum_add_distrib] at sum
    have t : ∑ j, b j ≤ A^2 * ∑ j, a j := by
      unfold b
      rw [←mul_sum];exact (energies f df).1
    have full := mul_le_mul_of_nonneg_left
      (abs_sum_le_sum_abs (fun j => b j/v j^2-a j/u j^2) univ) (sq_nonneg (B*n))
    have fin : (B*n)^2*|∑ j, (b j/v j^2-a j/u j^2)| ≤ err B D A * ∑ j, a j := by
      unfold err
      linarith only [full,sum,mul_le_mul_of_nonneg_left t (show 0≤4*B^4 by positivity)]
    rw [sum_sub_distrib] at fin
    simp only [a,b,x,y,mul_div_assoc,←mul_sum] at fin
    simpa only [E,ev,div_mul_eq_mul_div,mul_div_assoc] using fin
  have hm := V.hm i
  have hM := W.hm i
  unfold factor
  field_simp at h ⊢
  linarith only [mul_le_mul_of_nonneg_right r hm.le,
    mul_le_mul_of_nonneg_left h (show 0≤A by linarith)]

end
end CradleRemote

theorem spring_chain_remote_band_uniform_bound (C B : ℝ) (pc : 1 ≤ C) (pb : 1 ≤ B) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {n : ℕ}, 1 ≤ n →
    ∀ {u v m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ},
    ∀ (V : CradleCuts.Spectral (fun i => u i^2) m k)
      (W : CradleCuts.Spectral (fun i => v i^2) M K),
    u 0=0 → v 0=0 →
    (∀ i j : Fin (n+1), i ≤ j → ((j.val:ℝ)-i.val)/100 ≤ u j-u i) →
    (∀ i j : Fin (n+1), i ≤ j → ((j.val:ℝ)-i.val)/100 ≤ v j-v i) →
    (∀ j, |v j-u j| ≤ 4) →
    (∀ σ : ℝ, σ^2=1 → ∀ i j : Fin (n+1), i ≤ j →
      |∑ l ∈ Finset.Icc i j, (if (-1:ℝ)^l.val=σ then v l-u l else 0)| ≤
        C*Real.sqrt ((j.val:ℝ)+1-i.val)) →
    (∀ i, u i ≤ B*n) → (∀ i, v i ≤ B*n) →
    (∀ i, u i ≠ v i → (n:ℝ)/B ≤ u i ∧ (n:ℝ)/B ≤ v i) →
    (∀ i, m i.rev=m i) → (∀ i, M i.rev=M i) →
    (∀ i, k i.rev=k i) → (∀ i, K i.rev=K i) →
    ∀ c : ℝ, 0<c →
    c*(W.p 0*CradleWave.P (fun i => v i^2))=V.p 0*CradleWave.P (fun i => u i^2) →
    (∀ i, m i ≤ R*(M i/c) ∧ M i/c ≤ R*m i) ∧
    (∀ i, k i ≤ R*(K i/c) ∧ K i/c ≤ R*k i) := by
  obtain ⟨A,pa,compare⟩ := spring_chain_resolvent_energy_comparison C pc
  obtain ⟨D,pd,weight⟩ := spring_chain_remote_weight_ratio B pb
  let F := CradleRemote.factor B D A
  have pf : 1 ≤ F := by
    unfold F CradleRemote.factor
    have g : 1 ≤ 2*A^2 := by nlinarith
    exact one_le_mul_of_one_le_of_one_le pa (one_le_mul_of_one_le_of_one_le g (by nlinarith))
  refine ⟨F*A,one_le_mul_of_one_le_of_one_le pf pa,?_⟩
  intro n pn u v m M k K V W u0 v0 su sv short cost top top' far mm MM kk KK c cp scale
  obtain ⟨⟨a,b⟩,energy⟩ := compare pn V W u0 v0 su sv short cost c cp scale
  let d := V.p 0/W.p 0
  have pos := V.pp 0
  have pos' := W.pp 0
  have dp : 0<d := div_pos pos pos'
  have eq : d*W.p 0=V.p 0 := div_mul_cancel₀ _ pos'.ne'
  have lo : c≤A*d := by apply le_of_mul_le_mul_right _ pos'; rw [mul_assoc,eq]; exact a
  have hi : d≤A*c := by apply le_of_mul_le_mul_right _ pos'; rw [eq,mul_assoc];exact b
  have mu : StrictMono u := by
    intro i j h
    have : (i.val:ℝ)<j.val := by exact_mod_cast h
    linarith [su i j h.le]
  have mv : StrictMono v := by
    intro i j h
    have : (i.val:ℝ)<j.val := by exact_mod_cast h
    linarith [sv i j h.le]
  have short' (i) : |u i-v i| ≤ 4 := by rw [abs_sub_comm];exact short i
  have invf (j) (ne : v j ≠ u j) := (far j ne.symm).symm
  have invw := weight pn W V v0 u0 sv su short' top' top invf d⁻¹ (inv_pos.mpr dp)
    (by rw [←eq,inv_mul_cancel_left₀ dp.ne'])
  have row (i : Fin (n+1)) (l : 2*i.val ≤ n) :
      m i ≤ F*(M i/c) ∧ M i/c ≤ F*m i := by
    refine ⟨CradleRemote.mass pn pa pb pd V W u0 v0 mu mv top' far cp dp lo hi eq
      (weight pn V W u0 v0 su sv short top top' far d dp eq) energy i l,?_⟩
    have l' : c⁻¹ ≤ A*d⁻¹ := by
      rw [←one_div,←div_eq_mul_inv,div_le_div_iff₀ cp dp,one_mul]
      exact hi
    have h' : d⁻¹ ≤ A*c⁻¹ := by
      rw [←one_div,←div_eq_mul_inv,div_le_div_iff₀ dp cp,one_mul]
      exact lo
    have v := CradleRemote.mass pn pa pb pd W V v0 u0 mv mu top invf
      (inv_pos.mpr cp) (inv_pos.mpr dp) l' h' (by rw [←eq,inv_mul_cancel_left₀ dp.ne']) invw
      (fun f df => by
        dsimp only
        have u := energy f df
        dsimp only at u
        rw [mul_left_comm A c⁻¹,le_inv_mul_iff₀ cp,inv_mul_le_iff₀ cp,mul_left_comm c A]
        exact u.symm) i l
    rw [div_inv_eq_mul] at v
    rw [div_le_iff₀ cp,mul_assoc]
    exact v
  have mass (i) : m i ≤ F*(M i/c) ∧ M i/c ≤ F*m i := by
    by_cases l : 2*i.val ≤ n
    · exact row i l
    simpa only [mm i,MM i] using row i.rev (by rw [Fin.val_rev];omega)
  refine ⟨?_,spring_chain_stiffness_from_mass_comparison V W (by simp [u0]) (by simp [v0])
    mm MM kk KK (by linarith : 0<F) (by linarith : 0<A) cp scale energy mass⟩
  intro i
  have h : F ≤ F*A := le_mul_of_one_le_right (by linarith) pa
  exact ⟨(mass i).1.trans (mul_le_mul_of_nonneg_right h (div_pos (W.hm _) cp).le),
    (mass i).2.trans (mul_le_mul_of_nonneg_right h (V.hm _).le)⟩
