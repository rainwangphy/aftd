import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainResolventParityComparison
import AFTD.Kb.Physics.SpringChainDilatedSpectralData
import AFTD.Kb.Physics.SpringChainLowBandRounding
import AFTD.Kb.Physics.SpringChainTwoParityIntervalNorm
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.Physics.SpringChainIntervalNormComparison
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_resolvent_interval_comparability

Topic: classical_mechanics   Node: 1f14feae384f

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Choose an integer H≥10⁷ C. Dilate both frequency lists by H and interpolate linearly over H steps. Consecutive grids differ by v−u at each label. Switch one parity at a time, so every intermediate grid has gaps at least H/100−8. Realize each intermediate spectral system via CradleLowPick.realize. Apply the one-parity estimate 2H times, with the scales telescoping. Pull back the polynomial by X/H² and use aH² for the spectral parameter. Reversing u and v gives the reverse inequality.

For C≥1 there exists R≥1 uniform in the length. Given spectral systems on frequencies u and v from zero, each with gaps at least 1/100, suppose all shifts have magnitude ≤4 and on each parity their sum over any interval of length L has magnitude ≤C√L. Scale the new weights by c>0 to preserve the weight at zero times the product of positive squared frequencies. For every a>0 the squared polynomial norm with weights divided by squared frequency plus a is at most R times the original through degree n/2.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
namespace CradleWalk
open Finset
noncomputable section
variable {n : ℕ} {u v w : Fin (n+1) → ℝ} {C G R S : ℝ}

def Spaced (G : ℝ) (u : Fin (n+1) → ℝ) :=
  ∀ i j : Fin (n+1), i ≤ j → G*((j.val:ℝ)-i.val) ≤ u j-u i

def Bound (u v : Fin (n+1) → ℝ) (R : ℝ) :=
    ∀ ⦃m M : Fin (n+1) → ℝ⦄ ⦃k K : Fin n → ℝ⦄,
    ∀ (V : CradleCuts.Spectral (fun i => u i^2) m k)
      (W : CradleCuts.Spectral (fun i => v i^2) M K),
    ∀ c : ℝ, 0<c →
    c*(W.p 0*CradleWave.P (fun i => v i^2))=V.p 0*CradleWave.P (fun i => u i^2) →
    ∀ a : ℝ, 0<a → ∀ p : Polynomial ℝ, 2*p.natDegree ≤ n →
    c*(∑ j, W.p j/(v j^2+a)*p.eval (v j^2)^2) ≤
      R*(∑ j, V.p j/(u j^2+a)*p.eval (u j^2)^2)

lemma inc (gp : 0<G) (sep : Spaced G u) : StrictMono u :=
  fun i j hij => sub_pos.mp (gp.trans_le (CradleOmit.spacing gp sep i j hij))

lemma prod_pos (mu : StrictMono u) (u0 : u 0=0) :
    0 < CradleWave.P (fun j => u j^2) := by
  have pu (i) : 0 ≤ u i := by simpa only [u0] using mu.monotone (Fin.zero_le i)
  exact CradleWave.pp (fun i j h => (sq_lt_sq₀ (pu i) (pu j)).mpr (mu h)) (by simp [u0])

lemma compose (mu : StrictMono u) (mv : StrictMono v) (u0 : u 0=0) (v0 : v 0=0)
    (ps : 0 ≤ S) (h : Bound u v R) (h' : Bound v w S) : Bound u w (R*S) := by
  intro m M k K V W c cp scale a pa p dp
  obtain ⟨m',k',⟨T⟩,-⟩ := CradleLowPick.realize v0 mv
  let d := V.p 0*CradleWave.P (fun j => u j^2)/(T.p 0*CradleWave.P (fun j => v j^2))
  have pos := mul_pos (T.pp 0) (prod_pos mv v0)
  have pd : 0 < d := div_pos (mul_pos (V.pp 0) (prod_pos mu u0)) pos
  have e : d*(T.p 0*CradleWave.P (fun j => v j^2)) = V.p 0*CradleWave.P (fun j => u j^2) :=
    div_mul_cancel₀ _ pos.ne'
  have f : c/d*(W.p 0*CradleWave.P (fun j => w j^2)) =
      T.p 0*CradleWave.P (fun j => v j^2) := by
    rw [div_mul_eq_mul_div,scale,←e,mul_div_cancel_left₀ _ pd.ne']
  have hh := h V T d pd e a pa p dp
  have gg := h' T W (c/d) (div_pos cp pd) f a pa p dp
  have hh' := mul_le_mul_of_nonneg_left gg pd.le
  rw [←mul_assoc,mul_div_cancel₀ _ pd.ne',mul_left_comm d] at hh'
  exact hh'.trans (by rw [mul_comm R,mul_assoc];exact mul_le_mul_of_nonneg_left hh ps)

def factor (C : ℝ) := 4+Real.exp (4*C+256)

lemma factor_pos (C : ℝ) : 0 < factor C := by unfold factor;positivity

lemma both (pn : 1 ≤ n) (pc : 1 ≤ C) (u0 : u 0=0) (v0 : v 0=0)
    (su : Spaced (6400*C+8) u) (sv : Spaced (6400*C+8) v)
    (short : ∀ j, |v j-u j| ≤ 4)
    (cost : ∀ σ : ℝ, σ^2=1 → ∀ i j : Fin (n+1), i ≤ j →
      |∑ l ∈ Finset.Icc i j, (if (-1:ℝ)^l.val=σ then v l-u l else 0)| ≤
        C*Real.sqrt ((j.val:ℝ)+1-i.val)) : Bound u v (factor C ^ 2) := by
  let t : Fin (n+1) → ℝ := fun j => if (-1:ℝ)^j.val=1 then u j else v j
  have t0 : t 0=0 := by simp [t,u0]
  have de (j : Fin (n+1)) : t j-u j = (if (-1:ℝ)^j.val= -1 then v j-u j else 0) := by
    rcases neg_one_pow_eq_or ℝ j.val with h|h <;> norm_num [t,h]
  have do' (j : Fin (n+1)) : v j-t j = (if (-1:ℝ)^j.val=1 then v j-u j else 0) := by
    unfold t
    split <;> simp
  have s (j) : |t j-u j| ≤ 4 := by rw [de];split <;> simp [short]
  have s' (j) : |v j-t j| ≤ 4 := by rw [do'];split <;> simp [short]
  have sep (w : Fin (n+1) → ℝ) (sw : Spaced (6400*C+8) w) : Spaced (6400*C) w := by
    intro i j hij
    have : (i.val:ℝ) ≤ j.val := by exact_mod_cast hij
    linarith [sw i j hij]
  have st : Spaced (6400*C) t := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl|lt
    · simp
    have : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from lt)
    linarith [su i j hij,(abs_le.mp (s i)).2,(abs_le.mp (s j)).1]
  rw [sq]
  refine compose (inc (by linarith : 0<6400*C+8) su) (inc (by linarith : 0<6400*C) st)
    u0 t0 (factor_pos C).le ?_ ?_
  · intro m M k K V W c
    refine spring_chain_resolvent_parity_comparison (c:=c) pn V W u0 t0 pc le_rfl (sep _ su) st
      (σ:=1) (by norm_num) (by intro j h; simp [t,h]) s ?_
    intro i j hij
    simp_rw [de]
    exact cost (-1) (by norm_num) i j hij
  · intro m M k K V W c
    refine spring_chain_resolvent_parity_comparison (c:=c) pn V W t0 v0 pc le_rfl st (sep _ sv)
      (σ:= -1) (by norm_num) (by intro j h; norm_num [t,h]) s' ?_
    intro i j hij
    simp_rw [do']
    exact cost 1 (by norm_num) i j hij

lemma path (pn : 1 ≤ n) (pc : 1 ≤ C) (u0 : u 0=0) (v0 : v 0=0)
    (su : ∀ i j : Fin (n+1), i ≤ j → ((j.val:ℝ)-i.val)/100 ≤ u j-u i)
    (sv : ∀ i j : Fin (n+1), i ≤ j → ((j.val:ℝ)-i.val)/100 ≤ v j-v i)
    (short : ∀ j, |v j-u j| ≤ 4)
    (cost : ∀ σ : ℝ, σ^2=1 → ∀ i j : Fin (n+1), i ≤ j →
      |∑ l ∈ Finset.Icc i j, (if (-1:ℝ)^l.val=σ then v l-u l else 0)| ≤
        C*Real.sqrt ((j.val:ℝ)+1-i.val)) (H : ℕ) (hp : 0<H) (big : 6400*C+8 ≤ (H:ℝ)/100) :
    Bound (fun j => H*u j) (fun j => H*v j) ((factor C ^ 2)^H) := by
  let x (t : ℕ) := fun i => ((H:ℝ)-t)*u i + (t:ℝ)*v i
  have z (t : ℕ) : x t 0 = 0 := by simp [x,u0,v0]
  have sep (t : ℕ) (ht : t≤H) : Spaced (6400*C+8) (x t) := by
    intro i j hij
    have d : 0 ≤ (j.val:ℝ)-i.val := sub_nonneg.mpr (by exact_mod_cast hij)
    have h : 0 ≤ (H:ℝ)-t := sub_nonneg.mpr (by exact_mod_cast ht)
    unfold x
    linarith only [mul_le_mul_of_nonneg_right big d,mul_le_mul_of_nonneg_left (su i j hij) h,
      mul_le_mul_of_nonneg_left (sv i j hij) (Nat.cast_nonneg t : (0:ℝ) ≤ t)]
  have step (t : ℕ) (ht : t<H) : Bound (x t) (x (t+1)) (factor C ^ 2) := by
    have delta (j) : x (t+1) j - x t j = v j-u j := by unfold x;push_cast;ring
    exact both pn pc (z _) (z _) (sep _ ht.le) (sep _ ht) (by simp_rw [delta];exact short)
      (by simp_rw [delta];exact cost)
  have walk (t : ℕ) (p : 0<t) (ht : t≤H) : Bound (x 0) (x t) ((factor C ^ 2)^t) := by
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases h : t=0
      · subst t
        rw [pow_one]
        exact step 0 hp
      rw [pow_succ]
      have pos : 0 < 6400*C+8 := by linarith
      exact compose (inc pos (sep 0 (by omega))) (inc pos (sep t (by omega))) (z _) (z _)
        (sq_nonneg _) (ih (by omega) (by omega)) (step _ ht)
  simpa only [x,Nat.cast_zero,sub_zero,zero_mul,add_zero,sub_self,zero_add] using walk H hp le_rfl

lemma stretch (s : ℝ) (ps : 0<s) (h : Bound (fun i => s*u i) (fun i => s*v i) R) :
    Bound u v R := by
  intro m M k K V W c cp scale a pa p dp
  obtain ⟨V',vp,-⟩ := spring_chain_dilated_spectral_data V s ps
  obtain ⟨W',wp,-⟩ := spring_chain_dilated_spectral_data W s ps
  have prod (x : Fin (n+1) → ℝ) :
      CradleWave.P (fun i => (s*x i)^2) =
      (s^2)^((univ.erase (0 : Fin (n+1))).card)*CradleWave.P (fun i => x i^2) := by
    simp only [CradleWave.P,mul_pow,prod_mul_distrib,prod_const]
  have e : c*(W'.p 0*CradleWave.P (fun i => (s*v i)^2)) =
      V'.p 0*CradleWave.P (fun i => (s*u i)^2) := by
    rw [wp,vp,prod,prod]
    linear_combination (s^2)^((univ.erase (0 : Fin (n+1))).card)*scale
  let q := p.comp (Polynomial.C (1/s^2)*Polynomial.X)
  have dq : q.natDegree ≤ p.natDegree := by
    have t : (Polynomial.C (1/s^2)*Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    exact Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul (le_refl _) t).trans (by simp))
  have ev (x : ℝ) : q.eval ((s*x)^2) = p.eval (x^2) := by
    unfold q
    rw [Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      show 1/s^2*(s*x)^2=x^2 by field_simp]
  have sum (f x : Fin (n+1) → ℝ) :
      (∑ i, f i/((s*x i)^2+s^2*a)*q.eval ((s*x i)^2)^2) =
      (∑ i, f i/(x i^2+a)*p.eval (x i^2)^2)/s^2 := by
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [ev,mul_pow,←mul_add]; field_simp
  have res := h V' W' c cp e (s^2*a) (by positivity) q (by omega)
  rw [vp,wp,sum,sum,←mul_div_assoc,←mul_div_assoc] at res
  exact (div_le_div_iff_of_pos_right (by positivity : 0<s^2)).mp res

end
end CradleWalk

theorem spring_chain_resolvent_interval_comparability (C : ℝ) (pc : 1 ≤ C) :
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
    ∀ c : ℝ, 0<c →
    c*(W.p 0*CradleWave.P (fun i => v i^2))=V.p 0*CradleWave.P (fun i => u i^2) →
    ∀ a : ℝ, 0<a → ∀ p : Polynomial ℝ, 2*p.natDegree ≤ n →
    c*(∑ j, W.p j/(v j^2+a)*p.eval (v j^2)^2) ≤
      R*(∑ j, V.p j/(u j^2+a)*p.eval (u j^2)^2) := by
  let H := ⌈10^7*C⌉₊
  have h : 10^7*C ≤ (H:ℝ) := Nat.le_ceil _
  have p : 0 < (H:ℝ) := by linarith
  have q : 0 < H := by exact_mod_cast p
  refine ⟨(CradleWalk.factor C ^ 2)^H,?_,?_⟩
  · exact one_le_pow₀ (one_le_pow₀ (by
      unfold CradleWalk.factor
      linarith [Real.exp_pos (4*C+256)]))
  intro n pn u v m M k K V W u0 v0 su sv short cost
  exact CradleWalk.stretch _ p (CradleWalk.path pn pc u0 v0 su sv short cost H q (by linarith)) V W
