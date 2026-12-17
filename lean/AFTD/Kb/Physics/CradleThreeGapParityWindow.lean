import AFTD.Prelude
import AFTD.Kb.Physics.CradleTrialWindowIndices
import AFTD.Kb.Physics.CradleTrialScaleBudget
import AFTD.Kb.Physics.CradleTrialParityWindow
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.M

/-!
# cradle_three_gap_parity_window

Topic: classical_mechanics   Node: d62dbec8d525

Provenance: helper lemma. OP-3551, uniform component contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Cap three, the central quadratic segment and reflected polynomial comparison.

For n/200≤S≤2n, M≥1, M¹²⁸≤J and MJ≤n, consider X,Y with j≤nXⱼ,nYⱼ≤1000j and |S(Yⱼ−Xⱼ)|≤4. Put K=2M+1, t=MJ/S and L=K². With the stated scale, phase quantization, repair and pointwise carrier conditions for A≥1 and t≤10⁻⁵⁰, every index in the core [10⁸J/M,MJ/10⁸] is at least 2L. Every length L parity window meeting the core has the required labels and repaired samples and all polynomial cosine errors are ≤1/K.
-/

section
set_option maxHeartbeats 3000000
theorem cradle_three_gap_scale_budget {l L k : ℕ} {n A S J : ℝ}
    (pn : 1 ≤ n) (pa : 1 ≤ A) (sa : A ≤ 2) (ps : n/200 ≤ S) (hs : S ≤ 2*n)
    (lo : 1024*k ≤ l) (hi : 1024*k ≤ L-l) (hl : l ≤ L)
    (cap : (10^60)^2*2^L ≤ n^2)
    (pj : 0 < J) (eq : J^2=2^l) :
    let M := (2:ℝ)^(4*k)
    let K := 2*M+1
    let t := M*(J/S)
    M^128 ≤ J ∧ 10^60*M^128*J ≤ n ∧ t ≤ 1/10^50 ∧
      10^22*M^2*(1/n+t) ≤ 1/A ∧
      A*(10^19*(1/n+t)+8*t^2*K^2) ≤ 1/K := by
  intro M K t
  have m1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  have mp : 0 < M := by linarith
  have sp : 0 < S := by linarith
  have np : 0 < n := by linarith
  have ap : 0 < A := by linarith
  have kp : 0 < K := by unfold K;positivity
  have tp : 0 < t := by unfold t;positivity
  have bound : M^128 ≤ J := by
    apply le_of_sq_le_sq _ pj.le
    rw [eq]
    unfold M;rw [←pow_mul,←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have j1 : 1 ≤ J := (one_le_pow₀ m1).trans bound
  have hi' : 10^60*M^128*J ≤ n := by
    apply le_of_sq_le_sq _ np.le
    rw [mul_pow,mul_pow (10^60),eq]
    refine le_trans ?_ cap
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold M
    rw [←pow_mul,←pow_mul,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have t4 : 10^55*M^4*t ≤ 1 := by
    unfold t
    rw [←mul_assoc,←mul_div_assoc,div_le_iff₀ sp]
    have h : M^5 ≤ M^128 := pow_le_pow_right₀ m1 (by decide)
    linarith only [hi',ps,mul_le_mul_of_nonneg_left h (show 0 ≤ J by positivity),pn]
  have mul : 1 ≤ M^4 := one_le_pow₀ m1
  have st : t ≤ 1/10^50 := by
    linarith only [t4,mul_le_mul_of_nonneg_right mul tp.le]
  have dt : 1/n ≤ 2*t := by
    unfold t
    rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ np sp]
    linarith only [hs,mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le m1 j1) np.le]
  have m2 : M^2 ≤ M^4 := pow_le_pow_right₀ m1 (by decide)
  refine ⟨bound,hi',st,?_,?_⟩
  · apply le_trans _ (one_div_le_one_div_of_le ap sa)
    linarith only [t4,mul_le_mul_of_nonneg_left dt (show 0 ≤ M^2 by positivity),
      mul_le_mul_of_nonneg_left m2 (show 0 ≤ t by positivity)]
  have kt : K ≤ 3*M := by unfold K; linarith
  have m3 : M^3 ≤ M^4 := pow_le_pow_right₀ m1 (by decide)
  have kc : K^3 ≤ 27*M^4 := by
    linarith only [pow_le_pow_left₀ kp.le kt 3,m3]
  have km : K ≤ 3*M^4 := kt.trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ m1 (by norm_num)) (by norm_num))
  have tk : K^3*t ≤ 27*M^4 := by
    exact (mul_le_of_le_one_right (by positivity) (by linarith : t ≤ 1)).trans kc
  rw [le_div_iff₀ kp]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sa (by positivity)) kp.le)
  linarith only [t4,mul_le_mul_of_nonneg_left dt (show 0 ≤ K by positivity),
    mul_le_mul_of_nonneg_left km (show 0 ≤ t by positivity),
    mul_le_mul_of_nonneg_left tk (show 0 ≤ t by positivity)]
end

open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem cradle_three_gap_parity_window {n M : ℕ} {J A S : ℝ} (pM : 1 ≤ M)
    (big : (M:ℝ)^128 ≤ J) (small : (M:ℝ)*J ≤ n)
    (pn : 1 ≤ (n:ℝ)) (ps : (n:ℝ)/200 ≤ S) (hs : S ≤ 2*n)
    (X Y : Fin (n+1) → ℝ) (P T : ℝ → ℝ)
    (loc : ∀ j, (j.val:ℝ) ≤ n*X j ∧ n*X j ≤ 1000*j.val)
    (yloc : ∀ j, (j.val:ℝ) ≤ n*Y j ∧ n*Y j ≤ 1000*j.val)
    (sh : ∀ j, |S*(Y j-X j)| ≤ 4)
    (quant : ∀ j, X j ≤ 1/10^50 →
      |T (X j)-Real.pi*j.val| ≤ 10^18*(1/(n:ℝ)+X j))
    (repairs : ∀ (F : ℕ → Fin (n+1)) (h k L : ℕ) (t : ℝ),
      h ≤ 1 → 1 ≤ L → 0 ≤ t → t ≤ 1/10^50 →
      A*(10^19*(1/(n:ℝ)+t)+8*t^2*L) ≤ 1/Real.sqrt L →
      (∀ l ∈ Finset.Ico k (k+L), (F l).val=2*l+h ∧ 0 < (F l).val ∧ X (F l) ≤ t) →
      ∃ s v : ℕ → ℝ,
        let I := Finset.Ico k (k+L)
        (∀ l ∈ I, -1/2 ≤ s l ∧ s l < 1/2) ∧
        (∀ l ∈ I, |v l| ≤ 3/2) ∧
        ((I.filter (fun l => v l ≠ s l)).card:ℝ) ≤ 10^25*Real.sqrt L ∧
        (∀ α γ : ℝ, -1/2 ≤ α → α ≤ γ → γ ≤ 1/2 →
          |((I.filter (fun l => α ≤ s l ∧ s l < γ)).card:ℝ) -
            (γ-α)*L| ≤ 8000*Real.sqrt L) ∧
        ∀ l ∈ I, (∃ z : ℤ, A*S*X (F l)=Real.pi*((F l).val+2*(z:ℝ)+2*v l)) ∧
          S*(Y (F l)-X (F l))= -(2*Real.pi*(1/A)*v l))
    (p : Polynomial ℝ) (a : ℝ) (r : ℤ → ℕ) (β : ℤ → ℝ) (Q : ℤ → Polynomial ℝ) :
    let D := J/S
    let t := (M:ℝ)*D
    let K := 2*(M:ℝ)+1
    let L := (2*M+1)^2
    let U := Finset.Icc (-(M:ℤ)) (M:ℤ)
    let e := 1/A
    let G := (Finset.univ : Finset (Fin (n+1))).filter
      (fun j => 10^8*J/M ≤ j.val ∧ (j.val:ℝ) ≤ M*J/10^8)
    t ≤ 1/10^50 →
    A*(10^19*(1/(n:ℝ)+t)+8*t^2*K^2) ≤ 1/K →
    (∀ (j : ℕ) (x y v : ℝ), 0 ≤ x → x ≤ t → 4*(D/M) ≤ y → y ≤ t/4 →
      |T x-Real.pi*j| ≤ 100*(10^16*(1/(n:ℝ)+t)) → |S*(y-x)| ≤ 4 →
      (∃ z : ℤ, A*S*x=Real.pi*((j:ℝ)+2*z+2*v)) → S*(y-x)= -(2*Real.pi*e*v) →
      |p.eval (y^2)-Real.cos (P x+2*Real.pi*a*v)| ≤ e/K ∧
      ∀ m ∈ U, |(-1:ℝ)^(r m*j)*(Q m).eval (y^2)-
        Real.cos (P x+2*Real.pi*β m*v)| ≤ (if m=0 then e else 1)/K) →
    1 ≤ A →
    (∀ j ∈ G, 2*L ≤ j.val) ∧
    ∀ h : ℕ, h ≤ 1 → ∀ k : ℕ, k < n+1 →
      (∃ j ∈ G, ∃ l ∈ Finset.Ico k (k+L), j.val=2*l+h) →
      ∃ (F : ℕ → Fin (n+1)) (s v θ : ℕ → ℝ),
        let I := Finset.Ico k (k+L)
        (∀ l ∈ I, (F l).val=2*l+h) ∧
        (∀ l ∈ I, -1/2 ≤ s l ∧ s l < 1/2) ∧
        (∀ l ∈ I, |v l| ≤ 3/2) ∧
        ((I.filter (fun l => v l ≠ s l)).card:ℝ) ≤ 10^25*Real.sqrt L ∧
        (∀ α γ : ℝ, -1/2 ≤ α → α ≤ γ → γ ≤ 1/2 →
          |((I.filter (fun l => α ≤ s l ∧ s l < γ)).card:ℝ) -
            (γ-α)*L| ≤ 8000*Real.sqrt L) ∧
        (∀ l ∈ I, |p.eval (Y (F l)^2)-Real.cos (θ l+2*Real.pi*a*v l)| ≤ 1/K) ∧
        (∀ l ∈ I, ∀ m ∈ U, |(-1:ℝ)^(r m*(F l).val)*(Q m).eval (Y (F l)^2)-
          Real.cos (θ l+2*Real.pi*β m*v l)| ≤ 1/K) := by
  intro D t K L U e G st fit carrier pa
  have m1 : (1:ℝ) ≤ M := by exact_mod_cast pM
  have mj : (M:ℝ) ≤ J := (le_self_pow₀ m1 (by norm_num : (128:ℕ) ≠ 0)).trans big
  have j1 : 1 ≤ J := m1.trans mj
  have sp : 0 < S := by linarith
  have tp : 0 ≤ t := by unfold t D; positivity
  have kl : (L:ℝ)=K^2 := by unfold L K;push_cast;rfl
  have sk : Real.sqrt L=K := by rw [kl,Real.sqrt_sq (by unfold K; positivity)]
  have pL : 1 ≤ L := by unfold L; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  constructor
  · intro j hj
    obtain ⟨l,u⟩ := (mem_filter.mp hj).2
    exact (cradle_trial_window_indices (k:=0) pM big small (h:=0) (by decide) j l u).1
  intro h hh k _ meet
  obtain ⟨j,hj,l,hl,eq⟩ := meet
  obtain ⟨a',b'⟩ := (mem_filter.mp hj).2
  obtain ⟨last,hit⟩ := (cradle_trial_window_indices (k:=k) pM big small hh j a' b').2 l hl eq
  let I := Ico k (k+L)
  let F (s : ℕ) : Fin (n+1) := if q : 2*s+h ≤ n then ⟨2*s+h,by omega⟩ else 0
  have ind (s) (hs : s ∈ I) : (F s).val = 2*s+h := by
    have h' := (mem_Ico.mp hs).2
    change s < k+L at h'
    unfold F; rw [dif_pos (by omega : 2*s+h ≤ n)]
  have placed (s) (hs' : s ∈ I) :
      0 < (F s).val ∧ 0 ≤ X (F s) ∧ X (F s) ≤ t ∧ 4*(D/M) ≤ Y (F s) ∧
        Y (F s) ≤ t/4 ∧ |S*(Y (F s)-X (F s))| ≤ 4 := by
    obtain ⟨l',r'⟩ := hit s hs'
    rw [←ind s hs'] at l' r'
    have pos : 0 < ((F s).val:ℝ) :=
      lt_of_lt_of_le (by positivity : (0:ℝ)<10^7*J/M) l'
    have a1 := loc (F s)
    have a2 := yloc (F s)
    have xp : 0 ≤ X (F s) := nonneg_of_mul_nonneg_right (pos.le.trans a1.1) (by linarith)
    have yp : 0 ≤ Y (F s) := nonneg_of_mul_nonneg_right (pos.le.trans a2.1) (by linarith)
    refine ⟨by exact_mod_cast pos,xp,?_,?_,?_,sh _⟩
    · unfold t D
      rw [←mul_div_assoc,le_div_iff₀ sp]
      linarith only [mul_le_mul_of_nonneg_right hs xp,a1.2,r',pos]
    · unfold D
      rw [show 4*(J/S/M)=(4*(J/M))/S by ring,div_le_iff₀ sp]
      rw [show 10^7*J/M=10^7*(J/(M:ℝ)) by ring] at l'
      linarith only [mul_le_mul_of_nonneg_right ps yp,a2.1,l',pos]
    unfold t D
    rw [show (M:ℝ)*(J/S)/4=M*J/4/S by ring,le_div_iff₀ sp]
    linarith only [mul_le_mul_of_nonneg_right hs yp,a2.2,r',pos]
  have fit' : A*(10^19*(1/(n:ℝ)+t)+8*t^2*L) ≤ 1/Real.sqrt L := by rw [sk,kl];exact fit
  obtain ⟨s,v,rng,vb,cnt,dis,grid⟩ := repairs F h k L t hh pL tp st fit'
    (fun l hl => ⟨ind l hl,(placed l hl).1,(placed l hl).2.2.1⟩)
  refine ⟨F,s,v,fun l => P (X (F l)),ind,rng,vb,cnt,dis,?_⟩
  have all (l) (hl : l ∈ I) := by
    obtain ⟨_,xp,xt,yl,yu,sh'⟩ := placed l hl
    have val := quant (F l) (xt.trans st)
    exact carrier (F l).val _ _ _ xp xt yl yu (by linarith only [val,xt]) sh'
      (grid l hl).1 (grid l hl).2
  have se : e ≤ 1 := (div_le_one (by linarith : 0 < A)).mpr pa
  have kp : 0 ≤ K := by unfold K;positivity
  refine ⟨fun l hl => (all l hl).1.trans (div_le_div_of_nonneg_right se kp),?_⟩
  intro l hl m hm
  apply ((all l hl).2 m hm).trans
  exact div_le_div_of_nonneg_right (by split <;> linarith) kp
