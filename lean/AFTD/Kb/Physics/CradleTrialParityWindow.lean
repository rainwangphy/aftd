import AFTD.Prelude
import AFTD.Kb.Physics.CradleTrialWindowIndices
import AFTD.Kb.Physics.CradleTrialWindowLocation
import AFTD.Kb.Physics.SpringChainRoundedTrialCarriers
import AFTD.Kb.Physics.SpringChainRepairedTrialDoubling
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cradle_trial_parity_window

Topic: classical_mechanics   Node: 09debade90b2

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Use the core margins to lift each meeting block to actual frequencies. All its points are positive labels, the old samples are inside the quantization interval and all shifted samples lie in the plateau. Apply the given repair and carrier estimates on that block.

Given n/2≤S≤2n with n≥1, M≥1 integral, M^128≤J, MJ≤n, and real A, put D=J/S, t=MD, K=2M+1, L=K², e=1/A. Suppose j/10≤nXⱼ≤200000j, |n(Y−X)|≤1/100, phase T is quantized within 10⁸(1/n+X) for X≤10⁻¹¹, and on each valid nonzero parity window the stated repair bounds and lattice identities hold. Assume t≤10⁻¹¹, At≤10⁻¹⁵, A(10⁹(1/n+t)+8t²K²)≤1/K and the displayed pointwise carrier estimate on 0≤x≤t, 4D/M≤y≤t/4 with the phase, shift and lattice hypotheses. Then every core label in [10⁸J/M,MJ/10⁸] is at least 2L. Every length L parity window starting by n meeting this core admits actual labels, original saw and repair samples and common phases giving the count, repair and polynomial cosine bounds of spring_chain_repaired_trial_doubling. The valid input windows require h≤1, L≥1, t≥0 and the same smallness tests with length L, upper bound X≤t and positive labels.
-/

open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 3200

theorem cradle_trial_parity_window {n M : ℕ} {J A S : ℝ} (pM : 1 ≤ M)
    (big : (M:ℝ)^128 ≤ J) (small : (M:ℝ)*J ≤ n)
    (pn : 1 ≤ (n:ℝ)) (ps : (n:ℝ)/2 ≤ S) (hs : S ≤ 2*n)
    (X Y : Fin (n+1) → ℝ) (P T : ℝ → ℝ)
    (loc : ∀ j, (j.val:ℝ)/10 ≤ n*X j ∧ n*X j ≤ 200000*j.val)
    (sh : ∀ j, |(n:ℝ)*(Y j-X j)| ≤ 1/100)
    (quant : ∀ j, X j ≤ 1/10^11 →
      |T (X j)-Real.pi*j.val| ≤ 10^8*(1/(n:ℝ)+X j))
    (repairs : ∀ (F : ℕ → Fin (n+1)) (h k L : ℕ) (t : ℝ),
      h ≤ 1 → 1 ≤ L → 0 ≤ t → t ≤ 1/10^11 → A*t ≤ 1/10^15 →
      A*(10^9*(1/(n:ℝ)+t)+8*t^2*L) ≤ 1/Real.sqrt L →
      (∀ l ∈ Finset.Ico k (k+L), (F l).val=2*l+h ∧ 0 < (F l).val ∧ X (F l) ≤ t) →
      ∃ s v : ℕ → ℝ,
        let I := Finset.Ico k (k+L)
        (∀ l ∈ I, -1/2 ≤ s l ∧ s l < 1/2) ∧
        (∀ l ∈ I, |v l| ≤ 3/2) ∧
        ((I.filter (fun l => v l ≠ s l)).card:ℝ) ≤ 4004*Real.sqrt L ∧
        (∀ α γ : ℝ, -1/2 ≤ α → α ≤ γ → γ ≤ 1/2 →
          |((I.filter (fun l => α ≤ s l ∧ s l < γ)).card:ℝ) -
            (γ-α)*L| ≤ 1000*Real.sqrt L) ∧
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
    t ≤ 1/10^11 → A*t ≤ 1/10^15 →
    A*(10^9*(1/(n:ℝ)+t)+8*t^2*K^2) ≤ 1/K →
    (∀ (j : ℕ) (x y v : ℝ), 0 ≤ x → x ≤ t → 4*(D/M) ≤ y → y ≤ t/4 →
      |T x-Real.pi*j| ≤ 100*(1000000*(1/(n:ℝ)+t)) → |S*(y-x)| ≤ 1 →
      (∃ z : ℤ, A*S*x=Real.pi*((j:ℝ)+2*z+2*v)) → S*(y-x)= -(2*Real.pi*e*v) →
      |p.eval (y^2)-Real.cos (P x+2*Real.pi*a*v)| ≤ e/K ∧
      ∀ m ∈ U, |(-1:ℝ)^(r m*j)*(Q m).eval (y^2)-
        Real.cos (P x+2*Real.pi*β m*v)| ≤ (if m=0 then e else 1)/K) →
    (∀ j ∈ G, 2*L ≤ j.val) ∧
    ∀ h : ℕ, h ≤ 1 → ∀ k : ℕ, k < n+1 →
      (∃ j ∈ G, ∃ l ∈ Finset.Ico k (k+L), j.val=2*l+h) →
      ∃ (F : ℕ → Fin (n+1)) (s v θ : ℕ → ℝ),
        let I := Finset.Ico k (k+L)
        (∀ l ∈ I, (F l).val=2*l+h) ∧
        (∀ l ∈ I, -1/2 ≤ s l ∧ s l < 1/2) ∧
        (∀ l ∈ I, |v l| ≤ 3/2) ∧
        ((I.filter (fun l => v l ≠ s l)).card:ℝ) ≤ 4004*Real.sqrt L ∧
        (∀ α γ : ℝ, -1/2 ≤ α → α ≤ γ → γ ≤ 1/2 →
          |((I.filter (fun l => α ≤ s l ∧ s l < γ)).card:ℝ) -
            (γ-α)*L| ≤ 1000*Real.sqrt L) ∧
        (∀ l ∈ I, |p.eval (Y (F l)^2)-Real.cos (θ l+2*Real.pi*a*v l)| ≤ e/K) ∧
        (∀ l ∈ I, ∀ m ∈ U, |(-1:ℝ)^(r m*(F l).val)*(Q m).eval (Y (F l)^2)-
          Real.cos (θ l+2*Real.pi*β m*v l)| ≤ (if m=0 then e else 1)/K) := by
  intro D t K L U e G st at' fit carrier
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
        Y (F s) ≤ t/4 ∧ |S*(Y (F s)-X (F s))| ≤ 1 := by
    obtain ⟨l',r'⟩ := hit s hs'
    rw [←ind s hs'] at l' r'
    have pos : 0 < ((F s).val:ℝ) :=
      lt_of_lt_of_le (by positivity : (0:ℝ)<10^7*J/M) l'
    exact ⟨by exact_mod_cast pos,cradle_trial_window_location pn ps hs j1 m1 mj l' r'
      (loc _).1 (loc _).2 (sh _)⟩
  have fit' : A*(10^9*(1/(n:ℝ)+t)+8*t^2*L) ≤ 1/Real.sqrt L := by rw [sk,kl];exact fit
  obtain ⟨s,v,rng,vb,cnt,dis,grid⟩ := repairs F h k L t hh pL tp st at' fit'
    (fun l hl => ⟨ind l hl,(placed l hl).1,(placed l hl).2.2.1⟩)
  refine ⟨F,s,v,fun l => P (X (F l)),ind,rng,vb,cnt,dis,?_⟩
  have all (l) (hl : l ∈ I) := by
    obtain ⟨_,xp,xt,yl,yu,sh'⟩ := placed l hl
    have val := quant (F l) (xt.trans st)
    exact carrier (F l).val _ _ _ xp xt yl yu (by linarith only [val,xt]) sh'
      (grid l hl).1 (grid l hl).2
  exact ⟨fun l hl => (all l hl).1,fun l hl => (all l hl).2⟩
