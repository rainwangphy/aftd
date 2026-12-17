import AFTD.Prelude
import AFTD.Kb.Physics.CradleThreeGapTrialWindows
import AFTD.Kb.Physics.SpringChainRepairedTrialDoubling
import AFTD.Kb.Physics.SpringChainReflectedTrialDoubling
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.CradleWeightedTrialRatio
import AFTD.Kb.Physics.CradleThreeGapCarrierGrid
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.CradleReflectedWaveFit
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# spring_chain_three_gap_trial_doubling

Topic: classical_mechanics   Node: 04dd0de7cdb8

Provenance: helper lemma. OP-3551, uniform component contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Cap three, the central quadratic segment and reflected polynomial comparison.

At a scale U>0 in a symmetric spectral system, suppose a trial P and the displacement row p have degree ≤i, with P nonzero at −U and −2U. Use weights Zⱼ=zV.pⱼ/(xⱼ+U). Assume all trials matching P at −U have Z-energy ≥1/A and a coarse bound A is known for the absolute log change of P/p. With the listed three-gap branch, plateau windows, majorant w and tail conditions, the absolute log change is at most 10³² A³/t for 1≤t with t⁴≤2M+1. The row, carrier and window hypotheses include the two direct zeros, at most one threshold exception, an error of at most 1/(2M+1) for each wave, and individual tail energies at most A/(2M+1).
-/

open Finset
set_option maxHeartbeats 4300000
set_option maxRecDepth 4000

theorem spring_chain_three_gap_trial_doubling {n M : ℕ} {x d : Fin (n+1) → ℝ}
    {b : Fin n → ℝ} (V : CradleCuts.Spectral x d b) (hx : StrictMono x) (x0 : x 0=0)
    (i : Fin (n+1)) {P p : Polynomial ℝ}
    (dp : P.natDegree ≤ i.val) (dq : p.natDegree ≤ i.val) (vp : ∀ j, p.eval (x j)=V.v i j)
    {U z t A τ : ℝ} (pu : 0 < U) (pz : 0 < z) (pt : 1 ≤ t)
    (pa : 1 ≤ A) (big : 256*Real.exp (200200+16*10^8) ≤ A)
    (ptau : 0 ≤ τ) (stau : τ ≤ 1)
    (na : P.eval (-U) ≠ 0) (nb : P.eval (-(2*U)) ≠ 0)
    (pM : 4 ≤ M) (ht : t^4 ≤ 2*(M:ℝ)+1)
    (β : ℤ → ℝ) (Q : ℤ → Polynomial ℝ) (r : ℤ → ℕ) (ok : ∀ j ∈ CradleSmallTurn.inner M, CradleSmallTurn.rule τ (fun j => r j) j)
    (exc : ((CradleSmallTurn.inner M).filter (fun j => (r j:ℤ) ≠ CradleSmallTurn.step τ j)).card ≤ 1)
    (b0 : β 0=(1-τ)/CradleSmallTurn.A)
    (be : ∀ j ∈ CradleSmallTurn.inner M, β j=((CradleSmallTurn.k j:ℝ)-(r j:ℝ)-τ)/CradleSmallTurn.A)
    (G : Finset (Fin (n+1))) (w : ℕ → ℝ) (pw : ∀ j, 0 ≤ w j) (hw : Antitone w)
    (sw : (∑ j ∈ Finset.range (n+1), w j) ≤ A) :
    let a := -τ/CradleSmallTurn.A
    let K := 2*(M:ℝ)+1
    let L := (2*M+1)^2
    let J := Finset.Icc (-(M:ℤ)) (M:ℤ)
    let Z := fun j => z*V.p j/(x j+U)
    (∀ m ∈ J, ((r m=0 ∧ (Q m).natDegree ≤ i.val ∧ (Q m).eval (-U)=0 ∧ (Q m).eval (-(2*U))=0) ∨
       (r m=1 ∧ (Q m).natDegree ≤ n-i.val))) →
    (∀ R : Polynomial ℝ, R.natDegree ≤ i.val → R.eval (-U)=P.eval (-U) →
      1/A ≤ (∑ j, Z j*(R.eval (x j))^2)) →
    |Real.log (P.eval (-(2*U))/p.eval (-(2*U))) - Real.log (P.eval (-U)/p.eval (-U))| ≤ A →
    (∑ j ∈ Gᶜ, Z j*(P.eval (x j))^2) ≤ A/K →
    (∀ m ∈ J, (∑ j ∈ Gᶜ, Z j*((Q m).eval (x j))^2) ≤ A/K) →
    (∀ j ∈ G, 2*L ≤ j.val ∧ Z j ≤ w (j.val/2)) →
    (∀ h : ℕ, h ≤ 1 → ∀ k : ℕ, k < n+1 →
      (∃ j ∈ G, ∃ l ∈ Finset.Ico k (k+L), j.val=2*l+h) →
      ∃ (F : ℕ → Fin (n+1)) (s v θ : ℕ → ℝ),
        let S := Finset.Ico k (k+L)
        (∀ l ∈ S, (F l).val=2*l+h) ∧
        (∀ l ∈ S, -1/2 ≤ s l ∧ s l < 1/2) ∧
        (∀ l ∈ S, |v l| ≤ 3/2) ∧
        ((S.filter (fun l => v l ≠ s l)).card:ℝ) ≤ 10^25*Real.sqrt L ∧
        (∀ α γ : ℝ, -1/2 ≤ α → α ≤ γ → γ ≤ 1/2 →
          |((S.filter (fun l => α ≤ s l ∧ s l < γ)).card:ℝ) -
            (γ-α)*L| ≤ 8000*Real.sqrt L) ∧
        (∀ l ∈ S, |P.eval (x (F l))-Real.cos (θ l+2*Real.pi*a*v l)| ≤ 1/K) ∧
        (∀ l ∈ S, ∀ m ∈ J, |(-1:ℝ)^(r m*(F l).val)*(Q m).eval (x (F l))-
          Real.cos (θ l+2*Real.pi*β m*v l)| ≤ 1/K)) →
    |Real.log (P.eval (-(2*U))/p.eval (-(2*U))) - Real.log (P.eval (-U)/p.eval (-U))| ≤
      10^32*A^3/t := by
  intro a K L J Z rows norm coarse tail off core window
  have ap : 0 < A := by linarith
  have tp : 0 < t := by linarith
  have kp : 0 < K := by unfold K; positivity
  have t2 : t^2 ≤ Real.sqrt K := by
    rw [Real.le_sqrt (sq_nonneg _) kp.le,←pow_mul]
    exact ht
  let δ := 10^25*A^2/t
  have pd : 0 ≤ δ := by unfold δ;positivity
  by_cases ul : δ ≤ 1/100
  swap
  · apply coarse.trans
    rw [le_div_iff₀ tp]
    unfold δ at ul
    obtain u := (lt_div_iff₀ tp).mp (lt_of_not_ge ul)
    linarith only [mul_le_mul_of_nonneg_left u.le ap.le,pow_pos ap 3]
  obtain ⟨c,R,T,dec,dr,dt,eq1,eq2,_,right,fit⟩ :=
    cradle_three_gap_trial_windows (M:=M) (n:=n) (i:=i.val) (u:=U) pM (by omega) pa big
      ptau stau β P dp Q r ok exc b0 be rows
  let err := fun j => R.eval (x j)-(-1:ℝ)^j.val*T.eval (x j)
  let D := 10^44*A^2/t^2
  have blocks (h) (hh : h ≤ 1) (k) (hk : k < n+1)
      (meet : ∃ j ∈ G, ∃ l ∈ Finset.Ico k (k+L), j.val=2*l+h) :
      ∃ F : ℕ → Fin (n+1), (∀ l ∈ Finset.Ico k (k+L), (F l).val=2*l+h) ∧
        (∑ l ∈ Finset.Ico k (k+L), (err (F l))^2) ≤ D*L := by
    obtain ⟨F,s,v,θ,hF,sd,sv,sc,count,pw',qw⟩ := window h hh k hk meet
    have card : ((Ico k (k+L)).card:ℝ)=(L:ℝ) := by rw [Nat.card_Ico,Nat.add_sub_cancel_left]
    have hl : K^2 ≤ ((Ico k (k+L)).card:ℝ) := by
      rw [card]
      unfold K L
      push_cast
      exact le_rfl
    have r := fit (Ico k (k+L)) s v θ (fun l => x (F l)) (fun l => (F l).val)
      hl sd sv (by rw [card];exact sc) (by rw [card];exact count) pw' qw
    rw [card] at r
    refine ⟨F,hF,r.trans ?_⟩
    unfold D
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) t2
  have pL : 1 ≤ L := by unfold L;exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have gc : (∑ j ∈ G, Z j*(err j)^2) ≤ 2*D*A := by
    apply le_trans _ (mul_le_mul_of_nonneg_left sw (show 0 ≤ 2*D by unfold D;positivity))
    exact CradleCover.cover pL Z G w pw hw core err (by unfold D;positivity) blocks
  have pZ (j) : 0 ≤ Z j := by
    have h : 0 ≤ x j := by simpa only [x0] using hx.monotone (Fin.zero_le j)
    exact div_nonneg (mul_pos pz (V.pp j)).le (by positivity)
  let X := fun m j => (Q m).eval (x j)
  let B := fun j => ∑ m ∈ J, |c m| * |X m j|
  have ht2 : t^2 ≤ K := (pow_le_pow_right₀ pt (show 2 ≤ 4 by decide)).trans ht
  have out : (∑ j ∈ Gᶜ, Z j*(B j)^2) ≤ 10^10*A*A^2/t^2 :=
    (CradleWeightedTrial.sumsq (M:=M) Gᶜ Z pZ c X off).trans
      (CradleWeightedTrial.scale pa pt ht ap.le c dec)
  have tail2 : (∑ j ∈ Gᶜ, Z j*(P.eval (x j))^2) ≤ A/t^2 :=
    tail.trans (div_le_div_of_nonneg_left ap.le (by positivity) ht2)
  have dd (j) : |err j-P.eval (x j)| ≤ B j := by
    unfold err B
    rw [right,sub_right_comm,sub_self,zero_sub,abs_neg]
    exact (abs_sum_le_sum_abs _ _).trans (le_of_eq
      (sum_congr rfl fun m _ => by simp [X,abs_mul,abs_pow]))
  have ot : (∑ j ∈ Gᶜ, Z j*(err j)^2) ≤ 2*(A/t^2)+2*(10^10*A*A^2/t^2) := by
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left tail2 (by norm_num : (0:ℝ)≤2))
      (mul_le_mul_of_nonneg_left out (by norm_num : (0:ℝ)≤2)))
    rw [mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have d := pow_le_pow_left₀ (abs_nonneg _) (dd j) 2
    rw [sq_abs] at d
    linarith only [mul_nonneg (pZ j) (sq_nonneg (err j-2*P.eval (x j))),
      mul_le_mul_of_nonneg_left d (pZ j)]
  have rel : (∑ j, Z j*(err j)^2) ≤ δ^2*(∑ j, Z j*(R.eval (x j))^2) := by
    rw [← sum_add_sum_compl G]
    apply (add_le_add gc ot).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (norm R dr eq1) (sq_nonneg δ))
    unfold δ D
    field_simp
    nlinarith only [show A ≤ A^3 by exact le_self_pow₀ pa (by decide),pow_pos ap 3]
  have res : (∑ j, V.p j/(x j+U)*(R.eval (x j)-(-1:ℝ)^j.val*T.eval (x j))^2) ≤
      δ^2*(∑ j, V.p j/(x j+U)*R.eval (x j)^2) := by
    apply le_of_mul_le_mul_left _ pz
    rw [mul_left_comm z (δ^2),mul_sum,mul_sum]
    simp only [←mul_assoc z,←mul_div_assoc z]
    exact rel
  have step := spring_chain_reflected_trial_doubling V hx x0 i dq vp pu pd ul dr dt na nb eq1
    (by rw [eq2,div_self nb,sub_self,abs_zero];exact pd) res
  apply step.trans
  unfold δ
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ tp.le
  linarith only [mul_le_mul_of_nonneg_right pa (sq_nonneg A),sq_nonneg A]
