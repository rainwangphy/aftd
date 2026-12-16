import AFTD.Prelude
import AFTD.Kb.Physics.CradlePolynomialTrialWindows
import AFTD.Kb.Physics.CradleWeightedTrialRatio
import AFTD.Kb.Physics.CradleBackwardWindowSum
import AFTD.Kb.Physics.SpringChainReflectedTrialDoubling
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Tcs.F

/-!
# spring_chain_repaired_trial_doubling

Topic: classical_mechanics   Node: 962bca339e86

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Apply cradle_polynomial_trial_windows once, independently of the sample window. On each parity lift the core to its half-indices, extend the energies by zero and use cradle_backward_window_sum with length K². The monotone majorant then gives the two core bounds for cradle_weighted_trial_ratio. Remove the common factor z and finish with spring_chain_reflected_trial_doubling.

On a spectral grid with normalized row polynomial p at i compare a reference polynomial P of degree ≤i and nonzero at −U,−2U. Use weights Zⱼ=zV.pⱼ/(xⱼ+U). Suppose 1≤t, t⁴≤K=2M+1, A≥1, 0≤10¹⁰Ae≤1 and the original weighted squared norm is ≥1/A. Given direct and reflected polynomial carriers with the degree, zeros and frequency shifts of cradle_polynomial_trial_windows, assume off the core G the squared signed baseline residual is ≤Ae²/K and each carrier squared norm ≤A/K. On G assume j≥2K² and Zⱼ≤w(⌊j/2⌋) for a decreasing nonnegative sequence whose sum through n is ≤A/10²³. Every parity window of K² samples touching G must exist on the grid and satisfy the count, repair and pointwise cosine estimates of the trial with possibly different sample data in each window. Then the absolute change in log(P/p) from −U to −2U is at most 10⁸Ae/t.
-/

open Finset
set_option maxHeartbeats 4900000
set_option maxRecDepth 3600
namespace CradleCover
variable {n L : ℕ}

lemma cover (pL : 1 ≤ L) (Z : Fin (n+1) → ℝ) (G : Finset (Fin (n+1))) (w : ℕ → ℝ)
    (pw : ∀ j, 0 ≤ w j) (hw : Antitone w)
    (core : ∀ j ∈ G, 2*L ≤ j.val ∧ Z j ≤ w (j.val/2))
    (f : Fin (n+1) → ℝ) {D : ℝ} (pd : 0 ≤ D)
    (block : ∀ h : ℕ, h ≤ 1 → ∀ k : ℕ, k < n+1 →
      (∃ j ∈ G, ∃ l ∈ Finset.Ico k (k+L), j.val=2*l+h) →
      ∃ F : ℕ → Fin (n+1), (∀ l ∈ Finset.Ico k (k+L), (F l).val=2*l+h) ∧
        (∑ l ∈ Finset.Ico k (k+L), (f (F l))^2) ≤ D*L) :
    (∑ j ∈ G, Z j*(f j)^2) ≤ 2*D*∑ j ∈ range (n+1), w j := by
  let a := fun j : Fin (n+1) => j.val/2
  let H := fun h : ℕ => G.filter (fun j => j.val%2=h)
  let F := fun (h l : ℕ) => if s : 2*l+h < n+1 then (⟨2*l+h,s⟩ : Fin (n+1)) else 0
  have ok (h l) (j : Fin (n+1)) (u : j.val=2*l+h) : F h l=j := by
    have s : 2*l+h < n+1 := u ▸ j.isLt
    unfold F
    rw [dif_pos s]
    exact Fin.ext u.symm
  have parity (h : ℕ) (ph : h ≤ 1) :
      (∑ j ∈ H h, Z j*(f j)^2) ≤ D*∑ j ∈ range (n+1), w j := by
    let T := (H h).image a
    let u := fun l => (f (F h l))^2
    have eq (j : Fin (n+1)) (hj : j ∈ H h) : j.val=2*a j+h := by
      have e := (mem_filter.mp hj).2
      unfold a
      omega
    have m (l) (hl : l ∈ T) : ∃ j ∈ G, j.val=2*l+h := by
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hl
      exact ⟨j,(mem_filter.mp hj).1,eq j hj⟩
    have st (l) (hl : l ∈ T) : L ≤ l ∧ l < n+1 := by
      obtain ⟨j,hj,u⟩ := m l hl
      have q := (core j hj).1
      omega
    have inj : Set.InjOn a (H h : Set (Fin (n+1))) := by
      intro i hi j hj ij
      exact Fin.ext (by rw [eq i hi,eq j hj,ij])
    have bound : (∑ j ∈ H h, Z j*(f j)^2) ≤ ∑ l ∈ T, w l*u l := by
      unfold T
      rw [sum_image inj]
      refine sum_le_sum fun j hj => ?_
      unfold u
      rw [ok h (a j) j (eq j hj)]
      exact mul_le_mul_of_nonneg_right (core j (mem_filter.mp hj).1).2 (sq_nonneg _)
    apply bound.trans
    refine cradle_backward_window_sum pL u w (fun _ => sq_nonneg _) pw hw T st pd ?_
    intro k pk meet
    obtain ⟨l,hl,ly,uy⟩ := meet
    obtain ⟨j,hj,e⟩ := m l hl
    obtain ⟨F',hf,est⟩ := block h ph k pk ⟨j,hj,l,mem_Ico.mpr ⟨ly,uy⟩,e⟩
    apply le_trans _ est
    exact le_of_eq (sum_congr rfl fun b hb => by unfold u; rw [ok h b (F' b) (hf b hb)])
  have split : (∑ j ∈ H 0, Z j*(f j)^2)+(∑ j ∈ H 1, Z j*(f j)^2) = ∑ j ∈ G, Z j*(f j)^2 := by
    unfold H
    rw [sum_filter,sum_filter,←sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases e : j.val%2=0
    · simp [e]
    simp [show j.val%2=1 by omega]
  rw [←split,mul_assoc,two_mul]
  exact add_le_add (parity 0 (by decide)) (parity 1 (by decide))

end CradleCover

theorem spring_chain_repaired_trial_doubling {n M : ℕ} {x d : Fin (n+1) → ℝ}
    {b : Fin n → ℝ} (V : CradleCuts.Spectral x d b) (hx : StrictMono x) (x0 : x 0=0)
    (i : Fin (n+1)) {P p : Polynomial ℝ}
    (dp : P.natDegree ≤ i.val) (dq : p.natDegree ≤ i.val) (vp : ∀ j, p.eval (x j)=V.v i j)
    {U z t A a e : ℝ} (pu : 0 < U) (pz : 0 < z) (pt : 1 ≤ t)
    (pa : 1 ≤ A) (pe : 0 ≤ e) (sm : 10^10*A*e ≤ 1) (sa : |a| ≤ e)
    (na : P.eval (-U) ≠ 0) (nb : P.eval (-(2*U)) ≠ 0)
    (pM : 1 ≤ M) (ht : t^4 ≤ 2*(M:ℝ)+1)
    (β : ℤ → ℝ) (Q : ℤ → Polynomial ℝ) (r : ℤ → ℕ) (r0 : r 0=1)
    (G : Finset (Fin (n+1))) (w : ℕ → ℝ) (pw : ∀ j, 0 ≤ w j) (hw : Antitone w)
    (sw : (∑ j ∈ Finset.range (n+1), w j) ≤ A/10^23) :
    let K := 2*(M:ℝ)+1
    let L := (2*M+1)^2
    let J := Finset.Icc (-(M:ℤ)) (M:ℤ)
    let Z := fun j => z*V.p j/(x j+U)
    (∀ m ∈ J, |β m-(m:ℝ)| ≤ e ∧
      ((r m=0 ∧ (Q m).natDegree ≤ i.val ∧ (Q m).eval (-U)=0 ∧ (Q m).eval (-(2*U))=0) ∨
       (r m=1 ∧ (Q m).natDegree ≤ n-i.val))) →
    1/A ≤ (∑ j, Z j*(P.eval (x j))^2) →
    (∑ j ∈ Gᶜ, Z j*(P.eval (x j)-(-1:ℝ)^j.val*(Q 0).eval (x j))^2) ≤ A*e^2/K →
    (∀ m ∈ J, (∑ j ∈ Gᶜ, Z j*((Q m).eval (x j))^2) ≤ A/K) →
    (∀ j ∈ G, 2*L ≤ j.val ∧ Z j ≤ w (j.val/2)) →
    (∀ h : ℕ, h ≤ 1 → ∀ k : ℕ, k < n+1 →
      (∃ j ∈ G, ∃ l ∈ Finset.Ico k (k+L), j.val=2*l+h) →
      ∃ (F : ℕ → Fin (n+1)) (s v θ : ℕ → ℝ),
        let S := Finset.Ico k (k+L)
        (∀ l ∈ S, (F l).val=2*l+h) ∧
        (∀ l ∈ S, -1/2 ≤ s l ∧ s l < 1/2) ∧
        (∀ l ∈ S, |v l| ≤ 3/2) ∧
        ((S.filter (fun l => v l ≠ s l)).card:ℝ) ≤ 4004*Real.sqrt L ∧
        (∀ α γ : ℝ, -1/2 ≤ α → α ≤ γ → γ ≤ 1/2 →
          |((S.filter (fun l => α ≤ s l ∧ s l < γ)).card:ℝ) -
            (γ-α)*L| ≤ 1000*Real.sqrt L) ∧
        (∀ l ∈ S, |P.eval (x (F l))-Real.cos (θ l+2*Real.pi*a*v l)| ≤ e/K) ∧
        (∀ l ∈ S, ∀ m ∈ J, |(-1:ℝ)^(r m*(F l).val)*(Q m).eval (x (F l))-
          Real.cos (θ l+2*Real.pi*β m*v l)| ≤ (if m=0 then e else 1)/K)) →
    |Real.log (P.eval (-(2*U))/p.eval (-(2*U))) - Real.log (P.eval (-U)/p.eval (-U))| ≤
      10^8*A*e/t := by
  intro K L J Z rows norm tail off core window
  have ap : 0 < A := by linarith
  have tp : 0 < t := by linarith
  have kp : 0 < K := by unfold K; positivity
  have t2 : t^2 ≤ Real.sqrt K := by
    rw [Real.le_sqrt (sq_nonneg _) kp.le,←pow_mul]
    exact ht
  have se : e ≤ 1/10^8 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith only [sm,pe,mul_le_mul_of_nonneg_right pa pe]
  obtain ⟨c,R,T,dec,dr,dt,eq1,eq2,left,right,fit⟩ :=
    cradle_polynomial_trial_windows (M:=M) (n:=n) (i:=i.val) (u:=U) pM (by omega) pe se sa β
      (fun m hm => (rows m hm).1) P dp Q r r0 (fun m hm => (rows m hm).2)
  let err := fun j => R.eval (x j)-(-1:ℝ)^j.val*T.eval (x j)
  let dir := fun j => P.eval (x j)-R.eval (x j)
  let D := 10^22*e^2/t^2
  let H := 10^18*e^2
  have blocks (h) (hh : h ≤ 1) (k) (hk : k < n+1)
      (meet : ∃ j ∈ G, ∃ l ∈ Finset.Ico k (k+L), j.val=2*l+h) :
      ∃ F : ℕ → Fin (n+1), (∀ l ∈ Finset.Ico k (k+L), (F l).val=2*l+h) ∧
        (∑ l ∈ Finset.Ico k (k+L), (err (F l))^2) ≤ D*L ∧
        (∑ l ∈ Finset.Ico k (k+L), (dir (F l))^2) ≤ H*L := by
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
    refine ⟨F,hF,r.1.trans ?_,r.2⟩
    unfold D
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) t2
  have pL : 1 ≤ L := by unfold L;exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have gc : (∑ j ∈ G, Z j*(err j)^2) ≤ A*e^2/t^2 := by
    apply le_trans _ (show 2*D*∑ j ∈ range (n+1), w j ≤ A*e^2/t^2 by
      apply (mul_le_mul_of_nonneg_left sw (show 0 ≤ 2*D by unfold D;positivity)).trans
      unfold D
      rw [←mul_div_assoc 2,div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      linarith only [show 0 ≤ A*e^2 by positivity])
    refine CradleCover.cover pL Z G w pw hw core err (by unfold D;positivity) ?_
    intro h hh k hk meet
    obtain ⟨F,f,x,_⟩ := blocks h hh k hk meet
    exact ⟨F,f,x⟩
  have gd : (∑ j ∈ G, Z j*(dir j)^2) ≤ A*e^2 := by
    apply le_trans _ (show 2*H*∑ j ∈ range (n+1), w j ≤ A*e^2 by
      apply (mul_le_mul_of_nonneg_left sw (show 0 ≤ 2*H by unfold H;positivity)).trans
      unfold H
      linarith only [show 0 ≤ A*e^2 by positivity])
    refine CradleCover.cover pL Z G w pw hw core dir (by unfold H;positivity) ?_
    intro h hh k hk meet
    obtain ⟨F,f,_,x⟩ := blocks h hh k hk meet
    exact ⟨F,f,x⟩
  have pZ (j) : 0 ≤ Z j := by
    have h : 0 ≤ x j := by simpa only [x0] using hx.monotone (Fin.zero_le j)
    exact div_nonneg (mul_pos pz (V.pp j)).le (by positivity)
  have sq : 10^14*(A*e)^2 ≤ 1 := by
    have b := pow_le_pow_left₀ (show 0 ≤ 10^10*A*e by positivity) sm 2
    linarith only [b,sq_nonneg (A*e)]
  have rel := cradle_weighted_trial_ratio (M:=M) pe pa pt ht sq c r r0 P R T Q x Z pZ G
    dec left right norm gc gd tail off
  let δ := 10^7*A*e/t
  have pd : 0 ≤ δ := by unfold δ;positivity
  have ul : δ ≤ 1/100 := by
    unfold δ
    rw [div_le_div_iff₀ tp (by norm_num)]
    linarith only [sm,pt]
  have res : (∑ j, V.p j/(x j+U)*(R.eval (x j)-(-1:ℝ)^j.val*T.eval (x j))^2) ≤
      δ^2*(∑ j, V.p j/(x j+U)*R.eval (x j)^2) := by
    apply le_of_mul_le_mul_left _ pz
    rw [mul_left_comm z (δ^2),mul_sum,mul_sum]
    simp only [←mul_assoc z,←mul_div_assoc z]
    exact rel
  have step := spring_chain_reflected_trial_doubling V hx x0 i dq vp pu pd ul dr dt na nb eq1
    (by rw [eq2,div_self nb,sub_self,abs_zero];exact pd) res
  exact step.trans_eq (by unfold δ;ring)
