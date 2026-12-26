import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementFive
import AFTD.Kb.GameTheoryEconomics.CondorcetClockScaledSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFiveBudget
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints
import AFTD.Kb.GameTheoryEconomics.CondorcetClockElapsedFloor

/-!
# condorcet_clock_floor_vectors

Topic: social_choice   Node: 36bece682e05

Provenance: helper lemma. Serves OP-4157 (IN-2762). See state/campaigns/condorcet_four_tools/clock_floor.md, experiments 78627-78646.

Moment vectors of one retirement time that respect the elapsed survival floor. Let q be in (0,1), k=.42+.118q+.461q^2 and let Z be the elapsed time .42(1-q)/k. Take a mean A, a live mass V>=0 and two second moments N,R>=0 with N+R<=A-V. Suppose A is at most F=k(1+q-.999q^2), the largest activation the elapsed floor allows, and V+(A-V)(1-q)<=k, the speed line. If the inactive survival 1-ZA-(1-Z)V is at least .58, that is ZA+(1-Z)V<=.42, then (1,A,V,N,R) is a convex combination of the eight vectors listed first; if it is at most .58 it is a convex combination of the eight listed second. The vectors are explicit rational functions of q.
-/

namespace ClockFloor
open ClockFive ClockEcho Finset
noncomputable section
set_option maxHeartbeats 4000000

/-- Largest normalised activation allowed by the elapsed floor. -/
def most (q : ℝ) := dg q*(1+q-999/1000*q^2)
/-- Live mass of the speed line at that activation. -/
def high (q : ℝ) := dg q*(q*(1999/1000-999/1000*q))
/-- Live mass there at inactive survival .58. -/
def mid (q : ℝ) := high q*(21/50)/(269/500+461/1000*q)

lemma spread {F h1 h2 a1 a2 p r s t A V N R : ℝ} (n0 : 0 ≤ N) (r0 : 0 ≤ R) (last : N+R ≤ A-V)
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (one : p+r+s+t = 1)
    (ha : p*a1+r*a2+(s+t)*F = A) (hv : p*a1+r*a2+s*h1+t*h2 = V) :
    ∃ f : Fin 8 → ℝ, (∀ i, 0 ≤ f i) ∧ (∑ i, f i) = 1 ∧ ∀ j, ∑ i, f i*
      (![obs a1 a1 0 0,obs a2 a2 0 0,obs F h1 0 0,obs F h1 (F-h1) 0,obs F h1 0 (F-h1),
        obs F h2 0 0,obs F h2 (F-h2) 0,obs F h2 0 (F-h2)] : Fin 8 → Row) i j = obs A V N R j := by
  have d0 : 0 ≤ A-V := by linarith
  obtain ⟨m,k,m0,k0,mk,em,ek⟩ : ∃ m k : ℝ, 0 ≤ m ∧ 0 ≤ k ∧ m+k ≤ 1 ∧ m*(A-V) = N ∧ k*(A-V) = R := by
    rcases d0.eq_or_lt with e|e
    · exact ⟨0,0,le_rfl,le_rfl,by norm_num,by linarith,by linarith⟩
    · refine ⟨N/(A-V),R/(A-V),by positivity,by positivity,?_,div_mul_cancel₀ _ e.ne',div_mul_cancel₀ _ e.ne'⟩
      rw [← add_div,div_le_one e]; exact last
  have g : 0 ≤ 1-m-k := by linarith
  have key : s*(F-h1)+t*(F-h2) = A-V := by linarith
  refine ⟨![p,r,s*(1-m-k),s*m,s*k,t*(1-m-k),t*m,t*k],?_,?_,?_⟩
  · intro i; fin_cases i <;> simp <;> positivity
  · simp [Fin.sum_univ_succ]; linear_combination one
  · intro j
    fin_cases j <;> simp [Fin.sum_univ_succ,obs]
    · linear_combination one
    · linear_combination ha
    · linear_combination hv
    · linear_combination m*key+em
    · linear_combination k*key+ek

lemma data {q : ℝ} (ql : 0 < q) (qh : q < 1) :
    0 < dg q ∧ 21/50 < dg q ∧ dg q < most q ∧ 0 < mid q ∧ mid q < high q ∧ high q < most q ∧
    elapsed q*most q+(1-elapsed q)*mid q = 21/50 ∧ high q*q+most q*(1-q) = dg q := by
  obtain ⟨dp,z,zu,_,e1,e2⟩ := limits ql qh
  have k : 21/50 < dg q := by unfold dg; nlinarith [mul_pos ql ql]
  have a : 0 < 1999/1000-999/1000*q := by linarith
  have b : 0 < 269/500+461/1000*q := by linarith
  have hh : 0 < high q := by unfold high; positivity
  refine ⟨dp,k,?_,?_,?_,?_,?_,?_⟩
  · unfold most; nlinarith [mul_pos dp (mul_pos ql (show 0 < 1-999/1000*q by linarith))]
  · unfold mid; positivity
  · unfold mid; rw [div_lt_iff₀ b]; nlinarith
  · unfold high most
    apply mul_lt_mul_of_pos_left _ dp
    nlinarith
  · have m : (1-elapsed q)*mid q = 21/50*(q^2*(1999/1000-999/1000*q)) := by
      have : mid q = dg q*(q*(1999/1000-999/1000*q)*(21/50)/(269/500+461/1000*q)) := by
        unfold mid high; ring
      rw [this,← mul_assoc,e2]; unfold bar; field_simp
    rw [m]; unfold most; rw [← mul_assoc,e1]; ring
  · unfold high most; ring

end
end ClockFloor


namespace ClockFloor
open ClockFive ClockEcho ClockMean Finset
noncomputable section
/-- Scaled loss: each input is divided by the larger of one and its inactive mass over .58. -/
def scaledLoss (C Y x y z a b c : ℝ) :=
  ClockMean.sc C*(ClockMean.sc a*ClockMean.sc b*ClockMean.sc c)*
    ClockFive.loss (Y/ClockMean.sc C) (x/ClockMean.sc a) (y/ClockMean.sc b) (z/ClockMean.sc c)

def scaledBudget (q C Y w r g d : ℝ) (F : Plane) (a b c : Row) :=
  charge Y w r g d (X q a) (X q b) (X q c) (B q a) (B q b) (B q c) -
    g*scaledLoss C Y (X q a) (X q b) (X q c) (B q a) (B q b) (B q c) - ClockEcho.J w*F a b c

/-- `u` is an average of vectors of `S`, all on one side of inactive mass .58. -/
def sideHull (q : ℝ) (S : Set Row) (u : Row) : Prop :=
  ∃ (n : ℕ) (f : Fin n → ℝ) (p : Fin n → Row), (∀ i, 0 ≤ f i) ∧ (∑ i, f i) = 1 ∧ (∀ i, p i ∈ S) ∧
    (∀ j, ∑ i, f i*p i j = u j) ∧ ((∀ i, B q (p i) ≤ L) ∨ (∀ i, L ≤ B q (p i)))

/-- Survival between .58 and one, inactive mass at most survival. -/
def okRow (q : ℝ) (u : Row) := band q u ∧ B q u ≤ X q u


end
end ClockFloor

open ClockFive ClockEcho ClockFloor

theorem condorcet_clock_floor_vectors (q A V N R : ℝ) (ql : 0 < q) (qh : q < 1)
    (v0 : 0 ≤ V) (n0 : 0 ≤ N) (r0 : 0 ≤ R) (last : N+R ≤ A-V)
    (least : A ≤ ClockEcho.dg q*(1+q-999/1000*q^2)) (speed : V+(A-V)*(1-q) ≤ ClockEcho.dg q) :
    let k := ClockEcho.dg q
    let F := k*(1+q-999/1000*q^2)
    let g := k*(q*(1999/1000-999/1000*q))
    let h := g*(21/50)/(269/500+461/1000*q)
    let off := ClockEcho.elapsed q*A+(1-ClockEcho.elapsed q)*V
    let hull := fun p : Fin 8 → Fin 5 → ℝ => ∃ f : Fin 8 → ℝ, (∀ i, 0 ≤ f i) ∧ (∑ i, f i) = 1 ∧
      ∀ j, ∑ i, f i*p i j = ClockFive.obs A V N R j
    (off ≤ 21/50 → hull ![obs 0 0 0 0,obs (21/50) (21/50) 0 0,obs F h 0 0,obs F h (F-h) 0,obs F h 0 (F-h),
        obs F 0 0 0,obs F 0 (F-0) 0,obs F 0 0 (F-0)]) ∧
      (21/50 ≤ off → hull ![obs (21/50) (21/50) 0 0,obs k k 0 0,obs F h 0 0,obs F h (F-h) 0,obs F h 0 (F-h),
        obs F g 0 0,obs F g (F-g) 0,obs F g 0 (F-g)]) := by
  intro k F g h off hull
  obtain ⟨kp,ks,kF,hp,hg,gF,line,cap⟩ := data ql qh
  change k < F at kF
  change 0 < h at hp
  change h < g at hg
  change g < F at gF
  change elapsed q*F+(1-elapsed q)*h = 21/50 at line
  change g*q+F*(1-q) = k at cap
  change 21/50 < k at ks
  change A ≤ F at least
  change V+(A-V)*(1-q) ≤ k at speed
  obtain ⟨_,z,zu,_,_,_⟩ := limits ql qh
  have Fp : 0 < F := by linarith
  have d0 : 0 ≤ A-V := by linarith
  have hF : 0 < F-h := by linarith
  constructor
  · intro low
    change elapsed q*A+(1-elapsed q)*V ≤ 21/50 at low
    rcases le_total (A*h) (V*F) with c|c
    · -- triangle through the origin, the diagonal point and the crossing
      have s0 : 0 ≤ (A-V)/(F-h) := by positivity
      have es : (A-V)/(F-h)*(F-h) = A-V := div_mul_cancel₀ _ hF.ne'
      have r1 : 0 ≤ (V-(A-V)/(F-h)*h)/(21/50) := by
        apply div_nonneg _ (by norm_num)
        rw [sub_nonneg,div_mul_eq_mul_div,div_le_iff₀ hF]; linarith
      refine spread n0 r0 last (p := 1-(V-(A-V)/(F-h)*h)/(21/50)-(A-V)/(F-h))
        (r := (V-(A-V)/(F-h)*h)/(21/50)) (s := (A-V)/(F-h)) (t := 0) ?_ r1 s0 le_rfl (by ring) ?_ ?_
      · have e : 1-(V-(A-V)/(F-h)*h)/(21/50)-(A-V)/(F-h) = 50/21*(21/50-(elapsed q*A+(1-elapsed q)*V)) := by
          linear_combination (-(50/21)*elapsed q)*es+(50/21*((A-V)/(F-h)))*line
        rw [e]; linarith
      · linear_combination es
      · ring
    · have e1 : V/h*h = V := div_mul_cancel₀ _ hp.ne'
      have e2 : A/F*F = A := div_mul_cancel₀ _ Fp.ne'
      refine spread n0 r0 last (p := 1-A/F) (r := 0) (s := V/h) (t := A/F-V/h) ?_ le_rfl (by positivity) ?_
        (by ring) ?_ ?_
      · rw [sub_nonneg,div_le_one Fp]; exact least
      · rw [sub_nonneg,div_le_div_iff₀ hp Fp]; exact c
      · linear_combination e2
      · linear_combination e1
  · intro up
    change 21/50 ≤ elapsed q*A+(1-elapsed q)*V at up
    have kd : 0 < k-21/50 := by linarith
    have gd : 0 < g-h := by linarith
    have Fk : 0 < F-k := by linarith
    obtain ⟨σ,hσ⟩ : ∃ σ, σ = (A-V)/(F-h) := ⟨_,rfl⟩
    have s0 : 0 ≤ σ := by rw [hσ]; positivity
    have es : σ*(F-h) = A-V := by rw [hσ]; exact div_mul_cancel₀ _ hF.ne'
    have mass : elapsed q*A+(1-elapsed q)*V = V-σ*h+21/50*σ := by
      linear_combination (-elapsed q)*es+σ*line
    obtain ⟨κ,hκ⟩ : ∃ κ, κ = (V-σ*h+21/50*σ-21/50)/(k-21/50) := ⟨_,rfl⟩
    have k0 : 0 ≤ κ := by rw [hκ]; exact div_nonneg (by linarith) kd.le
    have ek : κ*(k-21/50) = V-σ*h+21/50*σ-21/50 := by rw [hκ]; exact div_mul_cancel₀ _ kd.ne'
    rcases le_total (κ+σ) 1 with c|c
    · refine spread n0 r0 last (p := 1-κ-σ) (r := κ) (s := σ) (t := 0) (by linarith) k0 s0 le_rfl (by ring) ?_ ?_
      · linear_combination ek+es
      · linear_combination ek
    · obtain ⟨ρ,hρ⟩ : ∃ ρ, ρ = (F-A)/(F-k) := ⟨_,rfl⟩
      have ρ0 : 0 ≤ ρ := by rw [hρ]; exact div_nonneg (by linarith) Fk.le
      have er : ρ*(F-k) = F-A := by rw [hρ]; exact div_mul_cancel₀ _ Fk.ne'
      obtain ⟨t,ht⟩ : ∃ t, t = (V-k*ρ-(1-ρ)*h)/(g-h) := ⟨_,rfl⟩
      have et : t*(g-h) = V-k*ρ-(1-ρ)*h := by rw [ht]; exact div_mul_cancel₀ _ gd.ne'
      have t0 : 0 ≤ t := by
        rw [ht]
        apply div_nonneg _ gd.le
        have e : (F-k)*(V-k*ρ-(1-ρ)*h) = (κ+σ-1)*((k-21/50)*(F-h)) := by
          linear_combination (h-k)*er+(k-F)*ek-(k-h)*(es+ek)
        have : 0 ≤ (F-k)*(V-k*ρ-(1-ρ)*h) := by rw [e]; exact mul_nonneg (by linarith) (by positivity)
        exact nonneg_of_mul_nonneg_right this Fk
      have u0 : 0 ≤ 1-ρ-t := by
        have e : q*(g-h)*(1-ρ-t) = k-(V+(A-V)*(1-q)) := by
          linear_combination (-q)*et+(1-q)*er+(1-ρ)*cap
        have : 0 ≤ q*(g-h)*(1-ρ-t) := by rw [e]; linarith
        exact nonneg_of_mul_nonneg_right this (mul_pos ql gd)
      refine spread n0 r0 last (p := 0) (r := ρ) (s := 1-ρ-t) (t := t) le_rfl ρ0 u0 t0 (by ring) ?_ ?_
      · linear_combination -er
      · linear_combination et
