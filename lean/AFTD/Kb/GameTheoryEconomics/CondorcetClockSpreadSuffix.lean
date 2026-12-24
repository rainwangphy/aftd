import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockScaledSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSpreadPolynomial
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMinimumCredit
import AFTD.Kb.GameTheoryEconomics.CondorcetClockProductComparison
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# condorcet_clock_spread_suffix

Topic: social_choice   Node: 54fe94d4ab67

Provenance: helper lemma. OP-4157, IN-2719. Experiments 77453–57, 77469 and 77473. See state/campaigns/condorcet_four_tools/clock_joint.md. Strengthens the suffix payment at the asymmetric observations that arise with a single shared clock.

In the scaled suffix estimate for four independent stopping histories, improve the lower credit by the sum of squared deviations of the four normalized survivals from their mean m times (.1+.3(m−.58)) and the product of the four scales. The finite tick error is at most 0.00000002 for steps of size at most 10^(-12).
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

open Finset ClockQuad ClockBand ClockRace
namespace ClockMean
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 28000

def spread (x : Profile) := (∑ i, (x i - avg x)^2)/10

def var4 (a b c d : ℝ) :=
  let m := (a+b+c+d)/4
  ((a-m)^2+(b-m)^2+(c-m)^2+(d-m)^2)/10

def charge4 (a b c d t : ℝ) :=
  let m := (a+b+c+d)/4
  ((a-m)*V a t+(b-m)*V b t+(c-m)*V c t+(d-m)*V d t)/5

def varWeight (m t : ℝ) := t+3*(m-L*t)
def correction (x : Profile) := varWeight (avg x) 1 * spread x
def weighted4 (a b c d t : ℝ) := varWeight ((a+b+c+d)/4) t * var4 a b c d
def penalty (a b c d t : ℝ) :=
  varWeight ((a+b+c+d)/4) t * charge4 a b c d t +
    3 * ((V a t+V b t+V c t+V d t)/4) * var4 a b c d

lemma spread_coeff (u v w r s : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    let t := u+v+w+r+s
    let a := L*t+H*u
    let b := L*t+H*(u+v)
    let c := L*t+H*(u+v+w)
    let d := L*t+H*(u+v+w+r)
    0 ≤ mix a b c d t - t^4*penalty a b c d t ∧ 0 ≤ charge4 a b c d t := by
  refine ⟨condorcet_clock_spread_polynomial u v w r s hu hv hw hr hs, ?_⟩
  dsimp only [charge4,V,H,L,shape]
  ring_nf
  positivity

lemma terminal_coeff (u v w r s : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    let t := u+v+w+r+s
    let a := L*t+H*u
    let b := L*t+H*(u+v)
    let c := L*t+H*(u+v+w)
    let d := L*t+H*(u+v+w+r)
    0 ≤ R ((a+b+c+d)/4) t - t^4*weighted4 a b c d t := by
  dsimp only [R,weighted4,varWeight,var4,H,L,ClockQuad.tail]
  ring_nf
  positivity
end
end ClockMean

open Finset ClockQuad ClockBand ClockRace
namespace ClockMean
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

lemma sorted_spread {a b c d : ℝ} (la : L ≤ a) (ab : a ≤ b) (bc : b ≤ c)
    (cd : c ≤ d) (ud : d ≤ 1) :
    (penalty a b c d 1 ≤ mix a b c d 1 ∧ 0 ≤ charge4 a b c d 1) ∧
      weighted4 a b c d 1 ≤ R ((a+b+c+d)/4) 1 := by
  have e : 0 ≤ H := by norm_num [H]
  have f := spread_coeff ((a-L)/H) ((b-a)/H) ((c-b)/H) ((d-c)/H) ((1-d)/H)
    (div_nonneg (sub_nonneg.mpr la) e) (div_nonneg (sub_nonneg.mpr ab) e)
    (div_nonneg (sub_nonneg.mpr bc) e) (div_nonneg (sub_nonneg.mpr cd) e)
    (div_nonneg (sub_nonneg.mpr ud) e)
  have g := terminal_coeff ((a-L)/H) ((b-a)/H) ((c-b)/H) ((d-c)/H) ((1-d)/H)
    (div_nonneg (sub_nonneg.mpr la) e) (div_nonneg (sub_nonneg.mpr ab) e)
    (div_nonneg (sub_nonneg.mpr bc) e) (div_nonneg (sub_nonneg.mpr cd) e)
    (div_nonneg (sub_nonneg.mpr ud) e)
  dsimp only at f g
  rw [show (a-L)/H+(b-a)/H+(c-b)/H+(d-c)/H+(1-d)/H=1 by unfold H L; ring,
    show L*1+H*((a-L)/H)=a by unfold H; ring,
    show L*1+H*((a-L)/H+(b-a)/H)=b by unfold H; ring,
    show L*1+H*((a-L)/H+(b-a)/H+(c-b)/H)=c by unfold H; ring,
    show L*1+H*((a-L)/H+(b-a)/H+(c-b)/H+(d-c)/H)=d by unfold H; ring,
    one_pow,one_mul] at f g
  exact ⟨⟨sub_nonneg.mp f.1,f.2⟩,sub_nonneg.mp g⟩

lemma spread_perm (e : Equiv.Perm (Fin 4)) (x : Profile) : spread (x ∘ e) = spread x := by
  have m : avg (x ∘ e) = avg x := by unfold avg; rw [← Equiv.sum_comp e x]; rfl
  unfold spread
  rw [m,← Equiv.sum_comp e (fun i => (x i - avg x)^2)]
  rfl

lemma spread_four (x : Profile) : spread x = var4 (x 0) (x 1) (x 2) (x 3) := by
  unfold spread
  rw [Fin.sum_univ_four,av]
  rfl

lemma corr_perm (e : Equiv.Perm (Fin 4)) (x : Profile) :
    correction (x ∘ e) = correction x := by
  have m : avg (x ∘ e) = avg x := by unfold avg; rw [← Equiv.sum_comp e x]; rfl
  rw [correction,correction,m,spread_perm]

lemma spread_cost {x : Profile} (l : low ≤ x) (u : x ≤ 1) :
    correction x ≤ R (avg x) 1 := by
  let e := Tuple.sort x
  have m : avg (x ∘ e) = avg x := by unfold avg; rw [← Equiv.sum_comp e x]; rfl
  have z : Monotone (x ∘ e) := Tuple.monotone_sort x
  rw [← m,← corr_perm e x,correction,spread_four,av]
  exact (sorted_spread (a:=x (e 0)) (b:=x (e 1)) (c:=x (e 2)) (d:=x (e 3)) (l (e 0)) (z (by decide)) (z (by decide)) (z (by decide))
    (u (e 3))).2

lemma spread_step (x y : Profile) (h : ℝ) (step : ∀ i, x i - y i = h*V (x i) 1) :
    spread x - spread y ≤ h*charge4 (x 0) (x 1) (x 2) (x 3) 1 := by
  have f (i : Fin 4) : (x i-avg x)^2-(y i-avg y)^2 ≤
      2*(x i-avg x)*(h*V (x i) 1-(avg x-avg y)) := by
    rw [← step]
    linarith only [sq_nonneg ((x i-avg x)-(y i-avg y))]
  have s := add_le_add (add_le_add (f 0) (f 1)) (add_le_add (f 2) (f 3))
  rw [av x,av y] at s
  rw [spread_four,spread_four]
  unfold var4 charge4
  dsimp only
  linarith only [s]

lemma corr_step (x y : Profile) (h : ℝ) (hp : 0 < h) (l : low ≤ y)
    (m : avg y ≤ avg x) (step : ∀ i, x i - y i = h*V (x i) 1)
    (charge : 0 ≤ charge4 (x 0) (x 1) (x 2) (x 3) 1) :
    correction x-correction y ≤ h*penalty (x 0) (x 1) (x 2) (x 3) 1 := by
  have ly : L ≤ avg y := by
    rw [av]
    have z (i : Fin 4) : L ≤ y i := l i
    linarith only [z 0,z 1,z 2,z 3]
  have p : 0 ≤ varWeight (avg y) 1 := by unfold varWeight; linarith only [ly]
  have q : varWeight (avg y) 1 ≤ varWeight (avg x) 1 := by
    unfold varWeight
    linarith only [m]
  have a := (mul_le_mul_of_nonneg_left (spread_step x y h step) p).trans
    (mul_le_mul_of_nonneg_right q (mul_nonneg hp.le charge))
  have b : avg x - avg y =
      h*(V (x 0) 1+V (x 1) 1+V (x 2) 1+V (x 3) 1)/4 := by
    rw [av,av]
    linarith only [step 0,step 1,step 2,step 3]
  have c := congrArg (fun s => s*spread x) b
  unfold correction penalty
  rw [← av x,← spread_four x]
  unfold varWeight at a ⊢
  linarith only [a,c]
end
end ClockMean

open Finset ClockQuad ClockBand ClockRace
namespace ClockMean
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

lemma spread_balance (h : ℝ) (hp : 0 < h) (hs : 1000000000000*h ≤ 1)
    (x : Profile) (l : low ≤ x) (u : x ≤ 1) (m : Monotone x) :
    let y := shift h x (floor x)
    (∏ i, x i) - (∏ i, y i) ≤ h*((∏ i, x i) - ∏ i, floor x i) +
      (avg x-avg y)*Q (avg x) 1 - (correction x - correction y) := by
  intro y
  have g := law h hp (by linarith)
  have ly : low ≤ y := g.keep x l u
  have sy : y ≤ x := (between g l u).2
  have k := decrease x y (fun i => (g.low i).trans (ly i)) sy
  have eq (i) : floor x i = C (x i) 1 := by unfold floor inactive C V; rw [fact,mul_one]; rfl
  have step (i) : x i - y i = h*V (x i) 1 := by
    unfold y shift
    rw [eq]
    unfold C
    ring
  have a := sorted_spread (a:=x 0) (b:=x 1) (c:=x 2) (d:=x 3) (l 0)
    (m (by decide)) (m (by decide)) (m (by decide)) (u 3)
  have v := mul_le_mul_of_nonneg_left a.1.1 hp.le
  have e : avg y ≤ avg x := by
    unfold avg
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => sy i) (by norm_num)
  have r := corr_step x y h hp ly e step a.1.2
  unfold mix at v
  have ae : avg x - avg y =
      h*(V (x 0) 1+V (x 1) 1+V (x 2) 1+V (x 3) 1)/4 := by
    rw [av,av]
    linarith only [step 0,step 1,step 2,step 3]
  rw [ae,av,four x,four (floor x),eq,eq,eq,eq]
  rw [four x,step,step,step,step] at k
  linarith only [v,k,r]

lemma general_spread_balance (h : ℝ) (hp : 0 < h) (hs : 1000000000000*h ≤ 1)
    (x : Profile) (l : low ≤ x) (u : x ≤ 1) :
    let y := shift h x (floor x)
    (∏ i, x i) - (∏ i, y i) ≤ h*((∏ i, x i) - ∏ i, floor x i) +
      (avg x-avg y)*Q (avg x) 1 - (correction x - correction y) := by
  let e := Tuple.sort x
  have p (a : Profile) : (∏ i, (a ∘ e) i) = ∏ i, a i := Equiv.prod_comp e a
  have v (a : Profile) : avg (a ∘ e) = avg a := by unfold avg; rw [← Equiv.sum_comp e a]; rfl
  have k := spread_balance h hp hs (x ∘ e) (fun i => l (e i)) (fun i => u (e i)) (Tuple.monotone_sort x)
  intro y
  change (∏ i, (x ∘ e) i) - (∏ i, (y ∘ e) i) ≤ h*((∏ i, (x ∘ e) i) -
    ∏ i, (floor x ∘ e) i) + (avg (x ∘ e)-avg (y ∘ e))*Q (avg (x ∘ e)) 1 -
      (correction (x ∘ e) - correction (y ∘ e)) at k
  rwa [p,p,p,v,v,corr_perm,corr_perm] at k
end
end ClockMean

open Finset ClockQuad ClockBand ClockRace
namespace ClockMean
noncomputable section
set_option maxHeartbeats 4000000

def spreadPred (x : Profile) := (∏ i, x i) - (R (avg x) 1 - correction x) - avg x / 1000000000

lemma spread_fast (h : ℝ) (hp : 0 < h) (hs : 1000000000000*h ≤ 1)
    (n : ℕ) (x : Profile) (l : low ≤ x) (u : x ≤ 1) :
    spreadPred x ≤ credit h floor n x := by
  have g := law h hp (by linarith)
  induction n generalizing x with
  | zero =>
    have a := box l u
    have b := spread_cost l u
    rw [credit,spreadPred]
    have s := a.1
    unfold L at s
    linarith
  | succ n ih =>
    let y := shift h x (floor x)
    have ly : low ≤ y := g.keep x l u
    have sy : y ≤ x := (between g l u).2
    have uy := sy.trans u
    have e : avg y ≤ avg x := by
      unfold avg
      exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => sy i) (by norm_num)
    have f : avg x - avg y ≤ h := by
      have a (i) : x i-y i ≤ h := by
        have d : x i ≤ 1 := u i
        unfold y shift
        nlinarith only [mul_le_mul_of_nonneg_left d hp.le,mul_nonneg hp.le (g.floor x l u i).1]
      rw [av,av]
      linarith only [a 0,a 1,a 2,a 3]
    have t := (support (box ly uy).1 (box l u).2 e).2.2
    have a := mul_nonneg (sub_nonneg.mpr e)
      (show 0 ≤ 1/1000000000-100*(avg x-avg y) by linarith only [hs,f])
    rw [credit]
    apply le_trans _ (add_le_add le_rfl (ih y ly uy))
    unfold spreadPred
    have b := general_spread_balance h hp hs x l u
    dsimp only at b
    change (∏ i, x i) - (∏ i, y i) ≤ h*((∏ i, x i) - ∏ i, floor x i) +
      (avg x-avg y)*Q (avg x) 1 - (correction x - correction y) at b
    linarith only [t,a,b]

end
end ClockMean
open ClockMean
set_option maxHeartbeats 4000000

theorem condorcet_clock_spread_suffix
    (h : ℝ) (hp : 0 < h) (hs : 1000000000000*h ≤ 1) (n : ℕ)
    (x z : ℕ → Profile) (c : Profile)
    (bounds : ∀ j ≤ n, ∀ i, L ≤ x j i ∧ x j i ≤ 1 ∧
      0 ≤ z j i ∧ z j i ≤ x j i ∧ floor (x j) i ≤ z j i ∧ c i ≤ z j i)
    (step : ∀ j < n, ∀ i, x (j+1) i = (1-h)*x j i + h*z j i) :
    fee (x 0) c + (∏ i, sc (c i))*correction (res c (x 0)) ≤ stream h x z n + 1/50000000 := by
  let X := fun j => res c (x j)
  let Z := fun j => res c (z j)
  have l (j) (e : j ≤ n) : low ≤ X j := fun i =>
    scale_lo (bounds j e i).1 ((bounds j e i).2.2.2.2.2.trans (bounds j e i).2.2.2.1)
  have u (j) (e : j ≤ n) : X j ≤ 1 := fun i => scale_hi (bounds j e i).2.1
  have f (j) (e : j < n) : floor (X j) ≤ Z j := by
    intro i
    obtain ⟨la,ua,p,q,r,s⟩ := bounds j e.le i
    by_cases eq : c i / L ≤ 1
    · simpa [floor,X,Z,res,sc,max_eq_left eq] using r
    · have a := (ClockRace.order L (X j i) le_rfl (u j e.le i) (l j e.le i)).1
      have t : inactive (ClockRace.norm L) = L := by norm_num [inactive,ClockRace.norm,state,shape,H,L]
      rw [t] at a
      refine a.trans ?_
      change L ≤ z j i / sc (c i)
      rw [le_div_iff₀ (scale_pos _),sc,max_eq_right (le_of_not_ge eq)]
      rwa [mul_div_cancel₀ _ (by norm_num [L])]
  have cmp := condorcet_clock_product_comparison (law h hp (by linarith)) n X Z l u
    (fun j e i => div_nonneg (bounds j e.le i).2.2.1 (scale_pos _).le)
    (fun j e i => div_le_div_of_nonneg_right (bounds j e.le i).2.2.2.1 (scale_pos _).le)
    (fun j e => funext fun i => by unfold X Z shift res; rw [step j e i]; ring)
  have a := (spread_fast h hp hs n (X 0) (l 0 (by omega)) (u 0 (by omega))).trans (cmp.1 f)
  let m := ∏ i, sc (c i)
  have mp : 0 < m := prod_pos fun i _ => scale_pos _
  have mu : m ≤ 16 := by
    have b (i : Fin 4) : sc (c i) ≤ 2 := by
      have t := bounds n le_rfl i
      unfold sc L
      exact max_le (by norm_num) (by linarith [t.2.1,t.2.2.2.1,t.2.2.2.2.2])
    calc
      _ ≤ ∏ _ : Fin 4, (2:ℝ) := prod_le_prod (fun _ _ => (scale_pos _).le) (fun i _ => b i)
      _ = 16 := by norm_num
  have prodR (v : Profile) : (∏ i, res c v i) = (∏ i, v i)/m := prod_div_distrib _ _
  have se : stream h X Z n = stream h x z n / m := by
    simp only [stream,X,Z,prodR,add_div,sum_div,sub_div,mul_div_assoc]
  rw [spreadPred,se,sub_sub,le_div_iff₀ mp] at a
  have eq : (∏ i, X 0 i)*m = ∏ i, x 0 i := by
    unfold X
    rw [prodR,div_mul_cancel₀ _ mp.ne']
  have t := mul_le_mul_of_nonneg_right (box (l 0 (by omega)) (u 0 (by omega))).2 mp.le
  change (∏ i, x 0 i) - m*R (avg (X 0)) 1 + m*correction (X 0) ≤ _
  linarith only [a,eq,t,mu]
