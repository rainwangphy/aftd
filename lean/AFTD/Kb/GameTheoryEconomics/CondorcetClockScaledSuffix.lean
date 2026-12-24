import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMinimumCredit
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.CondorcetClockProductComparison
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# condorcet_clock_scaled_suffix

Topic: social_choice   Node: 46415ec13e3f

Provenance: helper lemma. OP-4157, IN-2719. Independent clock histories, experiment 77173. See state/campaigns/condorcet_four_tools/clock_mean.md.

For four clock columns with survival in [.58,1], nonnegative inactive mass between the quadratic floor and survival, and ticks of size at most 10^(-12), fix four lower bounds c on inactive mass throughout. Divide initial survival in each column by the larger of one and c/.58. The initial product less the degree-seven loss R at the rescaled arithmetic mean times the product of these divisors is at most total credit plus .00001.
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

open Finset ClockQuad ClockBand ClockRace
namespace ClockMean
noncomputable section
set_option maxHeartbeats 32000000
set_option maxRecDepth 24000

def L : ℝ := 58/100
def V (a t : ℝ) := shape ((t-a)/H) t
def C (a t : ℝ) := a*t-V a t
def Q (a t : ℝ) := 4*(a*t)^3-(a*t+C a t)*((a*t)^2+(C a t)^2)
def R (a t : ℝ) := a^4*t^3-ClockQuad.tail ((t-a)/H) t
def avg (x : Profile) := (∑ i, x i)/4
def mix (a b c d t : ℝ) :=
  (V a t+V b t+V c t+V d t)/4 * Q ((a+b+c+d)/4) t -
  t^3*(V a t*b*c*d + a*V b t*c*d + a*b*V c t*d + a*b*c*V d t) +
  t^4*a*b*c*d - C a t*C b t*C c t*C d t

lemma positive (u v w r s : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    let t := u+v+w+r+s
    0 ≤ mix (L*t+H*u) (L*t+H*(u+v)) (L*t+H*(u+v+w)) (L*t+H*(u+v+w+r)) t := by
  dsimp only [mix,Q,C,V,H,L,shape]
  ring_nf
  positivity
end
end ClockMean

open Finset ClockQuad ClockBand ClockRace
namespace ClockMean
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 20000

lemma secants (u d v : ℝ) (hu : 0 ≤ u) (hd : 0 ≤ d) (hv : 0 ≤ v) :
    let t := u+d+v
    let a := L*t+H*u
    let b := a+H*d
    0 ≤ R b t - R a t - H*d*Q a t ∧
    0 ≤ R a t - R b t + H*d*Q b t ∧
    0 ≤ R b t - R a t - H*d*Q b t + 100*(H*d)^2*t^5 := by
  dsimp only [R,Q,C,V,H,L,shape,ClockQuad.tail]
  refine ⟨?_,?_,?_⟩ <;> ring_nf <;> positivity

lemma support {a b : ℝ} (ha : L ≤ a) (hb : b ≤ 1) (ab : a ≤ b) :
    (b-a)*Q a 1 ≤ R b 1-R a 1 ∧
    (a-b)*Q b 1 ≤ R a 1-R b 1 ∧
    (b-a)*Q b 1 ≤ R b 1-R a 1 + 100*(b-a)^2 := by
  have t := secants ((a-L)/H) ((b-a)/H) ((1-b)/H)
    (div_nonneg (sub_nonneg.mpr ha) (by norm_num [H]))
    (div_nonneg (sub_nonneg.mpr ab) (by norm_num [H]))
    (div_nonneg (sub_nonneg.mpr hb) (by norm_num [H]))
  dsimp only at t
  rw [show (a-L)/H+(b-a)/H+(1-b)/H=1 by unfold H L; ring,
    show L*1+H*((a-L)/H)=a by unfold H; ring,
    show H*((b-a)/H)=b-a by unfold H; ring, show a+(b-a)=b by ring] at t
  obtain ⟨e,f,g⟩ := t
  exact ⟨by linarith only [e],by linarith only [f],by linarith only [g]⟩

lemma slope {a b : ℝ} (ha : L ≤ a) (ua : a ≤ 1) (hb : L ≤ b) (ub : b ≤ 1) :
    R a 1 + (b-a)*Q a 1 ≤ R b 1 := by
  rcases le_total a b with e|e
  · linarith only [(support ha ub e).1]
  · linarith only [(support hb ua e).2.1]

lemma cost_nn {a : ℝ} (ha : L ≤ a) (ua : a ≤ 1) : 0 ≤ R a 1 := by
  have q := slope (a:=L) le_rfl (by norm_num [L]) ha ua
  have l : R L 1 = 0 := by norm_num [R,L,H,ClockQuad.tail]
  have s : Q L 1 = 0 := by norm_num [Q,C,V,L,H,shape]
  simpa [l,s] using q
end
end ClockMean

open Finset ClockQuad ClockBand ClockRace
namespace ClockMean
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

lemma four (x : Profile) : (∏ i, x i) = x 0*x 1*x 2*x 3 := by
  simp [Fin.prod_univ_succ,mul_assoc]
lemma av (x : Profile) : avg x = (x 0+x 1+x 2+x 3)/4 := by
  simp [avg,Fin.sum_univ_succ,add_assoc]
lemma box {x : Profile} (l : low ≤ x) (u : x ≤ 1) :
    L ≤ avg x ∧ avg x ≤ 1 := by
  have e (i) : L ≤ x i := l i
  have f (i) : x i ≤ 1 := u i
  rw [av]
  constructor
  · linarith only [e 0,e 1,e 2,e 3]
  · linarith only [f 0,f 1,f 2,f 3]

lemma sorted {a b c d : ℝ} (la : L ≤ a) (ab : a ≤ b) (bc : b ≤ c)
    (cd : c ≤ d) (ud : d ≤ 1) : 0 ≤ mix a b c d 1 := by
  have e : 0 ≤ H := by norm_num [H]
  have t := positive ((a-L)/H) ((b-a)/H) ((c-b)/H) ((d-c)/H) ((1-d)/H)
    (div_nonneg (sub_nonneg.mpr la) e) (div_nonneg (sub_nonneg.mpr ab) e)
    (div_nonneg (sub_nonneg.mpr bc) e) (div_nonneg (sub_nonneg.mpr cd) e)
    (div_nonneg (sub_nonneg.mpr ud) e)
  dsimp only at t
  convert t using 2
  all_goals unfold H L <;> ring

lemma decrease (x y : Profile) (l : ∀ i, 0 ≤ y i) (s : y ≤ x) :
    (∏ i, x i) - (∏ i, y i) ≤
    (x 0-y 0)*x 1*x 2*x 3 + x 0*(x 1-y 1)*x 2*x 3 +
    x 0*x 1*(x 2-y 2)*x 3 + x 0*x 1*x 2*(x 3-y 3) := by
  have p (i) := (l i).trans (s i)
  have q (i) := sub_nonneg.mpr (s i)
  rw [four,four]
  calc
    _ = (x 0-y 0)*x 1*x 2*x 3 + y 0*(x 1-y 1)*x 2*x 3 +
        y 0*y 1*(x 2-y 2)*x 3 + y 0*y 1*y 2*(x 3-y 3) := by ring
    _ ≤ _ := by gcongr <;> solve_by_elim [s,p,q,l,mul_nonneg]

lemma balance (h : ℝ) (hp : 0 < h) (hs : 1000000000000*h ≤ 1)
    (x : Profile) (l : low ≤ x) (u : x ≤ 1) (m : Monotone x) :
    let y := shift h x (floor x)
    (∏ i, x i) - (∏ i, y i) ≤ h*((∏ i, x i) - ∏ i, floor x i) +
      (avg x-avg y)*Q (avg x) 1 := by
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
  have a := sorted (a:=x 0) (b:=x 1) (c:=x 2) (d:=x 3) (l 0)
    (m (by decide)) (m (by decide)) (m (by decide)) (u 3)
  have v := mul_nonneg hp.le a
  unfold mix at v
  have ae : avg x - avg y =
      h*(V (x 0) 1+V (x 1) 1+V (x 2) 1+V (x 3) 1)/4 := by
    rw [av,av]
    linarith only [step 0,step 1,step 2,step 3]
  rw [ae,av,four x,four (floor x),eq,eq,eq,eq]
  rw [four x,step,step,step,step] at k
  linarith only [v,k]

lemma general_balance (h : ℝ) (hp : 0 < h) (hs : 1000000000000*h ≤ 1)
    (x : Profile) (l : low ≤ x) (u : x ≤ 1) :
    let y := shift h x (floor x)
    (∏ i, x i) - (∏ i, y i) ≤ h*((∏ i, x i) - ∏ i, floor x i) +
      (avg x-avg y)*Q (avg x) 1 := by
  let e := Tuple.sort x
  have p (a : Profile) : (∏ i, (a ∘ e) i) = ∏ i, a i := Equiv.prod_comp e a
  have v (a : Profile) : avg (a ∘ e) = avg a := by unfold avg; rw [← Equiv.sum_comp e a]; rfl
  have k := balance h hp hs (x ∘ e) (fun i => l (e i)) (fun i => u (e i)) (Tuple.monotone_sort x)
  intro y
  change (∏ i, (x ∘ e) i) - (∏ i, (y ∘ e) i) ≤ h*((∏ i, (x ∘ e) i) -
    ∏ i, (floor x ∘ e) i) + (avg (x ∘ e)-avg (y ∘ e))*Q (avg (x ∘ e)) 1 at k
  rwa [p,p,p,v,v] at k
end
end ClockMean

open Finset ClockQuad ClockBand ClockRace
namespace ClockMean
noncomputable section
set_option maxHeartbeats 4000000

def pred (x : Profile) := (∏ i, x i) - R (avg x) 1 - avg x / 10000000

lemma fast_bound (h : ℝ) (hp : 0 < h) (hs : 1000000000000*h ≤ 1)
    (n : ℕ) (x : Profile) (l : low ≤ x) (u : x ≤ 1) :
    pred x ≤ credit h floor n x := by
  have g := law h hp (by linarith)
  induction n generalizing x with
  | zero =>
    have a := box l u
    have b := cost_nn a.1 a.2
    rw [credit,pred]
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
      (show 0 ≤ 1/10000000-100*(avg x-avg y) by linarith only [hs,f])
    rw [credit]
    apply le_trans _ (add_le_add le_rfl (ih y ly uy))
    unfold pred
    have b := general_balance h hp hs x l u
    dsimp only at b
    change (∏ i, x i) - (∏ i, y i) ≤ h*((∏ i, x i) - ∏ i, floor x i) +
      (avg x-avg y)*Q (avg x) 1 at b
    linarith only [t,a,b]

def sc (c : ℝ) := max 1 (c/L)
def res (c x : Profile) := fun i => x i / sc (c i)
def fee (x c : Profile) := (∏ i, x i) - (∏ i, sc (c i)) * R (avg (res c x)) 1
lemma one_scale (c : ℝ) : 1 ≤ sc c := le_max_left _ _
lemma scale_pos (c : ℝ) : 0 < sc c := zero_lt_one.trans_le (one_scale _)
lemma scale_lo {c a : ℝ} (l : L ≤ a) (ca : c ≤ a) : L ≤ a / sc c := by
  rw [le_div_iff₀ (scale_pos _)]
  rcases max_choice (1:ℝ) (c/L) with t|t
  · rwa [sc,t,mul_one]
  · rw [sc,t,mul_div_cancel₀ _ (by norm_num [L])]
    exact ca
lemma scale_hi {c a : ℝ} (u : a ≤ 1) : a / sc c ≤ 1 := by
  rw [div_le_iff₀ (scale_pos _),one_mul]
  exact u.trans (one_scale c)

end
end ClockMean
open ClockMean
set_option maxHeartbeats 4000000

theorem condorcet_clock_scaled_suffix
    (h : ℝ) (hp : 0 < h) (hs : 1000000000000*h ≤ 1) (n : ℕ)
    (x z : ℕ → Profile) (c : Profile)
    (bounds : ∀ j ≤ n, ∀ i, L ≤ x j i ∧ x j i ≤ 1 ∧
      0 ≤ z j i ∧ z j i ≤ x j i ∧ floor (x j) i ≤ z j i ∧ c i ≤ z j i)
    (step : ∀ j < n, ∀ i, x (j+1) i = (1-h)*x j i + h*z j i) :
    fee (x 0) c ≤ stream h x z n + 1/100000 := by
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
  have a := (fast_bound h hp hs n (X 0) (l 0 (by omega)) (u 0 (by omega))).trans (cmp.1 f)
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
  rw [pred,se,sub_sub,le_div_iff₀ mp] at a
  have eq : (∏ i, X 0 i)*m = ∏ i, x 0 i := by
    unfold X
    rw [prodR,div_mul_cancel₀ _ mp.ne']
  have t := mul_le_mul_of_nonneg_right (box (l 0 (by omega)) (u 0 (by omega))).2 mp.le
  change (∏ i, x 0 i) - m*R (avg (X 0)) 1 ≤ _
  linarith only [a,eq,t,mu]
