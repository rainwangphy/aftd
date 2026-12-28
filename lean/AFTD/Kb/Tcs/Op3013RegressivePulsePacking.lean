import AFTD.Prelude

/-!
# op_3013_regressive_pulse_packing

Topic: automata   Node: c815b59f7583

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. IN-3245, experiment 87450. Limitation of the class of arbitrary regressive pulse transitions and unit blank transitions on one chain.

Feed each scan h letters with independent pulse probability p. At every pulse let the state i move anywhere up to i+1 and on every blank advance one. Count first exits whose lag over direct unit travel is between E and 4E. If this count on each word dominates a prescribed demand whose mean is at least E/8 at each of J successive doublings starting at p, with p·2^J≤1, then at least EJ/144 scans are required. The pulse map can be nonmonotone. A blank stall already invalidates the transform inequality used here.
-/

namespace GateWidth.PulseLaw
open Finset
open scoped Classical
set_option maxHeartbeats 1200000

/-- Independent trials, with a pulse of probability p at each step. -/
def mean (p : ℝ) : ℕ → (List Bool → ℝ) → ℝ
  | 0, F => F []
  | h+1, F => (1-p)*mean p h (fun w => F (false::w)) + p*mean p h (fun w => F (true::w))

variable {p z : ℝ} {h q i E : ℕ}

lemma linear (p a b : ℝ) (h : ℕ) (F G : List Bool → ℝ) :
    mean p h (fun w => a*F w + b*G w) = a*mean p h F + b*mean p h G := by
  induction h generalizing F G with
  | zero => rfl
  | succ h ih =>
    rw [mean,mean,mean]
    rw [ih (fun w => F (false::w)) (fun w => G (false::w)),
        ih (fun w => F (true::w)) (fun w => G (true::w))]
    ring

lemma unit (p : ℝ) (h : ℕ) (a : ℝ) : mean p h (fun _ => a) = a := by
  induction h with
  | zero => rfl
  | succ h ih => rw [mean,ih]; ring

lemma mono (hp : p ∈ Set.Icc (0:ℝ) 1) {F G : List Bool → ℝ}
    (le : ∀ w : List Bool, w.length=h → F w ≤ G w) :
    mean p h F ≤ mean p h G := by
  induction h generalizing F G with
  | zero => exact le [] rfl
  | succ h ih =>
    rw [mean,mean]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih fun w hw => le _ (by simp [hw]))
      (sub_nonneg.mpr hp.2)) (mul_le_mul_of_nonneg_left
        (ih fun w hw => le _ (by simp [hw])) hp.1)

lemma sums {ι : Type} (S : Finset ι) (p : ℝ) (h : ℕ) (F : ι → List Bool → ℝ) :
    mean p h (fun w => ∑ a ∈ S, F a w) = ∑ a ∈ S, mean p h (F a) := by
  induction h generalizing F with
  | zero => rfl
  | succ h ih =>
    rw [mean,ih (fun a w => F a (false::w)),ih (fun a w => F a (true::w)),
      Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    rfl

structure Scan where
  N : ℕ
  start : ℕ
  jump : ℕ → ℕ
  step : ∀ i, jump i ≤ i+1

namespace Scan
variable (g : Scan)

/-- Excess time at first passage to N. A timeout earns zero in each test. -/
def lag (q : ℕ) : List Bool → Option ℕ
  | [] => if g.N ≤ q then some 0 else none
  | b::w => if g.N ≤ q then some 0 else
      if b then (lag (g.jump q) w).map (fun l => iLag q + l)
      else lag (q+1) w
where iLag (i : ℕ) := i+1-g.jump i

def weight (z : ℝ) : Option ℕ → ℝ
  | none => 0
  | some l => z^l

def val (p z : ℝ) (h q : ℕ) := mean p h (fun w => weight z (g.lag q w))

lemma doneQ (hit : g.N ≤ q) (p z : ℝ) (h : ℕ) : g.val p z h q=1 := by
  have eq : (fun w => weight z (g.lag q w)) = (fun _ => (1:ℝ)) := by
    funext w
    cases w <;> simp [lag,hit,weight]
  rw [val,eq,unit]

lemma stepQ (lt : q < g.N) (p z : ℝ) (h : ℕ) :
    g.val p z (h+1) q =
      (1-p)*g.val p z h (q+1)+p*(z^(q+1-g.jump q)*g.val p z h (g.jump q)) := by
  have one (w) : weight z (g.lag q (true::w)) =
      z^(q+1-g.jump q)*weight z (g.lag (g.jump q) w) + 0* (1:ℝ) := by
    cases e : g.lag (g.jump q) w <;> simp [lag,lt.not_ge,lag.iLag,e,weight,pow_add]
  unfold val
  rw [mean]
  simp_rw [one]
  rw [linear]
  simp [lag,lt.not_ge]

lemma bound (hp : p ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) (h q : ℕ) :
    g.val p z h q ∈ Set.Icc (0:ℝ) 1 := by
  have t (w) : weight z (g.lag q w) ∈ Set.Icc (0:ℝ) 1 := by
    cases g.lag q w with
    | none => exact ⟨le_rfl,zero_le_one⟩
    | some l => exact ⟨pow_nonneg hz.1 l,pow_le_one₀ hz.1 hz.2⟩
  exact ⟨(unit p h 0).symm.le.trans (mono hp fun w _ => (t w).1),
    (mono hp fun w _ => (t w).2).trans (unit p h 1).le⟩

lemma more (hp : p ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) (h q : ℕ) :
    g.val p z h q ≤ g.val p z (h+1) q := by
  induction h generalizing q with
  | zero =>
    by_cases b : g.N ≤ q
    · rw [g.doneQ b,g.doneQ b]
    simpa [val,mean,lag,b,weight] using (g.bound hp hz 1 q).1
  | succ h ih =>
    by_cases b : g.N ≤ q
    · rw [g.doneQ b,g.doneQ b]
    rw [g.stepQ (by omega),g.stepQ (by omega) _ _ (h+1)]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ih _)
        (pow_nonneg hz.1 _)) hp.1)

lemma closer (hp : p ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (h : ℕ) (le : i ≤ q) : g.val p z h i ≤ g.val p z h q := by
  induction h generalizing i q with
  | zero =>
    by_cases b : g.N ≤ q
    · rw [g.doneQ b]; exact (g.bound hp hz _ _).2
    simp [val,mean,lag,b,show ¬ (g.N ≤ i) by omega,weight]
  | succ h ih =>
    rcases le.eq_or_lt with rfl|lt
    · exact le_rfl
    by_cases b : g.N ≤ q
    · rw [g.doneQ b]; exact (g.bound hp hz _ _).2
    rw [g.stepQ (q:=i) (by omega)]
    have a := mul_le_mul_of_nonneg_left (ih (show i+1≤q by omega)) (sub_nonneg.mpr hp.2)
    have c : z^(i+1-g.jump i)*g.val p z h (g.jump i) ≤ g.val p z h q :=
      (mul_le_of_le_one_left (g.bound hp hz h _).1
        (pow_le_one₀ hz.1 hz.2)).trans (ih ((g.step i).trans lt))
    apply le_trans (add_le_add a (mul_le_mul_of_nonneg_left c hp.1))
    rw [←add_mul, sub_add_cancel,one_mul]
    exact g.more hp hz h q

lemma square (hp : 0 ≤ p) (hp2 : 2*p ≤ 1) (hz : z ∈ Set.Icc (0:ℝ) 1) (h q : ℕ) :
    g.val (2*p) z h q ≤ (g.val p z h q)^2 := by
  have pl : p ∈ Set.Icc (0:ℝ) 1 := ⟨hp,by linarith⟩
  induction h generalizing q with
  | zero =>
    by_cases b : g.N ≤ q
    · rw [g.doneQ b,g.doneQ b]; norm_num
    simp [val,mean,lag,b,weight]
  | succ h ih =>
    by_cases b : g.N ≤ q
    · rw [g.doneQ b,g.doneQ b]; norm_num
    rw [g.stepQ (by omega),g.stepQ (by omega)]
    have hx := pow_nonneg hz.1 (q+1-g.jump q)
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (ih (q+1)) (sub_nonneg.mpr hp2))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ih (g.jump q)) hx)
        (by linarith : 0 ≤ 2*p)))
    have h0 := g.closer pl hz h (g.step q)
    have h1 := (g.bound pl hz h (g.jump q)).1
    generalize g.val p z h (q+1)=a at *
    generalize g.val p z h (g.jump q)=c at *
    generalize z^(q+1-g.jump q)=x at *
    nlinarith only [sq_nonneg (p*(a-x*c)),mul_nonneg (mul_nonneg (mul_nonneg hp hx) h1)
      (sub_nonneg.mpr h0)]


def counts (E : ℕ) (w : List Bool) : ℝ :=
  if ∃ l, g.lag g.start w=some l ∧ E≤l ∧ l≤4*E then 1 else 0

lemma estimate (hz : z ∈ Set.Icc (0:ℝ) 1) (zE : z^E=1/2) (w : List Bool) :
    g.counts E w ≤ 16 * weight z (g.lag g.start w) ∧
    g.counts E w ≤ 2 * (1-weight z (g.lag g.start w)) := by
  unfold counts
  split
  next hh =>
    obtain ⟨l,hl,lo,hi⟩ := hh
    rw [hl,weight]
    have a := pow_le_pow_of_le_one hz.1 hz.2 lo
    have b := pow_le_pow_of_le_one hz.1 hz.2 hi
    rw [show 4*E=E*4 by omega,pow_mul,zE] at b
    constructor <;> linarith
  next hh =>
    cases g.lag g.start w with
    | none => norm_num [weight]
    | some l =>
      rw [weight]
      have a := pow_nonneg hz.1 l
      have b : z^l≤1 := pow_le_one₀ hz.1 hz.2
      constructor <;> linarith

lemma local_mass (hp : 0≤p) (hp2 : 2*p≤1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (zE : z^E=1/2) (h : ℕ) :
    mean p h (g.counts E) ≤ 18*(g.val p z h g.start - g.val (2*p) z h g.start) := by
  have pl : p ∈ Set.Icc (0:ℝ) 1 := ⟨hp,by linarith⟩
  let F w := weight z (g.lag g.start w)
  have a : mean p h (g.counts E) ≤ mean p h (fun w => 16*F w + 0*(1:ℝ)) :=
    mono pl fun w _ => by simpa [F] using (g.estimate hz zE w).1
  have b : mean p h (g.counts E) ≤ mean p h (fun w => (-2)*F w + 2*(1:ℝ)) :=
    mono pl fun w _ => by unfold F; linarith [(g.estimate hz zE w).2]
  rw [linear,zero_mul,add_zero] at a
  rw [linear,unit] at b
  change mean p h (g.counts E) ≤ 16*g.val p z h g.start at a
  change mean p h (g.counts E) ≤ (-2)*g.val p z h g.start+2*1 at b
  have u := g.bound pl hz h g.start
  nlinarith only [mul_le_mul_of_nonneg_right a (sub_nonneg.mpr u.2),
    mul_le_mul_of_nonneg_right b u.1,g.square hp hp2 hz h g.start]

lemma mass (pos : 0 < E) (h J : ℕ) (p : ℝ) (hp : 0 ≤ p) (hpJ : p*2^J ≤ 1) :
    (∑ j ∈ range J, mean (p*2^j) h (g.counts E)) ≤ 18 := by
  obtain ⟨z,hz,zE⟩ : (1:ℝ)/2 ∈ (fun z : ℝ => z^E) '' Set.Icc (0:ℝ) 1 :=
    intermediate_value_Icc zero_le_one (show Continuous (fun z : ℝ => z^E) from continuous_id.pow E).continuousOn
      (by norm_num [Set.mem_Icc,zero_pow pos.ne'])
  let v (j : ℕ) := g.val (p*2^j) z h g.start
  have hi : v 0 ≤ 1 := (g.bound (p:=p*2^0)
    ⟨by positivity,le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.zero_le J)) hp) hpJ⟩ hz h g.start).2
  have lo : 0 ≤ v J := (g.bound (p:=p*2^J) ⟨by positivity,hpJ⟩ hz h g.start).1
  calc
    _ ≤ ∑ j ∈ range J, 18*(v j-v (j+1)) := by
      refine sum_le_sum fun j hj => ?_
      have eq : p*2^(j+1)=2*(p*2^j) := by rw [pow_succ]; ring
      have up := le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
        (by norm_num : (1:ℝ)≤2) (show j+1≤J by exact mem_range.mp hj)) hp) hpJ
      unfold v
      rw [eq] at up ⊢
      exact g.local_mass (by positivity) up hz zE h
    _ = 18*(v 0-v J) := by rw [←mul_sum,sum_range_sub' v]
    _ ≤ 18 := by linarith

/-- Swapping roles makes the blank stall and the pulse exit. Even this
small extension invalidates the comparison at horizon one. -/
lemma stalled_blank : ¬ (∀ (g : Scan) (p : ℝ), 0 ≤ p → 2*p ≤ 1 →
    g.val (1-2*p) (7/8) 1 0 ≤ (g.val (1-p) (7/8) 1 0)^2) := by
  intro all
  have c := all ⟨1,0,fun _ => 0,fun _ => Nat.zero_le _⟩ (1/4) (by norm_num) (by norm_num)
  norm_num [val,mean,lag,weight] at c

end Scan
end GateWidth.PulseLaw

open GateWidth.PulseLaw Finset in

theorem op_3013_regressive_pulse_packing {ι : Type} (S : Finset ι) (g : ι → Scan)
    (E h J : ℕ) (p : ℝ) (pos : 0<E) (hp : 0≤p) (hpJ : p*2^J≤1)
    (cuts : List Bool → ℝ)
    (cover : ∀ w : List Bool, w.length=h → cuts w ≤ ∑ i ∈ S, (g i).counts E w)
    (many : ∀ j<J, (E:ℝ)/8 ≤ mean (p*2^j) h cuts) :
    E*J ≤ 144*S.card := by
  have each (j : ℕ) (hj : j ∈ range J) :
      (E:ℝ)/8 ≤ ∑ i ∈ S, mean (p*2^j) h ((g i).counts E) := by
    rw [← sums S (p*2^j) h (fun i => (g i).counts E)]
    exact (many j (mem_range.mp hj)).trans (mono ⟨by positivity,
      le_trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (mem_range.mp hj).le) hp) hpJ⟩ cover)
  have le := (sum_le_sum each).trans (by
    rw [sum_comm]
    exact sum_le_sum (s:=S) fun i _ => (g i).mass pos h J p hp hpJ :
      (∑ j ∈ range J, ∑ i ∈ S, mean (p*2^j) h ((g i).counts E)) ≤ ∑ _i ∈ S, (18:ℝ))
  simp only [sum_const,card_range,nsmul_eq_mul] at le
  have c : (E:ℝ)*J ≤ 144*S.card := by linarith
  exact_mod_cast c
