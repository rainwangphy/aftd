import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeLogSumBound
import AFTD.Kb.Tcs.OddPrimeSieveRecurrence
import AFTD.Kb.Tcs.OddPrimeSieveResidue

/-!
# odd_prime_sieve_initial_power

Topic: graphs   Node: 0d4abc4f2fe6

Provenance: original. Related work: IN-3925. OP-4714. Towards Conjecture 25 in arXiv:2208.08488, the conjecture cited in arXiv:2612.45069 Section 1. A relative form of the small-prime estimate in odd_prime_sieve_window. See state/campaigns/every_prime_graph_is_odd_prime/sieve.md and experiment 101989. For background on combinatorial sieves see https://kskedlaya.org/ant/chap-brun.html.

Let n be any natural number at least 2 and k equal to 1 or 2. Put L equal to the natural logarithm of 2n. Let P be any finite set of primes coprime to k with 2400 times log p at most L for each member p. Write X for the number of indices i from 0 through n minus 1 for which no p in P divides ki+1, D for the product over P of 1 minus 1/p and M for the sum over P of (log p)/p. Then the absolute difference between X and nD is at most nD times M divided by 8L. In addition X is at least n times the product over P of 1 minus (1 plus log p divided by 3L) divided by p, and at most n times the product over P of 1 minus (1 minus log p divided by 3L) divided by p.
-/

namespace OPSFund
open Finset

noncomputable def mass (T : Finset ℕ) : ℝ := ∑ p ∈ T, Real.log p / p
noncomputable def dens (T : Finset ℕ) : ℝ := ∏ p ∈ T, (1-1/(p:ℝ))
noncomputable def width (d n : ℕ) : ℝ := 1 + Real.log n - Real.log d
noncomputable def budget (u t : ℝ) : ℝ := (200*u/t)^48
noncomputable def err (n k d : ℕ) (T : Finset ℕ) : ℝ :=
  (d:ℝ)*(((range n).filter fun i => d ∣ k*i+1 ∧ ∀ q ∈ T, ¬ q ∣ k*i+1).card:ℝ)
   - n*dens T

lemma mass_nn (T : Finset ℕ) : 0 ≤ mass T :=
  sum_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg _) (by positivity)

lemma mass_bd {p : ℕ} {T : Finset ℕ} (hp : 0 < p)
    (f : ∀ q ∈ T, q.Prime ∧ q ≤ p) : mass T ≤ Real.log p + 2 := by
  refine le_trans ?_ (odd_prime_log_sum_bound hp)
  exact sum_le_sum_of_subset_of_nonneg
    (fun q h => Nat.mem_primesLE.mpr ⟨(f q h).2,(f q h).1⟩)
    (fun q _ _ => div_nonneg (Real.log_natCast_nonneg _) (by positivity))

lemma dens_nn {T : Finset ℕ} (pr : ∀ q ∈ T, q.Prime) : 0 ≤ dens T := by
  apply prod_nonneg
  intro q h
  have u : (1:ℝ) ≤ q := by exact_mod_cast (pr q h).one_le
  exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : (0:ℝ) < q)).mpr (by linarith))

lemma width_ge {d n : ℕ} (hd : 0 < d) (dn : d ≤ n) : 1 ≤ width d n := by
  unfold width
  linarith only [Real.log_le_log (by positivity : (0:ℝ)<d) (Nat.cast_le.mpr dn)]

lemma log_half {p : ℕ} (hp : 2 ≤ p) : (1:ℝ)/2 ≤ Real.log p := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ p by exact_mod_cast hp)
  linarith only [h, Real.log_two_gt_d9]

lemma start {d n : ℕ} (hd : 0 < d) (dn : d ≤ n) {u : ℝ} (hu : 1/2 ≤ u) :
    (d:ℝ) ≤ n * budget u (width d n) := by
  have hn := hd.trans_le dn
  let z := Real.log n - Real.log d
  have hz : 0 ≤ z := sub_nonneg.mpr (Real.log_le_log (by positivity) (Nat.cast_le.mpr dn))
  have ht : 0 < width d n := by linarith only [width_ge hd dn]
  have a : width d n ≤ (200*u)*Real.exp (z/48) := by
    have e := Real.add_one_le_exp (z/48)
    have w := mul_le_mul_of_nonneg_right (show 100 ≤ 200*u by linarith) (Real.exp_pos (z/48)).le
    change 1 + Real.log n - Real.log d ≤ _
    dsimp [z] at *
    linarith only [w,e,hz]
  have b := pow_le_pow_left₀ ht.le a 48
  rw [mul_pow, ← Real.exp_nat_mul, show (↑(48:ℕ):ℝ)*(z/48) = z by ring,
      show Real.exp z = (n:ℝ)/d by unfold z; rw [Real.exp_sub, Real.exp_log (by positivity),
        Real.exp_log (by positivity)]] at b
  unfold budget
  rw [div_pow]
  have dp : (0:ℝ)<d := by positivity
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm (d:ℝ), mul_comm (n:ℝ)]
  rw [← mul_div_assoc, le_div_iff₀ dp] at b
  exact b

lemma grow {p a u v t : ℝ} (hp : 2 ≤ p) (_ha : 0 < a) (ht : 0 < t)
    (hu : 0 ≤ u) (hb : u ≤ 6*a) (hv : u+a/p ≤ v) :
    (1+8/p)*budget u t ≤ budget v t := by
  have pp : 0 < p := by linarith
  have e := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/(6*p) by linarith only [show 0 < 1/(6*p) by positivity]) 48
  have b : (1:ℝ)+8/p ≤ (1+1/(6*p))^48 := by
    refine le_trans (le_of_eq ?_) e
    push_cast
    field_simp
    ring
  unfold budget
  refine (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ (200*u/t)^48)).trans ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  field_simp
  have hv' := (div_le_iff₀ pp).mp (show a/p ≤ v-u by linarith)
  nlinarith only [hv',hb]

lemma shrink {u a t : ℝ} (hu : 0 ≤ u) (ha : 0 < a) (ht : 100*a ≤ t) :
    budget u (t-a) ≤ 2*budget u t := by
  have t0 : 0 < t := by linarith
  have h : 0 < t-a := by linarith
  have b : 200*u/(t-a) ≤ (100/99)*(200*u/t) := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left ht hu]
  unfold budget
  refine (pow_le_pow_left₀ (by positivity) b 48).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end OPSFund
namespace OPSFund
open Finset

lemma step {n k p d : ℕ} {T : Finset ℕ} (pp : 0 < p) (out : p ∉ T) (dp : d.Coprime p) :
    err n k d (insert p T) = err n k d T - err n k (d*p) T / p := by
  simpa only [mul_one, err, dens] using odd_prime_sieve_recurrence n k 1 T p pp out d dp

lemma trivial_lo (n k d : ℕ) (T : Finset ℕ) : -(n*dens T) ≤ err n k d T := by
  unfold err
  linarith only [show (0:ℝ) ≤ (d:ℝ)*
    (((range n).filter fun i => d ∣ k*i+1 ∧ ∀ q ∈ T, ¬ q ∣ k*i+1).card:ℝ) by positivity]

lemma absorb {x y z p B u v : ℝ} (hp : 2 ≤ p) (hb : 0 ≤ B)
    (e : z = x - y/p) (hx : |x| ≤ B*u)
    (gr : (1+8/p)*u ≤ v) (un : 0 ≤ u)
    (cases : |y| ≤ B*(2*u) ∨ (2 ≤ v ∧ -B ≤ y ∧ -(B*(1-1/p)) ≤ z)) :
    |z| ≤ B*(1-1/p)*v := by
  have pp : 0 < p := by linarith
  have g : (p+8)*u ≤ p*v := by
    field_simp at gr
    linarith only [gr]
  rcases cases with h | ⟨hv,hy,hz⟩
  · have b : (p+2)*u ≤ (p-1)*v := by
      apply le_of_mul_le_mul_left _ pp
      linarith only [mul_le_mul_of_nonneg_left g (show 0 ≤ p-1 by linarith),
        mul_nonneg (show 0 ≤ 5*p-8 by linarith) un]
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_of_pos pp]
    refine (add_le_add hx (div_le_div_of_nonneg_right h pp.le)).trans ?_
    field_simp
    linarith only [mul_le_mul_of_nonneg_left b hb]
  · have b : p*u+1 ≤ (p-1)*v := by
      apply le_of_mul_le_mul_left _ (show 0 < p+8 by linarith)
      linarith only [mul_le_mul_of_nonneg_left g pp.le,
        mul_le_mul_of_nonneg_left hv (show 0 ≤ 7*p-8 by linarith),hp]
    have b0 : 0 ≤ B*(1-1/p) :=
      mul_nonneg hb (sub_nonneg.mpr ((div_le_iff₀ pp).mpr (by linarith)))
    rw [abs_le]
    constructor
    · linarith only [hz,b0,mul_le_mul_of_nonneg_left hv b0]
    · rw [e]
      have w := (abs_le.mp hx).2
      field_simp
      linarith only [mul_le_mul_of_nonneg_left b hb,mul_le_mul_of_nonneg_left w pp.le,hy]

lemma prod_step {d p n : ℕ} (hd : 0 < d) (pp : 2 ≤ p) (hn : 0 < n)
    (h : 100 * Real.log p ≤ width d n) :
    d*p ≤ n ∧ width (d*p) n = width d n - Real.log p := by
  have lp := log_half pp
  have a : Real.log (↑(d*p):ℝ) = Real.log d + Real.log p := by
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  unfold width at *
  exact ⟨by
    by_contra! b
    linarith only [Real.log_lt_log (by positivity : (0:ℝ)<n) (Nat.cast_lt.mpr b),h,a,lp],
    by rw [a]; ring⟩

end OPSFund
namespace OPSFund
open Finset
set_option maxHeartbeats 800000 in
lemma rough (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 2)
    (T : Finset ℕ) (b d : ℕ) (hb : 2 ≤ b) (hd : 0 < d) (hn : d ≤ n)
    (cd : k.Coprime d)
    (pr : ∀ p ∈ T, p.Prime ∧ p ≤ b ∧ k.Coprime p ∧ d.Coprime p) :
    |err n k d T| ≤ n * dens T * budget (Real.log b + mass T) (width d n) := by
  induction T using Finset.induction_on_max generalizing b d with
  | empty =>
    simp only [err, dens, mass, prod_empty, sum_empty, notMem_empty, false_implies, implies_true,
      and_true, mul_one, add_zero]
    exact (odd_prime_sieve_residue n k d hk hk' hd cd).trans
      ((min_le_left _ _).trans (start hd hn (log_half hb)))
  | insert p T lt ih =>
    obtain ⟨pp,pb,kp,dp⟩ := pr p (mem_insert_self p T)
    have out : p ∉ T := fun h => (lt_irrefl p (lt p h))
    have f (q : ℕ) (h : q ∈ T) := pr q (mem_insert_of_mem h)
    have bm := mass_bd (T:=T) pp.pos (fun q h => ⟨(f q h).1,(lt q h).le⟩)
    have pp' : (2:ℝ) ≤ p := by exact_mod_cast pp.two_le
    have lp := log_half pp.two_le
    have mo := mass_nn T
    have t0 : 0 < width d n := by linarith only [width_ge hd hn]
    have pr' (q : ℕ) (h : q ∈ T) :=
      And.intro (f q h).1 (And.intro (lt q h).le (f q h).2.2)
    have b' := ih p d pp.two_le hd hn cd pr'
    have eq : dens (insert p T) = (1-1/(p:ℝ))*dens T := prod_insert out
    have nn := dens_nn (T:=T) (fun q h => (f q h).1)
    have hp : (0:ℝ)<p := by linarith
    have ins : (n:ℝ)*dens (insert p T) = n*dens T*(1-1/(p:ℝ)) := by rw [eq]; ring
    rw [ins]
    refine absorb pp' (by positivity) (step pp.pos out dp) b' (grow pp' (by linarith only [lp])
      t0 (by linarith only [mo,lp]) (by linarith only [bm,lp]) ?_) (by unfold budget; positivity) ?_
    · rw [show mass (insert p T) = Real.log p / p + mass T by exact sum_insert out]
      linarith only [Real.log_le_log hp (Nat.cast_le.mpr pb)]
    by_cases h : 100*Real.log p ≤ width d n
    · left
      obtain ⟨le,eqw⟩ := prod_step hd pp.two_le (hd.trans_le hn) h
      have aux := ih p (d*p) pp.two_le (Nat.mul_pos hd pp.pos) le (cd.mul_right kp) (by
        intro q hq
        have pq := (Nat.coprime_primes pp (f q hq).1).mpr (lt q hq).ne'
        exact ⟨(f q hq).1,(lt q hq).le,(f q hq).2.2.1,(f q hq).2.2.2.mul_left pq⟩)
      rw [eqw] at aux
      exact aux.trans (mul_le_mul_of_nonneg_left
        (shrink (by linarith only [lp,mo]) (by linarith only [lp]) h) (by positivity))
    · right
      refine ⟨?_, trivial_lo _ _ _ _, ?_⟩
      · have z : 2 ≤ 200*(Real.log b+mass (insert p T))/width d n := by
          apply (le_div_iff₀ t0).mpr
          linarith only [h, Real.log_le_log hp (Nat.cast_le.mpr pb),mass_nn (insert p T)]
        exact le_trans (show (2:ℝ) ≤ 2^48 by norm_num) (pow_le_pow_left₀ (by norm_num) z _)
      · rw [← ins]
        exact trivial_lo _ _ _ _
end OPSFund
namespace OPSFund
open Finset

lemma low {a t u L : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (hb : u ≤ 6*a)
    (small : 2400*a ≤ L) (hl : L ≤ t) :
    budget u t ≤ a/(64*L) := by
  have l : 0 < L := by linarith
  have ht : 0 < t := by linarith
  have s : 200*u/t ≤ 1200*a/L := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hb l.le,mul_le_mul_of_nonneg_left hl ha.le]
  have w : 200*u/t ≤ 1/2 := by
    rw [div_le_iff₀ ht]
    linarith
  unfold budget
  rw [pow_succ]
  refine le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) w 47) s
    (by positivity) (by positivity)) ?_
  field_simp
  linarith only [ha]

lemma normalize {x y z p B v a : ℝ} (hp : 2 ≤ p) (hb : 0 ≤ B)
    (ha : 0 ≤ a) (e : z = x - y/p) (hx : |x| ≤ B*v)
    (h₁ : |x| ≤ B*(a/8)) (h₂ : |y| ≤ B*(a/4)) :
    |z| ≤ B*(1-1/p)*(v+a/p) := by
  have pp : 0 < p := by linarith
  have b : 0 ≤ 1-1/p :=
    sub_nonneg.mpr ((div_le_iff₀ pp).mpr (by linarith))
  rw [show z = (1-1/p)*x+(x-y)/p by rw [e]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg b,abs_div,abs_of_pos pp]
  refine (add_le_add (mul_le_mul_of_nonneg_left hx b)
    (div_le_div_of_nonneg_right ((abs_sub x y).trans (add_le_add h₁ h₂)) pp.le)).trans ?_
  have t : 3/8 ≤ 1-1/p := by
    rw [le_sub_comm,div_le_iff₀ pp]
    linarith
  field_simp
  linarith only [mul_nonneg (show (0:ℝ) ≤ 5*p-8 by linarith) (mul_nonneg hb ha)]

lemma telescope (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hk' : k ≤ 2)
    (T : Finset ℕ) (L : ℝ) (hL : 0 < L) (hl : L ≤ width 1 n)
    (pr : ∀ p ∈ T, p.Prime ∧ k.Coprime p ∧ 2400*Real.log p ≤ L) :
    |err n k 1 T| ≤ n * dens T * (mass T/(8*L)) := by
  induction T using Finset.induction_on_max with
  | empty => simp [err,dens,mass]
  | insert p T lt ih =>
    obtain ⟨pp,kp,small⟩ := pr p (mem_insert_self p T)
    have out : p ∉ T := fun h => (lt_irrefl p (lt p h))
    have f (q : ℕ) (h : q ∈ T) := pr q (mem_insert_of_mem h)
    have bm := mass_bd (T:=T) pp.pos (fun q h => ⟨(f q h).1,(lt q h).le⟩)
    have pp' : (2:ℝ) ≤ p := by exact_mod_cast pp.two_le
    have lp := log_half pp.two_le
    have mo := mass_nn T
    have nn := dens_nn (T:=T) (fun q h => (f q h).1)
    have hp : (0:ℝ)<p := by linarith
    have g : 100*Real.log p ≤ width 1 n := by linarith only [lp,small,hl]
    have low' := low (u:=Real.log p + mass T) (by linarith only [lp] : 0 < Real.log p)
      (by linarith only [mo,lp]) (by linarith only [bm,lp]) small hl
    have e := step (n:=n) (k:=k) pp.pos out (Nat.coprime_one_left p)
    rw [one_mul] at e
    have eq : dens (insert p T) = (1-1/(p:ℝ))*dens T := prod_insert out
    rw [show (n:ℝ)*dens (insert p T) = n*dens T*(1-1/(p:ℝ)) by rw [eq]; ring,
        show mass (insert p T)/(8*L) = mass T/(8*L)+(Real.log p/(8*L))/p by
          rw [show mass (insert p T) = Real.log p / p + mass T by exact sum_insert out]; ring]
    refine normalize pp' (by positivity) (div_nonneg (by linarith only [lp]) (by positivity)) e (ih f) ?_ ?_
    · have z := rough n k hk hk' T p 1 pp.two_le (by decide) hn (Nat.coprime_one_right k)
        (fun q h => ⟨(f q h).1,(lt q h).le,(f q h).2.1,Nat.coprime_one_left q⟩)
      refine z.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact low'.trans_eq (by field_simp; ring)
    · obtain ⟨pn,wp⟩ := prod_step (d:=1) (by decide) pp.two_le hn g
      rw [one_mul] at pn wp
      have z := rough n k hk hk' T p p pp.two_le pp.pos pn kp
        (fun q h => ⟨(f q h).1,(lt q h).le,(f q h).2.1,
          (Nat.coprime_primes pp (f q h).1).mpr (lt q h).ne'⟩)
      rw [wp] at z
      refine z.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine (shrink (by linarith only [mo,lp]) (by linarith only [lp]) g).trans ?_
      exact (mul_le_mul_of_nonneg_left low' (by norm_num : (0:ℝ) ≤ 2)).trans_eq
        (by field_simp; ring)

end OPSFund
namespace OPSFund
open Finset

lemma gain (P : Finset ℕ) (u v w : ℕ → ℝ)
    (bounds : ∀ p ∈ P, 0 ≤ u p ∧ u p ≤ 1 ∧ 0 ≤ w p ∧ v p = u p + w p) :
    (∏ p ∈ P, u p) * (1 + ∑ p ∈ P, w p) ≤ ∏ p ∈ P, v p := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p T out ih =>
    obtain ⟨lo,hi,nn,eq⟩ := bounds _ (mem_insert_self p T)
    have f (q : ℕ) (h : q ∈ T) := bounds q (mem_insert_of_mem h)
    have ps := prod_nonneg (s:=T) (f:=u) (fun q h => (f q h).1)
    have ws := sum_nonneg (s:=T) (f:=w) (fun q h => (f q h).2.2.1)
    rw [prod_insert out, prod_insert out, sum_insert out, eq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih f) (add_nonneg lo nn))
    linarith only [mul_nonneg (mul_nonneg nn ps) (show 0 ≤ 1-u p+∑ q ∈ T,w q by linarith)]

lemma window {P : Finset ℕ} {L N X : ℝ} (hl : 0 < L) (hn : 0 ≤ N)
    (pr : ∀ p ∈ P, p.Prime ∧ Real.log p ≤ L) (bound : mass P ≤ 3*L)
    (e : |X-N*dens P| ≤ N*dens P*(mass P/(8*L))) :
    N * (∏ p ∈ P, (1-(1+(Real.log p/L)/3)/p)) ≤ X ∧
    X ≤ N * (∏ p ∈ P, (1-(1-(Real.log p/L)/3)/p)) := by
  let w (p : ℕ) := Real.log p / p / (3*L)
  let a (p : ℕ) := 1-1/(p:ℝ)
  let u (p : ℕ) := 1-(1+(Real.log p/L)/3)/p
  let v (p : ℕ) := 1-(1-(Real.log p/L)/3)/p
  have row (p : ℕ) (h : p ∈ P) :
      0 ≤ u p ∧ u p ≤ 1 ∧ 0 ≤ a p ∧ a p ≤ 1 ∧ 0 ≤ w p ∧ a p = u p+w p ∧ v p = a p+w p := by
    have p2 : (2:ℝ) ≤ p := by exact_mod_cast (pr p h).1.two_le
    have pp : (0:ℝ) < p := by linarith
    have lp := Real.log_natCast_nonneg p
    have lh := (pr p h).2
    dsimp [u,v,a,w]
    refine ⟨sub_nonneg.mpr ((div_le_iff₀ pp).mpr ?_), sub_le_self _ (by positivity),
      sub_nonneg.mpr ((div_le_iff₀ pp).mpr (by linarith)),sub_le_self _ (by positivity),
      by positivity, by ring, by ring⟩
    have r : Real.log p / L ≤ 1 := (div_le_iff₀ hl).mpr (by linarith)
    linarith
  have b := gain P u a w (fun p h => by
    obtain ⟨u0,u1,_,_,z,g,_⟩ := row p h
    exact ⟨u0,u1,z,g⟩)
  have c := gain P a v w (fun p h => by
    obtain ⟨_,_,a0,a1,z,_,g⟩ := row p h
    exact ⟨a0,a1,z,g⟩)
  have sw : ∑ p ∈ P,w p = mass P/(3*L) := by unfold w mass; rw [sum_div]
  have mn := mass_nn P
  let r := mass P/(3*L)
  rw [sw] at b c
  have r0 : 0 ≤ r := by unfold r; positivity
  have r1 : r ≤ 1 := (div_le_iff₀ (by positivity : 0 < 3*L)).mpr (by linarith)
  have dn := dens_nn (T:=P) (fun p h => (pr p h).1)
  have nd := mul_nonneg hn dn
  rw [show mass P/(8*L) = 3/8*r by unfold r; field_simp, abs_le] at e
  change (∏ p ∈ P, u p)*(1+r) ≤ dens P at b
  change dens P*(1+r) ≤ ∏ p ∈ P,v p at c
  constructor
  · apply le_of_mul_le_mul_right _ (show 0 < 1+r by positivity)
    refine (mul_assoc _ _ _).le.trans ((mul_le_mul_of_nonneg_left b hn).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right e.1 (show 0 ≤ 1+r by positivity),
      mul_nonneg (mul_nonneg nd r0) (show 0 ≤ 5-3*r by linarith)]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left c hn)
    linarith only [e.2,mul_nonneg nd r0]
end OPSFund

open Finset

theorem odd_prime_sieve_initial_power (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) (hk' : k ≤ 2)
    (P : Finset ℕ)
    (pr : ∀ p ∈ P, p.Prime ∧ k.Coprime p ∧ 2400*Real.log p ≤ Real.log (2*(n:ℝ))) :
    let L := Real.log (2*(n:ℝ))
    let X := (((range n).filter fun i => ∀ p ∈ P, ¬ p ∣ k*i+1).card:ℝ)
    |X-n*(∏ p ∈ P,(1-1/(p:ℝ)))| ≤
      n*(∏ p ∈ P,(1-1/(p:ℝ))) * ((∑ p ∈ P,Real.log p/p)/(8*L)) ∧
    n * (∏ p ∈ P, (1-(1+(Real.log p/L)/3)/p)) ≤ X ∧
    X ≤ n * (∏ p ∈ P, (1-(1-(Real.log p/L)/3)/p)) := by
  intro L X
  have h2 := OPSFund.log_half hn
  have he : L = Real.log 2 + Real.log n := Real.log_mul (by norm_num) (by positivity)
  have lp : 0 < L := by linarith only [h2,he,Real.log_two_gt_d9]
  have hL : L ≤ OPSFund.width 1 n := by
    simp only [OPSFund.width,Nat.cast_one,Real.log_one]
    linarith only [he,Real.log_two_lt_d9]
  have m (p : ℕ) (h : p ∈ P) : Real.log p ≤ Real.log n := by
    linarith only [h2,he,(pr p h).2.2,Real.log_two_lt_d9]
  have pm (p : ℕ) (h : p ∈ P) : p ≤ n := by
    by_contra! hi
    exact (m p h).not_gt (Real.log_lt_log (by positivity) (Nat.cast_lt.mpr hi))
  have sm : OPSFund.mass P ≤ 3*L := by
    have a := OPSFund.mass_bd (T:=P) (by omega : 0 < n) (fun p h => ⟨(pr p h).1,pm p h⟩)
    linarith only [a,h2,he,Real.log_two_gt_d9]
  have e := OPSFund.telescope n k (by omega) hk hk' P L lp hL pr
  simp only [OPSFund.err,one_dvd,true_and,Nat.cast_one,one_mul] at e
  exact ⟨e, OPSFund.window lp (Nat.cast_nonneg n) (fun p h =>
    ⟨(pr p h).1,by linarith only [(m p h),he,Real.log_two_gt_d9]⟩) sm e⟩
