import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindPoissonLosses
import AFTD.Kb.Tcs.PriorBlindPoissonLossSupMonoIndependence
import AFTD.Kb.Tcs.PriorBlindPoissonLossesNonempty
import AFTD.Kb.Tcs.PriorBlindPoissonLossesUpperBound
import AFTD.Kb.Tcs.PriorBlindContentionFinitePoissonCertificate
import AFTD.Kb.Tcs.PriorBlindUniformContentionValue
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.GameTheoryEconomics.Strict
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.Rate
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# prior_blind_contention_all_pairs_from_three_capacity

Topic: online_algorithms   Node: 197a270030ff

Provenance: original. Related work: OP-3559, the exact pairing part of a question proposed here following the finite Poisson moment reduction prior_blind_exact_poisson_minimax (OP-3532). The unbounded range and the proof are original.

For all natural numbers k at least one and even natural numbers m, the supremum of the prior-blind Poisson losses at order 3k−1+m equals that at the next order. A loss at order t and capacity k is the mean of max(0,H+1−k)/(H+1) under a finite law on nonnegative integer counts with binomial moment of order j equal to k^j/j! for every j from zero through t−1. There is no upper restriction on m.
-/

set_option maxHeartbeats 1600000
open Finset Polynomial Filter
open scoped Topology Classical
noncomputable section
namespace PairPhase
abbrev Row := ℕ → ℝ
variable {S : Finset ℕ} {d w u : Row} {n a k t j : ℕ}

def dot (S : Finset ℕ) (d f : Row) := ∑ x ∈ S, d x * f x
def ff (n : ℕ) : Row := fun x => (descPochhammer ℝ n).eval (x : ℝ)
def mom (S : Finset ℕ) (d : Row) (n : ℕ) := dot S d (ff n)
def shift (a : ℕ) (d : Row) : Row := fun x => ((x:ℝ)-a)*d x
/-- A signed difference annihilates moments below n and has positive moment at n. -/
def diff (S : Finset ℕ) (d : Row) (n : ℕ) :=
  (∀ j < n, mom S d j = 0) ∧ 0 < mom S d n

lemma ffs (n x : ℕ) : ff (n+1) x = ff n x * (x-n:ℝ) :=
  descPochhammer_succ_eval _ _
lemma ffz (x : ℕ) : ff 0 x = 1 := by simp [ff]
lemma ffn (n x : ℕ) : ff n x = n.factorial * (x.choose n : ℝ) := by
  simp [ff,descPochhammer_eval_eq_descFactorial,Nat.descFactorial_eq_factorial_mul_choose]

lemma shift_mom (S : Finset ℕ) (d : Row) (a j : ℕ) :
    mom S (shift a d) j = mom S d (j+1) + ((j:ℝ)-a)*mom S d j := by
  unfold mom dot
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by rw [ffs]; unfold shift; ring

lemma shift_diff (h : diff S d (n+1)) (a : ℕ) : diff S (shift a d) n := by
  constructor
  · intro j hj
    rw [shift_mom,h.1 _ (by omega),h.1 _ (by omega),mul_zero,add_zero]
  rw [shift_mom,h.1 n (by omega),mul_zero,add_zero]; exact h.2

lemma mom0 (S : Finset ℕ) (d : Row) : mom S d 0 = ∑ x ∈ S, d x := by simp [mom,dot,ffz]

/-- Undo multiplication by a linear factor, using one new atom to set the total to zero. -/
lemma undo (h : diff S u n) (ha : a ∈ S) (hu : u a = 0) :
    ∃ c, diff S c (n+1) ∧ shift a c = u ∧
      c a = -dot S u (fun x => 1/((x:ℝ)-a)) ∧
      ∀ x, x ≠ a → c x = u x / ((x:ℝ)-a) := by
  let g : Row := fun x => u x / ((x:ℝ) - a)
  let c : Row := fun x => g x - if x = a then ∑ y ∈ S, g y else 0
  have he : shift a c = u := by
    funext x
    by_cases e : x = a
    · subst x; simp [shift,hu]
    have ne : (x:ℝ)-a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast e)
    simp [shift,c,g,e]; field_simp
  have hz (j : ℕ) (hj : j < n+1) : mom S c j = 0 := by
    induction j with
    | zero => simp [mom0,c,sum_sub_distrib,ha]
    | succ j ih =>
      have e := shift_mom S c a j
      rw [he,h.1 j (by omega),ih (by omega),mul_zero,add_zero] at e
      exact e.symm
  refine ⟨c,⟨hz,?_⟩,he,?_,fun x hx => by simp [c,hx,g]⟩
  · have e := shift_mom S c a n
    rw [he,hz n (by omega),mul_zero,add_zero] at e
    rw [← e]; exact h.2
  simp [c,g,dot,div_eq_mul_inv]

def kernel : List ℝ → Row
  | [], _ => 1
  | r::rs, x => kernel rs x / ((x:ℝ)-r)

def good (S : Finset ℕ) (d : Row) (n b : ℕ) :=
  ∀ rs : List ℝ, rs ≠ [] → (∀ r ∈ rs, r < (b:ℝ)) → 0 < (-1:ℝ)^n * dot S d (kernel rs)

/-- Multiplying by x−a reduces the moment order by one. Removing one reciprocal factor gives the sign recursion, valid when every pole lies below the support. -/
lemma step_sign (low : ∀ x ∈ S, x < a → d x = 0) (h : diff S d (n+1)) (g : good S (shift a d) n (a+1)) :
    good S d (n+1) a := by
  intro rs
  induction rs with
  | nil => simp
  | cons r rs ih =>
    intro _ hb
    have hr := hb r (by simp)
    have hn := g (r::rs) (by simp) (fun z hz => by have := hb z hz; push_cast; linarith)
    have hp : 0 ≤ (-1:ℝ)^(n+1) * dot S d (kernel rs) := by
      by_cases e : rs = []
      · subst rs; have := h.1 0 (by omega); rw [mom0] at this; simp [kernel,dot,this]
      exact (ih e (fun z hz => hb z (by simp [hz]))).le
    have id : dot S (shift a d) (kernel (r::rs)) =
        dot S d (kernel rs) - ((a:ℝ)-r)*dot S d (kernel (r::rs)) := by
      unfold dot
      rw [Finset.mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun x hx => ?_
      by_cases e : d x = 0
      · simp [shift,e]
      by_cases ne : (x:ℝ)-r = 0
      · have hxa : x < a := by exact_mod_cast (show (x:ℝ) < a by linarith)
        exact (e (low x hx hxa)).elim
      simp only [shift,kernel]
      field_simp
      ring
    rw [id] at hn
    apply pos_of_mul_pos_right _ (sub_pos.mpr hr).le
    rw [pow_succ] at hp ⊢
    linarith


lemma choose_pos (h : diff S d n) : ∃ x ∈ S, 0 < (-1:ℝ)^n*d x := by
  by_contra! he
  have nx : ∀ x ∈ S, d x = 0 := by
    cases n with
    | zero =>
      have e := h.2
      rw [mom0] at e
      exact (e.not_ge (sum_nonpos (by simpa using he))).elim
    | succ n =>
      have hz := h.1 0 (by omega)
      rw [mom0] at hz
      have h0 : (∑ x ∈ S, (-1:ℝ)^(n+1)*d x) = 0 := by rw [← mul_sum, hz, mul_zero]
      intro x hx
      exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonpos he).mp h0 x hx)).resolve_left (by positivity)
  have zz : mom S d n = 0 :=
    sum_eq_zero fun x hx => by rw [nx x hx,zero_mul]
  exact h.2.ne' zz

/-- Extract a perturbation using only positive entries of d for its positive part. -/
lemma extract_tail (h : diff S d n) (b : ℕ)
    (hb : ∀ x ∈ S, 0 < (-1:ℝ)^n * d x → b ≤ x) :
    ∃ c, diff S c n ∧ good S c n b ∧
      (∀ x ∈ S, x < b → c x = 0) ∧ (∀ x ∈ S, 0 < c x → 0 < d x) := by
  induction n generalizing d b with
  | zero =>
    obtain ⟨a,ha,pa⟩ := choose_pos h
    have ab := hb a ha pa
    simp only [pow_zero,one_mul] at pa
    let c : Row := fun x => if x = a then 1 else 0
    refine ⟨c, ⟨by simp,by simp [mom0,c,ha]⟩,?_,?_,?_⟩
    · intro rs _ hr
      suffices v : 0 < kernel rs a by simpa [dot,c,ite_mul,ha] using v
      clear * - ab hr
      induction rs with
      | nil => simp [kernel]
      | cons r rs ih =>
        have g := (hr r (by simp)).trans_le (Nat.cast_le.mpr ab)
        exact div_pos (ih (fun z hz => hr z (by simp [hz]))) (sub_pos.mpr g)
    · intro x _ hx; simp [c,show x ≠ a by omega]
    intro x _ hx
    by_cases e : x = a
    · exact e.symm ▸ pa
    simp [c,e] at hx
  | succ n ih =>
    let E := S.filter fun x => 0 < (-1:ℝ)^(n+1) * d x
    obtain ⟨a,hea,min⟩ := exists_min_image E id (by
      obtain ⟨x,hx,hp⟩ := choose_pos h
      exact ⟨x,mem_filter.mpr ⟨hx,hp⟩⟩)
    obtain ⟨ha,hpa⟩ := mem_filter.mp hea
    have ba := hb a ha hpa
    have next (x) (hx : x ∈ S) (hp : 0 < (-1:ℝ)^n * shift a d x) : a+1 ≤ x := by
      by_contra! hlt
      have xa : x < a := by
        by_contra! e
        have : x = a := by omega
        simp [shift,this] at hp
      have hxa : 0 < (a:ℝ)-x := sub_pos.mpr (by exact_mod_cast xa)
      have pn : 0 < (-1:ℝ)^(n+1)*d x := by
        apply pos_of_mul_pos_right _ hxa.le
        rw [pow_succ]
        unfold shift at hp
        linarith
      exact xa.not_ge (min x (mem_filter.mpr ⟨hx,pn⟩))
    obtain ⟨u,hu,gu,lu,pu⟩ := ih (shift_diff h a) _ next
    obtain ⟨c,hc,he,hca,hcx⟩ := undo hu ha (lu a ha (by omega))
    have lc (x) (hx : x ∈ S) (lt : x < a) : c x = 0 := by
      rw [hcx x lt.ne, lu x hx (by omega), zero_div]
    refine ⟨c,hc,?_,fun x hx lt => lc x hx (by omega),?_⟩
    · have gc := step_sign lc hc (by rw [he]; exact gu)
      exact fun rs hn hr => gc rs hn (fun z hz => (hr z hz).trans_le (Nat.cast_le.mpr ba))
    intro x hx pos
    rcases lt_trichotomy x a with lt|e|gt
    · exact (pos.ne' (lc x hx lt)).elim
    · subst x
      have v := gu [a] (by simp) (by simp)
      simp only [kernel] at v
      have pc : 0 < (-1:ℝ)^(n+1)*c a := by rw [pow_succ,hca]; linarith
      exact pos_of_mul_pos_right hpa (pos_of_mul_pos_left pc pos.le).le
    have g : 0 < (x:ℝ)-a := sub_pos.mpr (by exact_mod_cast gt)
    have p : 0 < u x := by rw [← he]; exact mul_pos g pos
    exact pos_of_mul_pos_right (pu x hx p) g.le


def weighted (k : ℕ) (w : Row) : Row := fun x => ff k x * w x

lemma ws (k : ℕ) (w : Row) : weighted (k+1) w = shift k (weighted k w) := by
  funext x; simp only [weighted,shift,ffs]; ring

lemma wt (h : diff S d (k+n)) : diff S (weighted k d) n := by
  induction k generalizing n with
  | zero => simpa [show weighted 0 d = d by funext x; simp [weighted,ffz]] using h
  | succ k ih =>
    rw [ws]
    exact shift_diff (ih (n := n+1) (by rwa [show k+(n+1)=k+1+n by omega])) k

lemma wl (x : ℕ) (h : x < k) : ff k x = 0 := by simp [ffn,Nat.choose_eq_zero_of_lt h]

lemma lift (h : diff S u n) (low : ∀ x ∈ S, x < k → u x = 0)
    (inc : ∀ x < k, x ∈ S) :
    ∃ c, diff S c (k+n) ∧ (∀ x ∈ S, weighted k c x = u x) := by
  induction k generalizing n u with
  | zero =>
    exact ⟨u,by simpa using h, by simp [weighted,ffz]⟩
  | succ k ih =>
    have ha := inc k (by omega)
    obtain ⟨v,hv,e,_,eq⟩ := undo h ha (low k ha (by omega))
    obtain ⟨c,hc,g⟩ := ih hv (fun x hx lt => by
      rw [eq x lt.ne,low x hx (by omega), zero_div]) (fun x lt => inc x (by omega))
    refine ⟨c,by rwa [show k+1+n=k+(n+1) by omega],?_⟩
    intro x hx
    rw [ws,← e]
    simp only [shift,g x hx]

def args : ℕ → List ℝ
  | 0 => []
  | n+1 => ((n:ℝ)-1)::args n
def fee (k : ℕ) : Row := fun x => max 0 ((x:ℝ)+1-k) / ((x:ℝ)+1)

lemma factor (k x : ℕ) : fee k x = ff k x * kernel (args k) x := by
  by_cases lt : x < k
  · have e : (x:ℝ)+1 ≤ k := by exact_mod_cast lt
    rw [wl x lt,zero_mul]
    simp [fee,max_eq_left (sub_nonpos.mpr e)]
  induction k with
  | zero => simp [fee,ffz,args,kernel,max_eq_right (show (0:ℝ) ≤ x+1 by positivity),div_self (show (x:ℝ)+1 ≠ 0 by positivity)]
  | succ k ih =>
    have h : (k:ℝ)+1 ≤ x := by exact_mod_cast (show k+1 ≤ x by omega)
    have id := ih (by omega)
    unfold fee at id ⊢
    rw [max_eq_right (by linarith : (0:ℝ) ≤ x+1-k)] at id
    rw [Nat.cast_succ,max_eq_right (by linarith : (0:ℝ) ≤ x+1-(k+1:ℝ)),args,kernel,ffs]
    have z : (x:ℝ)-((k:ℝ)-1) ≠ 0 := by linarith
    have w : (x:ℝ)+1 ≠ 0 := by positivity
    field_simp at id ⊢
    linear_combination (x-(k:ℝ))*id

/-- Anchor the first k positions of the difference at 0 through k−1. The remaining kernel has a strict sign at odd order, and every positive coefficient can be subtracted from w. -/
lemma perturb (hk : 0 < k) (ho : Odd n) (h : diff S (w-u) (k+n))
    (hu : ∀ x ∈ S, 0 ≤ u x)
    (init : ∀ x < k, x ∈ S ∧ 0 < w x) :
    ∃ c, diff S c (k+n) ∧ dot S c (fee k) < 0 ∧ (∀ x ∈ S, 0 < c x → 0 < w x) := by
  obtain ⟨v,hv,gv,lv,pv⟩ := extract_tail (wt h) k (fun x _ p => by
    by_contra! lt
    simp [weighted,wl x lt] at p)
  obtain ⟨c,hc,hcv⟩ := lift hv lv (fun x hx => (init x hx).1)
  refine ⟨c,hc,?_,?_⟩
  · have id : dot S c (fee k) = dot S v (kernel (args k)) := by
      refine sum_congr rfl fun x hx => ?_
      rw [factor,← hcv x hx]
      unfold weighted; ring
    have bound (k : ℕ) : ∀ r ∈ args k, r < (k:ℝ) := by
      induction k with
      | zero => simp [args]
      | succ k ih =>
        intro r hr
        rw [args,List.mem_cons] at hr
        push_cast
        rcases hr with rfl|hr
        · linarith
        linarith [ih r hr]
    have ne : args k ≠ [] := by cases k <;> simp_all only [lt_self_iff_false,args,ne_eq,List.cons_ne_nil,not_false_eq_true]
    have out := gv (args k) ne (bound k)
    rw [ho.neg_one_pow] at out
    rw [id]; linarith
  intro x hx pos
  by_cases lt : x < k
  · exact (init x lt).2
  have hf : 0 < ff k x := by
    rw [ffn]; have := Nat.choose_pos (not_lt.mp lt); positivity
  have vpos := pv x hx (by rw [← hcv x hx]; exact mul_pos hf pos)
  have dw : 0 < w x - u x := pos_of_mul_pos_right vpos hf.le
  linarith [hu x hx]


/-- It suffices to check a truncated polynomial identity on falling factorials. -/
lemma onBasis (F : ℝ[X] → ℝ) (add : ∀ p q, F (p - q) = F p - F q)
    (scale : ∀ r p, F (C r * p) = r * F p)
    (n : ℕ) (h : ∀ j < n, F (descPochhammer ℝ j) = 0)
    (p : ℝ[X]) (hp : p.degree < n) : F p = 0 := by
  classical
  have zero : F 0 = 0 := by simpa using add 0 0
  induction n generalizing p with
  | zero =>
    by_cases e : p = 0
    · exact e ▸ zero
    have := (natDegree_lt_iff_degree_lt e).mpr hp
    omega
  | succ n ih =>
    by_cases e : p = 0
    · exact e ▸ zero
    have le := (natDegree_lt_iff_degree_lt e).mpr hp
    have aux := ih (fun i hi => h i (by omega))
    by_cases lt : p.natDegree < n
    · exact aux p ((natDegree_lt_iff_degree_lt e).mp lt)
    let q := C p.leadingCoeff * descPochhammer ℝ n
    have pl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr e
    have mq := monic_descPochhammer ℝ n
    have nh : q ≠ 0 := mul_ne_zero (C_ne_zero.mpr pl) mq.ne_zero
    have deg : p.degree = (n : WithBot ℕ) := by
      rw [degree_eq_natDegree e,show p.natDegree = n by omega]
    have dq : q.degree = p.degree := by
      rw [deg,degree_eq_natDegree nh]
      simp [q,natDegree_mul (C_ne_zero.mpr pl) mq.ne_zero,descPochhammer_natDegree]
    have lc : p.leadingCoeff = q.leadingCoeff := by simp [q,leadingCoeff_mul,mq.leadingCoeff]
    have hh := aux (p-q) ((degree_sub_lt_left dq.symm e lc).trans_eq deg)
    rw [add,show F q = 0 by unfold q; rw [scale,h n (by omega),mul_zero],sub_zero] at hh
    exact hh

def E (S : Finset ℕ) (w : Row) (j : ℕ) (p : ℝ[X]) :=
  ∑ x ∈ S, w x * ff j x * p.eval ((x:ℝ)-j)

lemma product (j n x : ℕ) :
    ff j x * (descPochhammer ℝ n).eval ((x:ℝ)-j) = ff (j+n) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_eval,← mul_assoc,ih,← Nat.add_assoc,ffs,Nat.cast_add]; ring

def fits (S : Finset ℕ) (w : Row) (t k : ℕ) :=
  ∀ i < t, mom S w i = (k:ℝ)^i

lemma transfer_bias (h : fits S w t k) (p : ℝ[X]) (hp : j + p.natDegree + 1 < t) :
    E S w j (X*p.comp (X-1)) = (k:ℝ)*E S w j p := by
  let F := fun r : ℝ[X] => E S w j (X*r.comp (X-1)) - (k:ℝ)*E S w j r
  apply sub_eq_zero.mp
  change F p = 0
  apply onBasis F _ _ (p.natDegree+1) _ p
  · exact (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _))
  · intro r s
    simp only [F,E,sub_comp,mul_sub,eval_sub,sum_sub_distrib]
    ring
  · intro z r
    simp only [F,E,eval_mul,eval_comp,eval_C,mul_sum]
    simp only [mul_left_comm _ z,← mul_sum]
    ring
  · intro i hi
    have eq (n : ℕ) : E S w j (descPochhammer ℝ n) = mom S w (j+n) := by
      simp only [E,mom,dot,mul_assoc,product]
    unfold F
    rw [← descPochhammer_succ_left,eq,eq,h _ (by omega),h _ (by omega),← Nat.add_assoc,pow_succ',sub_self]


/-- The raising operator p ↦ X p(X−1) − k p(X) produces monic polynomials orthogonal to all lower degrees under the required factorial moments. -/
def rise (k : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | n+1 => X*(rise k n).comp (X-1) - C (k:ℝ) * rise k n

lemma rise_deg (k n : ℕ) : (rise k n).Monic ∧ (rise k n).natDegree = n := by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    have a : ((rise k n).comp (X-1)).Monic := by simpa using ih.1.comp_X_sub_C 1
    have e : (X * (rise k n).comp (X-1)).natDegree = n+1 := by
      rw [natDegree_mul X_ne_zero a.ne_zero,natDegree_comp,ih.2,natDegree_X]
      rw [show (X-1 : ℝ[X]).natDegree = 1 by simpa using natDegree_X_sub_C (1:ℝ)]; omega
    have lt : (C (k:ℝ)*rise k n).natDegree < (X * (rise k n).comp (X-1)).natDegree := by
      rw [e]
      exact (natDegree_mul_le.trans (by simp [ih.2])).trans_lt (Nat.lt_succ_self n)
    rw [rise]
    exact ⟨(monic_X.mul a).sub_of_left (degree_lt_degree lt),
      (natDegree_sub_eq_left_of_natDegree_lt lt).trans e⟩

lemma rise_zero (k n : ℕ) : (rise k n).eval 0 = (-(k:ℝ))^n := by
  induction n with
  | zero => simp [rise]
  | succ n ih => simp [rise,ih,pow_succ']

lemma rise_one (k n : ℕ) : (rise k (n+1)).eval 1 = ((n:ℝ)+1-k)*(-(k:ℝ))^n := by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    rw [rise]
    simp only [eval_sub,eval_mul,eval_comp,eval_X,eval_one,sub_self,rise_zero,eval_C,ih,Nat.cast_succ]
    rw [pow_succ]; ring

lemma orth (h : fits S w t k) (n : ℕ) (q : ℝ[X]) (hq : q.degree < n)
    (ht : j+2*n ≤ t) : E S w j (rise k n*q) = 0 := by
  induction n generalizing q with
  | zero =>
    have z : q = 0 := by
      by_contra e; have := (natDegree_lt_iff_degree_lt e).mpr hq; omega
    simp [E,z]
  | succ n ih =>
    by_cases z : q = 0
    · simp [E,z]
    have nh := (natDegree_lt_iff_degree_lt z).mpr hq
    have cmp : (q.comp (X+1)).natDegree = q.natDegree := by rw [natDegree_comp,show (X+1 : ℝ[X]).natDegree = 1 by simpa using natDegree_X_add_C (1:ℝ),mul_one]
    have eq : (q.comp (X+1)).leadingCoeff = q.leadingCoeff := by
      have hl : (X + 1 : ℝ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1:ℝ)
      have mm : (X + 1 : ℝ[X]).Monic := by simpa using (monic_X_add_C (1:ℝ))
      rw [leadingCoeff_comp (by rw [hl]; decide),mm.leadingCoeff,one_pow,mul_one]
    have nz : q.comp (X+1) ≠ 0 := leadingCoeff_ne_zero.mp (eq.trans_ne (leadingCoeff_ne_zero.mpr z))
    have hd : (q.comp (X+1)).degree = q.degree := by
      rw [degree_eq_natDegree nz,degree_eq_natDegree z,cmp]
    have less : (q.comp (X+1) - q).degree < n :=
      (degree_sub_lt_left hd nz eq).trans_le (by rw [hd,degree_eq_natDegree z]; exact_mod_cast (show q.natDegree ≤ n by omega))
    have h1 := ih _ less (by omega)
    have h2 := transfer_bias (j := j) h (rise k n*q.comp (X+1)) (by
      have e := natDegree_mul_le (p := rise k n) (q := q.comp (X+1))
      rw [cmp,(rise_deg k n).2] at e
      omega)
    have aid : (q.comp (X+1)).comp (X-1) = q := by rw [comp_assoc]; simp
    rw [mul_comp,aid] at h2
    rw [rise]
    have sub (p r : ℝ[X]) : E S w j (p-r) = E S w j p - E S w j r := by
      simp [E,mul_sub,sum_sub_distrib]
    have cm (p : ℝ[X]) : E S w j (C (k:ℝ)*p) = k*E S w j p := by
      simp only [E,eval_mul,eval_C,Finset.mul_sum]
      exact sum_congr rfl fun x _ => by ring
    rw [mul_sub,sub,sub_eq_zero] at h1
    rw [sub_mul,sub,mul_assoc,h2,mul_assoc,cm,h1,sub_self]

lemma positive_monic (h : diff S d t) (p : ℝ[X]) (mp : p.Monic) (deg : p.natDegree = t) :
    0 < dot S d (fun x => p.eval x) := by
  let F := fun r : ℝ[X] => dot S d (fun x => r.eval x)
  have a (p q) : F (p-q) = F p-F q := by simp [F,dot,mul_sub,sum_sub_distrib]
  have b (r p) : F (C r*p) = r*F p := by
    simp only [F,dot,eval_mul,eval_C,mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have mq := monic_descPochhammer ℝ t
  have hd : p.degree = (descPochhammer ℝ t).degree := by
    rw [degree_eq_natDegree mp.ne_zero,degree_eq_natDegree mq.ne_zero,deg,descPochhammer_natDegree]
  have he := degree_sub_lt_left hd mp.ne_zero (mp.leadingCoeff.trans mq.leadingCoeff.symm)
  rw [degree_eq_natDegree mp.ne_zero,deg] at he
  have out := onBasis F a b t (fun i hi => h.1 i hi) _ he
  rw [a,sub_eq_zero] at out
  change 0 < F p
  rw [out]; exact h.2


/-- A missing initial atom would force the support into the zeros of a monic
polynomial square, contradicting the strict comparison of next moments. -/
lemma forced (hk : 1 ≤ k) (h : fits S w t k) (hd : diff S (w-u) t)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hu : ∀ x ∈ S, 0 ≤ u x)
    (bound : j + 2*k ≤ t) : j ∈ S ∧ 0 < w j := by
  have root : (rise k k).eval 1 = 0 := by
    cases k with
    | zero => omega
    | succ k => rw [rise_one,Nat.cast_succ]; ring
  obtain ⟨q,hq⟩ := (dvd_iff_isRoot (a := (1:ℝ)) (p := rise k k)).mpr root
  have m := (rise_deg k k).1
  have nz : q ≠ 0 := by intro e; apply m.ne_zero; rw [hq,e,mul_zero]
  have less : q.degree < k := by
    have e := (rise_deg k k).2
    rw [hq,natDegree_mul (X_sub_C_ne_zero _) nz,natDegree_X_sub_C] at e
    exact (natDegree_lt_iff_degree_lt nz).mp (by omega)
  have z := orth (j := j) h k q less bound
  by_contra bad
  let r := fun x : ℕ => (x:ℝ)-j
  have zn (x) (hx : x ∈ S) : x ≤ j → w x * ff j x = 0 := by
    intro xj
    rcases xj.eq_or_lt with e|lt
    · subst x
      have := (hw j hx).eq_or_lt
      rcases this with e|p
      · rw [← e,zero_mul]
      exact (bad ⟨hx,p⟩).elim
    rw [wl x lt,mul_zero]
  have fn (x) : 0 ≤ ff j x := by rw [ffn]; positivity
  let f := fun x : ℕ => w x * ff j x * (r x - 1) * (q.eval (r x))^2
  have ef : ∑ x ∈ S, f x = 0 := by
    rw [← z,hq]
    refine sum_congr rfl fun x _ => ?_
    simp only [f,r,eval_mul,eval_sub,eval_X,eval_C]; ring
  have nneg (x) (hx : x ∈ S) : 0 ≤ f x := by
    rcases le_or_gt x j with lt|gt
    · simp [f,zn x hx lt]
    have rr : 0 ≤ r x - 1 := by
      unfold r; have : (j:ℝ)+1 ≤ x := by exact_mod_cast gt
      linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (hw x hx) (fn x)) rr) (sq_nonneg _)
  let p := (descPochhammer ℝ j) * (rise k k).comp (X - C (j:ℝ)) ^ 2 * X^(t-(j+2*k))
  have mp : p.Monic := ((monic_descPochhammer ℝ j).mul ((m.comp_X_sub_C j).pow 2)).mul (monic_X_pow _)
  have deg : p.natDegree = t := by
    have cn := m.comp_X_sub_C (j:ℝ)
    have dn := monic_descPochhammer ℝ j
    unfold p
    rw [natDegree_mul (dn.mul (cn.pow _)).ne_zero (monic_X_pow _).ne_zero,
      natDegree_mul dn.ne_zero (cn.pow _).ne_zero,natDegree_pow,natDegree_comp,natDegree_X_sub_C,
      (rise_deg k k).2,descPochhammer_natDegree,natDegree_X_pow]
    omega
  apply (positive_monic hd p mp deg).not_ge
  refine sum_nonpos fun x hx => ?_
  have zero := (sum_eq_zero_iff_of_nonneg nneg).mp ef x hx
  have e : w x * p.eval (x:ℝ) = 0 := by
    calc
      _ = f x * (r x - 1) * (x:ℝ)^(t-(j+2*k)) := by
        simp only [p,hq,eval_mul,eval_pow,eval_comp,eval_sub,eval_C,eval_X,f,r,ff]; ring
      _ = 0 := by rw [zero,zero_mul,zero_mul]
  have pos : 0 ≤ p.eval (x:ℝ) := by
    simp only [p,eval_mul,eval_pow,eval_X]
    exact mul_nonneg (mul_nonneg (fn x) (sq_nonneg _)) (by positivity)
  simp only [Pi.sub_apply,sub_mul,e,zero_sub]
  exact neg_nonpos.mpr (mul_nonneg (hu x hx) pos)


structure law (S : Finset ℕ) (w : Row) (t k : ℕ) : Prop where
  nn : ∀ x ∈ S, 0 ≤ w x
  mm : fits S w t k

lemma dot_add (S : Finset ℕ) (w u f : Row) (a b : ℝ) :
    dot S (fun x => a*w x + b*u x) f = a*dot S w f+b*dot S u f := by
  simp [dot,add_mul,mul_sum,sum_add_distrib,mul_assoc]

lemma compact_best (S : Finset ℕ) (ht : 0 < t) (hw : law S w t k) :
    ∃ v, law S v t k ∧ ∀ z, law S z t k → dot S z (fee k) ≤ dot S v (fee k) := by
  let box := Set.Icc (0 : Row) (1 : Row)
  let cut := {v : Row | fits S v t k}
  have cl : IsClosed cut := by
    have eq : cut = ⋂ j : Fin t, {v : Row | mom S v j.val = (k:ℝ)^j.val} := by
      ext v; simp [cut,fits,Set.mem_iInter,Fin.forall_iff]
    rw [eq]
    apply isClosed_iInter
    intro j
    apply isClosed_eq _ continuous_const
    unfold mom dot; fun_prop
  have cc : IsCompact (box ∩ cut) := isCompact_Icc.inter_right cl
  have trunc (z) (hz : law S z t k) :
      ∃ v ∈ box ∩ cut, dot S v (fee k) = dot S z (fee k) := by
    let v := fun x => if x ∈ S then z x else 0
    have he (f : Row) : dot S v f = dot S z f :=
      sum_congr rfl fun x hx => by simp [v,hx]
    refine ⟨v,⟨⟨?_,?_⟩,?_⟩,he _⟩
    · intro x; change 0 ≤ v x
      unfold v; split
      · exact hz.nn x (by assumption)
      exact le_rfl
    · intro x; change v x ≤ 1
      unfold v; split
      · have e := hz.mm 0 ht
        rw [mom0,pow_zero] at e
        exact (single_le_sum (f := z) hz.nn (by assumption : x ∈ S)).trans e.le
      norm_num
    intro j hj
    unfold mom; rw [he]; exact hz.mm _ hj
  obtain ⟨q,hq,_⟩ := trunc w hw
  obtain ⟨v,hv,hm⟩ := cc.exists_isMaxOn ⟨q,hq⟩ (f := fun v => dot S v (fee k))
    (by unfold dot; fun_prop)
  refine ⟨v,⟨fun x _ => hv.1.1 x,hv.2⟩,?_⟩
  intro z hz
  obtain ⟨p,hp,he⟩ := trunc z hz
  rw [← he]
  exact hm hp

/-- Any maximizer on a fixed finite domain has next moment at most the target, provided that domain also carries a law matching one extra moment. -/
lemma lower_moment (hk : 1 ≤ k) (eq : t = k+n) (ho : Odd n) (ht : 3*k ≤ t+1)
    (hw : law S w t k) (hu : law S u (t+1) k)
    (best : ∀ z, law S z t k → dot S z (fee k) ≤ dot S w (fee k)) :
    mom S w t ≤ (k:ℝ)^t := by
  by_contra! e
  have md (i : ℕ) : mom S (w-u) i = mom S w i - mom S u i := by
    simp [mom,dot,sub_mul,sum_sub_distrib]
  have hd : diff S (w-u) t := by
    constructor
    · intro i hi; rw [md,hw.mm _ hi,hu.mm _ (by omega),sub_self]
    rw [md,hu.mm _ (by omega)]; exact sub_pos.mpr e
  have init (i) (hi : i < k) := forced (j := i) hk hw.mm hd hw.nn hu.nn (by omega)
  subst t
  obtain ⟨c,hc,neg,sign⟩ := perturb hk ho hd hu.nn init
  have pos : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ x ∈ S, 0 ≤ 1*w x + (-a)*c x := by
    refine (eventually_all_finset S).mpr (fun x hx => ?_)
    by_cases p : 0 < c x
    · have co : Continuous (fun a : ℝ => 1*w x + (-a)*c x) := by fun_prop
      exact (co.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually
        (le_mem_nhds (by simpa using sign x hx p))
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact add_nonneg (by simpa using hw.nn x hx)
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (le_of_lt ha)) (le_of_not_gt p))
  obtain ⟨a,pa,za⟩ := (pos.and (eventually_mem_nhdsWithin)).exists
  have ap : 0 < a := za
  have hh := best (fun x => 1*w x + (-a)*c x) ⟨pa,by
    intro i hi
    unfold mom; rw [dot_add]
    change 1*mom S w i + -a*mom S c i = _
    rw [hw.mm _ hi,hc.1 _ hi]; ring⟩
  rw [dot_add,one_mul] at hh
  linarith [mul_neg_of_pos_of_neg ap neg]


lemma collapse {I : Type} [Fintype I] (a : I → ℕ) (v : I → ℝ)
    (h : ∀ i, 0 ≤ v i)
    (hm : ∀ j : Fin t, ∑ i, v i * ( (a i).choose j.val : ℝ) = (k:ℝ)^j.val / j.val.factorial) :
    ∃ S w, law S w t k ∧ ∀ f : Row, dot S w f = ∑ i, v i*f (a i) := by
  let S := univ.image a
  let w := fun x => ∑ i, if a i = x then v i else 0
  have eq (f : Row) : dot S w f = ∑ i, v i*f (a i) := by
    simp only [dot,w,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp [S,mem_image_of_mem a (mem_univ i)]
  refine ⟨S,w,⟨?_,?_⟩,eq⟩
  · intro x _
    exact sum_nonneg fun i _ => by split; exact h i; exact le_rfl
  intro i hi
  have e := hm ⟨i,hi⟩
  simp only at e
  rw [mom,eq]
  simp_rw [ffn, mul_left_comm (v _) (i.factorial:ℝ), ← mul_sum]
  rw [e]
  field_simp

lemma ofLoss {v : ℝ} (hv : v ∈ prior_blind_poisson_losses t k) :
    ∃ S w, law S w t k ∧ dot S w (fee k) = v := by
  obtain ⟨n,a,w,hw,hm,rfl⟩ := hv
  obtain ⟨S,u,hu,e⟩ := collapse (k:=k) a w (fun i => (hw i).le) hm
  exact ⟨S,u,hu,e _⟩

lemma toLoss (h : law S w t k) : dot S w (fee k) ∈ prior_blind_poisson_losses t k := by
  let T := S.filter fun x => 0 < w x
  let e := (Fintype.equivFin (↥T)).symm
  have eq (f : Row) : dot S w f = ∑ i, w (e i).val*f (e i).val := by
    rw [Equiv.sum_comp e (fun x : ↥T => w x.val*f x.val)]
    change _ = ∑ x ∈ T.attach, w x.val*f x.val
    rw [sum_attach T (fun x => w x * f x)]
    symm
    apply sum_subset (filter_subset _ _)
    intro x hx hnx
    have le : w x ≤ 0 := le_of_not_gt (fun hp => hnx (mem_filter.mpr ⟨hx,hp⟩))
    rw [le_antisymm le (h.nn x hx),zero_mul]
  refine ⟨_,fun i => (e i).val,fun i => w (e i).val,fun i => (mem_filter.mp (e i).property).2,?_,eq _⟩
  intro j
  rw [← h.mm j.val j.isLt,mom,eq]
  simp_rw [ffn,mul_left_comm (w _) (j.val.factorial:ℝ),← mul_sum]
  field_simp

lemma extend {T : Finset ℕ} (h : law S w t k) (sub : S ⊆ T) :
    ∃ v, law T v t k ∧ ∀ f, dot T v f = dot S w f := by
  let v := fun x => if x ∈ S then w x else 0
  have e (f : Row) : dot T v f = dot S w f := by
    simp only [dot,v,ite_mul,zero_mul,← sum_filter]
    rw [filter_mem_eq_inter, inter_eq_right.mpr sub]
  refine ⟨v,⟨?_,fun i hi => (e _).trans (h.mm i hi)⟩,e⟩
  intro x _
  unfold v
  split
  · exact h.nn x (by assumption)
  exact le_rfl

/- The next three local proofs reuse the private seed construction of
prior_blind_contention_finite_poisson_certificate. -/

lemma finite_binomial_moment_coordinate_dual (t : ℕ) :
    ∃ L : Fin t → Fin t → ℝ, ∀ l j : Fin t,
      (∑ i, L i l * (i.val.choose j.val : ℝ)) = if l = j then 1 else 0 := by
  classical
  let A : Matrix (Fin t) (Fin t) ℝ := fun i j => (i.val.choose j.val : ℝ)
  have tri : A.IsLowerTriangular := by
    intro i j h
    simp [A, Nat.choose_eq_zero_of_lt (show i.val < j.val from h)]
  have det : A.det = 1 := by rw [Matrix.det_of_isLowerTriangular A tri]; simp [A]
  have inv := Matrix.nonsing_inv_mul A (show IsUnit A.det by rw [det]; exact isUnit_one)
  refine ⟨fun i l => A⁻¹ l i, fun l j => ?_⟩
  calc
    _ = (A⁻¹*A) l j := (Matrix.mul_apply (M := A⁻¹) (N := A) (i := l) (k := j)).symm
    _ = _ := by rw [inv, Matrix.one_apply]

lemma finite_binomial_count_factorial_moments (N j : ℕ) (hj : j ≤ N) (p : ℝ) :
    (∑ h ∈ range (N+1), ((N.choose h : ℝ) * p^h * (1-p)^(N-h)) *
      (h.choose j : ℝ)) = (N.choose j:ℝ)*p^j := by
  rw [show N+1 = j+(N-j+1) by omega, sum_range_add]
  have zero : (∑ h ∈ range j, ((N.choose h:ℝ)*p^h*(1-p)^(N-h))*(h.choose j:ℝ)) = 0 := by
    apply sum_eq_zero
    intro h hh
    simp [Nat.choose_eq_zero_of_lt (mem_range.mp hh)]
  rw [zero,zero_add]
  have row (h : ℕ) (hh : h ∈ range (N-j+1)) :
      ((N.choose (j+h):ℝ)*p^(j+h)*(1-p)^(N-(j+h)))*((j+h).choose j:ℝ) =
      ((N.choose j:ℝ)*p^j)*(p^h*(1-p)^(N-j-h)*((N-j).choose h:ℝ)) := by
    have id : (N.choose (j+h):ℝ)*((j+h).choose j:ℝ) = (N.choose j:ℝ)*((N-j).choose h:ℝ) := by
      exact_mod_cast (by simpa using (Nat.choose_mul (n := N) (Nat.le_add_right j h)) :
        N.choose (j+h)*(j+h).choose j=N.choose j*(N-j).choose h)
    rw [pow_add,show N-(j+h) = N-j-h by omega]
    linear_combination p^j*p^h*(1-p)^(N-j-h)*id
  rw [sum_congr rfl row, ← mul_sum, ← add_pow]
  simp

lemma positive_finite_poisson_moment_distribution (k t : ℕ) (hk : 0 < k) :
    ∃ (N : ℕ) (w : Fin (N+1) → ℝ) (L : Fin (N+1) → Fin t → ℝ),
      (∀ i, 0 < w i) ∧
      (∀ j : Fin t, (∑ i, w i * (i.val.choose j.val : ℝ)) =
        (k:ℝ)^j.val / j.val.factorial) ∧
      ∀ l j : Fin t, (∑ i, L i l * (i.val.choose j.val : ℝ)) =
        if l = j then 1 else 0 := by
  classical
  obtain ⟨U,hU⟩ := finite_binomial_moment_coordinate_dual t
  let p (N : ℕ) : ℝ := k / ((N : ℝ) + 1)
  have pzero : Tendsto p atTop (𝓝 0) := by
    simpa [p, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (k : ℝ)
  have prod (N : ℕ) : (N : ℝ) * p N = (k : ℝ) - p N := by
    dsimp [p]; field_simp; ring
  have rate : Tendsto (fun N : ℕ => (N : ℝ) * p N) atTop (𝓝 (k : ℝ)) := by
    simp only [prod]
    simpa using (tendsto_const_nhds (x := (k : ℝ))).sub pzero
  let e (N : ℕ) (j : Fin t) := (k : ℝ)^j.val / j.val.factorial -
    (N.choose j.val : ℝ) * (p N)^j.val
  have small (j : Fin t) : Tendsto (fun N => e N j) atTop (𝓝 0) := by
    simpa [e] using (tendsto_const_nhds (x := (k : ℝ)^j.val / j.val.factorial)).sub
      (ProbabilityTheory.tendsto_choose_mul_pow_atTop j.val rate)
  let b (N h : ℕ) := (N.choose h : ℝ) * p N^h * (1-p N)^(N-h)
  let C (N : ℕ) (i : Fin t) := ∑ l, e N l * U i l
  have corrected (i : Fin t) : ∀ᶠ N : ℕ in atTop, 0 < b N i.val + C N i := by
    have err : Tendsto (fun N => C N i) atTop (𝓝 (∑ l, (0:ℝ)*U i l)) :=
      tendsto_finsetSum _ (fun l _ => (small l).mul_const _)
    have corr : Tendsto (fun N => b N i.val + C N i) atTop
        (𝓝 (Real.exp (-(k:ℝ)) * (k:ℝ)^i.val / i.val.factorial)) := by
      simpa [b] using (ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop i.val rate).add err
    exact corr.eventually (Ioi_mem_nhds (by positivity))
  have ex := (eventually_all.2 corrected).and ((eventually_ge_atTop t).and (eventually_ge_atTop k))
  obtain ⟨N, pos, Nt, Nk⟩ := ex.exists
  let ext (f : Fin t → ℝ) (i : Fin (N+1)) := if hi : i.val < t then f ⟨i.val,hi⟩ else 0
  have trim (f : Fin t → ℝ) (j : Fin t) :
      (∑ i, ext f i * (i.val.choose j.val : ℝ)) = ∑ i, f i * (i.val.choose j.val : ℝ) := by
    let g (h : ℕ) := (if hh : h < t then f ⟨h,hh⟩ else 0) * (h.choose j.val : ℝ)
    change (∑ i : Fin (N+1), g i.val) = _
    rw [Fin.sum_univ_eq_sum_range]
    rw [show N+1 = t + (N+1-t) by omega, sum_range_add]
    have z : (∑ h ∈ range (N+1-t), g (t+h)) = 0 := by
      apply sum_eq_zero
      intro h _
      simp [g]
    rw [z,add_zero, ← Fin.sum_univ_eq_sum_range]
    simp [g]
  refine ⟨N, fun i => b N i.val + ext (C N) i, fun i l => ext (fun h => U h l) i, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i.val < t
    · simpa [ext,hi] using pos ⟨i.val,hi⟩
    · have p0 : 0 < p N := by dsimp [p]; positivity
      have p1 : p N < 1 := by
        apply (div_lt_one (by positivity : (0:ℝ)<(N:ℝ)+1)).2
        have NK : (k:ℝ) ≤ N := by exact_mod_cast Nk
        linarith
      have bin : 0 < (N.choose i.val:ℝ) := by exact_mod_cast Nat.choose_pos (show i.val ≤ N by omega)
      simp only [ext, dif_neg hi, add_zero, b]
      positivity
  · intro j
    simp only [add_mul, sum_add_distrib, trim]
    have bin : (∑ i : Fin (N+1), b N i.val * (i.val.choose j.val : ℝ)) =
        (N.choose j.val:ℝ)*(p N)^j.val := by
      rw [Fin.sum_univ_eq_sum_range (fun h : ℕ => b N h * (h.choose j.val : ℝ))]
      exact finite_binomial_count_factorial_moments N j.val (by omega) (p N)
    have correct : (∑ i : Fin t, C N i * (i.val.choose j.val : ℝ)) = e N j := by
      simp only [C, sum_mul, mul_assoc]
      rw [sum_comm]
      simp only [← mul_sum, hU]
      simp [mul_ite]
    rw [bin, correct]
    dsimp [e]; ring
  · intro l j
    exact (trim (fun h => U h l) j).trans (hU l j)


/-- A vanishing mass at a remote integer can carry an arbitrarily large
next factorial moment. The seed weights correct all lower moments exactly. -/
lemma large (hk : 0 < k) (t : ℕ) (B : ℝ) :
    ∃ S w, law S w t k ∧ B < mom S w t := by
  obtain ⟨N,w,L,wp,wm,dual⟩ := positive_finite_poisson_moment_distribution k t hk
  let p := fun n : ℕ => 1 / ((n:ℝ) + 1)
  let D := |B| + 1
  have dp : 0 < D := by unfold D; positivity
  let eps := fun n : ℕ => D*(p n)^t
  let corr (n : ℕ) (i : Fin (N+1)) :=
    ∑ j : Fin t, (eps n * (n.choose j.val : ℝ))*L i j
  have lim : Tendsto p atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have rate : Tendsto (fun n : ℕ => (n:ℝ)*p n) atTop (𝓝 1) := by
    have he (n : ℕ) : (n:ℝ)*p n = 1-p n := by unfold p; field_simp; ring
    simp_rw [he]
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub lim
  have sm (j : Fin t) : Tendsto (fun n : ℕ => eps n * (n.choose j.val:ℝ)) atTop (𝓝 0) := by
    have l := ProbabilityTheory.tendsto_choose_mul_pow_atTop j.val rate
    have z := lim.pow (t-j.val)
    rw [zero_pow (by have := j.isLt; omega)] at z
    have v := (l.mul z).const_mul D
    rw [mul_zero,mul_zero] at v
    refine v.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [eps]
    rw [mul_assoc (n.choose j.val:ℝ),← pow_add,Nat.add_sub_of_le j.isLt.le]; ring
  have small (i : Fin (N+1)) : Tendsto (fun n => corr n i) atTop (𝓝 0) := by
    simpa [corr] using tendsto_finsetSum (univ : Finset (Fin t))
      (fun j _ => (sm j).mul_const (L i j))
  have big : Tendsto (fun n => eps n * ff t n) atTop (𝓝 D) := by
    have f := ProbabilityTheory.tendsto_choose_mul_pow_atTop t rate
    have g := f.const_mul (D*(t.factorial:ℝ))
    rw [one_pow, show D * (t.factorial:ℝ) * (1 / (t.factorial:ℝ)) = D by field_simp] at g
    refine g.congr' (Eventually.of_forall fun n => ?_)
    simp only [eps,ffn]; ring
  have pos : ∀ᶠ n in atTop, ∀ i, corr n i < w i :=
    eventually_all.mpr fun i => (small i).eventually (gt_mem_nhds (wp i))
  obtain ⟨n,hs,hb⟩ := (pos.and (big.eventually (lt_mem_nhds (show B < D by
    unfold D; linarith [le_abs_self B])))).exists
  let a := fun i : Option (Fin (N+1)) => i.elim n (fun j => j.val)
  let v := fun i : Option (Fin (N+1)) => i.elim (eps n) (fun j => w j - corr n j)
  have vp (i) : 0 ≤ v i := by
    cases i with
    | none => change 0 ≤ eps n; unfold eps p; positivity
    | some j => exact sub_nonneg.mpr (hs j).le
  have vm (j : Fin t) : (∑ i, v i * ((a i).choose j.val:ℝ)) = (k:ℝ)^j.val/j.val.factorial := by
    rw [Fintype.sum_option]
    have id : ∑ i, corr n i * (i.val.choose j.val:ℝ) = eps n*(n.choose j.val:ℝ) := by
      simp only [corr,sum_mul,mul_assoc]
      rw [sum_comm]
      simp only [← mul_sum,dual]
      simp [mul_ite]
    simp only [v,a,Option.elim_none,Option.elim_some,sub_mul,sum_sub_distrib,wm,id]
    ring
  obtain ⟨S,u,hu,eq⟩ := collapse (k:=k) a v vp vm
  refine ⟨S,u,hu,?_⟩
  rw [mom,eq,Fintype.sum_option]
  apply lt_of_lt_of_le hb
  apply le_add_of_nonneg_right
  exact sum_nonneg fun i _ => mul_nonneg (vp _) (by rw [ffn]; positivity)

/-- When the next moment is too small, mix in a vanishing proportion of
a law with a large next moment. -/
lemma approx (hk : 1 ≤ k) (ht : 2 ≤ t) (h : law S w t k)
    (le : mom S w t ≤ (k:ℝ)^t) :
    dot S w (fee k) ≤ sSup (prior_blind_poisson_losses (t+1) k) := by
  let V := sSup (prior_blind_poisson_losses (t+1) k)
  let P := (k:ℝ)^t
  let m := mom S w t
  let y := dot S w (fee k)
  change y ≤ V
  by_contra! bad
  have near : ∀ᶠ a : ℝ in 𝓝[>] 0, V < (1-a)*y :=
    (show ContinuousWithinAt (fun a : ℝ => (1-a)*y) (Set.Ioi 0) 0 by fun_prop).eventually
      (lt_mem_nhds (by simpa using bad))
  obtain ⟨a,hnear,ha⟩ := (near.and (eventually_mem_nhdsWithin)).exists
  have ap : 0 < a := ha
  obtain ⟨T,z,hz,hzbig⟩ := large hk t (max P (m+(P-m)/a))
  let M := mom T z t
  have hm : m ≤ P := le
  have high : P < M := (le_max_left _ _).trans_lt hzbig
  have dif : 0 < M-m := by linarith
  let r := (P-m)/(M-m)
  have pos : 0 ≤ r := div_nonneg (sub_nonneg.mpr hm) dif.le
  have one : 0 ≤ 1-r := sub_nonneg.mpr ((div_le_one dif).mpr (by linarith))
  have tiny : r < a := by
    have lo : m+(P-m)/a < M := (le_max_right _ _).trans_lt hzbig
    apply (div_lt_iff₀ dif).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ ap).mp (by linarith)
  obtain ⟨v,hv,ev⟩ := extend (T:=S ∪ T) h subset_union_left
  obtain ⟨u,hu,eu⟩ := extend (T:=S ∪ T) hz subset_union_right
  let c := fun x => (1-r)*v x + r*u x
  have hc : law (S ∪ T) c (t+1) k := by
    refine ⟨fun x hx => add_nonneg (mul_nonneg one (hv.nn x hx)) (mul_nonneg pos (hu.nn x hx)),?_⟩
    intro j hj
    unfold c mom
    rw [dot_add,ev,eu]
    change (1-r)*mom S w j + r*mom T z j = _
    rcases (show j ≤ t by omega).eq_or_lt with e|lt
    · subst j
      change (1-r)*m + r*M = P
      unfold r; field_simp; ring
    rw [h.mm _ lt,hz.mm _ lt]; ring
  have ub : dot (S ∪ T) c (fee k) ≤ V :=
    le_csSup ⟨_,prior_blind_poisson_losses_upper_bound _ _ (by omega) hk⟩ (toLoss hc)
  unfold c at ub
  rw [dot_add,ev,eu] at ub
  have nn {R : Finset ℕ} {p : Row} (h : law R p t k) : 0 ≤ dot R p (fee k) :=
    sum_nonneg fun x hx => mul_nonneg (h.nn x hx)
      (div_nonneg (le_max_left _ _) (by positivity))
  exact hnear.not_ge ((mul_le_mul_of_nonneg_right (sub_le_sub_left tiny.le 1)
    (nn h)).trans ((le_add_of_nonneg_right (mul_nonneg pos (nn hz))).trans ub))


/-- Every pair from the onset onward agrees, even without an upper cutoff on the order. -/
theorem paired (hk : 1 ≤ k) (ho : Odd n) (ht : 3*k ≤ k+n+1) :
    sSup (prior_blind_poisson_losses (k+n) k) =
    sSup (prior_blind_poisson_losses (k+n+1) k) := by
  have two : 2 ≤ k+n := by omega
  refine le_antisymm (csSup_le (prior_blind_poisson_losses_nonempty _ _ two hk) ?_)
    (prior_blind_poisson_loss_sup_mono_independence _ _ _ two (by omega) hk)
  intro y hy
  obtain ⟨S,w,hw,rfl⟩ := ofLoss hy
  obtain ⟨z,hz⟩ := prior_blind_poisson_losses_nonempty (k+n+1) k (by omega) hk
  obtain ⟨T,u,hu,_⟩ := ofLoss hz
  obtain ⟨a,ha,ea⟩ := extend (T:=S ∪ T) hw subset_union_left
  obtain ⟨b,hb,_⟩ := extend (T:=S ∪ T) hu subset_union_right
  obtain ⟨v,hv,top⟩ := compact_best _ (by omega : 0 < k+n) ha
  rw [← ea]
  exact (top a ha).trans (approx hk two hv (lower_moment hk rfl ho ht hv hb top))

end PairPhase
end

theorem prior_blind_contention_all_pairs_from_three_capacity (k m : ℕ) (hk : 1 ≤ k) (hm : Even m) :
    sSup (prior_blind_poisson_losses (3*k-1+m) k) =
    sSup (prior_blind_poisson_losses (3*k-1+m+1) k) := by
  obtain ⟨a,rfl⟩ := hm
  rw [show 3*k-1+(a+a) = k+(2*(k-1+a)+1) by omega]
  exact PairPhase.paired hk ⟨k-1+a,rfl⟩ (by omega)
