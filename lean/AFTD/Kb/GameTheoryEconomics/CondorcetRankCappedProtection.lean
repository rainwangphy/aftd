import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankCappedCrossing
import AFTD.Kb.GameTheoryEconomics.CondorcetRankCappedAllocation
import AFTD.Kb.GameTheoryEconomics.CondorcetRankCappedPrice

/-!
# condorcet_rank_capped_protection

Topic: social_choice   Node: 986e9982c782

Provenance: helper lemma. OP-4157, IN-2670. For condorcet_rank_shared_reserve in the independent attempt on condorcet_dimension_le_four. See state/campaigns/condorcet_four_tools/bin_caps.md and the opposition problem in https://hexagonmath.org/pdf/2611.00898v1.

For either Boolean test, take a trace at k≤n on nonnegative masses of total one with iu at most top(Gᵢ) for i≤n. Let x=max(.4577,ku)≥.499. Suppose 0≤f≤cap(b,x), total input weighted by f at least x³, and weighted input prefix mass at least B(b,Sⱼ) at every positive cap jump j<n, including the initial cap if positive. Then total weighted input minus total weighted outstanding mass is at least x−.499.
-/

open Finset RankSlab
namespace CapRun
noncomputable section
set_option maxHeartbeats 1100000
variable {n k i j : ℕ} {p w c h f : ℕ → ℝ} {u t x q : ℝ}
variable {y g a s : ℝ} {b : Bool}

def exc (p h : ℕ → ℝ) (q : ℝ) (i : ℕ) := max 0 (h i-q*p i)
lemma excess (hp : ∀ i < n, 0 ≤ p i) (hi : i ≤ n) (sup : Supports q y)
    (gy : G p i ≤ y) :
    (∑ j ∈ Ico i n, exc p (inc P p) q j) ≤ P y-P (G p i)-q*(y-G p i) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    simp only [Ico_self,sum_empty]
    linarith only [sup (G p n)]
  | of_succ i hi ih =>
    have le := ordered hp (Nat.le_succ i) hi
    have add : exc p (inc P p) q i + (∑ j ∈ Ico (i+1) n, exc p (inc P p) q j) =
        ∑ j ∈ Ico i n, exc p (inc P p) q j := by
      linarith only [cut (exc p (inc P p) q) hi,cut (exc p (inc P p) q) hi.le,
        step (exc p (inc P p) q) i]
    rw [← add]
    have id := congrArg (fun a => q*a) (step p i)
    by_cases e : G p (i+1) ≤ y
    · have z : 0 ≤ inc P p i-q*p i := by
        unfold inc; linarith only [id,before sup le e]
      rw [exc,max_eq_right z]
      unfold inc at *
      linarith only [id,ih e]
    have zero : (∑ j ∈ Ico (i+1) n, exc p (inc P p) q j)=0 := by
      apply sum_eq_zero
      intro j hj
      obtain ⟨jl,jr⟩ := mem_Ico.mp hj
      have ye := (lt_of_not_ge e).le.trans (ordered hp jl jr.le)
      rw [exc,max_eq_left]
      unfold inc
      linarith only [after sup ye (ordered hp (Nat.le_succ j) jr),
        congrArg (fun a => q*a) (step p j)]
    rw [zero,add_zero,exc,max_le_iff,inc]
    constructor <;> linarith only [sup (G p i),sup (G p (i+1)),id]

lemma tail (hp : ∀ i < n, 0 ≤ p i) (xl : 499/1000 ≤ x)
    (T : Trace n p u k c h) (pt : Point n p c b x i q g s) :
    (∑ j ∈ Ico i n, exc p h q j) ≤
      P (Y b x s g)-P g-q*(Y b x s g-g)+s-x := by
  have ss := pt.exactTime
  have sx : s≤x := ss.trans_le (min_le_left ..)
  let y := Y b x s g
  have gy : g≤y := (ygt b xl sx g).le
  have d : (∑ j ∈ Ico i n, exc p h q j) ≤
      ∑ j ∈ Ico i n, (exc p (inc P p) q j-debt p c j) := by
    apply sum_le_sum
    intro j hj
    obtain ⟨ij,jn⟩ := mem_Ico.mp hj
    have a := mul_le_mul_of_nonneg_right (pt.post.trans (T.up ij)) (hp j jn)
    rw [exc,max_le_iff]
    constructor
    · exact sub_nonneg.mpr (max_le_max le_rfl (by linarith))
    exact le_trans (by linarith only [stale T j jn] :
      h j-q*p j ≤ inc P p j-q*p j-debt p c j) (sub_le_sub (le_max_right ..) le_rfl)
  rw [sum_sub_distrib] at d
  by_cases eq : s=S n p c x i + P g-P (G p i)-q*(g-G p i)
  · have ee := excess hp pt.index pt.support (pt.left.trans gy)
    unfold S at eq
    linarith only [eq,ee,d]
  rw [min_eq_left (by
      by_contra! lt
      exact eq (ss.trans (min_eq_right lt.le))) ] at ss
  have gt : x < S n p c x i + P g-P (G p i)-q*(g-G p i) := by
    by_contra! e
    exact eq (pt.exactTime.trans (min_eq_right e))
  have m : i < n ∧ q=c i ∧ g≤G p (i+1) := by
    rcases pt.mid with e|e
    · rw [e] at gt
      linarith only [gt,show S n p c x i ≤ x from upperS]
    exact e
  have yb : y ≤ G p (i+1) := by
    by_contra! l
    have a := before pt.support m.2.2 l.le
    have z := diffS (c:=c) (p:=p) (t:=x) m.1
    have w := le_max_right 0 (inc P p i-c i*p i)
    rw [← m.2.1,inc] at w
    rw [debt,← m.2.1,inc] at z
    linarith only [gt,a,z,w,congrArg (fun a => q*a) (step p i),
      show S n p c x (i+1) ≤ x from upperS]
  have zero : (∑ j ∈ Ico i n, exc p h q j)=0 := by
    apply sum_eq_zero
    intro j hj
    obtain ⟨ij,jn⟩ := mem_Ico.mp hj
    apply max_eq_left
    rcases ij.eq_or_lt with e|e
    · rw [← e,m.2.1]; exact sub_nonpos.mpr (T.rem _ m.1)
    have jj := yb.trans (ordered hp e jn.le)
    have z := T.orig j jn
    unfold inc at z
    linarith only [after pt.support jj (ordered hp (Nat.le_succ j) jn),z,
      congrArg (fun a => q*a) (step p j)]
  linarith only [zero,ss,pt.support g]

end
end CapRun

open Finset RankSlab
namespace CapRun
noncomputable section
set_option maxHeartbeats 1100000
variable {n k i j : ℕ} {p w c h f : ℕ → ℝ} {u t x q : ℝ}
variable {y g a s l : ℝ} {b : Bool} {d m : ℕ}

lemma timeLower (T : Trace n p u k c h) (one : G p n=1) (ik : i≤n) :
    init ≤ S n p c (max init (k*u)) i := by
  refine le_trans ?_ (monoS (Nat.zero_le i) ik)
  have r : G h n ≤ ∑ j ∈ range n, (inc P p j-debt p c j) :=
    sum_le_sum fun j hj => stale T j (mem_range.mp hj)
  rw [sum_sub_distrib,← G,telesc,one,T.mass] at r
  unfold S
  rw [Nat.Ico_zero_eq_range]
  rw [show P 1=5423/10000 by norm_num [P],show P 0=0 by norm_num [P]] at r
  unfold init at *
  linarith

lemma start (hp : ∀ i < n, 0 ≤ p i) (T : Trace n p u k c h) (one : G p n=1)
    (topLaw : ∀ j≤n, j*u ≤ RankSlab.top (G p j))
    (xt : x=max init (k*u)) (pt : Point n p c b x i q g s) :
    ∃ d, d ≤ i ∧ (∀ j < d, c j=0) ∧ init ≤ S n p c x d ∧ S n p c x d ≤ RankSlab.top (G p d) := by
  classical
  have in' : i < n := pt.index.lt_of_ne (by
    intro eq
    have a := pt.left.trans pt.right
    rw [eq,one] at a; norm_num at a)
  have ci : (0:ℝ) < c i := lt_of_lt_of_le (by norm_num) (pt.lo.trans pt.post)
  have z : ∃ j, (0:ℝ) < c j := ⟨i,ci⟩
  let d := Nat.find z
  have di : d ≤ i := Nat.find_min' z ci
  have dn := di.trans_lt in'
  have cp : 0 < c d := Nat.find_spec z
  have zero (j : ℕ) (hj : j < d) : c j=0 :=
    le_antisymm (le_of_not_gt (Nat.find_min z hj)) (T.low _)
  rw [xt]
  refine ⟨d,di,zero,timeLower T one dn.le,?_⟩
  refine (T.time d dn (fun j hj => by rw [zero j hj]; exact cp) cp).trans
    (max_le ?_ (topLaw _ dn.le))
  have ge := pos hp dn.le
  unfold init RankSlab.top
  exact le_add_of_le_of_nonneg (by norm_num) (div_nonneg ge (by norm_num))

lemma lowRise (hp : ∀ i < n, 0 ≤ p i) (cl : ∀ j, 0≤c j)
    (xl : 499/1000 ≤ x) (pt : Point n p c b x i q g s) (di : d ≤ i) :
    P (G p i)-P (G p d)-q*(G p i-G p d) ≤ S n p c x i-S n p c x d ∧
    S n p c x i-S n p c x d ≤ P (G p i)-P (G p d) := by
  have gy := pt.left.trans (ygt b xl (pt.exactTime.trans_le (min_le_left ..)) g).le
  have aux (j : ℕ) (ji : j ≤ i) :
      P (G p i)-P (G p j)-q*(G p i-G p j) ≤ S n p c x i-S n p c x j ∧
      S n p c x i-S n p c x j ≤ P (G p i)-P (G p j) := by
    induction ji using Nat.decreasingInduction with
    | self => simp
    | of_succ j ji ih =>
      have jn := ji.trans_le pt.index
      have ee := before pt.support (ordered hp (Nat.le_succ j) jn) ((ordered hp ji pt.index).trans gy)
      have lo := mul_le_mul_of_nonneg_right (pt.pre j ji) (hp j jn)
      have eq := congrArg (fun a => q*a) (step p j)
      have ge : 0 ≤ inc P p j-c j*p j := by unfold inc; linarith only [ee,eq,lo]
      rw [diffS jn,debt,max_eq_right ge,inc] at ih
      constructor <;> linarith only [ih.1,ih.2,eq,lo,mul_nonneg (show 0≤c j by
        exact cl _) (hp j jn)]
  exact aux d di

lemma segment (hp : ∀ i < n, 0 ≤ p i) (cl : ∀ j, 0≤c j)
    (xl : 499/1000 ≤ x) (pt : Point n p c b x i q g s) (di : d ≤ i) :
    0 ≤ s-S n p c x d ∧ s-S n p c x d ≤ g-G p d ∧
    P g-P (G p d)-(s-S n p c x d) ≥ 0 := by
  have ll := lowRise hp cl xl pt di
  have ge := (ordered hp di pt.index).trans pt.left
  have ss := pt.exactTime
  have gx := (ygt b xl (ss.trans_le (min_le_left ..)) g).le
  have r := before pt.support pt.left gx
  have ee := ss.trans_le (min_le_right ..)
  have m : S n p c x i ≤ s := by
    rw [ss]; exact le_min upperS (by linarith only [r])
  have posq : 0 ≤ q := by linarith [pt.lo]
  have loss := mul_nonneg posq (sub_nonneg.mpr pt.left)
  refine ⟨sub_nonneg.mpr ((monoS di pt.index).trans m),?_⟩
  constructor <;> linarith only [ee,loss,ll.2,(slopes ge).2]

lemma line (hp : ∀ i < n, 0 ≤ p i) (T : Trace n p u k c h)
    (xl : 499/1000 ≤ x) (pt : Point n p c b x i q g s) (dm : d ≤ m) (mi : m ≤ i)
    (eq : s = S n p c x d+l*(g-G p d)) :
    S n p c x d+l*(G p m-G p d) ≤ S n p c x m := by
  have lm := ordered hp dm (mi.trans pt.index)
  have mg := (ordered hp mi pt.index).trans pt.left
  have pg := pt.left.trans (ygt b xl (pt.exactTime.trans_le (min_le_left ..)) g).le
  have price (j : ℕ) (ji : j < i) :
      S n p c x (j+1)=S n p c x j + P (G p (j+1))-P (G p j)-c j*p j := by
    have jn := ji.trans_le pt.index
    have e := before pt.support (ordered hp (Nat.le_succ j) jn) ((ordered hp ji pt.index).trans pg)
    have lo := mul_le_mul_of_nonneg_right (pt.pre j ji) (hp j jn)
    have eqj := congrArg (fun a => q*a) (step p j)
    rw [diffS jn,debt,inc,max_eq_right (by linarith only [e,eqj,lo])]
    ring
  have left : S n p c x d+P (G p m)-P (G p d)-c m*(G p m-G p d) ≤ S n p c x m := by
    clear lm eq
    induction dm using Nat.decreasingInduction with
    | self => simp
    | of_succ j jm ih =>
      have jn := (jm.trans_le mi).trans_le pt.index
      linarith only [ih,price j (jm.trans_le mi),congrArg (fun a => c m*a) (step p j),
        mul_le_mul_of_nonneg_right (T.up jm.le) (hp j jn)]
  have right : s ≤ S n p c x m+P g-P (G p m)-min (c m) q*(g-G p m) := by
    have aux (j : ℕ) (mj : m≤j) (ji : j ≤ i) :
        S n p c x j ≤ S n p c x m+P (G p j)-P (G p m)-min (c m) q*(G p j-G p m) := by
      induction j,mj using Nat.le_induction with
      | base => simp
      | succ j hj ih =>
        linarith only [ih (by omega),price j ji,congrArg (fun a => min (c m) q*a) (step p j),
          mul_le_mul_of_nonneg_right ((min_le_left (c m) q).trans (T.up hj)) (hp j (ji.trans pt.index))]
    linarith only [aux i mi le_rfl,pt.exactTime.trans_le (min_le_right ..),
      mul_le_mul_of_nonneg_right (min_le_right (c m) q) (sub_nonneg.mpr pt.left)]
  by_cases e : m=i
  · subst m
    have a := (lowRise hp T.low xl pt dm).1
    have z : S n p c x d+P (G p i)-P (G p d)-q*(G p i-G p d) ≤ S n p c x i := by linarith only [a]
    rw [min_eq_right pt.post] at right
    obtain ⟨t,tp,to',te⟩ := RankSlab.split lm mg
    have ch := chord (y:=G p d) (z:=g) tp to'
    rw [← te] at ch
    linarith only [ch,mul_le_mul_of_nonneg_left z (sub_nonneg.mpr to'),
      mul_le_mul_of_nonneg_left right tp,congrArg (fun a => t*a) eq,congrArg (fun a => (l+q)*a) te]
  rw [min_eq_left (pt.pre _ (mi.lt_of_ne e))] at right
  obtain ⟨t,tp,to',te⟩ := RankSlab.split lm mg
  have ch := chord (y:=G p d) (z:=g) tp to'
  rw [← te] at ch
  linarith only [ch,mul_le_mul_of_nonneg_left left (sub_nonneg.mpr to'),
    mul_le_mul_of_nonneg_left right tp,congrArg (fun a => t*a) eq,congrArg (fun a => (l+c m)*a) te]


def wt (f h : ℕ → ℝ) (j : ℕ) := f j*h j

lemma gain (hp : ∀ i < n, 0 ≤ p i) (T : Trace n p u k c h)
    (xl : 499/1000 ≤ x) (pt : Point n p c b x i q g s)
    (in' : i < n) (di : d ≤ i) (hz : ∀ j < d, c j=0)
    (eq : s = S n p c x d+l*(g-G p d)) (ll : 0≤l)
    (fp : ∀ j < n, 0 ≤ f j)
    (guard : ∀ j < n, (∀ v < j, c v < c j) → 0 < c j → B b (S n p c x j) ≤ G (wt f p) j) :
    G (wt f h) i ≤ q*(G (wt f p) i-B b s)+slope b*l*(P g-P (G p d)-s+S n p c x d) := by
  let L := slope b*l
  let A := S n p c x d
  let K := fun j => B b A+L*(G p j-G p d)
  let R := fun j => P (G p j)-P (G p d)-(S n p c x j-A)
  have sl := (costs b xl).1.le
  have lp : 0≤L := mul_nonneg sl ll
  have check (j : ℕ) (dj : d≤j) (ji : j ≤ i) (jump : ∀ v < j, c v < c j)
      (cp : 0 < c j) : K j ≤ G (wt f p) j := by
    refine le_trans ?_ (guard j (ji.trans_lt in') jump cp)
    have h' := line hp T xl pt dj ji eq
    unfold K L B A
    linarith only [mul_le_mul_of_nonneg_left h' sl]
  have main (j : ℕ) (dj : d≤j) (ji : j ≤ i) (v : ℝ)
      (vl : 0≤v) (vh : v≤c j) (prev : ∀ r < j, c r≤v) :
      G (wt f h) j ≤ v*(G (wt f p) j-K j)+L*R j := by
    induction j,dj using Nat.le_induction generalizing v with
    | base =>
      have e : G (wt f h) d=0 := by
        apply sum_eq_zero
        intro j hj
        have jd := mem_range.mp hj
        have jn := (jd.trans_le di).trans in'
        have hm := T.rem j jn
        rw [hz j jd,zero_mul] at hm
        rw [wt,le_antisymm hm (T.zero j jn),mul_zero]
      rw [e,show R d=0 by simp [R,A],mul_zero,add_zero]
      rcases vl.eq_or_lt with e|e
      · rw [← e,zero_mul]
      have h' := e.trans_le vh
      exact mul_nonneg vl (sub_nonneg.mpr (check d le_rfl di (fun j hj => by rw [hz j hj]; exact h') h'))
    | succ j dj ih =>
      have jn := ji.trans pt.index
      have ir := ih (by omega) (c j) (T.low _) le_rfl (fun r hr => T.up hr.le)
      have e : R (j+1)=R j+c j*p j := by
        have z := before pt.support (ordered hp (Nat.le_succ j) jn)
          ((ordered hp ji pt.index).trans (pt.left.trans (ygt b xl
            (pt.exactTime.trans_le (min_le_left ..)) g).le))
        have lo := mul_le_mul_of_nonneg_right (pt.pre j ji) (hp j jn)
        have mul := congrArg (fun a => q*a) (step p j)
        unfold R
        rw [diffS jn,debt,inc,max_eq_right (by linarith only [mul,z,lo])]
        ring
      have ke : K (j+1)=K j+L*p j := by unfold K; rw [step]; ring
      have one : G (wt f h) (j+1) ≤ c j*(G (wt f p) (j+1)-K (j+1))+L*R (j+1) := by
        rw [step,step,e,ke,wt,wt]
        linarith only [ir,mul_le_mul_of_nonneg_left (T.rem j jn) (fp j jn)]
      rcases (prev j (Nat.lt_succ_self j)).eq_or_lt with he|he
      · rw [← he]; exact one
      have jump : ∀ r < j+1, c r < c (j+1) := fun r hr =>
        (T.up (Nat.le_of_lt_succ hr)).trans_lt (he.trans_le vh)
      have cpos := (T.low j).trans_lt (he.trans_le vh)
      have e' := check (j+1) (by omega) ji jump cpos
      linarith only [one,mul_nonneg (sub_nonneg.mpr he.le) (sub_nonneg.mpr e')]
  have mv := main i di le_rfl q (by linarith [pt.lo]) pt.post pt.pre
  have ee : B b s=K i+L*(g-G p i) := by
    unfold K L B A
    rw [eq]; ring
  have u' : R i+q*(g-G p i) ≤ P g-P (G p d)-s+S n p c x d := by
    unfold R A
    linarith only [pt.exactTime.trans_le (min_le_right ..)]
  rw [ee]
  change _ ≤ _ + L*_
  linarith only [mv,mul_le_mul_of_nonneg_left u' lp]

end
end CapRun

open Finset RankSlab
namespace CapRun
noncomputable section
set_option maxHeartbeats 1100000
variable {n k i j : ℕ} {p w c h f : ℕ → ℝ} {u t x q : ℝ}
variable {b : Bool}

lemma convertTail (hp : ∀ i < n, 0 ≤ p i) (xl : 499/1000 ≤ x)
    (T : Trace n p u k c h) {g s : ℝ} (pt : Point n p c b x i q g s)
    (fp : ∀ j < n, 0≤f j) (fc : ∀ j < n, f j≤cap b x) :
    G (wt f h) n-G (wt f h) i ≤
      q*(G (wt f p) n-G (wt f p) i) + cap b x*(P (Y b x s g)-P g+s-x) -q*(x^3-B b s) := by
  have hs := costs b xl
  have cp := hs.1.trans_le hs.2.1
  have c1 := mul_le_mul_of_nonneg_left (tail hp xl T pt) cp.le
  have e : (∑ j ∈ Ico i n, wt f h j) ≤
      ∑ j ∈ Ico i n, (q*wt f p j+cap b x*exc p h q j) := by
    apply sum_le_sum
    intro j hj
    have jn := (mem_Ico.mp hj).2
    have r := mul_le_mul_of_nonneg_left (show h j-q*p j ≤ exc p h q j from le_max_right ..) (fp j jn)
    have d := mul_le_mul_of_nonneg_right (fc j jn) (show 0≤exc p h q j from le_max_left ..)
    unfold wt
    linarith only [r,d]
  rw [sum_add_distrib,← mul_sum,← mul_sum] at e
  have id : cap b x*(Y b x s g-g)=x^3-B b s := by
    rw [Y,add_sub_cancel_left,mul_div_cancel₀ _ cp.ne']
  linarith only [e,c1,cut (wt f h) pt.index,congrArg (fun a => q*a) (cut (wt f p) pt.index),
    congrArg (fun a => q*a) id]

end
end CapRun

open CapRun

theorem condorcet_rank_capped_protection {n k : ℕ} {p c h f : ℕ → ℝ} {x u : ℝ} {b : Bool}
    (hp : ∀ i < n, 0 ≤ p i) (one : G p n=1)
    (topLaw : ∀ j≤n, j*u ≤ RankSlab.top (G p j))
    (T : Trace n p u k c h) (kn : k≤n) (xl : 499/1000 ≤ x) (xt : x=max init (k*u))
    (fp : ∀ j < n, 0≤f j) (fc : ∀ j < n, f j≤cap b x) (total : x^3≤G (wt f p) n)
    (guard : ∀ j < n, (∀ v < j, c v < c j) → 0 < c j → B b (S n p c x j) ≤ G (wt f p) j) :
    x-499/1000 ≤ G (wt f p) n-G (wt f h) n := by
  by_cases bad : ∃ j < n, 2/5 < c j ∧ G p j < 247/500
  · obtain ⟨i,q,g,s,pt⟩ := condorcet_rank_capped_crossing hp xl T.up (T.free n kn) bad b
    have in' := pt.index.lt_of_ne (by
      intro e; have h' := pt.left.trans pt.right; rw [e,one] at h'; norm_num at h')
    obtain ⟨d,di,hz,base,top⟩ := start hp T one topLaw xt pt
    have ug := (ordered hp di pt.index).trans pt.left
    have dl := segment hp T.low xl pt di
    obtain ⟨l,ll,lh,eq⟩ : ∃ l : ℝ, 0≤l ∧ l≤1 ∧ s=S n p c x d+l*(g-G p d) := by
      obtain ⟨l,ll,lh,e⟩ := RankSlab.split dl.1 dl.2.1
      exact ⟨l,ll,lh,by linarith only [e]⟩
    have gain' := gain hp T xl pt in' di hz eq ll fp guard
    have cost := convertTail hp xl T pt fp fc
    have sx := pt.exactTime.trans_le (min_le_left ..)
    have price := condorcet_rank_capped_price b x l g (G p d) (S n p c x d)
      ug pt.right (pos hp (di.trans pt.index)) base top ll lh xl (eq ▸ sx)
    unfold Price at price
    dsimp only at price
    rw [← eq] at price
    have q1 : q≤1 := pt.post.trans ((T.up pt.index).trans_eq (T.free n kn))
    unfold Y CapRun.B at cost
    unfold CapRun.B at gain'
    linarith only [price,cost,gain',mul_nonneg (sub_nonneg.mpr q1) (sub_nonneg.mpr total)]
  have each (j : ℕ) (jn : j < n) : h j≤2/5*p j := by
    by_cases low : c j≤2/5
    · exact (T.rem j jn).trans (mul_le_mul_of_nonneg_right low (hp j jn))
    have high : 247/500 ≤ G p j := le_of_not_gt (fun err => bad ⟨j,jn,lt_of_not_ge low,err⟩)
    apply le_trans (T.orig j jn)
    rw [inc,endP (high.trans (ordered hp (Nat.le_succ j) jn)),endP high,step]
    linarith
  have low : G (wt f h) n ≤ 2/5*G (wt f p) n := by
    unfold G
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have jn := mem_range.mp hj
    unfold CapRun.wt
    linarith only [mul_le_mul_of_nonneg_left (each j jn) (fp j jn)]
  have cube := RankSlab.cube x (746/1000) (by linarith) (by norm_num)
  linarith only [cube,total,low,xl]
