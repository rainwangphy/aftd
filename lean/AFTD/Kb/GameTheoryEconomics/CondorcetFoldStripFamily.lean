import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetFoldClockClosure
import AFTD.Kb.GameTheoryEconomics.CondorcetFourSingletonGateExpectation
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# condorcet_fold_strip_family

Topic: social_choice   Node: f5070cd7b9a2

Provenance: helper lemma. OP-4157, IN-2587. Testing the four-child fold rule for the election problem in https://hexagonmath.org/pdf/2611.00898v1. The finite analysis and integer pricing experiment 74547 are in state/campaigns/condorcet_four_tools/finite_floor.md.

A four-child local fold rule with loss parameter 4998 forces a convex family of score survival functions. The family admits unary and independent four-child updates and their mixtures, with simultaneous one-sided estimates, jump control and a loss bound at every allowed offset above the reversed mark thresholds.
-/

open Finset FoldLaw
set_option maxHeartbeats 4400000
set_option maxRecDepth 3400
noncomputable section
namespace FoldStrip
abbrev Law := ℕ → ℝ
variable {N b r : ℕ} {u : ℕ → ℕ}
def Bnd (F : Law) := Antitone F ∧ F 0=1 ∧ ∀ s, F s ∈ Set.Icc (0:ℝ) 1
def tail (m s : ℕ) : ℝ := if s ≤ m then 1 else 0
def score (u : ℕ → ℕ) (d n : ℕ) := u n+d
def view (u : ℕ → ℕ) (G : Law) (d n : ℕ) := G (score u d n)
def prior (u : ℕ → ℕ) (G : Law) (d n : ℕ) := ∑ i ∈ range n, view u G d i

structure Rules (N b : ℕ) (u : ℕ → ℕ) (G Y : Law) (l : ℝ) : Prop where
  cold : ∀ n < N, ∀ s, u n < s → N*Y (s+b) ≤ n*G s
  heat : ∀ n < N, 0 < n → ∀ s, s ≤ u (n-1) → ∀ j < s, n*(G j-G s) ≤ N*Y (j+1)
  gates : ∀ n < N, ∀ d, b < d → 2*d ≤ u n →
    n*view u G d n ≤ N*view u Y d n + prior u G d n ∧
    N*view u Y d n + prior u G d n ≤ ((n:ℝ)+1)*view u G d n +
      N*(G (score u d n-b)-view u G d n) ∧
    (0 < n → n*(view u G d n-G (score u d (n-1)-b)) ≤
      N*(view u Y d n-view u Y d (n-1))) ∧
    prior u G d n+((N:ℝ)-n-1)*view u G d n ≤ N*l

lemma mix {f g y z : Law} {l q a c : ℝ}
    (p : Rules N b u f y l) (r : Rules N b u g z q) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    Rules N b u (a • f+c • g) (a • y+c • z) (a*l+c*q) := by
  constructor
  · intro n hn s hs
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (p.cold n hn s hs) ha,
      mul_le_mul_of_nonneg_left (r.cold n hn s hs) hc]
  · intro n hn np s hs j hj
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (p.heat n hn np s hs j hj) ha,
      mul_le_mul_of_nonneg_left (r.heat n hn np s hs j hj) hc]
  intro n hn d hd h
  obtain ⟨p1,p2,p3,p4⟩ := p.gates n hn d hd h
  obtain ⟨q1,q2,q3,q4⟩ := r.gates n hn d hd h
  simp only [prior,view,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,←mul_sum] at *
  refine ⟨?_,?_,fun k => ?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left p1 ha,mul_le_mul_of_nonneg_left q1 hc]
  · linarith only [mul_le_mul_of_nonneg_left p2 ha,mul_le_mul_of_nonneg_left q2 hc]
  · linarith only [mul_le_mul_of_nonneg_left (p3 k) ha,mul_le_mul_of_nonneg_left (q3 k) hc]
  · linarith only [mul_le_mul_of_nonneg_left p4 ha,mul_le_mul_of_nonneg_left q4 hc]

def loss (m R b least : ℕ) : ℝ := if R ≤ b ∧ least ≤ m then 1 else 0

structure Rising (m r t b : ℕ) : Prop where
  up : r ≤ m+b
  lid : r ≤ t+b
  win : m < t → m < r
  pass : min m (2*t-m) ≤ r
  reset : 2*t < m → r ≤ b

lemma rising {m t R : ℕ} (hb : 0 < b) (top : t+2*b ≤ 4*b*b)
    (h : let z := min m (2*t-m)
         Nat.dist R (min (4*b*b) (z+8*b-z/b)) ≤ b) : Rising m R t (9*b) := by
  let z := min m (2*t-m)
  change R - min (4*b*b) (z+8*b-z/b) + (min (4*b*b) (z+8*b-z/b)-R) ≤ b at h
  have zm : z ≤ m := min_le_left _ _
  have zt : z ≤ t := by unfold z; omega
  have dm : z / b ≤ 4*b := Nat.div_le_of_le_mul (by rw [mul_comm b (4*b)]; omega)
  have zm1 : min (4*b*b) (z+8*b-z/b) ≤ z+8*b-z/b := min_le_right _ _
  have zm2 : z+8*b-z/b ≤ z+8*b := Nat.sub_le _ _
  have law : z ≤ R := by omega
  have eq (a : 2*t < m) : z=0 := by unfold z; omega
  refine ⟨by omega,by omega,?_,law,?_⟩
  · intro mt
    have : z=m := by unfold z; omega
    omega
  · intro mt
    have := eq mt
    omega

lemma tn (m s : ℕ) : 0 ≤ tail m s := by unfold tail; split <;> norm_num
lemma tu (m s : ℕ) : tail m s ≤ 1 := by unfold tail; split <;> norm_num
lemma sum_shorter (f : ℕ → ℝ) (n N : ℕ) (nN : n ≤ N) (pos : ∀ i < N, 0 ≤ f i) :
    ∑ i ∈ range n, f i ≤ ∑ i ∈ range N, f i :=
  sum_le_sum_of_subset_of_nonneg (range_mono nN) (fun i hi _ => pos i (mem_range.mp hi))

lemma point {m least : ℕ} {R : ℕ → ℕ} (hn : 0 < N)
    (sep : ∀ i j, i < j → j < N → 2*u j < u i) (sm : ∀ i < N, least ≤ u i)
    (rise : ∀ i < N, Rising m (R i) (u i) b) :
    Rules N b u (tail m) (fun s => (∑ i ∈ range N, tail (R i) s)/N)
      ((∑ i ∈ range N, loss m (R i) b least)/N) := by
  have np : (N:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have cmp (i j) (ij : i ≤ j) (jN : j < N) : u j ≤ u i := by
    rcases ij.eq_or_lt with e|l
    · rw [e]
    have := sep i j l jN
    omega
  constructor
  · intro n nN s l
    rw [mul_div_cancel₀ _ np,←sum_range_add_sum_Ico _ nN.le]
    have rest : ∑ i ∈ Ico n N, tail (R i) (s+b) = 0 := by
      apply sum_eq_zero
      intro i hi
      obtain ⟨a,c⟩ := mem_Ico.mp hi
      exact if_neg (by have := (rise i c).lid; have := cmp n i a c; omega)
    rw [rest,add_zero]
    have e := sum_le_sum (s:=range n) (g:=fun _ => tail m s) (f:=fun i => tail (R i) (s+b))
      (by
        intro i hi
        have := (rise i ((mem_range.mp hi).trans nN)).up
        unfold tail
        split_ifs <;> norm_num <;> omega)
    simpa only [sum_const,card_range,nsmul_eq_mul] using e
  · intro n nN ns s l j js
    rw [mul_div_cancel₀ _ np]
    refine le_trans ?_ (sum_shorter (fun i => tail (R i) (j+1)) n N nN.le (fun i _ => tn _ _))
    have e (i) (hi : i ∈ range n) : tail m j - tail m s ≤ tail (R i) (j+1) := by
      have lt := mem_range.mp hi
      have ge := cmp i (n-1) (by omega) (by omega)
      by_cases p : j ≤ m ∧ m < s
      · have w := (rise i (by omega)).win (by omega)
        rw [tail,if_pos p.1,tail,if_neg (not_le.mpr p.2),tail,if_pos (by omega)]
        norm_num
      unfold tail
      split_ifs <;> norm_num <;> omega
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum e
  intro n nN d bd ds
  let s i := u i+d
  let f i := tail m (s i)
  let g i := tail (R i) (s n)
  let z i := if s n ≤ m ∧ R i ≤ b then (1:ℝ) else 0
  have lower (i) (hi : i ∈ range n) : f n ≤ g i+f i := by
    have l := mem_range.mp hi
    have h := sep i n l nN
    have p := (rise i (l.trans nN)).pass
    unfold f g s tail
    split_ifs <;> norm_num <;> omega
  have rise_sum : (n:ℝ)*f n ≤ (∑ i ∈ range N, g i) + ∑ i ∈ range n, f i := by
    have e := sum_le_sum lower
    rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib] at e
    exact e.trans (add_le_add_left (sum_shorter g n N nN.le (fun _ _ => tn _ _)) _)
  have drop (i) (hi : i ∈ range n) : f i ≤ z (i+1) := by
    have l := mem_range.mp hi
    have su := cmp i n l.le nN
    have se := sep i (i+1) (by omega) (by omega)
    have a : u i ≤ m → R (i+1) ≤ b := fun e => (rise (i+1) (by omega)).reset (by omega)
    unfold f z s tail
    split_ifs <;> norm_num <;> grind
  have later (i) (hi : i ∈ Ico (n+1) N) : f n ≤ z i := by
    obtain ⟨l,r⟩ := mem_Ico.mp hi
    have se := sep n i l r
    have a : u n ≤ m → R i ≤ b := fun e => (rise i r).reset (by omega)
    unfold f z s tail
    split_ifs <;> norm_num <;> grind
  have reset : (∑ i ∈ range n, f i)+((N:ℝ)-n-1)*f n ≤ ∑ i ∈ range N, z i := by
    rw [←sum_range_add_sum_Ico _ (show n+1 ≤ N by omega),sum_range_succ']
    have a := sum_le_sum drop
    have b := sum_le_sum later
    rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub (show n+1 ≤ N by omega),
      Nat.cast_add,Nat.cast_one] at b
    have nz : 0 ≤ z 0 := by unfold z; split <;> norm_num
    linarith only [a,b,nz]
  have upper (i) (hi : i ∈ range N) : g i+z i ≤ tail m (s n-b) := by
    have up := (rise i (mem_range.mp hi)).up
    unfold g z tail s
    split_ifs <;> norm_num <;> omega
  have costs (i) (_ : i ∈ range N) : z i ≤ loss m (R i) b least := by
    have := sm n nN
    unfold z loss s
    split_ifs <;> norm_num <;> omega
  simp only [view,prior,mul_div_cancel₀ _ np]
  refine ⟨rise_sum,?_,?_,reset.trans (sum_le_sum costs)⟩
  · have a := sum_le_sum upper
    rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib] at a
    change _ + (∑ i ∈ range n, f i) ≤ ((n:ℝ)+1)*f n + N*(tail m (s n-b)-f n)
    change (∑ i ∈ range N, g i) + _ ≤ _
    linarith only [a,reset]
  intro p
  rw [mul_sub (N:ℝ),mul_div_cancel₀ _ np,mul_div_cancel₀ _ np]
  let cost i := g i-tail (R i) (s (n-1))
  have nn (i) (_ : i < N) : 0 ≤ cost i := by
    have := sep (n-1) n (by omega) nN
    unfold cost g s tail
    split_ifs <;> norm_num <;> omega
  have e (i) (hi : i ∈ range n) : f n-tail m (s (n-1)-b) ≤ cost i := by
    have l := mem_range.mp hi
    have up := (rise i (l.trans nN)).up
    have extra := (rise i (l.trans nN)).pass
    have ge := cmp i (n-1) (by omega) (by omega)
    have a := sep (n-1) n (by omega) nN
    unfold cost f g s tail
    split_ifs <;> norm_num <;> omega
  have j := (sum_le_sum e).trans (sum_shorter cost n N nN.le nn)
  rw [sum_const,card_range,nsmul_eq_mul] at j
  unfold cost at j
  rw [sum_sub_distrib] at j
  exact j

def rev (t : Fin N → ℕ) (i : ℕ) := if h : i < N then t (Fin.rev ⟨i,h⟩) else 0
def mark (n : 0 < N) (i : ℕ) : Fin N := if h : i < N then Fin.rev ⟨i,h⟩ else ⟨0,n⟩

lemma order (t : Fin N → ℕ) (s : ∀ i j, i < j → 2*t i < t j) :
    ∀ i j, i < j → j < N → 2*rev t j < rev t i := by
  intro i j l jN
  simp only [rev,dif_pos (l.trans jN),dif_pos jN]
  apply s
  simp only [Fin.lt_def,Fin.val_rev]
  omega

lemma reset {X : Type} [Fintype X] [DecidableEq X] (hn : 0 < N) (p : X)
    (f : (X → Fin N) → ℝ) :
    mean (fun v => (∑ i ∈ range N, f (Function.update v p (mark hn i)))/N) = mean f := by
  have val (v : X → Fin N) : ∑ i ∈ range N, f (Function.update v p (mark hn i)) =
      ∑ i, f (Function.update v p i) := by
    rw [←Fin.sum_univ_eq_sum_range]
    simp only [mark,dif_pos (Fin.isLt _)]
    exact Equiv.sum_comp Fin.revPerm (fun i => f (Function.update v p i))
  simp only [mean,val,←sum_div,FoldQuery.reset]
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne')]

lemma rule_average {X : Type} [Fintype X] [Nonempty X] (G Y : X → Law) (z : X → ℝ)
    (e : ∀ v, Rules N b u (G v) (Y v) (z v)) :
    Rules N b u (fun j => mean (fun v => G v j)) (fun j => mean (fun v => Y v j)) (mean z) := by
  let A : Set (Law × Law × ℝ) := {x | Rules N b u x.1 x.2.1 x.2.2}
  have cv : Convex ℝ A := fun x hx y hy a c ha hc _ => mix hx hy ha hc
  let w (i : X) := 1/(Fintype.card X:ℝ)
  let f (i : X) := (G i,Y i,z i)
  have eq : (∑ i, w i) = 1 := by simp [w,mul_div_cancel₀ _ (by positivity : (Fintype.card X:ℝ) ≠ 0)]
  have s : (∑ i, w i • f i) ∈ A := cv.sum_mem (fun i _ => by unfold w; positivity) eq (fun i _ => e i)
  have id : (∑ i, w i • f i) =
      ((fun j => mean (fun v => G v j)),(fun j => mean (fun v => Y v j)),mean z) := by
    ext <;> simp [f,w,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,mean,div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum,mul_comm]
  rw [id] at s
  exact s

def lawF {X : Type} [Fintype X] (R : X → ℕ) : Law := fun s => mean fun v => tail (R v) s

lemma bnd_law {X : Type} [Fintype X] [Nonempty X] (R : X → ℕ) : Bnd (lawF R) := by
  have mon {f g : X → ℝ} (a : ∀ i, f i ≤ g i) : mean f ≤ mean g :=
    div_le_div_of_nonneg_right (sum_le_sum fun i _ => a i) (by positivity)
  constructor
  · intro i j ij
    exact mon (fun v => by unfold tail; split_ifs <;> norm_num <;> omega)
  refine ⟨?_,fun s => ⟨?_,?_⟩⟩
  · simp [lawF,tail,mean_const]
  · exact (mean_const (X:=X) 0).symm.trans_le (mon (fun v => tn (R v) s))
  exact (mon (fun v => tu (R v) s)).trans_eq (mean_const 1)

lemma bound_convex : Convex ℝ {F | Bnd F} := by
  intro F hf G hg a c ha hc s
  change Bnd F at hf
  change Bnd G at hg
  refine ⟨fun i j ij => add_le_add (mul_le_mul_of_nonneg_left (hf.1 ij) ha)
    (mul_le_mul_of_nonneg_left (hg.1 ij) hc),?_,?_⟩
  · simp [hf.2.1,hg.2.1,s]
  intro j
  obtain ⟨f,g⟩ := hf.2.2 j
  obtain ⟨x,y⟩ := hg.2.2 j
  exact ⟨add_nonneg (mul_nonneg ha f) (mul_nonneg hc x),
    (add_le_add (mul_le_of_le_one_right ha g) (mul_le_of_le_one_right hc y)).trans_eq s⟩

lemma realize {X : Type} [Fintype X] [DecidableEq X] (hn : 0 < N)
    (t : Fin N → ℕ) (sep : ∀ i j, i < j → 2*t i < t j)
    (p : X) (m R : (X → Fin N) → ℕ)
    (free : ∀ v i, m (Function.update v p i) = m v)
    (step : ∀ v, Rising (m v) (R v) (t (v p)) b)
    (j : ℕ) (hj : b < j) (lo : ∀ i, j ≤ t i)
    (gap : 10000*(univ.filter (fun v => R v < j)).card ≤ 4998*Fintype.card (X → Fin N)+
        10000*(univ.filter (fun v => m v+b < j)).card) :
    ∃ l ≤ 4998/10000, Rules N b (rev t) (lawF m) (lawF R) l := by
  letI : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  let L (v) := loss (m v) (R v) b j
  have top : mean L ≤ 4998/10000 := by
    have h (v : X → Fin N) (_ : v ∈ univ) :
        L v + (if m v+b < j then (1:ℝ) else 0) ≤ (if R v < j then (1:ℝ) else 0) := by
      have := (step v).up
      unfold L loss
      split_ifs <;> norm_num <;> omega
    have e := sum_le_sum h
    simp only [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_one] at e
    have g : 10000*((univ.filter (fun v => R v < j)).card:ℝ) ≤ 4998*Fintype.card (X → Fin N)+
        10000*((univ.filter (fun v => m v+b < j)).card:ℝ) := by exact_mod_cast gap
    unfold mean
    rw [div_le_iff₀ (by positivity)]
    linarith only [e,g]
  let y (v : X → Fin N) (i) := R (Function.update v p (mark hn i))
  let Y (v) (s) := (∑ i ∈ range N, tail (y v i) s)/N
  let Z (v) := (∑ i ∈ range N, loss (m v) (y v i) b j)/N
  have law (v) : Rules N b (rev t) (tail (m v)) (Y v) (Z v) := by
    apply point hn (order t sep)
    · intro i hi
      simp only [rev,dif_pos hi]
      exact lo _
    intro i hi
    have h := step (Function.update v p (mark hn i))
    rw [free,Function.update_self] at h
    simpa only [y,mark,rev,dif_pos hi] using h
  have ZL : mean Z = mean L := by
    have e := reset hn p L
    simp only [L,free] at e
    exact e
  have YR : (fun s => mean fun v => Y v s) = lawF R :=
    funext fun s => reset hn p (fun v => tail (R v) s)
  have e := rule_average _ _ _ law
  rw [ZL,YR] at e
  exact ⟨mean L,top,e⟩

def full (p q r s : Law) : Law := fun x => 1-(1-p x)*((1-q x)*((1-r x)*(1-s x)))

open Classical in
lemma sing (hn : 0 < N) (f : (Path → Fin N) → ℕ) (D : Tree r) :
    lawF (M f (unary D)) = lawF (R f D) := by
  letI : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  funext s
  have h : mean (fun v => tail (M f (unary D) v) s) =
      mean (fun v : Fin N × (D.L → Fin N) => tail (R f D v.2) s) := by
    refine mean_equiv (X:= (unary D).L → Fin N) (singleEquiv D.L N) _ _ ?_
    intro v
    have e : M f (unary D) v = R f D (fun x => v (some x)) := by
      unfold FoldLaw.M
      exact le_antisymm (Finset.sup_le (fun i _ => le_rfl)) (Finset.le_sup (f:=fun i : Fin 4 =>
        f (fun p => v ((unary D).c (i::p)))) (mem_univ 0))
    rw [e]
    rfl
  simpa only [lawF,h,mean_prod,mean_const] using h

lemma mean_times {X : Type} [Fintype X] (f : X → ℝ) (a : ℝ) :
    mean (fun x => f x * a) = mean f*a := by
  simp only [mean,←sum_mul]
  ring

lemma below {X : Type} [Fintype X] [Nonempty X] (v : X → ℕ) (s : ℕ) :
    mean (fun x => if v x < s then 1 else 0) = 1-lawF v s := by
  have e (x : X) : (if v x < s then (1:ℝ) else 0) = 1-tail (v x) s := by
    unfold tail
    split_ifs <;> norm_num <;> omega
  simp only [e,lawF,mean,sum_sub_distrib,sub_div]
  rw [show (∑ _i : X, (1:ℝ)) / (Fintype.card X:ℝ) = 1 from mean_const 1]

lemma fourcut (v : Fin 4 → ℕ) (s : ℕ) :
    (if univ.sup v < s then (1:ℝ) else 0) =
      (if v 0 < s then 1 else 0)*((if v 1 < s then 1 else 0)*
        ((if v 2 < s then 1 else 0)*(if v 3 < s then 1 else 0))) := by
  have e : univ.sup v < s ↔ v 0 < s ∧ v 1 < s ∧ v 2 < s ∧ v 3 < s := by
    by_cases h : s = 0
    · simp [h]
    rw [Finset.sup_lt_iff (show (⊥ : ℕ) < s from Nat.pos_of_ne_zero h)]
    simp [Fin.forall_fin_succ]
  simp only [e]
  split_ifs <;> simp_all

open Classical in
lemma quad (hn : 0 < N) (f : (Path → Fin N) → ℕ) (D : Fin 4 → Tree r) :
    lawF (M f (join D)) =
      full (lawF (R f (D 0))) (lawF (R f (D 1))) (lawF (R f (D 2))) (lawF (R f (D 3))) := by
  letI : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  funext s
  let F i (x : (D i).L → Fin N) := if R f (D i) x < s then (1:ℝ) else 0
  let V (i) := (D i).L → Fin N
  have h : mean (fun v => if M f (join D) v < s then 1 else 0) =
      mean (fun y : Fin N × V 0 × V 1 × V 2 × V 3 =>
        F 0 y.2.1*(F 1 y.2.2.1*(F 2 y.2.2.2.1*F 3 y.2.2.2.2))) := by
    refine mean_equiv (X:= (join D).L → Fin N) (splitEquiv (fun i => (D i).L) N) _ _ ?_
    intro v
    unfold FoldLaw.M
    rw [fourcut]
    rfl
  have left {X : Type} [Fintype X] (a : ℝ) (f : X → ℝ) :
      mean (fun x => a*f x) = a*mean f := by simp only [mean,←mul_sum,mul_div_assoc]
  rw [below,mean_prod] at h
  simp only [mean_prod,left,mean_times,mean_const] at h
  have a (i) : mean (F i) = 1-lawF (R f (D i)) s := below _ _
  simp only [a] at h
  unfold full
  linarith only [h]

def allowed (N b : ℕ) (u : ℕ → ℕ) (Q : Set Law) (G : Law) :=
  ∃ Y ∈ Q, ∃ l ≤ 4998/10000, Rules N b u G Y l

lemma allow_convex {Q : Set Law} (cv : Convex ℝ Q) :
    Convex ℝ {f | allowed N b u Q f} := by
  intro f hf g hg a c ha hc s
  obtain ⟨y,hy,l,lt,p⟩ := hf
  obtain ⟨z,hz,q,qt,r⟩ := hg
  refine ⟨_,cv hy hz ha hc s,_,?_,mix p r ha hc⟩
  linarith only [s,mul_le_mul_of_nonneg_left lt ha,mul_le_mul_of_nonneg_left qt hc]

lemma extend {A : Set Law} (B : Set Law) (cb : Convex ℝ B) (p : Law → Law)
    (lin : ∀ f g (a b : ℝ), a+b=1 → p (a • f+b • g) = a • p f+b • p g)
    (sub : ∀ f ∈ A, p f ∈ B) : ∀ f ∈ convexHull ℝ A, p f ∈ B := by
  have c : Convex ℝ {f | p f ∈ B} := by
    intro f hf g hg a c ha hc s
    change p _ ∈ B
    rw [lin _ _ _ _ s]
    exact cb hf hg ha hc s
  exact fun _ ht => convexHull_min (fun f hf => sub f hf) c ht

lemma extend4 {A : Set Law} (B : Set Law) (cb : Convex ℝ B)
    (h : ∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A, ∀ s ∈ A, full p q r s ∈ B) :
    ∀ p ∈ convexHull ℝ A, ∀ q ∈ convexHull ℝ A, ∀ r ∈ convexHull ℝ A,
      ∀ s ∈ convexHull ℝ A, full p q r s ∈ B := by
  intro p hp q hq r hr s hs
  refine extend B cb (fun v => full v q r s) ?_ ?_ _ hp
  · intro f g a b e
    funext i
    simp only [full,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination (1-(1-q i)*((1-r i)*(1-s i))) * -e
  intro p hp
  refine extend B cb (fun v => full p v r s) ?_ ?_ _ hq
  · intro f g a b e
    funext i
    simp only [full,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination ((1-p i)*((1-r i)*(1-s i))-1) * e
  intro q hq
  refine extend B cb (fun v => full p q v s) ?_ ?_ _ hr
  · intro f g a b e
    funext i
    simp only [full,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination ((1-p i)*((1-q i)*(1-s i))-1) * e
  intro r hr
  refine extend B cb (fun v => full p q r v) ?_ (h _ hp _ hq _ hr) _ hs
  intro f g a b e
  funext i
  simp only [full,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination ((1-p i)*((1-q i)*(1-r i))-1) * e

end FoldStrip
end
open FoldStrip

theorem condorcet_fold_strip_family
    {N b r : ℕ} (hN : 10000 ≤ N) (hb : 0 < b)
    (t : Fin N → ℕ) (top : ∀ i, t i + 2*b ≤ 4*b*b)
    (sep : ∀ i j, i < j → 2*t i < t j)
    (f : (List (Fin 4) → Fin N) → ℕ)
    (loc : ∀ u v, (∀ p : List (Fin 4), p.length ≤ r → u p = v p) → f u = f v)
    (approx : ∀ u, let m := Finset.univ.sup fun i : Fin 4 => f (fun p => u (i :: p))
                    let z := min m (2*t (u []) - m)
                    Nat.dist (f u) (min (4*b*b) (z + 8*b - z/b)) ≤ b)
    (gap : ∀ (X : Type) [Fintype X] [DecidableEq X] (c : List (Fin 4) → X),
      (∀ p w : List (Fin 4), p.length ≤ r → w.length ≤ r → c p = c w →
        ∀ i, c (p ++ [i]) = c (w ++ [i])) →
      (∀ W : Finset X, W.Nonempty → (∀ x ∈ W, ∃ p : List (Fin 4), p.length ≤ r+1 ∧ c p = x) →
        ∃ x ∈ W, ∀ p : List (Fin 4), p.length ≤ r → c p ∈ W → ∀ i, c (p ++ [i]) ≠ x) →
      ∃ j : ℕ, 9*b < j ∧ (∀ i, j ≤ t i) ∧
        10000 * (Finset.univ.filter (fun u : X → Fin N => f (fun p => u (c p)) < j)).card ≤
          4998 * Fintype.card (X → Fin N) + 10000 * (Finset.univ.filter (fun u : X → Fin N =>
            (Finset.univ.sup fun i : Fin 4 => f (fun p => u (c (i::p)))) + 9*b < j)).card) :
    let u := fun i : ℕ => if h : i < N then t (Fin.rev ⟨i,h⟩) else 0
    let B := 9*b
    let s := fun d n => u n+d
    let J := fun (G : ℕ → ℝ) d n => ∑ i ∈ Finset.range n, G (s d i)
    (∀ i < N, B < u i) ∧ (∀ i j, i < j → j < N → 2*u j < u i) ∧
    ∃ Q : Set (ℕ → ℝ), Q.Nonempty ∧ Convex ℝ Q ∧
      (∀ F ∈ Q, Antitone F ∧ F 0=1 ∧ ∀ n, F n ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ F ∈ Q, ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → a+c=1 →
        let G := fun n => a*F n+c*(1-(1-F n)^4)
        ∃ Y ∈ Q,
          (∀ n < N, ∀ x, u n < x → N*Y (x+B) ≤ n*G x) ∧
          (∀ n < N, 0 < n → ∀ x, x ≤ u (n-1) → ∀ j < x, n*(G j-G x) ≤ N*Y (j+1)) ∧
          ∀ n < N, ∀ d, B < d → 2*d ≤ u n →
            n*G (s d n) ≤ N*Y (s d n)+J G d n ∧
            N*Y (s d n)+J G d n ≤ ((n:ℝ)+1)*G (s d n)+N*(G (s d n-B)-G (s d n)) ∧
            (0 < n → n*(G (s d n)-G (s d (n-1)-B)) ≤ N*(Y (s d n)-Y (s d (n-1)))) ∧
            J G d n+((N:ℝ)-n-1)*G (s d n) ≤ (N:ℝ)*(4998/10000) := by
  classical
  intro u B s J
  have hn : 0 < N := by omega
  let A := Set.range (fun D : Tree r => lawF (R f D))
  let Q := convexHull ℝ A
  have cv : Convex ℝ Q := convex_convexHull _ _
  have sub : A ⊆ Q := subset_convexHull _ _
  have incl (D : Tree r) : lawF (R f D) ∈ Q := sub ⟨D,rfl⟩
  obtain ⟨D,_⟩ := regular r
  obtain ⟨j,hj,lo,_⟩ := gap D.L D.c D.stable (fun W h _ => source D W h)
  refine ⟨fun i hi => ?_,order t sep,Q,⟨_,incl D⟩,cv,?_,?_⟩
  · simp only [u,dif_pos hi]
    exact hj.trans_le (lo _)
  · have incl : A ⊆ {F | Bnd F} := by
      rintro _ ⟨d,rfl⟩
      letI : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
      exact bnd_law _
    exact fun _ hf => convexHull_min incl bound_convex hf
  let L := {G | allowed N B u Q G}
  have lc : Convex ℝ L := allow_convex cv
  have ready (D : Tree r) : lawF (M f D) ∈ L := by
    obtain ⟨j,hj,lo,g⟩ := gap D.L D.c D.stable (fun W h _ => source D W h)
    refine ⟨_,incl D,?_⟩
    exact realize hn t sep (D.c []) (M f D) (R f D) (free f loc D) (fun v =>
      rising hb (top _) (approx (fun p => v (D.c p)))) j hj lo g
  have un : A ⊆ L := by
    rintro _ ⟨d,rfl⟩
    change lawF (R f d) ∈ L
    rw [←sing hn f d]
    exact ready _
  have fullstep (p) (hp : p ∈ A) (q) (hq : q ∈ A) (y) (hy : y ∈ A) (x) (hx : x ∈ A) :
      full p q y x ∈ L := by
    obtain ⟨d1,rfl⟩ := hp
    obtain ⟨d2,rfl⟩ := hq
    obtain ⟨d3,rfl⟩ := hy
    obtain ⟨d4,rfl⟩ := hx
    have z := ready (join ![d1,d2,d3,d4])
    rw [quad hn] at z
    exact z
  intro F hF a c ha hc ac G
  have one : F ∈ L := convexHull_min un lc hF
  have four := extend4 L lc fullstep F hF F hF F hF F hF
  have eq : G = a • F + c • full F F F F := by
    funext n
    simp only [G,Pi.add_apply,Pi.smul_apply,smul_eq_mul,full]
    ring
  have mem : G ∈ L := eq.symm ▸ lc one four ha hc ac
  obtain ⟨Y,hy,l,hl,h⟩ := mem
  refine ⟨Y,hy,h.cold,h.heat,?_⟩
  intro n nN d bd ds
  obtain ⟨p,q,r,z⟩ := h.gates n nN d bd ds
  exact ⟨p,q,r,z.trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))⟩
