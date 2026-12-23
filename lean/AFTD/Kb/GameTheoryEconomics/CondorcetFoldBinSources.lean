import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetFoldStripFamily
import AFTD.Kb.GameTheoryEconomics.CondorcetClockBinAverage
import AFTD.Kb.GameTheoryEconomics.CondorcetClockTickObstruction
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# condorcet_fold_bin_sources

Topic: social_choice   Node: 853735254139

Provenance: helper lemma. OP-4157, IN-2587. Testing the four-child fold rule for the election problem in https://hexagonmath.org/pdf/2611.00898v1. The finite analysis and integer pricing experiment 74547 are in state/campaigns/condorcet_four_tools/finite_floor.md.

A convex survival family satisfying the strip inequalities yields, for every eligible starting index k, a seed with extremely small mass above the preceding mark and a uniform positive contribution in every bin from k onward.
-/

open ClockGroups ClockBin FoldStrip Finset
set_option maxHeartbeats 4800000
set_option maxRecDepth 4000
noncomputable section
namespace ClockFarm
variable {N M B : ℕ} {u : ℕ → ℕ} {Q : Set Law}

def h (N : ℕ) := 1/(N:ℝ)
def m (N : ℕ) := N^12
def D (N : ℕ) := N^28
def W (N : ℕ) := 2*N*(6*m N)
def q (a c : ℝ) (F : Law) : Law := fun s => a*F s+c*g (F s)
def Can (N B : ℕ) (u : ℕ → ℕ) (G Y : Law) := Rules N B u G Y (4998/10000)

structure Farm (N M B : ℕ) (u : ℕ → ℕ) (Q : Set Law) : Prop where
  big : 10000 ≤ N
  bp : 0 < B
  lt : M < N
  large : 951/1000 ≤ X (h N) M
  wid : 4*(B*D N) ≤ u M
  sep : ∀ i j, i < j → j < N → 2*u j < u i
  ne : Q.Nonempty
  cv : Convex ℝ Q
  valid : ∀ F ∈ Q, Bnd F
  act : ∀ F ∈ Q, ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → a+c=1 →
    ∃ Y ∈ Q, Can N B u (q a c F) Y

variable (p : Farm N M B u Q)
include p
lemma Farm.np : 0 < N := lt_of_lt_of_le (by decide) p.big
lemma Farm.nr : (10000:ℝ) ≤ N := by exact_mod_cast p.big
lemma Farm.rp : 0 < (N:ℝ) := by exact_mod_cast p.np
lemma Farm.hp : 0 < h N := one_div_pos.mpr p.rp
lemma Farm.hs : h N ≤ 1/10000 := one_div_le_one_div_of_le (by norm_num) p.nr
lemma Farm.inv : (N:ℝ)*h N = 1 := mul_one_div_cancel p.rp.ne'
lemma Farm.time : Time (h N) (m N) := by
  refine ⟨p.hp,p.hs,?_⟩
  unfold m
  rw [Nat.cast_pow,←mul_pow,p.inv,one_pow]
lemma Farm.mx {n : ℕ} (l : n ≤ M) : X (h N) n ≤ 1 :=
  ((xm p.hp).monotone (l.trans p.lt.le)).trans_eq p.inv
lemma Farm.small {x y : ℝ} (l : N*x ≤ y) : x ≤ h N*y := by
  rw [h,one_div,inv_mul_eq_div,le_div_iff₀ p.rp,mul_comm]
  exact l
lemma Farm.mul {x y : ℝ} (l : x ≤ N*y) : h N*x ≤ y := by
  rw [h,one_div,inv_mul_eq_div,div_le_iff₀ p.rp,mul_comm]
  exact l
lemma Farm.ul {i j : ℕ} (ij : i ≤ j) (jn : j ≤ M) : u j ≤ u i := by
  rcases ij.eq_or_lt with l|l
  · rw [l]
  have := p.sep i j l (jn.trans_lt p.lt)
  omega
lemma Farm.width {i : ℕ} (li : i ≤ M) : 4*(B*D N) ≤ u i := p.wid.trans (p.ul li le_rfl)
lemma Farm.ds : 1 < D N := one_lt_pow₀ (show 1 < N by have := p.big; omega) (by decide)
lemma Farm.wd : 1+W N+m N ≤ D N := by
  have b := p.big
  have a : 1 ≤ m N := Nat.one_le_pow 12 N p.np
  have e : D N ≥ N^2*m N := by
    unfold D m
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  unfold W
  have u : 12*N+2 ≤ N^2 := by nlinarith
  nlinarith only [a,e,Nat.mul_le_mul_right (m N) u]
lemma Farm.power : (h N)^12 ≤ (h N)^6 ∧ (h N)^6 ≤ (h N)^4 ∧ (h N)^4 ≤ (h N)^3 ∧
    (h N)^3 ≤ (h N)^2 ∧ (h N)^2 ≤ h N/10000 := by
  have b := p.hp
  have s : h N ≤ 1 := by linarith [p.hs]
  exact ⟨pow_le_pow_of_le_one b.le s (by decide),pow_le_pow_of_le_one b.le s (by decide),
    pow_le_pow_of_le_one b.le s (by decide),pow_le_pow_of_le_one b.le s (by decide),
    by linarith only [mul_le_mul_of_nonneg_left p.hs b.le]⟩
lemma Farm.cool : (1+h N/2)^W N ≥ (64:ℝ)^m N := by
  have h0 := p.hp
  have h1 := one_add_mul_le_pow (show -2 ≤ h N/2 by linarith) (2*N)
  push_cast at h1
  have b : 2 ≤ (1+h N/2)^(2*N) := by linarith only [h1,p.inv]
  unfold W
  rw [pow_mul,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num : (64:ℝ) ≤ 2^6)
    (pow_le_pow_left₀ (by norm_num) b 6)) _
lemma Farm.huge : (4:ℝ)^m N ≤ (64:ℝ)^m N*(h N)^12 := by
  have a : (m N:ℝ) ≤ (16:ℝ)^m N := by
    have l := one_add_mul_le_pow (show (-2:ℝ) ≤ 15 by norm_num) (m N)
    norm_num at l
    linarith only [l,Nat.cast_nonneg (α:=ℝ) (m N)]
  apply le_of_mul_le_mul_right _ p.time.mp
  rw [mul_assoc, mul_comm ((h N)^12),p.time.length,mul_one,
    show (64:ℝ)=4*16 by norm_num,mul_pow]
  exact mul_le_mul_of_nonneg_left a (by positivity)
omit p

lemma q_bound {a c x : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (s : a+c=1)
    (bx : x ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ a*x+c*g x ∧ a*x+c*g x ≤ (a+4*c)*x ∧
      (a+4*c)*x-6*x^2 ≤ a*x+c*g x := by
  obtain ⟨l,r⟩ := ge bx
  have h : 4*x-6*x^2 ≤ g x := by
    unfold ClockGroups.g
    linarith only [mul_nonneg (pow_nonneg bx.1 3) (show 0 ≤ 4-x by linarith [bx.2])]
  exact ⟨add_nonneg (mul_nonneg ha bx.1) (mul_nonneg hc l),by
    linarith only [mul_le_mul_of_nonneg_left r hc],by
    linarith only [mul_le_mul_of_nonneg_left h hc,
      mul_le_mul_of_nonneg_right (show c ≤ 1 by linarith) (sq_nonneg x)]⟩

lemma choose_coeff {x h : ℝ} (l : 32/100 ≤ x) (u : x ≤ 1)
    (hp : 0 < h) (hs : h ≤ 1/10000) :
    ∃ a c : ℝ, 0 ≤ a ∧ 0 ≤ c ∧ a+c=1 ∧
      (x-h)*(a+4*c) ≤ 1-h/2 ∧ 1+h/2 ≤ x*(a+4*c) := by
  let c := (1/(x-h/2)-1)/3
  have d : 0 < x-h/2 := by linarith
  have b : 0 ≤ c := by
    have z := (one_le_div d).mpr (show x-h/2 ≤ 1 by linarith)
    unfold c
    linarith
  have y : c ≤ 1 := by
    have z := (div_le_iff₀ d).mpr (show 1 ≤ 4*(x-h/2) by linarith)
    unfold c
    linarith
  have eq := div_mul_cancel₀ (1:ℝ) d.ne'
  have e : (x-h/2)*(1-c+4*c) = 1 := by unfold c; linarith only [eq]
  exact ⟨1-c,c,sub_nonneg.mpr y,b,by ring,by linarith [mul_nonneg hp.le b],
    by linarith [mul_nonneg hp.le b]⟩

lemma pick_series {A : Set Law} (ne : A.Nonempty) (R : Law → Law → Prop)
    (act : ∀ F ∈ A, ∃ Y ∈ A, R F Y) (H : Law) (mem : H ∈ A) :
    ∃ f : ℕ → Law, f 0=H ∧ (∀ i, f i ∈ A) ∧ ∀ i, R (f i) (f (i+1)) := by
  classical
  let step (f : A) : A := ⟨(act f f.property).choose,(act f f.property).choose_spec.1⟩
  let U i := step^[i] (⟨H,mem⟩ : A)
  refine ⟨fun i => (U i).val,rfl,fun i => (U i).property,?_⟩
  intro i
  have e : U (i+1) = step (U i) := Function.iterate_succ_apply' _ _ _
  change R (U i).val (U (i+1)).val
  rw [e]
  exact (act _ (U i).property).choose_spec.2

def tiny (N B : ℕ) (u : ℕ → ℕ) (n : ℕ) (F : Law) :=
  (64:ℝ)^m N*F (u (n-1)+B*(1+W N)) ≤ 1
def hot (N B : ℕ) (u : ℕ → ℕ) (n : ℕ) (F : Law) :=
  h N^4 ≤ F (u n+2*(B*D N))

include p
lemma Farm.source (n : ℕ) (l : 32/100 ≤ X (h N) n) (nm : n ≤ M) :
    ∃ F ∈ Q, tiny N B u n F ∧ hot N B u n F := by
  have np : 0 < n := by
    by_contra! a
    rw [show n=0 by omega] at l
    norm_num [X] at l
  have nN := nm.trans_lt p.lt
  obtain ⟨a,c,ha,hc,s,cold,warm⟩ := choose_coeff l (p.mx nm) p.hp p.hs
  obtain ⟨H,hH⟩ := p.ne
  obtain ⟨f,_,valid,act⟩ := pick_series p.ne (fun F Y => Can N B u (q a c F) Y)
    (fun z hz => p.act z hz a c ha hc s) H hH
  let x j := u (n-1)+B*(1+j)
  have hp := p.hp
  have cg (j i : ℕ) (ji : j ≤ i) :
      (1+h N/2)^j * f i (x j) ≤ 1 := by
    induction j generalizing i with
    | zero => simpa using ((p.valid _ (valid i)).2.2 (x 0)).2
    | succ j ih =>
      cases i with
      | zero => omega
      | succ i =>
        have bp := p.bp
        have high : u (n-1) < x j := by unfold x; exact Nat.lt_add_of_pos_right (by positivity)
        have e : x (j+1)=x j+B := by unfold x; ring
        have step := p.small ((act i).cold (n-1) (by omega) (x j) high)
        rw [← e] at step
        have b := (p.valid _ (valid i)).2.2 (x j)
        have bound := (q_bound ha hc s b).2.1
        have qx : q a c (f i) (x j) ≤ (a+4*c)*f i (x j) := bound
        have eq : X (h N) n - h N = ((n-1:ℕ):ℝ)*h N := by
          rw [X,Nat.cast_sub np,Nat.cast_one]
          ring
        rw [eq] at cold
        have h0 := mul_le_mul_of_nonneg_left qx (show 0 ≤ ((n-1:ℕ):ℝ)*h N by positivity)
        have h1 := mul_le_mul_of_nonneg_right cold b.1
        have h2 : f (i+1) (x (j+1)) ≤ (1-h N/2)*f i (x j) := by linarith only [step,h0,h1]
        have h3 : (1+h N/2)*f (i+1) (x (j+1)) ≤ f i (x j) := by
          linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1+h N/2 by positivity),
            mul_nonneg (sq_nonneg (h N)) b.1]
        rw [pow_succ,mul_assoc]
        exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (ih i (by omega))
  let S := u n+2*(B*D N)
  have se : S ≤ u (n-1) := by
    have := p.sep (n-1) n (by omega) nN
    have := p.width nm
    unfold S
    omega
  have mx := p.mx nm
  have gain (v j : ℕ) (js : j < S) (lo : h N/100 ≤ f v j) (small : f v S < h N^4) :
      h N/100 ≤ f (v+1) (j+1) := by
    have act' := p.mul ((act v).heat n nN np S se j js)
    have e := p.hs
    have z : h N/100 ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity,by linarith⟩
    have b := (p.valid _ (valid v)).2.2 j
    have gl := gm lo b.2
    have lq : (a+4*c)*(h N/100)-6*(h N/100)^2 ≤ q a c (f v) j :=
      (q_bound ha hc s z).2.2.trans (add_le_add (mul_le_mul_of_nonneg_left lo ha)
        (mul_le_mul_of_nonneg_left gl hc))
    have y := (q_bound ha hc s ((p.valid _ (valid v)).2.2 S)).2.1
    have uq : q a c (f v) S ≤ 4*h N^4 :=
      y.trans ((mul_le_mul_of_nonneg_right (show a+4*c ≤ 4 by linarith)
        ((p.valid _ (valid v)).2.2 S).1).trans (by linarith))
    have b1 := mul_le_mul_of_nonneg_left lq (xp hp n)
    have b2 := mul_le_mul_of_nonneg_left uq (xp hp n)
    have b3 := mul_le_mul_of_nonneg_right warm (by positivity : 0 ≤ h N)
    have b4 := mul_le_mul_of_nonneg_right mx (by positivity : 0 ≤ (h N)^2)
    have b5 := mul_le_mul_of_nonneg_right mx (by positivity : 0 ≤ (h N)^4)
    have b6 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le e 2) (sq_nonneg (h N))
    rw [←mul_assoc,mul_comm (h N),show (n:ℝ)*h N = X (h N) n from rfl] at act'
    linarith only [act',b1,b2,b3,b4,b5,b6,sq_nonneg (h N)]
  have hot_exists : ∃ i ≥ W N, hot N B u n (f i) := by
    by_contra! bad
    have push (j) (hj : j ≤ S) : h N/100 ≤ f (W N+j) j := by
      induction j with
      | zero =>
        rw [(p.valid _ (valid _)).2.1]
        linarith [p.hs]
      | succ j ih =>
        exact gain _ j hj (ih (by omega)) (lt_of_not_ge (bad _ (Nat.le_add_right _ _)))
    have b : f (W N+S) S < h N^4 := lt_of_not_ge (bad _ (Nat.le_add_right _ _))
    obtain ⟨_,_,d,e,f'⟩ := p.power
    linarith only [push S le_rfl,b,d,e,f',hp]
  obtain ⟨i,hi,h0⟩ := hot_exists
  refine ⟨f i,valid i,?_,h0⟩
  exact (mul_le_mul_of_nonneg_right p.cool ((p.valid _ (valid i)).2.2 (x (W N))).1).trans (cg _ _ hi)

lemma Farm.mix_avg (A : Finset ℕ) (ne : A.Nonempty) (f : ℕ → Law) (mem : ∀ j ∈ A, f j ∈ Q) :
    (fun s => (∑ j ∈ A, f j s)/(A.card:ℝ)) ∈ Q := by
  have pos : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  let w (_ : ℕ) := 1/(A.card:ℝ)
  have eq : ∑ j ∈ A, w j = 1 := by
    simp [w,mul_inv_cancel₀ pos.ne']
  have e : (∑ j ∈ A, w j • f j) ∈ Q := p.cv.sum_mem (fun _ _ => by unfold w; positivity) eq mem
  convert e using 1
  funext s
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,w,←mul_sum]
  ring
lemma Farm.seeds {k : ℕ} (cl : 32/100 ≤ X (h N) k) (km : k ≤ M) :
    ∃ H ∈ Q, tiny N B u k H ∧ ∀ n, k ≤ n → n ≤ M →
      h N^6 ≤ H (u n+2*(B*D N)) - H (u (n-1)+B*(1+W N)) := by
  classical
  let A := Icc k M
  have ne : A.Nonempty := ⟨k,mem_Icc.mpr ⟨le_rfl,km⟩⟩
  have pick (j) : ∃ F, j ∈ A → F ∈ Q ∧ tiny N B u j F ∧ hot N B u j F := by
    by_cases l : j ∈ A
    · obtain ⟨a,b⟩ := mem_Icc.mp l
      obtain ⟨F,z⟩ := p.source j (cl.trans ((xm p.hp).monotone a)) b
      exact ⟨F,fun _ => z⟩
    exact ⟨fun _ => 0,fun h => (l h).elim⟩
  choose f hf using pick
  have pos : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  have mono (j) (hj : j ∈ A) := (p.valid _ (hf j hj).1).1
  refine ⟨_,p.mix_avg A ne f (fun i hi => (hf i hi).1),?_,?_⟩
  · let s := u (k-1)+B*(1+W N)
    have l (i) (hi : i ∈ A) : (64:ℝ)^m N * f i s ≤ 1 := by
      obtain ⟨a,b⟩ := mem_Icc.mp hi
      have v := p.ul (show k-1 ≤ i-1 by omega) (by omega)
      exact (mul_le_mul_of_nonneg_left (mono i hi (show u (i-1)+B*(1+W N) ≤ s by
        unfold s; omega)) (by positivity)).trans (hf i hi).2.1
    have b := sum_le_sum l
    rw [←mul_sum,sum_const,nsmul_eq_mul,mul_one] at b
    unfold tiny
    dsimp only
    rw [←mul_div_assoc,div_le_iff₀ pos,one_mul]
    exact b
  intro n kn nm
  let a := u n+2*(B*D N)
  let b := u (n-1)+B*(1+W N)
  have hp := p.hp
  have nk : 0 < k := by
    by_contra! bad
    rw [show k = 0 by omega] at cl
    norm_num [X] at cl
  have e := p.sep (n-1) n (by omega) (nm.trans_lt p.lt)
  have w := p.width nm
  have ab : a ≤ b := by unfold a b; omega
  have mem : n ∈ A := mem_Icc.mpr ⟨kn,nm⟩
  have small : f n b ≤ h N^12 := by
    have v := (hf n mem).2.1
    change (64:ℝ)^m N * f n b ≤ 1 at v
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 64^m N by positivity)
    exact v.trans ((one_le_pow₀ (show (1:ℝ) ≤ 4 by norm_num)).trans p.huge)
  have l := single_le_sum (s:=A) (f:=fun i => f i a-f i b)
    (fun i hi => sub_nonneg.mpr (mono i hi ab)) mem
  rw [←sub_div,←sum_sub_distrib,le_div_iff₀ pos]
  have an : (A.card:ℝ) ≤ N := by
    have eq : A.card = M+1-k := Nat.card_Icc _ _
    exact_mod_cast (show A.card ≤ N by have := p.lt; omega)
  have c : h N^6*(A.card:ℝ) ≤ h N^5 := by
    have eq := congrArg (fun v => v*h N^5) p.inv
    linarith only [mul_le_mul_of_nonneg_left an (by positivity : 0 ≤ h N^6),eq]
  have b1 := mul_le_mul_of_nonneg_left p.hs (show 0 ≤ h N^4 by positivity)
  have b2 := pow_le_pow_of_le_one hp.le (show h N ≤ 1 by linarith [p.hs]) (show 5 ≤ (12:ℕ) by decide)
  have y : h N^4 ≤ f n a := (hf n mem).2.2
  exact le_trans (by linarith only [c,b1,b2,y,small,pow_nonneg hp.le 4]) l

omit p
end ClockFarm
end
open ClockFarm

theorem condorcet_fold_bin_sources (N M B : ℕ) (u : ℕ → ℕ) (Q : Set (ℕ → ℝ))
    (big : 10000 ≤ N) (bp : 0 < B) (lt : M < N) (large : 951/1000 ≤ (M:ℝ)*(1/(N:ℝ)))
    (wid : 4*(B*N^28) ≤ u M) (sep : ∀ i j, i < j → j < N → 2*u j < u i)
    (ne : Q.Nonempty) (cv : Convex ℝ Q)
    (valid : ∀ F ∈ Q, Antitone F ∧ F 0=1 ∧ ∀ n, F n ∈ Set.Icc (0:ℝ) 1) :
    let s := fun d n => u n+d
    let J := fun (G : ℕ → ℝ) d n => ∑ i ∈ Finset.range n, G (s d i)
    (∀ F ∈ Q, ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → a+c=1 →
        let G := fun n => a*F n+c*(1-(1-F n)^4)
        ∃ Y ∈ Q,
          (∀ n < N, ∀ x, u n < x → N*Y (x+B) ≤ n*G x) ∧
          (∀ n < N, 0 < n → ∀ x, x ≤ u (n-1) → ∀ j < x, n*(G j-G x) ≤ N*Y (j+1)) ∧
          ∀ n < N, ∀ d, B < d → 2*d ≤ u n →
            n*G (s d n) ≤ N*Y (s d n)+J G d n ∧
            N*Y (s d n)+J G d n ≤ ((n:ℝ)+1)*G (s d n)+N*(G (s d n-B)-G (s d n)) ∧
            (0 < n → n*(G (s d n)-G (s d (n-1)-B)) ≤ N*(Y (s d n)-Y (s d (n-1)))) ∧
            J G d n+((N:ℝ)-n-1)*G (s d n) ≤ (N:ℝ)*(4998/10000)) →
    ∀ k : ℕ, 32/100 ≤ (k:ℝ)*(1/(N:ℝ)) → k ≤ M →
      ∃ H ∈ Q,
        (64:ℝ)^(N^12)*H (u (k-1)+B*(1+2*N*(6*N^12))) ≤ 1 ∧
        ∀ n, k ≤ n → n ≤ M →
          (1/(N:ℝ))^6 ≤ H (u n+2*(B*N^28))-H (u (n-1)+B*(1+2*N*(6*N^12))) := by
  intro s J act
  have p : Farm N M B u Q :=
    ⟨big,bp,lt,large,wid,sep,ne,cv,valid,fun F hf a c ha hc eq => by
      obtain ⟨Y,hy,p,q,r⟩ := act F hf a c ha hc eq
      exact ⟨Y,hy,p,q,r⟩⟩
  intro k h hk
  exact p.seeds h hk
