import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetFoldBinSources
import AFTD.Kb.GameTheoryEconomics.CondorcetFoldStripFamily
import AFTD.Kb.GameTheoryEconomics.CondorcetClockBinAverage
import AFTD.Kb.GameTheoryEconomics.CondorcetClockTickObstruction
import AFTD.Kb.GameTheoryEconomics.CondorcetClockTickTable

/-!
# condorcet_finite_floor_profiles

Topic: social_choice   Node: a4273e2f602d

Provenance: helper lemma. OP-4157, IN-2587. Testing the four-child fold rule for the election problem in https://hexagonmath.org/pdf/2611.00898v1. The finite analysis and integer pricing experiment 74547 are in state/campaigns/condorcet_four_tools/finite_floor.md.

No convex family of survival functions obeys the stated strip update and loss inequalities at separated scores with at least ten thousand marks and enough width through .951 of the reversed grid.
-/

open ClockGroups ClockBin ClockFarm FoldStrip Finset
set_option maxHeartbeats 5200000
set_option maxRecDepth 4600
noncomputable section
namespace ClockChain
variable {N M B k : ℕ} {u : ℕ → ℕ} {Q : Set Law}

def peak (F : Law) : Law := fun s => g (F s)
def readAt (M : ℕ) (u : ℕ → ℕ) (d : ℕ) (F : Law) : Law := fun n => F (score u d (min n M))
def Surface (N B d : ℕ) := B*D N ≤ d ∧ d ≤ 2*(B*D N)
def Good (N M B : ℕ) (u : ℕ → ℕ) (d : ℕ) (F : Law) :=
  ∀ n ≤ M, peak F (score u d n-B)-peak F (score u d n) ≤ h N^11

structure Pure (N B : ℕ) (u : ℕ → ℕ) (Q : Set Law) (T : Law → Law) : Prop where
  mem : ∀ F ∈ Q, T F ∈ Q
  rule : ∀ F ∈ Q, Can N B u (peak F) (T F)

variable (p : Farm N M B u Q)

include p
lemma pure_exists : ∃ T, Pure N B u Q T := by
  classical
  have pick (F : Law) : ∃ Y, F ∈ Q → Y ∈ Q ∧ Can N B u (peak F) Y := by
    by_cases mem : F ∈ Q
    · obtain ⟨y,hy,e⟩ := p.act F mem 0 1 le_rfl zero_le_one (by norm_num)
      rw [show q 0 1 F = peak F by funext n; simp [q,peak]] at e
      exact ⟨y,fun _ => ⟨hy,e⟩⟩
    exact ⟨F,fun a => (mem a).elim⟩
  choose T ht using pick
  exact ⟨T,fun F hf => (ht F hf).1,fun F hf => (ht F hf).2⟩

lemma level {F : Law} (mem : F ∈ Q) (s : ℕ) : peak F s ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(ClockGroups.ge ((p.valid F mem).2.2 s)).1,by unfold peak ClockGroups.g; exact sub_le_self _ (by positivity)⟩

lemma choose_d (L : ℕ → ℕ → Law) (valid : ∀ i < 41, ∀ j < m N, L i j ∈ Q) :
    ∃ d, Surface N B d ∧ ∀ i < 41, ∀ j < m N, Good N M B u d (L i j) := by
  let V := Fin 41 × Fin (m N) × Fin (M+1)
  let R (v : V) := peak (L v.1.val v.2.1.val)
  let y (v : V) (j : ℕ) := u v.2.2.val+B*(D N+j)
  let r (v : V) (j : ℕ) := R v (y v j)-R v (y v (j+1))
  let P := N^26
  have low (v : V) (j : ℕ) : 0 ≤ r v j := by
    have e := p.valid _ (valid _ v.1.isLt _ v.2.1.isLt)
    have w : y v j ≤ y v (j+1) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    exact sub_nonneg.mpr (gm (e.1 w) (e.2.2 _).2)
  have row (v : V) (_ : v ∈ univ) : ∑ j ∈ range P, r v j ≤ 1 := by
    have t := sum_range_sub (fun j => R v (y v j)) P
    have s : ∑ j ∈ range P, r v j = R v (y v 0)-R v (y v P) := by
      unfold r
      simp only [sum_sub_distrib] at t ⊢
      linarith only [t]
    rw [s]
    exact (sub_le_self _ (level p (valid _ v.1.isLt _ v.2.1.isLt) _).1).trans
      (level p (valid _ v.1.isLt _ v.2.1.isLt) _).2
  have tot := sum_le_sum row
  rw [sum_comm,sum_const,card_univ,nsmul_eq_mul,mul_one] at tot
  have n := p.np
  have pn : 0 < P := by unfold P; positivity
  have hsize : (Fintype.card V:ℝ) ≤ P*h N^11 := by
    have e : Fintype.card V ≤ N^15 := by
      have cc : Fintype.card V = 41 * (m N * (M+1)) := by
        unfold V
        rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
      rw [cc,m]
      have c := p.big
      have k := p.lt
      have b := Nat.mul_le_mul (show 41 ≤ N by omega)
        (Nat.mul_le_mul_left (N^12) (show M+1 ≤ N by omega))
      exact b.trans ((show N*(N^12*N)=N^14 by ring).trans_le (Nat.pow_le_pow_right (by omega) (by decide : 14 ≤ 15)))
    have eq : (P:ℝ)*h N^11 = (N:ℝ)^15 := by
      unfold P
      rw [Nat.cast_pow,show (N:ℝ)^26=(N:ℝ)^15*N^11 by ring,mul_assoc,←mul_pow,p.inv,one_pow,mul_one]
    rw [eq]
    exact_mod_cast e
  have pick : ∃ j < P, (∑ v, r v j) ≤ h N^11 := by
    by_contra! bad
    have e := sum_lt_sum_of_nonempty (⟨0,mem_range.mpr pn⟩)
      (fun j hj => bad j (mem_range.mp hj))
    rw [sum_const,card_range,nsmul_eq_mul] at e
    exact (not_lt.mpr (tot.trans hsize)) e
  obtain ⟨j,hj,small⟩ := pick
  let d := B*(D N+j+1)
  have jd : P ≤ D N := Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨d,⟨Nat.mul_le_mul_left _ (by omega),?_⟩,?_⟩
  · rw [←mul_left_comm]
    exact Nat.mul_le_mul_left B (by omega)
  intro i hi l hl z hz
  let v : V := (⟨i,hi⟩,⟨l,hl⟩,⟨z,by omega⟩)
  have a := (single_le_sum (s:=univ) (f:=fun v => r v j) (fun v _ => low v j) (mem_univ v)).trans small
  have ip : score u d z = y v (j+1) := by
    change u z+B*(D N+j+1)=u z+B*(D N+(j+1))
    ring
  have im : score u d z-B = y v j := by
    change u z+B*(D N+j+1)-B=u z+B*(D N+j)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  rw [ip] at im ⊢
  rw [im]
  exact a

lemma constants :
    h N^11 ≤ error ∧ h N^12 ≤ error ∧ h N^11 ≤ h N^10 ∧
    h N^12 ≤ h N^11 ∧ h N^10 ≤ h N^4 ∧ h N^4 ≤ h N^3/10000 := by
  have hp := p.hp
  have hs := p.hs
  have l : h N ≤ 1 := by linarith
  refine ⟨?_,?_,pow_le_pow_of_le_one hp.le l (by decide),pow_le_pow_of_le_one hp.le l (by decide),
    pow_le_pow_of_le_one hp.le l (by decide),?_⟩
  · exact (pow_le_pow_left₀ hp.le hs 11).trans (by norm_num [error])
  · exact (pow_le_pow_left₀ hp.le hs 12).trans (by norm_num [error])
  · linarith only [mul_le_mul_of_nonneg_left hs (pow_nonneg hp.le 3)]
variable {T : Law → Law} {d : ℕ}

lemma view_law (d : ℕ) {F : Law} (mem : F ∈ Q) :
    Monotone (readAt M u d F) ∧ ∀ n, readAt M u d F n ∈ Set.Icc (0:ℝ) 1 := by
  have b := p.valid F mem
  refine ⟨fun i j ij => b.1 ?_,fun n => b.2.2 _⟩
  exact Nat.add_le_add_right (p.ul (min_le_min_right M ij) (min_le_right j M)) d

lemma surface {n : ℕ} (sd : Surface N B d) (nm : n ≤ M) : B < d ∧ 2*d ≤ u n := by
  have b := p.bp
  have a := Nat.mul_lt_mul_of_pos_left p.ds b
  rw [Nat.mul_one] at a
  have c := p.width nm
  obtain ⟨e,f⟩ := sd
  omega

lemma convert_link (pure : Pure N B u Q T) {F : Law} (mem : F ∈ Q)
    (sd : Surface N B d) (good : Good N M B u d F)
    (n : ℕ) (nm : n ≤ M) :
    let f := readAt M u d F
    let y := readAt M u d (T F)
    let G := fun i => g (f i)
    let J := I (h N) G n
    X (h N) n*G n ≤ y n+J ∧
    y n+J ≤ (X (h N) n+h N)*G n+h N^11 ∧
    (0 < n → X (h N) n*(G n-G (n-1)-h N^11) ≤ y n-y (n-1)) ∧
    J+(1-X (h N) n-h N)*G n ≤ 4998/10000 := by
  intro f y G J
  obtain ⟨l,b⟩ := surface p sd nm
  obtain ⟨c,e,r,a⟩ := (pure.rule F mem).gates n (nm.trans_lt p.lt) d l b
  have gf (i) (im : i ≤ M) : view u (peak F) d i = G i := by
    simp only [G,f,view,readAt,peak,min_eq_left im]
  have gy (i) (im : i ≤ M) : view u (T F) d i = y i := by
    simp only [y,view,readAt,min_eq_left im]
  have pre : J = h N*prior u (peak F) d n := by
    unfold J I prior
    exact congrArg (fun v => h N*v) (sum_congr rfl fun i hi => (gf i (by
      exact (mem_range.mp hi).le.trans nm)).symm)
  have one := mul_le_mul_of_nonneg_left c p.hp.le
  have two := mul_le_mul_of_nonneg_left e p.hp.le
  have last := mul_le_mul_of_nonneg_left a p.hp.le
  have reg := good n nm
  change _ - view u (peak F) d n ≤ _ at reg
  rw [gf n nm,gy n nm] at one two
  rw [gf n nm] at last reg
  rw [X,pre]
  have nn := p.inv
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [one,congrArg (fun v => v*y n) nn]
  · linarith only [two,reg,congrArg (fun v => v*y n) nn,congrArg (fun v => v*(peak F (score u d n-B)-G n)) nn]
  · intro np
    have ri := p.mul (r np)
    have m : n-1 ≤ M := by omega
    rw [gf n nm,gy n nm,gy _ m] at ri
    have b : peak F (score u d (n-1)-B)-G (n-1) ≤ h N^11 := (gf _ m) ▸ good (n-1) m
    linarith only [ri,mul_le_mul_of_nonneg_left b (show 0 ≤ (n:ℝ)*h N from xp p.hp n)]
  · linarith only [last,nn,congrArg (fun v => v*G n) nn]

lemma capped {F : ℕ → Law} (pure : Pure N B u Q T) (sd : Surface N B d)
    (mem : ∀ j < 6, F j ∈ Q) (step : ∀ j, F (j+1) = T (F j))
    (good : ∀ i < 6, Good N M B u d (F i)) :
    Process (h N) M (fun j => readAt M u d (F j)) := by
  refine ⟨fun i hi => view_law p d (mem i hi),?_,?_⟩
  · intro i hi n hn
    rw [step]
    have t := convert_link p pure (mem _ (Nat.lt_succ_of_lt hi)) sd (good _ (Nat.lt_succ_of_lt hi)) n hn
    exact ⟨t.1,t.2.1.trans (add_le_add_right (constants p).1 _)⟩
  exact fun n hn => (convert_link p pure (mem 5 (by decide)) sd (good 5 (by decide)) n hn).2.2.2

def combine (N : ℕ) (H F Y : Law) : Law :=
  (1-h N^3) • F + h N^3 • ((1-h N^4) • Y + h N^4 • H)
def turn (N : ℕ) (H : Law) (T : Law → Law) (j : ℕ) :=
  (fun F => combine N H F (T F))^[j] H

lemma weights : 0 ≤ 1-h N^3 ∧ 0 ≤ 1-h N^4 := by
  have hp := p.hp
  have hs : h N ≤ 1 := by linarith [p.hs]
  exact ⟨sub_nonneg.mpr (pow_le_one₀ hp.le hs),sub_nonneg.mpr (pow_le_one₀ hp.le hs)⟩

lemma inQ (pure : Pure N B u Q T) {H : Law} (hm : H ∈ Q) (j) : turn N H T j ∈ Q := by
  have hp := p.hp
  induction j with
  | zero => exact hm
  | succ j ih =>
    rw [turn,Function.iterate_succ_apply']
    exact p.cv ih (p.cv (pure.mem _ ih) hm (weights p).2 (by positivity) (by ring))
      (weights p).1 (by positivity) (by ring)

omit p in
lemma evaluation (H : Law) (T : Law → Law) (N j s : ℕ) :
    turn N H T (j+1) s = (1-h N^3)*turn N H T j s+
      h N^3*((1-h N^4)*T (turn N H T j) s+h N^4*H s) := by
  unfold turn
  rw [Function.iterate_succ_apply']
  rfl

lemma earlier (pure : Pure N B u Q T) {H : Law} (hm : H ∈ Q)
    (tiny : ClockFarm.tiny N B u k H) (sd : Surface N B d)
    (j : ℕ) (hj : j ≤ m N) (n : ℕ) (nk : n < k) (km : k ≤ M) :
    readAt M u d (turn N H T j) n ≤ h N^12 := by
  let z i := u (k-1)+B*(1+W N+i)
  let P := (64:ℝ)^m N
  have pp : 0 < P := by unfold P; positivity
  have e (i) : P * turn N H T i (z i) ≤ 4^i := by
    induction i with
    | zero => rw [pow_zero]; exact tiny
    | succ i ih =>
      let F := turn N H T i
      have mem := inQ p pure hm i
      have b := (p.valid _ mem).2.2 (z i)
      have bp := p.bp
      have un : u (k-1) < z i := Nat.lt_add_of_pos_right (by positivity)
      have l := p.small ((pure.rule F mem).cold (k-1) ((Nat.sub_le k 1).trans_lt (km.trans_lt p.lt)) _ un)
      rw [show z i+B = z (i+1) by unfold z; ring] at l
      have g : T F (z (i+1)) ≤ 4*F (z i) := by
        rw [←mul_assoc,mul_comm (h N) _] at l
        exact l.trans ((mul_le_of_le_one_left (level p mem _).1 (p.mx (show k-1 ≤ M by omega))).trans
          (ClockGroups.ge b).2)
      have ty := (p.valid _ hm).1 (show z 0 ≤ z (i+1) by unfold z; gcongr; omega)
      have a : P*H (z (i+1)) ≤ 4^(i+1) :=
        ((mul_le_mul_of_nonneg_left ty pp.le).trans tiny).trans (one_le_pow₀ (by norm_num))
      have y : P*T F (z (i+1)) ≤ 4^(i+1) := by
        rw [pow_succ]
        change P*F (z i) ≤ _ at ih
        linarith only [mul_le_mul_of_nonneg_left g pp.le,ih]
      have l1 := add_le_add (mul_le_mul_of_nonneg_left y (weights p).2)
        (mul_le_mul_of_nonneg_left a (pow_nonneg p.hp.le 4))
      have h1 : P*((1-h N^4)*T F (z (i+1))+h N^4*H (z (i+1))) ≤ 4^(i+1) := by
        linarith only [l1]
      have r : P*turn N H T i (z (i+1)) ≤ 4^(i+1) :=
        ((mul_le_mul_of_nonneg_left ((p.valid _ mem).1 (show z i ≤ z (i+1) by
          unfold z; gcongr; omega)) pp.le).trans ih).trans (pow_le_pow_right₀ (by norm_num) (by omega))
      rw [evaluation]
      unfold F at h1
      linarith only [mul_le_mul_of_nonneg_left r (weights p).1,
        mul_le_mul_of_nonneg_left h1 (pow_nonneg p.hp.le 3)]
  have d0 : z j ≤ score u d (min n M) := by
    rw [min_eq_left (nk.le.trans km)]
    have l := p.ul (show n ≤ k-1 by omega) (show k-1 ≤ M by omega)
    have v := Nat.mul_le_mul_left B (show 1+W N+j ≤ D N by have := p.wd; omega)
    exact Nat.add_le_add l (v.trans sd.1)
  refine ((p.valid _ (inQ p pure hm j)).1 d0).trans ?_
  exact le_of_mul_le_mul_left ((e j).trans ((pow_le_pow_right₀ (by norm_num) hj).trans p.huge)) pp

lemma forgive (x y z w : ℝ) (x0 : 0 ≤ x) (zp : h N^6 ≤ z) (w4 : w ≤ 4)
    (ye : w*x ≤ y+h N^10) :
    x+δ (h N)*((w-1-δ (h N))*x) ≤ (1-h N^3)*x+h N^3*((1-h N^4)*y+h N^4*z) := by
  have hp := p.hp
  have r : h N^4*w*x ≤ h N^3*x := by
    have e := (constants p).2.2.2.2.2
    exact mul_le_mul_of_nonneg_right (by
      linarith only [e,mul_le_mul_of_nonneg_left w4 (pow_nonneg hp.le 4),pow_nonneg hp.le 4]) x0
  have l : (w-h N^3)*x ≤ (1-h N^4)*y+h N^4*z := by
    linarith only [r,mul_le_mul_of_nonneg_left zp (pow_nonneg hp.le 4),
      mul_le_mul_of_nonneg_left ye (weights p).2,pow_nonneg hp.le 14]
  unfold δ
  linarith only [mul_le_mul_of_nonneg_left l (pow_nonneg hp.le 3)]

def Seed (N B k : ℕ) (u : ℕ → ℕ) (M : ℕ) (H : Law) :=
  tiny N B u k H ∧ ∀ n, k ≤ n → n ≤ M →
    h N^6 ≤ H (u n+2*(B*D N)) - H (u (n-1)+B*(1+W N))
lemma gap_seed {H : Law} (hm : H ∈ Q) (seed : Seed N B k u M H)
    (sd : Surface N B d) (n : ℕ) (kn : k ≤ n) (nm : n ≤ M) :
    h N^6 ≤ readAt M u d H n - readAt M u d H (n-1) := by
  have l : B*(1+W N) ≤ d :=
    (Nat.mul_le_mul_left _ (show 1+W N ≤ D N by have := p.wd; omega)).trans sd.1
  simp only [readAt,score,min_eq_left nm,min_eq_left (show n-1 ≤ M by omega)]
  have e := (p.valid H hm).1
  exact (seed.2 n kn nm).trans (sub_le_sub (e (Nat.add_le_add_left sd.2 _))
    (e (Nat.add_le_add_left l _)))

lemma one_frame {H F : Law} (pure : Pure N B u Q T)
    (hm : H ∈ Q) (seed : Seed N B k u M H)
    (mf : F ∈ Q) (sd : Surface N B d) (good : Good N M B u d F)
    (cl : 32/100 ≤ X (h N) k) (early : ∀ i < k, readAt M u d F i ≤ h N^12)
    (n : ℕ) (kn : k ≤ n) (nm : n ≤ M) :
    let f := readAt M u d F
    let y := readAt M u d (combine N H F (T F))
    let b := f n-f (n-1)
    let w := h N
    (f n+w^3*((X w k * P (f n)-1-w^3)*f n) ≤ y n) ∧
    (b+w^3*((X w n * S (f n)-1-w^3)*b) ≤ y n-y (n-1)) ∧
    y n-f n ≤ w^3*((X w n+w)*g (f n)+w^3-f n-I w (fun i => g (f i)) n) := by
  intro f y b w
  let Y := readAt M u d (T F)
  let A := readAt M u d H
  let G i := g (f i)
  have eq (i : ℕ) : y i = (1-w^3)*f i+w^3*((1-w^4)*Y i+w^4*A i) := rfl
  obtain ⟨lo,up,inc,_⟩ := convert_link p pure mf sd good n nm
  have a : w^6 ≤ A n-A (n-1) := gap_seed p hm seed sd n kn nm
  have nf := view_law p d mf
  have nh := view_law p d hm
  have ny := view_law p d (pure.mem _ mf)
  have hp : 0 < w := p.hp
  have hs : w ≤ 1/10000 := p.hs
  have kp : 0 < k := by
    by_contra! b
    rw [show k=0 by omega] at cl
    norm_num [X] at cl
  have np : 0 < n := by omega
  have fb : f n ∈ Set.Icc (0:ℝ) 1 := nf.2 _
  have fn := sub_nonneg.mpr fb.2
  have fn' : 1-f n ≤ 1 := sub_le_self _ fb.1
  have posg (i) : 0 ≤ G i := (ClockGroups.ge (nf.2 _)).1
  have mono : Monotone G := fun i j ij => gm (nf.1 ij) (nf.2 _).2
  have xn : X w n ≤ 1 := p.mx nm
  have xk : X w k ≤ 1 := p.mx (kn.trans nm)
  have xx : 0 ≤ X w n := xp hp n
  have h11 : w^11 ≤ w^10 := (constants p).2.2.1
  refine ⟨?_,?_,?_⟩
  · rw [eq]
    apply forgive p _ _ _ _ fb.1 (a.trans (sub_le_self _ (nh.2 _).1))
    · have b : P (f n) ≤ 4 := by
        rw [poly]
        unfold Psec
        linarith [pow_le_one₀ fn fn' (n:=2),pow_le_one₀ fn fn' (n:=3)]
      exact (mul_le_of_le_one_left (by unfold P; positivity) xk).trans b
    have pr := (tail_block hp G k n kn 0 (G n)
      (fun i hi => ⟨posg i,mono (mem_Ico.mp hi).2.le⟩)).2
    have start : I w G k ≤ 4*w^12 := by
      have g := sum_le_sum (s:=range k) (g:=fun _ => 4*w^12)
        (f:=G) (fun i hi => (ClockGroups.ge (nf.2 i)).2.trans
          (mul_le_mul_of_nonneg_left (early i (mem_range.mp hi)) (by norm_num)))
      rw [sum_const,card_range,nsmul_eq_mul] at g
      unfold I
      unfold X at xk
      linarith only [mul_le_mul_of_nonneg_left g hp.le,
        mul_le_mul_of_nonneg_right xk (pow_nonneg hp.le 12)]
    have h : 4*w^12 ≤ w^10 := by
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hs 2)
        (pow_nonneg hp.le 10),pow_nonneg hp.le 10]
    change X w n*G n ≤ Y n+I w G n at lo
    have z : G n = f n*P (f n) := relation _
    linarith only [lo,pr,start,h,congrArg (fun v => X w k*v) z]
  · rw [eq,eq]
    have ub : X w n*S (f n) ≤ 4 := by
      have sb : S (f n) ≤ 4 := by unfold S; linarith [pow_le_one₀ fn fn' (n:=3)]
      exact (mul_le_of_le_one_left (by unfold S; positivity) xn).trans sb
    have ab : f (n-1) ≤ f n := nf.1 (Nat.sub_le _ _)
    have lower : S (f n)*b ≤ G n-G (n-1) := by
      have e := sub_nonneg.mpr ab
      have q : 0 ≤ (f n-f (n-1))^2*(6*(1-f n)^2+4*(f n-f (n-1))*(1-f n)+(f n-f (n-1))^2) := by
        positivity
      unfold S b G ClockGroups.g
      linarith only [q]
    have l : X w n*(G n-G (n-1)-w^11) ≤ Y n-Y (n-1) := inc np
    have t : X w n*S (f n)*b ≤ Y n-Y (n-1)+w^10 := by
      linarith only [l,mul_le_mul_of_nonneg_left lower xx,h11,
        mul_le_mul_of_nonneg_right xn (pow_nonneg hp.le 11)]
    have z := forgive p b _ _ _ (sub_nonneg.mpr ab) a ub t
    unfold δ at z
    change b+w^3*((X w n*S (f n)-1-w^3)*b) ≤ (1-w^3)*b+w^3*((1-w^4)*(Y n-Y (n-1))+w^4*(A n-A (n-1))) at z
    unfold b at z ⊢
    linarith only [z]
  · rw [eq]
    have e : (1-w^4)*Y n+w^4*A n + I w G n ≤ (X w n+w)*G n+w^3 := by
      change Y n+I w G n ≤ (X w n+w)*G n+w^11 at up
      have a1 : w^10 ≤ w^4 := (constants p).2.2.2.2.1
      have a2 : w^4 ≤ w^3/10000 := (constants p).2.2.2.2.2
      have a3 : 0 ≤ Y n := (ny.2 _).1
      have a4 : A n ≤ 1 := (nh.2 _).2
      linarith only [up,h11,a1,a2,pow_nonneg hp.le 3,
        mul_nonneg (pow_nonneg hp.le 4) a3,mul_le_mul_of_nonneg_left a4 (pow_nonneg hp.le 4)]
    change _ ≤ w^3*((X w n+w)*G n+w^3-f n-I w G n)
    linarith only [mul_le_mul_of_nonneg_left e (pow_nonneg hp.le 3)]
def daily (N : ℕ) (H : Law) (T : Law → Law) : Law := fun s => avg (m N) (fun j => turn N H T j s)

lemma member (pure : Pure N B u Q T) {H : Law} (hm : H ∈ Q) :
    daily N H T ∈ Q := by
  have mp : 0 < m N := by exact_mod_cast p.time.mp
  have e := p.mix_avg (range (m N)) ⟨0,mem_range.mpr mp⟩ (turn N H T)
    (fun j _ => inQ p pure hm j)
  rw [card_range] at e
  exact e

lemma produces (pure : Pure N B u Q T) {H : Law} (hm : H ∈ Q)
    (seed : Seed N B k u M H) (km : k ≤ M) (sd : Surface N B d)
    (good : ∀ j < m N, Good N M B u d (turn N H T j))
    {a : ℝ} (ap : 32/100 ≤ a) (ac : a ≤ X (h N) k) (ca : X (h N) k < a+h N) :
    profile (h N) a M (readAt M u d (daily N H T)) := by
  let F j := readAt M u d (turn N H T j)
  have step (j) (hj : j < m N) (n) (kn : k ≤ n) (nm : n ≤ M) :=
    one_frame p pure hm seed (inQ p pure hm j) sd (good j hj) (ap.trans ac)
      (fun i hi => earlier p pure hm seed.1 sd j hj.le i hi km) n kn nm
  have succ (j) : turn N H T (j+1) = combine N H (turn N H T j) (T (turn N H T j)) :=
    Function.iterate_succ_apply' _ _ _
  have v : Flow (h N) (m N) k M F := by
    refine ⟨p.time,ap.trans ac,p.mx le_rfl,km,fun j _ => view_law p d (inQ p pure hm j),
      fun j hj n hn => (earlier p pure hm seed.1 sd j hj.le n hn km).trans (constants p).2.1,
      gap_seed p hm seed sd,?_,?_,?_⟩
    · intro j hj n kn nm
      unfold F
      rw [succ]
      exact (step j hj n kn nm).1
    · intro j hj n kn nm b
      unfold F
      rw [succ]
      exact (step j hj n kn nm).2.1
    intro j hj n kn nm
    unfold F
    rw [succ]
    exact (step j hj n kn nm).2.2
  exact v.profile ap ac ca

lemma impossible : False := by
  classical
  obtain ⟨T,pure⟩ := pure_exists p
  apply condorcet_clock_tick_obstruction M (h N) p.hp p.hs p.large
  intro t a endpt last zero total info
  have cuts : Cuts (h N) t M := ⟨p.hp,p.hs,p.large,last,endpt,fun i hi => (info i hi).2⟩
  let ind := ClockGroups.k (h N) t
  have lower (i) (hi : i < 41) : 32/100 ≤ X (h N) (ind i) :=
    (info i hi).2.1.trans (ClockGroups.round cuts hi).1
  have le (i) (hi : i < 41) : ind i ≤ M := (indices cuts hi (belongs cuts hi)).2.2.2
  have pick (i) : ∃ H, i < 41 → H ∈ Q ∧ Seed N B (ind i) u M H := by
    by_cases hi : i < 41
    · obtain ⟨H,q,r⟩ := p.seeds (lower i hi) (le i hi)
      exact ⟨H,fun _ => ⟨q,r⟩⟩
    exact ⟨0,fun b => (hi b).elim⟩
  choose H hh using pick
  let A i := daily N (H i) T
  let L := ∑ i ∈ range 41, a i • A i
  have lm : L ∈ Q := p.cv.sum_mem (fun i hi => (info i (mem_range.mp hi)).1) total
    (fun i hi => member p pure (hh i (mem_range.mp hi)).1)
  let V (j : ℕ) := T^[j] L
  have next (j) : V (j+1) = T (V j) := Function.iterate_succ_apply' T j L
  have vm (j) : V j ∈ Q := by
    induction j with
    | zero => exact lm
    | succ j ih => rw [next]; exact pure.mem _ ih
  let family (i j : ℕ) := if i < 40 then turn N (H i) T j else V j
  have all (i) (hi : i < 41) (j) (_ : j < m N) : family i j ∈ Q := by
    unfold family
    split
    · exact inQ p pure (hh i hi).1 j
    exact vm j
  obtain ⟨d,sd,good⟩ := choose_d p family all
  have mp : 6 ≤ m N := (show 6 ≤ N by have := p.big; omega).trans
    (Nat.le_self_pow (by decide) N)
  have v : Process (h N) M (fun j => readAt M u d (V j)) := by
    refine capped p pure sd (fun j _ => vm j) next ?_
    intro j hj
    simpa only [family,if_neg (show ¬(40:ℕ)<40 by decide)] using good 40 (by decide) j (hj.trans_le mp)
  refine ⟨fun i => readAt M u d (A i),fun j => readAt M u d (V j),?_,?_,v.valid,v.step,v.cap⟩
  · intro i hi
    have hi' : i < 41 := by omega
    refine produces p pure (hh i hi').1 (hh i hi').2 (le i hi') sd ?_ (info i hi').2.1
      (ClockGroups.round cuts hi').1 (ClockGroups.round cuts hi').2
    intro j hj
    simpa only [family,if_pos hi] using good i hi' j hj
  intro n
  change readAt M u d L n = _
  simp only [L,readAt,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
end ClockChain
end
open ClockChain

theorem condorcet_finite_floor_profiles (N M B : ℕ) (u : ℕ → ℕ) (Q : Set (ℕ → ℝ))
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
    False := by
  intro s J act
  have p : Farm N M B u Q :=
    ⟨big,bp,lt,large,wid,sep,ne,cv,valid,fun F hf a c ha hc eq => by
      obtain ⟨Y,hy,p,q,r⟩ := act F hf a c ha hc eq
      exact ⟨Y,hy,p,q,r⟩⟩
  exact impossible p
