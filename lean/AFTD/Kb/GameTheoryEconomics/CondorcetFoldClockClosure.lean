import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRegularFoldEnvelope
import AFTD.Kb.GameTheoryEconomics.CondorcetRegularFoldQuantile
import AFTD.Kb.GameTheoryEconomics.CondorcetLocalTransitionWindow
import AFTD.Kb.GameTheoryEconomics.CondorcetFourSingletonGateExpectation
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# condorcet_fold_clock_closure

Topic: social_choice   Node: 24f8c16d585d

Provenance: helper lemma. OP-4157, IN-2587. An independent-branch test of the four-seat fold certificate in condorcet_four_local_gap. Election problem from https://hexagonmath.org/pdf/2611.00898v1. The continuous common source test in experiment 74389 motivates the finite reduction.

A finite local fold rule with parameter 4998, as in condorcet_four_local_gap and with all cutoffs above nine times the tolerance, forces a family of probability laws on the N+1 equally spaced clocks. One member has survival within 2 divided by the square root of N of the critical value u at p=(N−1−i)/N whenever 2 to the i is at least 2N and 4pu³=1 with u in [0,1]. The family is closed up to error 2/N against all unit Lipschitz tests under a unary clock gate and under a gate on the minimum of four independent members. A gate keeps clock x with probability x and otherwise returns one. The mean of every such independent minimum is at least 5002/10000 minus 1/N.
-/

open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 2500
noncomputable section
namespace FoldLaw

variable {N b r : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
abbrev C (N : ℕ) := Fin (N+1)
def x (i : C N) : ℝ := (i.val:ℝ)/N
def G (g : C N → ℝ) (i : C N) := x i*g i+(1-x i)*g (Fin.last N)
def Lip (g : C N → ℝ) := ∀ i j, |g i - g j| ≤ |x i - x j|
def T (t : Fin N → ℕ) (s : ℕ) : C N :=
  ⟨(univ.filter (fun i => s < t i)).card, Nat.lt_succ_of_le (card_finset_fin_le _)⟩
def mean (f : X → ℝ) := (∑ i, f i) / Fintype.card X
def law (Y : X → C N) (i : C N) := mean fun u => if i = Y u then 1 else 0
def E (μ g : C N → ℝ) := ∑ i, μ i * g i

lemma law_mean (Y : X → C N) (g : C N → ℝ) :
    E (law Y) g = mean (fun u => g (Y u)) := by
  unfold E law mean
  simp only [div_mul_eq_mul_div,←sum_div,sum_mul]
  rw [Finset.sum_comm]
  simp

lemma norm [Nonempty X] (Y : X → C N) :
    (∀ i, 0 ≤ law Y i) ∧ ∑ i, law Y i = 1 := by
  constructor
  · intro i
    unfold law mean
    exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)
  have h := law_mean Y (fun _ => 1)
  simpa [E,mean,div_self (show (Fintype.card X:ℝ) ≠ 0 by positivity)] using h

lemma mean_prod (f : X × Y → ℝ) :
    mean f = mean fun i : X => mean fun j : Y => f (i,j) := by
  simp only [mean,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,←sum_div,div_div]
  rw [mul_comm (Fintype.card X:ℝ)]

lemma mean_const [Nonempty X] (a : ℝ) : mean (fun _ : X => a) = a := by
  simp [mean,mul_div_cancel_left₀ _ (show (Fintype.card X:ℝ) ≠ 0 by positivity)]

lemma mean_equiv (e : X ≃ Y) (f : X → ℝ) (g : Y → ℝ) (h : ∀ a, f a = g (e a)) :
    mean f = mean g := by
  unfold mean
  rw [Fintype.card_congr e,Fintype.sum_equiv e f g h]

lemma mean_ind (P : X → Prop) [DecidablePred P] :
    mean (fun i => if P i then 1 else 0) =
      ((univ.filter P).card:ℝ)/Fintype.card X := by
  simp [mean]

lemma time_mono (t : Fin N → ℕ) : Antitone (T t) := by
  intro i j h
  exact Finset.card_le_card (s:=univ.filter fun k => j < t k)
    (t:=univ.filter fun k => i < t k)
    (fun k hk => mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt h (mem_filter.mp hk).2⟩)

lemma near (t : Fin N → ℕ) (sep : ∀ i j, i < j → 2*t i < t j)
    (first : ∀ i, 9*b < t i) (m y : ℕ) (a : m ≤ y) (d : y ≤ m+9*b) :
    |x (T t y) - x (T t m)| ≤ 1/(N:ℝ) := by
  let A := univ.filter fun i => m < t i
  let B := univ.filter fun i => y < t i
  have sub : B ⊆ A := fun i hi => mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt a (mem_filter.mp hi).2⟩
  have band (i) (hi : i ∈ A \ B) : m < t i ∧ t i ≤ y := by
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
    exact ⟨(mem_filter.mp ha).2, le_of_not_gt fun h => hb (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  have small : (A \ B).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have li := band i hi
    have lj := band j hj
    rcases lt_trichotomy i j with h|h|h
    · have := sep i j h
      have := first i
      omega
    · exact h
    · have := sep j i h
      have := first j
      omega
  rw [card_sdiff_of_subset sub] at small
  have sl : (A.card:ℝ) ≤ B.card+1 := by exact_mod_cast (show A.card ≤ B.card+1 by omega)
  have ge : (B.card:ℝ) ≤ A.card := by exact_mod_cast card_le_card sub
  change |(B.card:ℝ)/N-A.card/N| ≤ 1/(N:ℝ)
  rw [←sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ N from Nat.cast_nonneg N)]
  exact div_le_div_of_nonneg_right (abs_le.mpr (by constructor <;> linarith)) (Nat.cast_nonneg N)

lemma step {X : Type} [Fintype X] [DecidableEq X] [Nonempty (X → Fin N)]
    (hn : 0 < N) (hb : 0 < b) (t : Fin N → ℕ)
    (top : ∀ i, t i + 2*b ≤ 4*b*b)
    (sep : ∀ i j, i < j → 2*t i < t j) (first : ∀ i, 9*b < t i)
    (o : X) (M R : (X → Fin N) → ℕ) (free : ∀ u i, M (Function.update u o i) = M u)
    (ap : ∀ u, let z := min (M u) (2*t (u o)-M u)
               Nat.dist (R u) (min (4*b*b) (z+8*b-z/b)) ≤ b)
    (j : ℕ) (hj : 9*b < j) (small : ∀ i, j ≤ t i)
    (gap : 10000 * (univ.filter (fun u => R u < j)).card ≤
      4998 * Fintype.card (X → Fin N) + 10000 * (univ.filter (fun u => M u+9*b < j)).card) :
    5002/10000-1/(N:ℝ) ≤ mean (fun u => x (T t (M u))) ∧
    ∀ g, Lip g → |mean (fun u => g (T t (R u))) - mean (fun u => G g (T t (M u)))| ≤ 2/(N:ℝ) := by
  let V := X → Fin N
  let K := Fintype.card V
  have nk : (0:ℝ) < K := by exact_mod_cast (Fintype.card_pos (α:=V))
  have nn : (0:ℝ) < N := by exact_mod_cast hn
  let W (u : V) := t (u o) ≤ M u ∧ M u ≤ 2*t (u o)
  let P (u : V) := M u < t (u o)
  let : DecidablePred W := fun u => inferInstanceAs (Decidable (_ ∧ _))
  let : DecidablePred P := fun u => Nat.decLt _ _
  have rare : N * (univ.filter W).card ≤ K := condorcet_local_transition_window o t sep M free
  have rare' : ((univ.filter W).card:ℝ) ≤ K * (1/(N:ℝ)) := by
    have h : (N:ℝ) * (univ.filter W).card ≤ K := by exact_mod_cast rare
    rw [←mul_div_assoc,mul_one,le_div_iff₀ nn,mul_comm]
    exact h
  have test (a d : V → ℝ) (fa : ∀ u i, a (Function.update u o i) = a u)
      (fd : ∀ u i, d (Function.update u o i) = d u) :
      (∑ u, if P u then a u else d u) =
      ∑ u, (x (T t (M u)) * a u + (1-x (T t (M u))) * d u) := by
    let S (u : V) := univ.filter fun i => M u < t i
    have h := FoldQuery.reset o (fun u : V => if P u then a u else d u)
    have key (u : V) : (∑ i, if P (Function.update u o i) then a (Function.update u o i)
          else d (Function.update u o i)) =
        (N:ℝ) * (x (T t (M u)) * a u + (1-x (T t (M u))) * d u) := by
      have iff (i) : P (Function.update u o i) ↔ i ∈ S u := by
        simp [P,S,free]
      simp_rw [iff,fa,fd]
      rw [FoldQuery.two]
      change _ = (N:ℝ) * ((S u).card/N * a u + (1-(S u).card/N) * d u)
      field_simp
    apply mul_left_cancel₀ nn.ne'
    rw [←h,mul_sum]
    exact sum_congr rfl (fun u _ => key u)
  have facts (u : V) : R u ≤ M u+9*b ∧ (P u → M u < R u) ∧
      (¬ P u → ¬ W u → R u ≤ 9*b) := by
    have h := ap u
    have ht := top (u o)
    dsimp only [Nat.dist] at h
    have ub : min (4*b*b) (min (M u) (2*t (u o)-M u)+8*b-min (M u) (2*t (u o)-M u)/b)
        ≤ M u+8*b :=
      (min_le_right _ _).trans ((Nat.sub_le _ _).trans (Nat.add_le_add_right (min_le_left _ _) _))
    refine ⟨by omega,?_,?_⟩
    · intro hm
      unfold P at hm
      have dm : M u / b ≤ 4*b := Nat.div_le_of_le_mul (by rw [mul_comm b (4*b)]; omega)
      rw [show min (M u) (2*t (u o)-M u) = M u by omega] at h
      omega
    · intro hm hw
      unfold P at hm
      unfold W at hw
      rw [show min (M u) (2*t (u o)-M u) = 0 by omega,Nat.zero_div] at h
      omega
  constructor
  · have hp := test (fun _ => 1) (fun _ => 0) (by intros; rfl) (by intros; rfl)
    simp only [←sum_filter,sum_const,nsmul_eq_mul,mul_one,mul_zero,add_zero] at hp
    have pt (u : V) : (if M u+9*b < j then 1 else 0) + 1 ≤
        (if R u < j then 1 else 0) + (if P u then 1 else 0) + (if W u then 1 else 0) := by
      obtain ⟨l,_,off⟩ := facts u
      have fj : M u+9*b < j → P u := fun h =>
        lt_of_lt_of_le (by omega : M u < j) (small _)
      split_ifs <;> omega
    have hs := sum_le_sum (s:=univ) fun u _ => pt u
    simp only [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_one,card_univ] at hs
    let A := (univ.filter fun u : V => R u < j).card
    let B := (univ.filter fun u : V => M u+9*b < j).card
    have l : (B:ℝ)+K ≤ (A:ℝ)+(univ.filter P).card+(univ.filter W).card := by exact_mod_cast hs
    have g : 10000 * (A:ℝ) ≤ 4998 * K + 10000 * (B:ℝ) := by exact_mod_cast gap
    unfold mean
    rw [←hp]
    exact (le_div_iff₀ nk).mpr (by linarith only [l,g,rare'])
  · intro g hg
    let F (u : V) := if P u then g (T t (M u)) else g (Fin.last N)
    have hf : (∑ u, F u) = ∑ u, G g (T t (M u)) :=
      test (fun u => g (T t (M u))) (fun _ => g (Fin.last N))
        (by intros; simp only [free]) (by intros; rfl)
    have pt (u : V) : |g (T t (R u)) - F u| ≤ 1/(N:ℝ) + (if W u then 1 else 0) := by
      obtain ⟨l,pass,off⟩ := facts u
      unfold F
      by_cases hp : P u
      · rw [if_pos hp]
        exact (hg _ _).trans ((near t sep first _ _ (pass hp).le l).trans
          (le_add_of_nonneg_right (by split <;> norm_num)))
      rw [if_neg hp]
      by_cases hw : W u
      · rw [if_pos hw]
        refine (hg _ _).trans ?_
        have u1 : (T t (R u)).val ≤ N := Nat.le_of_lt_succ (Fin.isLt _)
        have ux : x (T t (R u)) ≤ 1 := (div_le_iff₀ nn).mpr (by rw [one_mul]; exact_mod_cast u1)
        have lx : 0 ≤ x (T t (R u)) := by unfold x; positivity
        rw [show x (Fin.last N) = 1 from div_self nn.ne',abs_le]
        constructor <;> linarith [show (0:ℝ) ≤ 1/N by positivity]
      · have eq : T t (R u) = Fin.last N := by
          have f : univ.filter (fun i => R u < t i) = univ :=
            filter_true_of_mem (fun i _ => lt_of_le_of_lt (off hp hw) (first i))
          apply Fin.ext
          simp [T,f]
        rw [eq,sub_self,abs_zero,if_neg hw]
        positivity
    unfold mean
    rw [←hf,←sub_div,abs_div,abs_of_pos nk,div_le_iff₀ nk,←sum_sub_distrib]
    have hs := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=univ) fun u _ => pt u)
    simp only [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_one,card_univ] at hs
    refine hs.trans ?_
    change (K:ℝ)*(1/N) + (univ.filter W).card ≤ 2/(N:ℝ) * K
    calc
      _ ≤ (K:ℝ)*(1/N) + K*(1/N) := add_le_add le_rfl rare'
      _ = _ := by ring

abbrev Path := List (Fin 4)
structure Tree (r : ℕ) where
  L : Type
  inst : Fintype L
  c : Path → L
  d : L → ℕ
  depth : ∀ p : Path, p.length ≤ r+1 → d (c p) = p.length
  stable : ∀ p w : Path, p.length ≤ r → w.length ≤ r → c p = c w → ∀ i, c (p ++ [i]) = c (w ++ [i])
attribute [instance] Tree.inst

open Classical in
def R (f : (Path → Fin N) → ℕ) (D : Tree r) (u : D.L → Fin N) := f fun p => u (D.c p)
open Classical in
def M (f : (Path → Fin N) → ℕ) (D : Tree r) (u : D.L → Fin N) :=
  univ.sup fun i : Fin 4 => f (fun p => u (D.c (i::p)))
open Classical in
def dist (t : Fin N → ℕ) (f : (Path → Fin N) → ℕ) (D : Tree r) :=
  law fun u => T t (R f D u)

lemma source (D : Tree r) (W : Finset D.L) (hne : W.Nonempty) :
    ∃ z ∈ W, ∀ p : Path, p.length ≤ r → D.c p ∈ W → ∀ i, D.c (p ++ [i]) ≠ z := by
  obtain ⟨z,mem,least⟩ := W.exists_min_image D.d hne
  refine ⟨z,mem,?_⟩
  intro p hp h i he
  have l := least _ h
  rw [←he,D.depth _ (by simp; omega),D.depth _ (by omega),List.length_append] at l
  simp at l

lemma free (f : (Path → Fin N) → ℕ)
    (loc : ∀ u v, (∀ p : Path, p.length ≤ r → u p = v p) → f u = f v)
    (D : Tree r) [DecidableEq D.L] (u : D.L → Fin N) (i : Fin N) :
    M f D (Function.update u (D.c []) i) = M f D u := by
  apply congrArg (fun g : Fin 4 → ℕ => univ.sup g)
  funext k
  apply loc
  intro p hp
  apply Function.update_of_ne
  intro h
  have e := congrArg D.d h
  rw [D.depth _ (by simpa using hp),D.depth _ (by simp)] at e
  simp at e

def unary (D : Tree r) : Tree r where
  L := Option D.L
  inst := inferInstance
  c p := match p with
    | [] => none
    | _::q => some (D.c q)
  d z := match z with
    | none => 0
    | some v => D.d v + 1
  depth := by
    rintro (_|⟨i,p⟩) hp
    · rfl
    · simpa using congrArg Nat.succ (D.depth p (by simp at hp; omega))
  stable := by
    rintro (_|⟨i,p⟩) (_|⟨j,q⟩) hp hq he k <;> simp at hp hq he ⊢
    exact D.stable p q (by omega) (by omega) he k

def join (D : Fin 4 → Tree r) : Tree r where
  L := Option (Σ i, (D i).L)
  inst := inferInstance
  c p := match p with
    | [] => none
    | i::q => some ⟨i,(D i).c q⟩
  d z := match z with
    | none => 0
    | some ⟨i,v⟩ => (D i).d v + 1
  depth := by
    rintro (_|⟨i,p⟩) hp
    · rfl
    · simpa using congrArg Nat.succ ((D i).depth p (by simp at hp; omega))
  stable := by
    rintro (_|⟨i,p⟩) (_|⟨j,q⟩) hp hq he k <;> simp at hp hq he ⊢
    obtain ⟨rfl,h⟩ := he
    exact ⟨rfl,heq_of_eq ((D i).stable p q (by omega) (by omega) (eq_of_heq h) k)⟩

lemma regular (r : ℕ) : ∃ D : Tree r,
    ∀ p q : Path, p.length ≤ r+1 → q.length ≤ r+1 → D.c p = D.c q → p = q := by
  classical
  have words : ∀ d : ℕ, ∃ W : Finset Path, ∀ p : Path, p ∈ W ↔ p.length ≤ d := by
    intro d
    induction d with
    | zero => exact ⟨{[]},fun p => by simp⟩
    | succ d ih =>
      obtain ⟨W,hw⟩ := ih
      refine ⟨insert [] (univ.biUnion (fun i : Fin 4 => W.image (List.cons i))),?_⟩
      rintro (_|⟨i,p⟩)
      · simp
      simp [hw]
  obtain ⟨W,hW⟩ := words (r+1)
  let c (p : Path) : W := if h : p ∈ W then ⟨p,h⟩ else ⟨[],(hW _).mpr (by simp)⟩
  have val (p : Path) (hp : p.length ≤ r+1) : (c p).val = p := by simp [c,(hW p).mpr hp]
  have inj (p q : Path) (hp : p.length ≤ r+1) (hq : q.length ≤ r+1) (e : c p = c q) :
      p = q := by rw [←val p hp,e,val q hq]
  refine ⟨⟨W,inferInstance,c,fun z => z.val.length,?_,?_⟩,inj⟩
  · exact fun p hp => congrArg List.length (val p hp)
  · intro p q hp hq e i
    rw [inj p q (by omega) (by omega) e]

def singleEquiv (X : Type) (N : ℕ) : (Option X → Fin N) ≃ Fin N × (X → Fin N) where
  toFun u := (u none, fun i => u (some i))
  invFun v := fun | none => v.1 | some x => v.2 x
  left_inv u := by funext i; cases i <;> rfl
  right_inv v := rfl

def splitEquiv (A : Fin 4 → Type) (N : ℕ) :
    (Option (Σ i, A i) → Fin N) ≃ Fin N × (A 0 → Fin N) × (A 1 → Fin N) ×
        (A 2 → Fin N) × (A 3 → Fin N) where
  toFun u := (u none,fun x => u (some ⟨0,x⟩),fun x => u (some ⟨1,x⟩),
    fun x => u (some ⟨2,x⟩),fun x => u (some ⟨3,x⟩))
  invFun v :=
    let d : ∀ i : Fin 4, A i → Fin N := by
      refine Fin.cases v.2.1 ?_
      refine Fin.cases v.2.2.1 ?_
      refine Fin.cases v.2.2.2.1 ?_
      exact Fin.cases v.2.2.2.2 (fun i => i.elim0)
    fun | none => v.1 | some ⟨i,x⟩ => d i x
  left_inv u := by
    funext z
    rcases z with _|⟨i,x⟩
    · rfl
    fin_cases i <;> rfl
  right_inv v := by rfl

lemma four_min (t : Fin N → ℕ) (v : Fin 4 → ℕ) :
    T t (univ.sup v) = min (min (T t (v 0)) (T t (v 1))) (min (T t (v 2)) (T t (v 3))) := by
  have upper (i : Fin 4) : T t (univ.sup v) ≤ T t (v i) :=
    time_mono t (le_sup (mem_univ i))
  refine le_antisymm (le_min (le_min (upper _) (upper _)) (le_min (upper _) (upper _))) ?_
  obtain ⟨i,_,hi⟩ := univ.exists_mem_eq_sup (univ_nonempty (α:=Fin 4)) v
  rw [hi]
  fin_cases i <;> simp only [Fin.zero_eta,Fin.reduceFinMk] <;> simp

def four (μ : Fin 4 → C N → ℝ) (g : C N → ℝ) :=
  E (μ 0) fun i => E (μ 1) fun j => E (μ 2) fun k => E (μ 3) fun l =>
    g (min (min i j) (min k l))

open Classical in
lemma unary_mean (hn : 0 < N) (t : Fin N → ℕ) (f : (Path → Fin N) → ℕ)
    (D : Tree r) (g : C N → ℝ) :
    mean (fun u => g (T t (M f (unary D) u))) = E (dist t f D) g := by
  let : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  have h : mean (fun u => g (T t (M f (unary D) u))) =
      mean (fun v : Fin N × (D.L → Fin N) => g (T t (R f D v.2))) := by
    refine mean_equiv (X:= (unary D).L → Fin N) (singleEquiv D.L N) _ _ ?_
    intro u
    apply congrArg g
    rw [M,four_min]
    simp only [unary,min_self]
    rfl
  simp only [h,mean_prod,mean_const,dist,law_mean]

open Classical in
lemma join_mean (hn : 0 < N) (t : Fin N → ℕ) (f : (Path → Fin N) → ℕ)
    (D : Fin 4 → Tree r) (g : C N → ℝ) :
    mean (fun u => g (T t (M f (join D) u))) = four (fun i => dist t f (D i)) g := by
  let : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  let V (i) := (D i).L → Fin N
  have h : mean (fun u => g (T t (M f (join D) u))) =
      mean (fun v : Fin N × V 0 × V 1 × V 2 × V 3 =>
        g (min (min (T t (R f (D 0) v.2.1)) (T t (R f (D 1) v.2.2.1)))
          (min (T t (R f (D 2) v.2.2.2.1)) (T t (R f (D 3) v.2.2.2.2))))) := by
    refine mean_equiv (X:= (join D).L → Fin N) (splitEquiv (fun i => (D i).L) N) _ _ ?_
    intro u
    apply congrArg g
    rw [M,four_min]
    rfl
  simp only [h,mean_prod,mean_const]
  unfold four dist
  simp only [law_mean]
  rfl

lemma cutoff (hn : 0 < N) (t : Fin N → ℕ) (sep : ∀ i j, i < j → 2*t i < t j) (i : Fin N) :
    x (T t (t i)) = ((N-1-i.val : ℕ) : ℝ)/N ∧
    ∀ s, x (T t (t i)) < x (T t s) ↔ s < t i := by
  have strict : StrictMono t := fun i j hij => by have := sep i j hij; omega
  have e : univ.filter (fun a => t i < t a) = Ioi i := by
    ext a
    simp [strict.lt_iff_lt]
  refine ⟨by simp [x,T,e,Fin.card_Ioi],?_⟩
  intro s
  have nn : (0:ℝ) < N := by exact_mod_cast hn
  unfold x
  rw [div_lt_div_iff_of_pos_right nn,Nat.cast_lt]
  constructor
  · intro h
    exact lt_of_not_ge (fun a => (not_le.mpr h) (time_mono t a))
  intro hs
  refine card_lt_card (s:=univ.filter fun a => t i < t a) (t:=univ.filter fun a => s < t a) ⟨fun a ha => mem_filter.mpr ⟨mem_univ _,hs.trans (mem_filter.mp ha).2⟩,?_⟩
  intro h
  exact lt_irrefl _ (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ i,hs⟩))).2

open Classical in
lemma quantile (hn : 0 < N) (hb : 0 < b)
    (t : Fin N → ℕ) (top : ∀ i, t i + 2*b ≤ 4*b*b)
    (sep : ∀ i j, i < j → 2*t i < t j) (first : ∀ i, 9*b < t i)
    (f : (Path → Fin N) → ℕ)
    (loc : ∀ u v, (∀ p : Path, p.length ≤ r → u p = v p) → f u = f v)
    (approx : ∀ u, let m := Finset.univ.sup fun i : Fin 4 => f (fun p => u (i :: p))
                    let z := min m (2*t (u []) - m)
                    Nat.dist (f u) (min (4*b*b) (z + 8*b - z/b)) ≤ b)
    (D : Tree r)
    (inj : ∀ p q : Path, p.length ≤ r+1 → q.length ≤ r+1 → D.c p = D.c q → p = q)
    (i : Fin N) (hi : 2*N ≤ 2^i.val) :
    let p := ((N-1-i.val : ℕ) : ℝ) / N
    ∀ u : ℝ, 0 ≤ u → u ≤ 1 → 4*p*u^3 = 1 →
      (E (dist t f D) (fun a => if p < x a then 1 else 0) - u)^2 ≤ 4/(N:ℝ) := by
  intro p u hu hu' crit
  let : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  let V := D.L → Fin N
  let A (s) := univ.filter fun v : V => R f D v < s
  let H (s) := ((A s).card:ℝ) / Fintype.card V
  have pos : (0:ℝ) < Fintype.card V := by positivity
  have mono : Monotone H := by
    intro s z h
    apply div_le_div_of_nonneg_right _ pos.le
    exact Nat.cast_le.mpr (card_le_card fun a ha =>
      mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp ha).2 h⟩)
  have lo (s) : 0 ≤ H s := by unfold H; positivity
  have up (s) : H s ≤ 1 := by
    apply (div_le_iff₀ pos).mpr
    rw [one_mul]
    exact Nat.cast_le.mpr (card_le_univ _)
  have grow (j : ℕ) (hj : j < N) : 2^j*(9*b) ≤ t ⟨j,hj⟩ := by
    induction j with
    | zero => simpa using (first ⟨0,hj⟩).le
    | succ j ih =>
      have a := ih (by omega)
      have c := sep ⟨j,by omega⟩ ⟨j+1,hj⟩ (by simp)
      rw [pow_succ,mul_comm (2^j),mul_assoc]
      omega
  have hs : 2*(N*(9*b)) ≤ t i := by
    rw [←mul_assoc]
    exact (Nat.mul_le_mul_right _ hi).trans (grow i.val i.isLt)
  obtain ⟨eq,iff⟩ := cutoff hn t sep i
  change x (T t (t i)) = p at eq
  rw [←eq] at crit ⊢
  unfold dist
  rw [law_mean]
  simp_rw [iff]
  rw [mean_ind]
  exact condorcet_regular_fold_quantile hn (show 0 < 9*b by omega) t sep H mono lo up
    (t i) hs u hu hu' crit (fun s h => condorcet_regular_fold_envelope hn hb t top sep f loc
      approx D.c inj s h u hu hu')

end FoldLaw
end
open FoldLaw

theorem condorcet_fold_clock_closure
    {N b r : ℕ} (hN : 10000 ≤ N) (hb : 0 < b)
    (t : Fin N → ℕ) (top : ∀ i, t i + 2*b ≤ 4*b*b)
    (sep : ∀ i j, i < j → 2*t i < t j) (first : ∀ i, 9*b < t i)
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
    let C := Fin (N+1)
    let x := fun i : C => (i.val : ℝ) / N
    let E := fun μ g : C → ℝ => ∑ i, μ i * g i
    let G := fun g : C → ℝ => fun i : C => x i * g i + (1-x i)*g (Fin.last N)
    let Lip := fun g : C → ℝ => ∀ i j, |g i - g j| ≤ |x i - x j|
    let four := fun (μ : Fin 4 → C → ℝ) (g : C → ℝ) =>
      E (μ 0) fun i => E (μ 1) fun j => E (μ 2) fun k => E (μ 3) fun l =>
        g (min (min i j) (min k l))
    ∃ A : Set (C → ℝ),
      (∀ μ ∈ A, (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1) ∧
      (∃ μ ∈ A, ∀ i : Fin N, 2*N ≤ 2^i.val →
        let p := ((N-1-i.val : ℕ) : ℝ) / N
        ∀ u : ℝ, 0 ≤ u → u ≤ 1 → 4*p*u^3 = 1 →
          (E μ (fun a => if p < x a then 1 else 0) - u)^2 ≤ 4/(N:ℝ)) ∧
      (∀ μ ∈ A, ∃ ν ∈ A, ∀ g, Lip g → |E ν g - E μ (G g)| ≤ 2/(N:ℝ)) ∧
      (∀ μ : Fin 4 → C → ℝ, (∀ i, μ i ∈ A) →
        5002/10000 - 1/(N:ℝ) ≤ four μ x ∧
        ∃ ν ∈ A, ∀ g, Lip g → |E ν g - four μ (G g)| ≤ 2/(N:ℝ)) := by
  classical
  intro C' x' E' G' Lip' four'
  have hn : 0 < N := by omega
  let : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  have step' (D : Tree r) :
      5002/10000 - 1/(N:ℝ) ≤ mean (fun u => x (T t (M f D u))) ∧
      ∀ g, Lip g → |E (FoldLaw.dist t f D) g - mean (fun u => G g (T t (M f D u)))| ≤ 2/(N:ℝ) := by
    obtain ⟨j,hj,small,gap'⟩ := gap D.L D.c D.stable (fun W h _ => source D W h)
    unfold FoldLaw.dist
    simp_rw [law_mean]
    exact FoldLaw.step hn hb t top sep first (D.c []) (M f D) (R f D) (free f loc D)
      (fun u => approx (fun p => u (D.c p))) j hj small gap'
  refine ⟨Set.range (FoldLaw.dist t f (r:=r)),?_,?_,?_,?_⟩
  · rintro _ ⟨D,rfl⟩
    exact FoldLaw.norm _
  · obtain ⟨D,inj⟩ := regular r
    exact ⟨_,⟨D,rfl⟩,fun i hi => quantile hn hb t top sep first f loc approx D inj i hi⟩
  · rintro _ ⟨D,rfl⟩
    refine ⟨_,⟨unary D,rfl⟩,?_⟩
    intro g hg
    have h := (step' (unary D)).2 g hg
    rw [unary_mean hn] at h
    exact h
  · intro μ hμ
    choose D hd using hμ
    have e : (fun i => FoldLaw.dist t f (D i)) = μ := funext hd
    have a := (step' (FoldLaw.join D)).1
    rw [join_mean hn,e] at a
    refine ⟨a,_,⟨FoldLaw.join D,rfl⟩,?_⟩
    intro g hg
    have h := (step' (FoldLaw.join D)).2 g hg
    rw [join_mean hn,e] at h
    exact h
