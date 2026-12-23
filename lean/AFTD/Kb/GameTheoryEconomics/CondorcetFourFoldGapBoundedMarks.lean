import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockUniformObstruction
import AFTD.Kb.GameTheoryEconomics.CondorcetClockConvexExtension
import AFTD.Kb.GameTheoryEconomics.CondorcetFoldClockClosure
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFloorForcing
import AFTD.Kb.GameTheoryEconomics.CondorcetSeededClockSaturation
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.V

/-!
# condorcet_four_fold_gap_bounded_marks

Topic: social_choice   Node: 7ef00fe2d8d8

Provenance: helper lemma. OP-4157, IN-2587. Obstruction to the particular fold certificate for the election problem in https://hexagonmath.org/pdf/2611.00898v1. The mixture in 74479 and the cumulative arithmetic in 74506 are described in state/campaigns/condorcet_four_tools/floor_laws.md.

There exists a finite upper bound on the number of marks N in any local four-branch folded score certificate with gap parameter 4998 and N at least 10000. The bound is independent of the score tolerance, cutoff array and locality radius. This leaves certificates with bounded N and the election question open.
-/

open Set Filter FoldLaw ClockConvex
set_option maxHeartbeats 3900000
set_option maxRecDepth 2600
noncomputable section
namespace ClockTransfer
variable {N : ℕ} {μ ν : V N}

def ind (t : ℝ) (i : C N) : ℝ := if x i ≤ t then 1 else 0
def cdf (μ : V N) (t : ℝ) := E μ (ind t)

structure Avg (L : Exp N) : Prop where
  mono : Monotone L
  mix : ∀ a b : ℝ, ∀ f g : V N, L (fun i => a*f i+b*g i) = a*L f+b*L g
  const : ∀ a : ℝ, L (fun _ => a) = a

lemma xp (i : C N) : 0 ≤ x i := by unfold x; positivity
lemma xu (i : C N) (hn : 0 < N) : x i ≤ 1 := by
  have nn : (0:ℝ) < N := by exact_mod_cast hn
  unfold x
  rw [div_le_iff₀ nn,one_mul]
  exact_mod_cast Nat.le_of_lt_succ i.isLt
lemma xm (i j : C N) : x (min i j) = min (x i) (x j) := by
  have h : Monotone (@x N) := fun i j ij =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr ij) (Nat.cast_nonneg N)
  exact h.map_min

lemma avg (h : prob μ) : Avg (E μ) := by
  refine ⟨?_,funlin μ,?_⟩
  · intro f g l
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (l i) (h.1 i)
  intro a
  simp only [E,←Finset.sum_mul,h.2,one_mul]

lemma Law (h : prob μ) : ClockWeak.Law (cdf μ) := by
  have a := avg h
  constructor
  · intro v hv w hw l
    exact a.mono (show ind v ≤ ind w by
      intro i
      unfold ind
      split_ifs <;> linarith)
  intro t ht
  have l : (fun _ => (0:ℝ)) ≤ (ind t : V N) := by intro i; unfold ind; split <;> norm_num
  have u : (ind t : V N) ≤ (fun _ => (1:ℝ)) := by intro i; unfold ind; split <;> norm_num
  exact ⟨(a.const 0).symm.trans_le (a.mono l),(a.mono u).trans_eq (a.const 1)⟩

lemma bind (h : prob μ) (F : C N → Exp N) (a : ∀ i, Avg (F i)) :
    Avg (fun g => E μ (fun i => F i g)) := by
  have e := avg h
  refine ⟨fun f g l => e.mono (fun i => (a i).mono l),?_,?_⟩
  · intro x y f g
    simp only [fun i => (a i).mix x y f g,funlin]
  intro x
  simp only [fun i => (a i).const x,e.const]

lemma joint (h : prob μ) : Avg (at4 μ μ μ μ) := by
  unfold at4
  apply bind h
  intro i
  apply bind h
  intro j
  apply bind h
  intro k
  apply bind h
  intro l
  exact ⟨fun f g e => e _,fun _ _ _ _ => rfl,fun _ => rfl⟩

lemma Avg.sub {L : Exp N} (a : Avg L) (f g : V N) :
    L (fun i => f i - g i) = L f - L g := by
  simpa only [one_mul,neg_one_mul,← sub_eq_add_neg] using a.mix 1 (-1) f g

lemma Avg.mul {L : Exp N} (a : Avg L) (u : ℝ) (f : V N) :
    L (fun i => u * f i) = u * L f := by
  simpa only [zero_mul,add_zero] using a.mix u 0 f f

lemma four_ind (h : prob μ) (t : ℝ) :
    at4 μ μ μ μ (ind t) = 1-(1-cdf μ t)^4 := by
  let J (i : C N) := 1-ind t i
  have eq (i j k l : C N) :
      1-ind t (min (min i j) (min k l)) = J i*(J j*(J k*J l)) := by
    simp only [J,ind,xm,min_le_iff]
    by_cases m : x i ≤ t
    · simp [m]
    by_cases n : x j ≤ t
    · simp [m,n]
    by_cases p : x k ≤ t
    · simp [m,n,p]
    by_cases q : x l ≤ t <;> simp [m,n,p,q]
  have a := avg h
  have b := joint h
  have comp : E μ J = 1-cdf μ t := by
    unfold J cdf
    rw [a.sub (fun _ => 1) (ind t),a.const]
  have e : 1-at4 μ μ μ μ (ind t) = at4 μ μ μ μ (fun i => 1-ind t i) :=
    by rw [b.sub (fun _ => 1) (ind t),b.const]
  have mul (v : V N) (r : ℝ) : E μ (fun i => v i*r) = E μ v*r := by
    simp only [E,← mul_assoc,←Finset.sum_mul]
  unfold at4 at e
  simp only [eq,mul,a.mul,comp] at e
  unfold at4
  linarith only [e]

def value {N : ℕ} (L : Exp N) (t : ℝ) := L (fun i => x i*ind t i)

lemma gate {L : Exp N} (a : Avg L) :
    ClockWeak.Gate (fun t => L (ind t)) (value L) := by
  constructor
  · intro t ht
    unfold value
    constructor
    · rw [←a.const 0]
      apply a.mono
      intro i
      dsimp [ind]
      split <;> simp [xp]
    rw [←a.mul]
    apply a.mono
    intro i
    dsimp [ind]
    split <;> simp [*]
  intro t ht u hu le
  unfold value
  rw [←a.sub (ind u) (ind t),←a.sub (fun i => x i*ind u i) (fun i => x i*ind t i),
    ←a.mul,←a.mul]
  constructor <;> apply a.mono <;> intro i <;> dsimp only [ind] <;>
    split_ifs <;> linarith

lemma loss {L : Exp N} (a : Avg L) (hn : 0 < N)
    (ok : 5002/10000-1/(N:ℝ) ≤ L x) (t : ℝ) (ht : t ∈ ClockWeak.unit) :
    t*L (ind t) - value L t ≤ 4998/10000+1/(N:ℝ) := by
  have h : t*L (ind t) - value L t ≤ 1-L x := by
    unfold value
    rw [←a.mul,←a.sub,←a.const 1,←a.sub]
    apply a.mono
    intro i
    dsimp only [ind]
    split <;> linarith [ht.2,xu i hn]
  linarith

lemma ramp {L : Exp N} (a : Avg L) (b : prob ν) (hn : 0 < N)
    (h : ∀ g, Lip g → |E ν g - L (G g)| ≤ 2/(N:ℝ))
    {e : ℝ} (he : 0 < e) (margin : 2/(N:ℝ) ≤ e^2) :
    ClockWeak.Near e (value L) (cdf ν) := by
  intro t ht u hu tu
  have nn : (0:ℝ) < N := by exact_mod_cast hn
  let g (i : C N) := min e (max 0 (u-x i))
  have lip : Lip g := by
    intro i j
    have one (v w : ℝ) (l : v ≤ w) :
        0 ≤ min e (max 0 (u-v))-min e (max 0 (u-w)) ∧
        min e (max 0 (u-v))-min e (max 0 (u-w)) ≤ w-v := by
      simp only [min_def,max_def]
      split_ifs <;> constructor <;> linarith
    unfold g
    rcases le_total (x i) (x j) with r|r
    · rw [abs_of_nonpos (show x i-x j ≤ 0 from sub_nonpos.mpr r),abs_le]
      constructor <;> linarith only [one _ _ r,r]
    rw [abs_of_nonneg (show 0 ≤ x i-x j from sub_nonneg.mpr r),abs_le]
    constructor <;> linarith only [one _ _ r,r]
  have zero : g (Fin.last N) = 0 := by
    unfold g
    rw [show x (Fin.last N) = 1 from div_self nn.ne',max_eq_left (sub_nonpos.mpr hu.2.le),
      min_eq_right he.le]
  have gx (i) : G g i = x i*g i := by simp [G,zero]
  have lower (i) : e * ind t i ≤ g i := by
    unfold g ind
    split
    next l => rw [mul_one]; exact le_min le_rfl (le_max_of_le_right (by linarith))
    next => rw [mul_zero]; exact le_min he.le (le_max_left _ _)
  have upper (i) : g i ≤ e*ind u i := by
    unfold g ind
    split
    next => rw [mul_one]; exact min_le_left _ _
    next l =>
      rw [mul_zero]
      exact min_le_of_right_le (max_le le_rfl (by linarith))
  have eν := avg b
  have n1 : e*cdf ν t ≤ E ν g := by
    unfold cdf
    rw [←eν.mul]
    exact eν.mono lower
  have n2 : E ν g ≤ e*cdf ν u := by
    unfold cdf
    rw [←eν.mul]
    exact eν.mono upper
  have v1 : e*value L t ≤ L (G g) := by
    unfold value
    rw [←a.mul]
    refine a.mono fun i => ?_
    dsimp only
    rw [gx,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (lower i) (xp _)
  have v2 : L (G g) ≤ e*value L u := by
    unfold value
    rw [←a.mul]
    refine a.mono fun i => ?_
    dsimp only
    rw [gx,mul_left_comm e]
    exact mul_le_mul_of_nonneg_left (upper i) (xp _)
  obtain ⟨p,q⟩ := abs_le.mp ((h g lip).trans margin)
  constructor <;> apply le_of_mul_le_mul_left _ he <;> linarith only [n1,n2,v1,v2,p,q]

lemma sourceExists : ∃ H : ℝ → ℝ, ClockWeak.Law H ∧ H (1/4) = 0 ∧
    ∀ t ∈ Ioo (1/4:ℝ) 1, 4*t*(1-H t)^3 = 1 := by
  obtain ⟨R,hR⟩ := FloorClock.chooseShape (1/4) 0 1 (by norm_num) (by norm_num)
    le_rfl zero_lt_one (by norm_num)
  let H (x : ℝ) := if x ≤ 1/4 then 0 else R x
  have bd (t : ℝ) (ht : t ∈ ClockWeak.unit) : H t ∈ Icc (0:ℝ) 1 := by
    unfold H
    split
    · exact ⟨le_rfl,zero_le_one⟩
    next h => exact (hR t ⟨lt_of_not_ge h,ht.2⟩).1
  have eq (t : ℝ) (ht : t ∈ Ioo (1/4:ℝ) 1) : 4*t*(1-H t)^3 = 1 := by
    obtain ⟨b,p,s,e⟩ := hR t ht
    have pos : 0 < R t := by
      by_contra! neg
      rw [le_antisymm neg b.1] at s
      norm_num [ClockSaturation.S] at s
      linarith [ht.1]
    rw [show H t = R t from if_neg (not_le.mpr ht.1)]
    rcases e with z|p|s
    · exact (pos.ne' z).elim
    · have a := ClockSaturation.antiP 0 zero_lt_one pos b.2
      norm_num [ClockSaturation.P] at a p
      linarith
    · unfold ClockSaturation.S at s
      linarith
  refine ⟨H,⟨?_,bd⟩,by simp [H],eq⟩
  intro x hx y hy xy
  by_cases c : x ≤ 1/4
  · rw [show H x = 0 from if_pos c]
    exact (bd y hy).1
  have xp : 1/4 < x := lt_of_not_ge c
  have ex := eq x ⟨xp,hx.2⟩
  have ey := eq y ⟨xp.trans_le xy,hy.2⟩
  by_contra! bad
  have u := pow_lt_pow_left₀ (sub_lt_sub_left bad 1) (sub_nonneg.mpr (bd x hx).2) (by decide : 3 ≠ 0)
  have l := mul_lt_mul_of_pos_left u hx.1
  have m := mul_le_mul_of_nonneg_right xy (pow_nonneg (sub_nonneg.mpr (bd y hy).2) 3)
  linarith only [l,m,ex,ey]

lemma squarePow (i : ℕ) (h : 4 ≤ i) : i^2 ≤ 2^i := by
  induction i, h using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    rw [pow_succ 2 n]
    nlinarith

lemma findGrid {e u : ℝ} (ne : 0 < N) (he : 0 < e) (hs : e ≤ 1/2)
    (large : 64 ≤ N*e^2) (up : 0 < u) (gap : u+e ≤ 1) :
    ∃ i : Fin N, 2*N ≤ 2^i.val ∧
      let z := ((N-1-i.val:ℕ):ℝ)/N
      u ≤ z ∧ z ≤ u+1/(N:ℝ) ∧ z < 1 := by
  have n : (0:ℝ) < N := by exact_mod_cast ne
  have big : 64 ≤ (N:ℝ)*e := large.trans (mul_le_mul_of_nonneg_left (by nlinarith) n.le)
  let k := ⌈u*(N:ℝ)⌉₊
  have low : u*N ≤ (k:ℝ) := Nat.le_ceil _
  have high : (k:ℝ) < u*N+1 := Nat.ceil_lt_add_one (by positivity)
  have un := mul_le_mul_of_nonneg_right gap n.le
  have lt : k < N := by exact_mod_cast (show (k:ℝ) < N by linarith)
  let i : Fin N := ⟨N-1-k,by omega⟩
  have sub : N-1-i.val = k := by dsimp [i]; omega
  have eq : (i.val:ℝ)+1+k = N := by exact_mod_cast (show i.val+1+k=N by dsimp [i]; omega)
  have ineq : (N:ℝ)*e/2 ≤ i.val := by linarith
  have pos : 4 ≤ i.val := by exact_mod_cast (show (4:ℝ) ≤ i.val by linarith)
  have sq := pow_le_pow_left₀ (by positivity) ineq 2
  have l := mul_le_mul_of_nonneg_left large n.le
  have largei : 2*N ≤ i.val^2 := by
    exact_mod_cast (show 2*(N:ℝ) ≤ (i.val:ℝ)^2 by linarith only [sq,l,n])
  refine ⟨i,largei.trans (squarePow _ pos),?_⟩
  dsimp only
  rw [sub]
  refine ⟨(le_div_iff₀ n).mpr low,(div_le_iff₀ n).mpr ?_,(div_lt_iff₀ n).mpr ?_⟩
  · rw [add_mul,div_mul_cancel₀ _ n.ne']
    exact high.le
  · rw [one_mul]
    exact_mod_cast lt

lemma sourceNear {e : ℝ} (ne : 0 < N) (he : 0 < e) (hs : e ≤ 1/2)
    (large : 64 ≤ N*e^2) (hμ : prob μ)
    (reg : ∀ i : Fin N, 2*N ≤ 2^i.val →
      let p := ((N-1-i.val : ℕ) : ℝ) / N
      ∀ u : ℝ, 0 ≤ u → u ≤ 1 → 4*p*u^3 = 1 →
        (E μ (fun a => if p < x a then 1 else 0) - u)^2 ≤ 4/(N:ℝ))
    {H : ℝ → ℝ} (lawH : ClockWeak.Law H) (zero : H (1/4) = 0)
    (eq : ∀ t ∈ Ioo (1/4:ℝ) 1, 4*t*(1-H t)^3 = 1) : ClockWeak.Near e H (cdf μ) := by
  intro a ha b hb ab
  have n : (0:ℝ) < N := by exact_mod_cast ne
  have small : 1/(N:ℝ) ≤ e/64 := by
    rw [div_le_iff₀ n]
    have f : 64 ≤ (N:ℝ)*e := large.trans (mul_le_mul_of_nonneg_left (by nlinarith) n.le)
    linarith
  obtain ⟨i,hi,l,r,z1⟩ := findGrid ne he hs large (u:=max a (1/4))
    (ha.1.trans_le (le_max_left _ _)) (by rw [max_def]; split <;> linarith [hb.2])
  let z := ((N-1-i.val:ℕ):ℝ)/N
  have cz : 1/4 ≤ z := (le_max_right _ _).trans l
  have az : a ≤ z := (le_max_left _ _).trans l
  have hz : z ∈ ClockWeak.unit := ⟨ha.1.trans_le az,z1⟩
  have crit : 4*z*(1-H z)^3 = 1 := by
    rcases cz.eq_or_lt with h|h
    · rw [←h,zero]; norm_num
    · exact eq z ⟨h,z1⟩
  have bnd := lawH.2 z hz
  have q := reg i hi (1-H z) (sub_nonneg.mpr bnd.2) (sub_le_self _ bnd.1) crit
  have comp : E μ (fun a => if z < x a then 1 else 0) = 1-cdf μ z := by
    have g := avg hμ
    have h (a : C N) : (if z < x a then (1:ℝ) else 0) = 1-ind z a := by
      unfold ind
      split_ifs <;> linarith
    simp only [h]
    rw [g.sub (fun _ => 1) (ind z),g.const]
    rfl
  rw [comp] at q
  have size : 4/(N:ℝ) ≤ (e/2)^2 := by rw [div_le_iff₀ n]; linarith
  have close : -(e/2) ≤ cdf μ z-H z ∧ cdf μ z-H z ≤ e/2 := by
    constructor <;> nlinarith only [q,size,he]
  have mon := (Law hμ).1
  rcases le_total (1/4) a with c|c
  · rw [max_eq_left c] at r
    have zb : z ≤ b := by change z ≤ a+1/(N:ℝ) at r; linarith
    constructor
    · linarith only [he,lawH.1 ha hz az,close.1,mon hz hb zb]
    · linarith only [he,mon ha hz az,close.2,lawH.1 hz hb zb]
  rw [max_eq_right c] at r
  change z ≤ 1/4+1/(N:ℝ) at r
  have m0 : 0 ≤ 1-H z := sub_nonneg.mpr bnd.2
  have m1 : 1-H z ≤ 1 := sub_le_self _ bnd.1
  have cube : (1-H z)^3 ≤ 1-H z :=
    pow_le_of_le_one m0 m1 (by decide)
  have high : H z ≤ 4*z-1 := by
    have a1 := mul_le_mul_of_nonneg_left cube hz.1.le
    have a2 := mul_le_mul_of_nonneg_right cz bnd.1
    linarith only [a1,a2,crit]
  have neg := lawH.1 ha (show (1/4:ℝ) ∈ ClockWeak.unit by constructor <;> norm_num) c
  constructor
  · linarith only [neg,zero,(Law hμ).2 b hb |>.1,he]
  · linarith only [mon ha hz az,close.2,high,r,small,he,(lawH.2 b hb).1]

def Family (H : ℝ → ℝ) (e : ℝ) (B : Set (ℝ → ℝ)) :=
  (∀ f ∈ B, ClockWeak.Law f) ∧ Convex ℝ B ∧ (∃ f ∈ B, ClockWeak.Near e H f) ∧
  (∀ f ∈ B, ∀ k : Bool, ∃ v u, u ∈ B ∧ ClockWeak.Near e v u ∧
    ClockWeak.Test k (ClockWeak.mode k f) v e)

lemma transfer {e : ℝ} (ne : 0 < N) (he : 0 < e) (hs : e ≤ 1/2)
    (large : 64 ≤ N*e^2) {H : ℝ → ℝ} (lawH : ClockWeak.Law H) (zero : H (1/4) = 0)
    (eq : ∀ t ∈ Ioo (1/4:ℝ) 1, 4*t*(1-H t)^3 = 1)
    (A : Set (V N)) (pr : ∀ μ ∈ A, prob μ)
    (reg : ∃ μ ∈ A, ∀ i : Fin N, 2*N ≤ 2^i.val →
      let p := ((N-1-i.val : ℕ) : ℝ) / N
      ∀ u : ℝ, 0 ≤ u → u ≤ 1 → 4*p*u^3 = 1 →
        (E μ (fun a => if p < x a then 1 else 0) - u)^2 ≤ 4/(N:ℝ))
    (un : ∀ μ ∈ A, ok A (E μ))
    (quad : ∀ μ : Fin 4 → V N, (∀ i, μ i ∈ A) → good A (at4 (μ 0) (μ 1) (μ 2) (μ 3))) :
    ∃ B, Family H e B := by
  let C' := convexHull ℝ A
  have incl : A ⊆ C' := subset_convexHull ℝ A
  have cv : Convex ℝ C' := convex_convexHull _ _
  obtain ⟨p,u,q⟩ := condorcet_clock_convex_extension N A ⟨pr,un,quad⟩
  have n : (0:ℝ) < N := by exact_mod_cast ne
  have small : 1/(N:ℝ) ≤ e := by
    rw [div_le_iff₀ n]
    have f : 64 ≤ (N:ℝ)*e := large.trans (mul_le_mul_of_nonneg_left (by nlinarith) n.le)
    linarith
  have margin : 2/(N:ℝ) ≤ e^2 := by rw [div_le_iff₀ n]; linarith
  refine ⟨cdf '' C',?_,?_,?_,?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact Law (p v hv)
  · rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ a b ha hb s
    exact ⟨_,cv hv hw ha hb s,funext fun t => lin v w a b (ind t)⟩
  · obtain ⟨v,hv,r⟩ := reg
    exact ⟨_,⟨v,incl hv,rfl⟩,sourceNear ne he hs large (pr _ hv) r lawH zero eq⟩
  rintro _ ⟨μ,hμ,rfl⟩ k
  have h : prob μ := p μ hμ
  cases k
  · obtain ⟨ν,hν,prop⟩ := u μ hμ
    exact ⟨_,_,⟨ν,hν,rfl⟩,ramp (avg h) (p ν hν) ne prop he margin,
      gate (avg h),by intro h; contradiction⟩
  have j : good C' (at4 μ μ μ μ) := q (fun _ => μ) (fun _ => hμ)
  obtain ⟨l,ν,hν,prop⟩ := j
  refine ⟨_,_,⟨ν,hν,rfl⟩,ramp (joint h) (p ν hν) ne prop he margin,?_⟩
  have a : ClockWeak.mode true (cdf μ) = fun t => at4 μ μ μ μ (ind t) :=
    funext fun t => (four_ind h t).symm
  rw [a]
  exact ⟨gate (joint h),fun _ t ht => (loss (joint h) ne l t ht).trans (add_le_add_right small _)⟩

lemma impossible (ε : ℕ → ℝ) (eps : ∀ n, 0 < ε n) (zero : Tendsto ε atTop (nhds 0))
    {H : ℝ → ℝ} (lawH : ClockWeak.Law H) (hz : H (1/4) = 0)
    (eq : ∀ t ∈ Ioo (1/4:ℝ) 1, 4*t*(1-H t)^3 = 1)
    (h : ∀ n, ∃ B, Family H (ε n) B) : False := by
  choose B a using h
  refine condorcet_clock_uniform_obstruction B (fun n => (a n).1) (fun n => (a n).2.1)
    ε eps zero H lawH hz eq (fun n => (a n).2.2.1) ?_
  intro n f hf k
  obtain ⟨v,u,hu,r,t⟩ := (a n).2.2.2 f hf k
  refine ⟨v,u,hu,r,?_⟩
  cases k <;> exact t

end ClockTransfer
end
open ClockTransfer

theorem condorcet_four_fold_gap_bounded_marks :
    ∃ M : ℕ, ∀ {N b r : ℕ} (hN : 10000 ≤ N) (hb : 0 < b)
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
            (Finset.univ.sup fun i : Fin 4 => f (fun p => u (c (i::p)))) + 9*b < j)).card),
    N ≤ M := by
  classical
  by_contra! bad
  obtain ⟨H,lawH,hz,eq⟩ := sourceExists
  let ε (n : ℕ) := (1/2:ℝ)*(1/(n+1:ℝ))
  have eps (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have zero : Tendsto ε atTop (nhds 0) := by
    simpa [ε] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1/2:ℝ)
  refine impossible ε eps zero lawH hz eq ?_
  intro n
  have e := eps n
  have hs : ε n ≤ 1/2 := by
    unfold ε
    exact mul_le_of_le_one_right (by norm_num) ((div_le_one (by positivity)).mpr (by simp))
  obtain ⟨M,hM⟩ := exists_nat_gt (64/(ε n)^2)
  obtain ⟨N,b,r,hn,hb,t,top,sep,f,loc,ap,gap,lt⟩ := bad M
  have large : 64 ≤ (N:ℝ)*ε n^2 :=
    ((div_lt_iff₀ (by positivity)).mp (hM.trans (Nat.cast_lt.mpr lt))).le
  obtain ⟨D,_⟩ := regular r
  obtain ⟨j,hj,small,_⟩ := gap D.L D.c D.stable (fun W h _ => FoldLaw.source D W h)
  obtain ⟨A,pr,reg,un,quad⟩ := condorcet_fold_clock_closure hn hb t top sep
    (fun i => hj.trans_le (small i)) f loc ap gap
  exact transfer (show 0 < N by omega) e hs large lawH hz eq A pr reg un quad
