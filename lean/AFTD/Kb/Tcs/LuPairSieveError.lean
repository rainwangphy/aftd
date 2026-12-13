import AFTD.Prelude
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.G

/-!
# lu_pair_sieve_error

Topic: graphs   Node: f4b8a9186cd3

Provenance: helper lemma. OP-3535. Counting extension of the transfer, polynomial divisor, character variance and shift methods used for OP-3475 in lu_girth_linear_coprime and its dependencies.

For a finite system of truncated multiplicative recurrences with the given local error and opposite-sign hypotheses, isolate the degree-one bias. At any positive level up to m the absolute error is bounded by exp(|bias|+x) times (bias squared plus x), with x bounding the rest of the price.
-/

set_option maxHeartbeats 2800000

namespace LUSieve
open Finset Real
variable {ι : Type} [DecidableEq ι]
noncomputable section


def bias (d : ι → ℕ) (a : ι → ℝ) (S : Finset ι) (j : ℕ) :=
  ∑ i ∈ S, if d i=j then a i else 0

def price (m : ℕ) (d : ι → ℕ) (a t : ι → ℝ) (S : Finset ι) :=
  (∑ j ∈ range (m+1), |bias d a S j|) + 30*∑ i ∈ S, t i

def cut (v : ℕ → ℝ) (j r : ℕ) := if j ≤ r then v (r-j) else 0

def Step (m : ℕ) (d : ι → ℕ) (a t : ι → ℝ) (Z : Finset ι → ℕ → ℝ)
    (S : Finset ι) (i : ι) : Prop :=
  ∀ B : ℝ, 0 ≤ B → (∀ r, r ≤ m → |Z S r| ≤ B) →
    ∀ r, r ≤ m → |Z (insert i S) r - Z S r - a i * cut (Z S) (d i) r| ≤ t i * B

structure Data (m : ℕ) (d : ι → ℕ) (a t : ι → ℝ) (Z : Finset ι → ℕ → ℝ)
    (S : Finset ι) : Prop where
  base : ∀ r, r ≤ m → Z ∅ r = 1
  zero : ∀ U ⊆ S, Z U 0 = 1
  deg : ∀ i ∈ S, 0 < d i ∧ d i ≤ m
  bd : ∀ i ∈ S, |a i| ≤ 1 ∧ a i ^ 2 ≤ t i ∧ t i ≤ 20
  opp : ∀ i ∈ S, ∀ j ∈ S, d i = d j → a i*a j < 0 → a i + a j = 0
  step : ∀ U, ∀ i ∈ S, U ⊆ S → i ∉ U → Step m d a t Z U i

variable {m : ℕ} {d : ι → ℕ} {a t : ι → ℝ} {Z : Finset ι → ℕ → ℝ} {S : Finset ι}

theorem Data.sub (h : Data m d a t Z S) {U : Finset ι} (hU : U ⊆ S) : Data m d a t Z U :=
  ⟨h.base, fun V hV => h.zero V (hV.trans hU),fun i hi => h.deg i (hU hi),fun i hi => h.bd i (hU hi),
   fun i hi j hj => h.opp i (hU hi) j (hU hj),fun V i hi hV => h.step V i (hU hi) (hV.trans hU)⟩

theorem price_ge (hm : 0 < m) (h : Data m d a t Z S) :
    |bias d a S 1| ≤ price m d a t S := by
  have hn : 0 ≤ ∑ i ∈ S, t i := sum_nonneg fun i hi => (sq_nonneg _).trans (h.bd i hi).2.1
  exact (single_le_sum (f:=fun j => |bias d a S j|) (fun j _ => abs_nonneg _)
    (show 1 ∈ range (m+1) from mem_range.mpr (by omega))).trans (le_add_of_nonneg_right (by positivity))

theorem price_one (h : Data m d a t Z S) {i : ι} (hi : i ∈ S)
    (single : ∀ j ∈ S, d i = d j → 0 ≤ a i*a j) :
    let U := S.erase i
    price m d a t S = price m d a t U + (|a i|+30*t i) ∧
      bias d a S 1 = bias d a U 1 + (if d i=1 then a i else 0) ∧
      |bias d a S 1| = |bias d a U 1| + (if d i=1 then |a i| else 0) := by
  let U := S.erase i
  have hu : i ∉ U := notMem_erase _ _
  have id : insert i U = S := insert_erase hi
  have b (j : ℕ) : bias d a S j = bias d a U j + (if d i=j then a i else 0) := by
    unfold bias
    rw [←id,sum_insert hu,add_comm]
  have e (j : ℕ) : |bias d a S j| = |bias d a U j| + (if d i=j then |a i| else 0) := by
    rw [b]
    by_cases he : d i=j
    · rw [if_pos he,if_pos he]
      have hn : 0 ≤ a i * bias d a U j := by
        unfold bias
        rw [mul_sum]
        apply sum_nonneg
        intro l hl
        split
        · rename_i hh
          exact single l (mem_of_mem_erase hl) (he.trans hh.symm)
        · simp
      have hh : |bias d a U j + a i|^2 = (|bias d a U j|+|a i|)^2 := by
        rw [sq_abs,add_sq (|_|),sq_abs,sq_abs,mul_assoc,mul_comm |bias d a U j|,
          ←abs_mul,abs_of_nonneg hn]
        ring
      exact (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp hh
    · simp [he]
  refine ⟨?_,b 1,e 1⟩
  have hl : d i < m+1 := by have := h.deg i hi; omega
  have ts : ∑ j ∈ S, t j = t i + ∑ j ∈ U, t j := by rw [←id,sum_insert hu]
  change _ = price m d a t U + _
  unfold price
  simp_rw [e]
  rw [sum_add_distrib,ts,sum_ite_eq_of_mem _ _ _ (mem_range.mpr hl)]
  ring

theorem price_pair (h : Data m d a t Z S) {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    (hd : d i = d j) (hp : a i*a j < 0) :
    let U := (S.erase i).erase j
    price m d a t S = price m d a t U + 30*(t i+t j) ∧ bias d a S 1 = bias d a U 1 := by
  have ne : j ≠ i := by rintro rfl;nlinarith
  let U := (S.erase i).erase j
  have g := h.opp i hi j hj hd hp
  have e (l : ℕ) : bias d a S l = bias d a U l := by
    unfold bias
    dsimp [U]
    rw [← add_sum_erase _ _ hi,← add_sum_erase _ _ (mem_erase.mpr ⟨ne,hj⟩),hd]
    split <;> linarith
  refine ⟨?_, e 1⟩
  have ts : ∑ l ∈ S, t l = t i + (t j + ∑ l ∈ U, t l) := by
    rw [← add_sum_erase _ _ hi,← add_sum_erase _ _ (mem_erase.mpr ⟨ne,hj⟩)]
  change _ = price m d a t U + _
  unfold price
  simp_rw [e]
  rw [ts];ring


def Tight (m : ℕ) (d : ι → ℕ) (a t : ι → ℝ) (Z : Finset ι → ℕ → ℝ)
    (S : Finset ι) : Prop :=
  ∀ r, 0 < r → r ≤ m → |Z S r - 1 - bias d a S 1| ≤
    exp (price m d a t S) - 1 - |bias d a S 1|

theorem Tight.close (h : Data m d a t Z S) (hm : 0 < m) (p : Tight m d a t Z S)
    (r : ℕ) (hr : r ≤ m) : |Z S r - 1| ≤ exp (price m d a t S) - 1 := by
  by_cases he : r=0
  · have hu := (abs_nonneg _).trans (price_ge hm h)
    rw [he,h.zero S (by rfl),sub_self,abs_zero]
    linarith [add_one_le_exp (price m d a t S)]
  · have g := p r (by omega) hr
    exact (abs_sub_le (Z S r) (1+bias d a S 1) 1).trans (by
      rw [← sub_sub,add_sub_cancel_left];linarith)

theorem Tight.bound (h : Data m d a t Z S) (hm : 0 < m) (p : Tight m d a t Z S)
    (r : ℕ) (hr : r ≤ m) : |Z S r| ≤ exp (price m d a t S) := by
  rw [← sub_add_cancel (Z S r) 1]
  exact (abs_add_le _ _).trans (by rw [abs_one];linarith [p.close h hm r hr])

theorem grow_exp (x y : ℝ) : exp x + y * exp x ≤ exp (x+y) := by
  rw [exp_add]
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp y) (exp_pos x).le]

theorem cut_bound {B : ℝ} {v : ℕ → ℝ} (hb : 0 ≤ B)
    (h : ∀ r, r ≤ m → |v r| ≤ B) (d r : ℕ) (hr : r ≤ m) : |cut v d r| ≤ B := by
  unfold cut
  split
  · exact h _ (by omega)
  · simpa

theorem tight_one (hm : 0 < m) (h : Data m d a t Z S) {i : ι} (hi : i ∈ S)
    (single : ∀ j ∈ S, d i = d j → 0 ≤ a i*a j)
    (p : Tight m d a t Z (S.erase i)) : Tight m d a t Z S := by
  let U := S.erase i
  have u : U ⊆ S := erase_subset _ _
  have g := h.sub u
  let E := exp (price m d a t U)
  have ep : 0 ≤ E := (exp_pos _).le
  have ti := mul_nonneg ((sq_nonneg _).trans (h.bd i hi).2.1) ep
  intro r hr hr'
  have A : |Z S r - Z U r - a i * cut (Z U) (d i) r| ≤ t i*E := by
    have e := h.step U i hi u (notMem_erase _ _) E ep (p.bound g hm) r hr'
    rwa [show insert i U=S from insert_erase hi] at e
  obtain ⟨pc,b,ab⟩ := price_one h hi single
  have GG : E + (|a i| + 30*t i)*E ≤ exp (price m d a t S) := by rw [pc];exact grow_exp .. 
  have C : |a i * cut (Z U) (d i) r - (if d i=1 then a i else 0)| ≤
      |a i| * E - (if d i=1 then |a i| else 0) := by
    by_cases H : d i=1
    · rw [if_pos H,if_pos H,cut,H,if_pos (show 1 ≤ r by omega),←mul_sub_one,abs_mul]
      exact (mul_le_mul_of_nonneg_left (p.close g hm (r-1) (by omega)) (abs_nonneg (a i))).trans (by
        dsimp [E];exact le_of_eq (by ring))
    · rw [if_neg H,if_neg H,sub_zero,sub_zero,abs_mul]
      exact mul_le_mul_of_nonneg_left (cut_bound ep (p.bound g hm) _ _ hr') (abs_nonneg _)
  have P : |Z U r - 1 - bias d a U 1| ≤ E - 1 - |bias d a U 1| := p r hr hr'
  change bias d a S 1 = bias d a U 1 + _ at b
  change |bias d a S 1| = |bias d a U 1| + _ at ab
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp A,abs_le.mp P,abs_le.mp C,b,ab,ti,GG]

theorem tight_pair (hm : 0 < m) (h : Data m d a t Z S) {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    (hd : d i=d j) (hp : a i*a j < 0) (p : Tight m d a t Z ((S.erase i).erase j)) :
    Tight m d a t Z S := by
  let V := S.erase i
  let U := V.erase j
  have hv : V ⊆ S := erase_subset _ _
  have hu : U ⊆ S := (erase_subset j V).trans hv
  have hjv : j ∈ V := mem_erase.mpr ⟨by rintro rfl;nlinarith,hj⟩
  have g := h.sub hu
  let E := exp (price m d a t U)
  have ep : 0 ≤ E := (exp_pos _).le
  have ib := h.bd i hi
  have jb := h.bd j hj
  have ti := mul_nonneg ((sq_nonneg _).trans ib.2.1) ep
  have tj := mul_nonneg ((sq_nonneg _).trans jb.2.1) ep
  have dif (r) (hr : r ≤ m) : |Z V r - Z U r| ≤ (|a j|+t j)*E := by
    have e := h.step U j hj hu (notMem_erase _ _) E ep (p.bound g hm) r hr
    rw [show insert j U=V from insert_erase hjv] at e
    have k : |a j * cut (Z U) (d j) r| ≤ |a j| * E := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (cut_bound ep (p.bound g hm) _ _ hr) (abs_nonneg _)
    rw [abs_le]; constructor <;> linarith only [abs_le.mp e,abs_le.mp k]
  have B (r) (hr : r ≤ m) : |Z V r| ≤ 22*E := by
    have k : |Z U r| ≤ E := p.bound g hm r hr
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (dif _ hr),abs_le.mp k,
      mul_le_mul_of_nonneg_right jb.1 ep,mul_le_mul_of_nonneg_right jb.2.2 ep]
  intro r hr hr'
  have A := h.step U j hj hu (notMem_erase _ _) E ep (p.bound g hm) r hr'
  have C := h.step V i hi hv (notMem_erase _ _) (22*E) (by positivity) B r hr'
  rw [show insert j U=V from insert_erase hjv] at A
  rw [show insert i V=S from insert_erase hi,hd,show a i = -a j by linarith [h.opp i hi j hj hd hp]] at C
  have k : |a j * (cut (Z V) (d j) r - cut (Z U) (d j) r)| ≤ 2*t j*E := by
    unfold cut
    split
    · rw [abs_mul]
      apply (mul_le_mul_of_nonneg_left (dif (r-d j) (by omega)) (abs_nonneg (a j))).trans
      rw [←mul_assoc]
      apply mul_le_mul_of_nonneg_right _ ep
      rw [mul_add,←sq,sq_abs]
      linarith only [jb.2.1,mul_le_mul_of_nonneg_right jb.1 ((sq_nonneg _).trans jb.2.1)]
    · rw [sub_self,mul_zero,abs_zero];linarith
  obtain ⟨pc,b⟩ := price_pair h hi hj hd hp
  have GG : E + 30*(t i+t j)*E ≤ exp (price m d a t S) := by rw [pc];exact grow_exp ..
  have P : |Z U r - 1 - bias d a U 1| ≤ E - 1 - |bias d a U 1| := p r hr hr'
  change bias d a S 1 = bias d a U 1 at b
  rw [b,abs_le]
  constructor <;> linarith only [abs_le.mp A,abs_le.mp P,abs_le.mp C,abs_le.mp k,ti,tj,GG]


theorem tight (hm : 0 < m) (h : Data m d a t Z S) : Tight m d a t Z S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · intro r _ hr
      simp [h.base r hr,price,bias]
    have lt := erase_ssubset hi
    by_cases e : ∀ j ∈ S, d i=d j → 0 ≤ a i*a j
    · exact tight_one hm h hi e (ih _ lt (h.sub lt.1))
    push Not at e
    obtain ⟨j,hj,hd,hp⟩ := e
    apply tight_pair hm h hi hj hd hp
    exact ih _ (Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) lt)
      (h.sub ((erase_subset _ _).trans lt.1))

theorem exp_error {b x : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) :
    exp (b+x) - 1 - b ≤ exp (b+x)*(b^2 + x) := by
  have bound (r : ℝ) : exp r - 1 ≤ r*exp r := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-r)) (exp_pos r).le
    rw [←exp_add,neg_add_cancel,exp_zero] at h
    linarith
  have p := grow_exp (b+x) (-x)
  rw [add_neg_cancel_right] at p
  linarith only [p,bound b,mul_le_mul_of_nonneg_left (bound b) hb,
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (show b ≤ b+x by linarith)) (sq_nonneg b)]

theorem error (hm : 0 < m) (h : Data m d a t Z S)
    {x : ℝ} (hx : price m d a t S ≤ |bias d a S 1|+x)
    (r : ℕ) (hr : 0 < r) (hr' : r ≤ m) :
    |Z S r-1-bias d a S 1| ≤ exp (|bias d a S 1|+x)*((bias d a S 1)^2+x) := by
  have h0 : 0 ≤ x := by linarith [price_ge hm h]
  have H := exp_error (abs_nonneg (bias d a S 1)) h0
  rw [sq_abs] at H
  exact (tight hm h r hr hr').trans (le_trans (by linarith only [exp_le_exp.mpr hx]) H)


end
end LUSieve

theorem lu_pair_sieve_error {ι : Type} [DecidableEq ι] {m : ℕ}
    {d : ι → ℕ} {a t : ι → ℝ} {Z : Finset ι → ℕ → ℝ} {S : Finset ι}
    (hm : 0 < m) (h : LUSieve.Data m d a t Z S)
    {x : ℝ} (hx : LUSieve.price m d a t S ≤ |LUSieve.bias d a S 1|+x)
    (r : ℕ) (hr : 0 < r) (hr' : r ≤ m) :
    |Z S r-1-LUSieve.bias d a S 1| ≤
      Real.exp (|LUSieve.bias d a S 1|+x)*((LUSieve.bias d a S 1)^2+x) := by
  exact LUSieve.error hm h hx r hr hr'
