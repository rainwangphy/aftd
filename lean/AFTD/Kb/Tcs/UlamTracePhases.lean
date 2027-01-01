import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTraceTruncation
import AFTD.Kb.Tcs.UlamTraceFourth
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# ulam_trace_phases

Topic: combinatorics   Node: 002286658377

Provenance: helper lemma. IN-3904, OP-4544. For the t=3 two-list support approach to Conjecture 1 in arXiv:2403.02276 and the second question in arXiv:2612.40620 §6. See state/campaigns/ulam_three_anticode/riffle.md and the finite proof notes. Related global estimates in arXiv:2307.01356.

For each e>0 and positive integer P one can construct arbitrarily fine finite priority grids with a uniform one-letter covariance inequality. A shared random seed and independent slot give a score strictly increasing between distinct cells, even for different slots. Adding one slot width times a random binary color whose two masses are at least 1/P gives the indicated Cost inequality with coefficient L independent of the resolution and of the color alphabet.
-/

open Finset
open scoped BigOperators
namespace UFans
noncomputable section

def pos0 (w : ℕ → ℕ) (j : ℕ) : ℕ := ∑ l ∈ range j, w l
def src0 (w : ℕ → ℕ) (W j r : ℕ) : ℕ := pos0 w j + r / (W / w j)
def mass {m : ℕ} (w : ℕ → ℕ) (h : ℕ → ℝ) : ℝ := ∑ j ∈ range m, (w j:ℝ) * h j
def zval (W : ℕ) (g : ℕ → ℝ) (c : ℕ) (r j : ℕ) := g ((j+c)*W+r)
def mW {k N : ℕ} (s : Fin k → Fin N) (j : ℕ) : ℕ :=
  let q := j % (k+2)
  let a := if h : j/(k+2)<k then (s ⟨j/(k+2),h⟩).val else 0
  if q = 0 then N+a else if q = k+1 then 2*N-a else N

def Rich {B : Type} [Fintype B] (P : ℕ) (c : B → ℕ) : Prop :=
  (∀ b, c b ≤ 1) ∧ ∀ i : ℕ, i ≤ 1 → 1 ≤ (P : ℝ) * (𝔼 b, if c b = i then (1:ℝ) else 0)
end
end UFans

open Finset
open scoped BigOperators

namespace UFans

private lemma phase_moment {k N : ℕ} [NeZero N] (g : Fin k → Fin N → ℝ) :
    (𝔼 s : Fin k → Fin N, (∑ i, g i (s i))^2) ≤
      (∑ i, 𝔼 a, (g i a)^2) + (∑ i, 𝔼 a, g i a)^2 := by
  -- The coordinate swap used in avupd, specialized to these finite phases.
  have refresh (i : Fin k) (F : (Fin k → Fin N) → ℝ) :
      (𝔼 s, 𝔼 a, F (Function.update s i a)) = 𝔼 s, F s := by
    let t : (Fin k → Fin N) × Fin N → (Fin k → Fin N) × Fin N :=
      fun z => (Function.update z.1 i z.2, z.1 i)
    have inv : Function.Involutive t := by
      intro z
      simp [t]
    have prodAvg (G : (Fin k → Fin N) × Fin N → ℝ) :
        (𝔼 z, G z) = 𝔼 s, 𝔼 a, G (s, a) := by
      simpa using expect_product univ univ G
    have h := Fintype.expect_equiv inv.toPerm (fun z => F (t z).1) (fun z => F z.1)
      (fun _ => rfl)
    simpa only [prodAvg, t, Fintype.expect_const] using h
  have one (i : Fin k) (F : Fin N → ℝ) :
      (𝔼 s : Fin k → Fin N, F (s i)) = 𝔼 a, F a := by
    rw [← refresh i (fun s => F (s i))]
    simp only [Function.update_self, Fintype.expect_const]
  let m (i : Fin k) := 𝔼 a, g i a
  let d (i : Fin k) := 𝔼 a, (g i a)^2
  have entry (i j : Fin k) :
      (𝔼 s : Fin k → Fin N, g i (s i) * g j (s j)) ≤
        (if j = i then d i else 0) + m i * m j := by
    by_cases e : j = i
    · subst j
      rw [if_pos rfl, one i (fun a => g i a * g i a)]
      simpa only [d, sq] using le_add_of_nonneg_right (a := d i) (mul_self_nonneg (m i))
    · have cross : (𝔼 s : Fin k → Fin N, g i (s i) * g j (s j)) = m i * m j := by
        rw [← refresh i (fun s => g i (s i) * g j (s j))]
        simp only [Function.update_self, Function.update_of_ne e, ← expect_mul]
        rw [← mul_expect, one j (g j)]
      rw [if_neg e, zero_add, cross]
  calc
    _ = ∑ i, ∑ j, 𝔼 s : Fin k → Fin N, g i (s i) * g j (s j) := by
      simp only [sq, sum_mul_sum, expect_sum_comm]
    _ ≤ ∑ i, ∑ j, ((if j = i then d i else 0) + m i * m j) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => entry i j
    _ = (∑ i, d i) + (∑ i, m i)^2 := by
      simp [sum_add_distrib, sq, sum_mul_sum]

private lemma phase_window {k N : ℕ} (u : Fin N) :
    ∃ W : Finset ℕ, W ⊆ range ((k+3)*N) ∧ (range ((k+3)*N) \ W).card = 3*N ∧
      ∀ G : ℕ → ℝ, (∑ a : Fin N, ∑ j ∈ range k, G ((j+1)*N + a.val + u.val)) =
        ∑ j ∈ W, G j := by
  let loc (p : Fin N × ℕ) := (p.2+1)*N + p.1.val + u.val
  have inj : Function.Injective loc := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    change (i+1)*N + a.val + u.val = (j+1)*N + b.val + u.val at h
    have ha := a.isLt
    have hb := b.isLt
    have ij : i = j := by
      rcases lt_trichotomy i j with lt | eq | gt
      · have le : (i+1)*N ≤ j*N := Nat.mul_le_mul_right N lt
        rw [Nat.add_mul j 1 N, one_mul] at h
        omega
      · exact eq
      · have le : (j+1)*N ≤ i*N := Nat.mul_le_mul_right N gt
        rw [Nat.add_mul i 1 N, one_mul] at h
        omega
    subst j
    have ab : a = b := Fin.ext (by omega)
    rw [ab]
  let W := ((univ : Finset (Fin N)) ×ˢ range k).image loc
  have sub : W ⊆ range ((k+3)*N) := by
    intro y hy
    obtain ⟨⟨a,j⟩, hj, rfl⟩ := mem_image.mp hy
    have lt : j < k := mem_range.mp (mem_product.mp hj).2
    have le : (j+1)*N ≤ k*N := Nat.mul_le_mul_right N lt
    have ha := a.isLt
    have hu := u.isLt
    apply mem_range.mpr
    change (j+1)*N + a.val + u.val < (k+3)*N
    rw [Nat.add_mul k 3 N]
    omega
  refine ⟨W, sub, ?_, ?_⟩
  · have cardW : W.card = k*N := by
      unfold W
      rw [card_image_of_injective _ inj, card_product, card_univ, Fintype.card_fin,
        card_range, mul_comm]
    rw [card_sdiff_of_subset sub, card_range, cardW, Nat.add_mul k 3 N]
    omega
  · intro G
    unfold W
    rw [sum_image inj.injOn, sum_product]

lemma phase {k N : ℕ} [NeZero k] [NeZero N] (f : Fin k → ℕ → ℝ)
    (hf : (∑ i, ∑ j ∈ range ((k+3)*N), f i j) = 0) (u : Fin N) :
    (𝔼 s : Fin k → Fin N, (∑ i, ∑ j ∈ range k, f i ((j+1)*N + (s i).val + u.val))^2) *
      (N : ℝ) ≤ 16*k * (∑ i, ∑ j ∈ range ((k+3)*N), (f i j)^2) := by
  obtain ⟨W, sub, count, cover⟩ := phase_window (k := k) u
  let Z := range ((k+3)*N) \ W
  change Z.card = 3*N at count
  let g (i : Fin k) (a : Fin N) := ∑ j ∈ range k, f i ((j+1)*N + a.val + u.val)
  let E := ∑ i, ∑ j ∈ range ((k+3)*N), (f i j)^2
  have np : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have en : 0 ≤ E := sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  have mult (G : Fin N → ℝ) : (N : ℝ) * (𝔼 a, G a) = ∑ a, G a := by
    simpa only [Fintype.card_fin] using Fintype.card_mul_expect G
  -- The aggregate mean equals the negative of the omitted entries, after scaling by N.
  have row (i : Fin k) : (N : ℝ) * (𝔼 a, g i a) = ∑ j ∈ W, f i j :=
    (mult (g i)).trans (cover (f i))
  have mean : (N : ℝ) * (∑ i, 𝔼 a, g i a) = -(∑ i, ∑ j ∈ Z, f i j) := by
    rw [mul_sum]
    simp_rw [row]
    have split : (∑ i, ∑ j ∈ Z, f i j) + (∑ i, ∑ j ∈ W, f i j) = 0 := by
      rw [← sum_add_distrib]
      exact (sum_congr rfl fun i _ => sum_sdiff (f := f i) sub).trans hf
    linarith only [split]
  have edgeSq : (∑ i, ∑ j ∈ Z, f i j)^2 ≤ (k : ℝ) * (3*(N : ℝ)*E) := by
    have outer := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => ∑ j ∈ Z, f i j)
    rw [card_univ, Fintype.card_fin] at outer
    refine outer.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    unfold E
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have inner := sq_sum_le_card_mul_sum_sq (s := Z) (f := f i)
    rw [count, Nat.cast_mul, Nat.cast_ofNat] at inner
    refine inner.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun j _ _ => sq_nonneg _)
  have meanSq : (∑ i, 𝔼 a, g i a)^2 * (N : ℝ) ≤ 3*(k : ℝ)*E := by
    refine le_of_mul_le_mul_left ?_ np
    calc
      _ = ((N : ℝ) * (∑ i, 𝔼 a, g i a))^2 := by ring
      _ = (∑ i, ∑ j ∈ Z, f i j)^2 := by rw [mean, neg_sq]
      _ ≤ (k : ℝ) * (3*(N : ℝ)*E) := edgeSq
      _ = _ := by ring
  -- For each fixed phase the row sum contains just k entries.
  have sec (i : Fin k) : (𝔼 a, (g i a)^2) * (N : ℝ) ≤
      (k : ℝ) * ∑ j ∈ range ((k+3)*N), (f i j)^2 := by
    rw [mul_comm _ (N : ℝ), mult]
    calc
      _ ≤ ∑ a : Fin N, (k : ℝ) * ∑ j ∈ range k, (f i ((j+1)*N + a.val + u.val))^2 := by
        refine sum_le_sum fun a _ => ?_
        simpa only [g, card_range] using sq_sum_le_card_mul_sum_sq (s := range k)
          (f := fun j => f i ((j+1)*N + a.val + u.val))
      _ = (k : ℝ) * ∑ j ∈ W, (f i j)^2 := by
        rw [← mul_sum]
        exact congrArg (fun v : ℝ => (k : ℝ) * v) (cover (fun j => (f i j)^2))
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
  have secAll : (∑ i, 𝔼 a, (g i a)^2) * (N : ℝ) ≤ (k : ℝ)*E := by
    unfold E
    rw [sum_mul, mul_sum]
    exact sum_le_sum fun i _ => sec i
  refine (mul_le_mul_of_nonneg_right (phase_moment g) np.le).trans ?_
  rw [add_mul]
  refine (add_le_add secAll meanSq).trans ?_
  change (k : ℝ)*E + 3*(k : ℝ)*E ≤ 16*(k : ℝ)*E
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) en]

end UFans

open Finset
open scoped BigOperators
namespace UFans
noncomputable section

private lemma pack_succ (w : ℕ → ℕ) (j : ℕ) :
    pos0 w (j + 1) = pos0 w j + w j := sum_range_succ w j

private lemma pack_mono (w : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) :
    pos0 w i ≤ pos0 w j := sum_le_sum_of_subset (range_mono h)

lemma pack_chunks (w : ℕ → ℕ) (m : ℕ) (g : ℕ → ℝ) :
    (∑ x ∈ range (pos0 w m), g x) =
      ∑ j ∈ range m, ∑ l ∈ range (w j), g (pos0 w j + l) := by
  induction m with
  | zero => simp [pos0]
  | succ m ih => rw [pack_succ, sum_range_add, ih, sum_range_succ]

private lemma pack_rect (m n : ℕ) (g : ℕ → ℝ) :
    (∑ x ∈ range (m*n), g x) = ∑ l ∈ range m, ∑ a ∈ range n, g (l*n+a) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

private lemma pack_quot (l : ℕ) {a n : ℕ} (ha : a < n) : (l*n+a)/n = l := by
  rw [Nat.mul_comm l n, Nat.mul_add_div (by omega : 0 < n), Nat.div_eq_of_lt ha, Nat.add_zero]

private lemma pack_repeat (q n : ℕ) (g : ℕ → ℝ) :
    (∑ a ∈ range (q*n), g (a/n)) = ∑ r ∈ range q, (n:ℝ) * g r := by
  rw [pack_rect]
  refine sum_congr rfl fun r _ => ?_
  calc
    _ = ∑ _a ∈ range n, g r :=
      sum_congr rfl fun a ha => congrArg g (pack_quot r (mem_range.mp ha))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

-- A bin of width n has n consecutive groups of W/n scores. Each score
-- appears n times as the auxiliary slot varies over the width-W grid.
lemma pack_count {W n : ℕ} (hd : n ∣ W) (p b : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ l ∈ range n, ∑ a ∈ range W, F (p+l) (b+(l*(W/n)+a/n))) =
      ∑ r ∈ range W, (n:ℝ) * F (p+r/(W/n)) (b+r) := by
  let q := W/n
  have hq : q*n = W := Nat.div_mul_cancel hd
  have hn : n*q = W := (Nat.mul_comm _ _).trans hq
  have rect := pack_rect n q (fun r => (n:ℝ) * F (p+r/q) (b+r))
  rw [hn] at rect
  refine Eq.trans ?_ rect.symm
  refine sum_congr rfl fun l _ => ?_
  have rep := pack_repeat q n (fun r => F (p+l) (b+(l*q+r)))
  rw [hq] at rep
  refine rep.trans (sum_congr rfl fun r hr => ?_)
  rw [pack_quot l (mem_range.mp hr)]

private lemma pack_find (w : ℕ → ℕ) {m x : ℕ} (hx : x < pos0 w m) :
    ∃ j < m, ∃ l < w j, x = pos0 w j + l := by
  induction m with
  | zero => simp [pos0] at hx
  | succ m ih =>
    rw [pack_succ] at hx
    by_cases h : x < pos0 w m
    · obtain ⟨j, hj, l, hl, he⟩ := ih h
      exact ⟨j, by omega, l, hl, he⟩
    exact ⟨m, by omega, x - pos0 w m, by omega, by omega⟩

private def packScore (w : ℕ → ℕ) (W m x a : ℕ) : ℕ :=
  ∑ j ∈ range m, if pos0 w j ≤ x ∧ x < pos0 w (j+1) then
    j*W + ((x-pos0 w j)*(W/w j)+a/w j) else 0

private lemma pack_at (w : ℕ → ℕ) (W : ℕ) {m j l : ℕ} (hj : j < m) (hl : l < w j)
    (a : ℕ) : packScore w W m (pos0 w j+l) a = j*W + (l*(W/w j)+a/w j) := by
  have yes : pos0 w j ≤ pos0 w j+l ∧ pos0 w j+l < pos0 w (j+1) := by
    rw [pack_succ]
    omega
  have no (k : ℕ) (ne : k ≠ j) :
      ¬ (pos0 w k ≤ pos0 w j+l ∧ pos0 w j+l < pos0 w (k+1)) := by
    rcases lt_or_gt_of_ne ne with h|h
    · have sep : pos0 w (k+1) ≤ pos0 w j := pack_mono w h
      omega
    · have sep : pos0 w (j+1) ≤ pos0 w k := pack_mono w h
      omega
  unfold packScore
  rw [sum_eq_single_of_mem j (mem_range.mpr hj)]
  · rw [if_pos yes, Nat.add_sub_cancel_left]
  · intro k _ ne
    exact if_neg (no k ne)

private lemma pack_gap {W n l r a : ℕ} (hp : 0 < n) (hd : n ∣ W)
    (hl : l < r) (ha : a < W) : l*(W/n)+a/n < r*(W/n) := by
  have small : a/n < W/n :=
    (Nat.div_lt_iff_lt_mul hp).mpr (ha.trans_eq (Nat.div_mul_cancel hd).symm)
  have ord : (l+1)*(W/n) ≤ r*(W/n) := Nat.mul_le_mul_right _ hl
  rw [Nat.succ_mul] at ord
  omega

private lemma pack_strict {m W : ℕ} (w : ℕ → ℕ) (hp : ∀ j < m, 0 < w j)
    (dv : ∀ j < m, w j ∣ W) {x z a : ℕ} (hxz : x < z) (hz : z < pos0 w m)
    (ha : a < W) (b : ℕ) : packScore w W m x a < packScore w W m z b := by
  obtain ⟨j, hj, l, hl, rfl⟩ := pack_find w (hxz.trans hz)
  obtain ⟨k, hk, r, hr, rfl⟩ := pack_find w hz
  rw [pack_at w W hj hl, pack_at w W hk hr]
  have ord : j ≤ k := by
    by_contra! h
    have sep : pos0 w (k+1) ≤ pos0 w j := pack_mono w h
    rw [pack_succ] at sep
    omega
  rcases ord.eq_or_lt with h|h
  · subst k
    have gap := pack_gap (hp j hj) (dv j hj) (show l < r by omega) ha
    have bp := Nat.zero_le (b / w j)
    omega
  have eq : w j * (W/w j) = W := (Nat.mul_comm _ _).trans (Nat.div_mul_cancel (dv j hj))
  have gap := (pack_gap (hp j hj) (dv j hj) hl ha).trans_eq eq
  have next : (j+1)*W ≤ k*W := Nat.mul_le_mul_right _ h
  rw [Nat.succ_mul] at next
  have bp := Nat.zero_le (b / w k)
  omega

private lemma pack_tally {m W : ℕ} (w : ℕ → ℕ) (dv : ∀ j < m, w j ∣ W)
    (F : ℕ → ℕ → ℝ) :
    (∑ x ∈ range (pos0 w m), ∑ a ∈ range W, F x (packScore w W m x a)) =
      ∑ r ∈ range W, mass (m:=m) w (fun j => F (src0 w W j r) (j*W+r)) := by
  unfold mass
  rw [pack_chunks, sum_comm (s := range W) (t := range m)]
  refine sum_congr rfl fun j hj => ?_
  refine Eq.trans ?_ (pack_count (dv j (mem_range.mp hj)) (pos0 w j) (j*W) F)
  refine sum_congr rfl fun l hl => sum_congr rfl fun a _ => ?_
  rw [pack_at w W (mem_range.mp hj) (mem_range.mp hl)]

lemma pack {m M N W : ℕ} [NeZero W] [NeZero N] (w : ℕ → ℕ)
    (lo : ∀ j < m, N ≤ w j) (dv : ∀ j < m, w j ∣ W) (tot : pos0 w m = M) :
    ∃ Y : Fin M → Fin W → ℕ,
      (∀ x z : Fin M, x < z → ∀ a b, Y x a < Y z b) ∧
      (∀ j < m, ∀ r < W, src0 w W j r < M) ∧
      ∀ F : ℕ → ℕ → ℝ, (∑ x, ∑ a, F x.val (Y x a)) =
        ∑ r ∈ range W, mass (m:=m) w (fun j => F (src0 w W j r) (j*W+r)) := by
  have hp (j : ℕ) (hj : j < m) : 0 < w j := (NeZero.pos N).trans_le (lo j hj)
  refine ⟨fun x a => packScore w W m x.val a.val, ?_, ?_, ?_⟩
  · intro x z h a b
    exact pack_strict w hp dv (show x.val < z.val from h)
      (z.isLt.trans_eq tot.symm) a.isLt b.val
  · intro j hj r hr
    have eq : w j * (W/w j) = W := (Nat.mul_comm _ _).trans (Nat.div_mul_cancel (dv j hj))
    have qp : 0 < W/w j := by
      have := NeZero.pos W
      by_contra! h
      rw [show W/w j = 0 from Nat.eq_zero_of_le_zero h, Nat.mul_zero] at eq
      omega
    have small : r/(W/w j) < w j := (Nat.div_lt_iff_lt_mul qp).mpr (hr.trans_eq eq.symm)
    have bound : pos0 w (j+1) ≤ pos0 w m := pack_mono w hj
    rw [pack_succ, tot] at bound
    unfold src0
    omega
  · intro F
    calc
      _ = ∑ x : Fin M, ∑ a ∈ range W, F x.val (packScore w W m x.val a) :=
        sum_congr rfl fun x _ =>
          Fin.sum_univ_eq_sum_range (fun a => F x.val (packScore w W m x.val a)) W
      _ = ∑ x ∈ range M, ∑ a ∈ range W, F x (packScore w W m x a) :=
        Fin.sum_univ_eq_sum_range (fun x => ∑ a ∈ range W, F x (packScore w W m x a)) M
      _ = _ := by rw [← tot]; exact pack_tally w dv F

end
end UFans

open Finset
open scoped BigOperators

namespace UFans
noncomputable section

-- Each vertex occurs at most twice among the endpoints on the path from 0 to j.
private lemma path_distance {m P : ℕ} (h v : ℕ → ℝ) (nv : ∀ j < m, 0 ≤ v j)
    (d : ∀ j : ℕ, j+1 < m → (h (j+1)-h j)^2 ≤ 2*(P:ℝ)*(v j+v (j+1)))
    (j : ℕ) (hj : j < m) :
    (h j - h 0)^2 ≤ (m:ℝ) * (4*(P:ℝ) * ∑ i ∈ range m, v i) := by
  have prefix_le (k : ℕ) (hk : k ≤ m) : (∑ i ∈ range k, v i) ≤ ∑ i ∈ range m, v i :=
    sum_le_sum_of_subset_of_nonneg (range_mono hk) fun i hi _ => nv i (mem_range.mp hi)
  have right : (∑ i ∈ range j, v (i+1)) ≤ ∑ i ∈ range m, v i := by
    refine le_trans ?_ (prefix_le (j+1) hj)
    rw [sum_range_succ']
    exact le_add_of_nonneg_right (nv 0 ((Nat.zero_le j).trans_lt hj))
  have step : (∑ i ∈ range j, (h (i+1)-h i)^2) ≤ 4*(P:ℝ) * ∑ i ∈ range m, v i := by
    calc
      _ ≤ ∑ i ∈ range j, 2*(P:ℝ)*(v i+v (i+1)) :=
        sum_le_sum fun i hi => d i (lt_of_le_of_lt (Nat.succ_le_of_lt (mem_range.mp hi)) hj)
      _ = 2*(P:ℝ) * ((∑ i ∈ range j, v i) + (∑ i ∈ range j, v (i+1))) := by
        rw [← mul_sum, sum_add_distrib]
      _ ≤ 2*(P:ℝ) * ((∑ i ∈ range m, v i) + (∑ i ∈ range m, v i)) :=
        mul_le_mul_of_nonneg_left (add_le_add (prefix_le j hj.le) right) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ (j:ℝ) * (∑ i ∈ range j, (h (i+1)-h i)^2) := by
      simpa only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one,
        sum_range_sub h j] using
        sum_mul_sq_le_sq_mul_sq (range j) (fun _ => (1:ℝ)) (fun i => h (i+1)-h i)
    _ ≤ _ := mul_le_mul (by exact_mod_cast hj.le) step
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

private lemma path_anchor {m N P : ℕ} (w : ℕ → ℕ)
    (lo : ∀ j < m, N ≤ w j) (hi : ∀ j < m, w j ≤ 2*N)
    (h v : ℕ → ℝ) (nv : ∀ j < m, 0 ≤ v j)
    (d : ∀ j : ℕ, j+1 < m → (h (j+1)-h j)^2 ≤ 2*(P:ℝ)*(v j+v (j+1))) :
    mass (m:=m) w (fun j => (h j - h 0)^2) ≤ 8*((m:ℝ)^2*P*mass (m:=m) w v) := by
  have hlow : (N:ℝ) * (∑ i ∈ range m, v i) ≤ mass (m:=m) w v := by
    unfold mass
    rw [mul_sum]
    refine sum_le_sum fun i hi' => mul_le_mul_of_nonneg_right ?_ (nv i (mem_range.mp hi'))
    exact_mod_cast lo i (mem_range.mp hi')
  calc
    _ ≤ ∑ _j ∈ range m, 8*(m:ℝ)*P * mass (m:=m) w v := by
      unfold mass
      refine sum_le_sum fun j hj' => ?_
      have hj := mem_range.mp hj'
      calc
        _ ≤ (2*(N:ℝ)) * ((m:ℝ) * (4*(P:ℝ) * ∑ i ∈ range m, v i)) :=
          mul_le_mul (by exact_mod_cast hi j hj) (path_distance h v nv d j hj)
            (sq_nonneg _) (by positivity)
        _ = 8*(m:ℝ)*P * ((N:ℝ) * (∑ i ∈ range m, v i)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

private lemma path_center {m : ℕ} (w : ℕ → ℕ) (h : ℕ → ℝ) {a M : ℝ}
    (wt : (∑ j ∈ range m, (w j:ℝ)) = M) (ha : mass (m:=m) w h = M*a) (z : ℝ) :
    mass (m:=m) w (fun j => (h j-a)^2) + M*(a-z)^2 =
      mass (m:=m) w (fun j => (h j-z)^2) := by
  have expand (b : ℝ) :
      mass (m:=m) w (fun j => (h j-b)^2) =
        mass (m:=m) w (fun j => (h j)^2) - (2*b)*mass (m:=m) w h + b^2*M := by
    unfold mass
    rw [← wt, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [expand a, expand z, ha]
  ring

private lemma path_cross (m : ℕ) (w : ℕ → ℕ) (f h : ℕ → ℝ) (a e : ℝ) :
    2*e * mass (m:=m) w (fun j => f j * h j) ≤
      e^2 * mass (m:=m) w (fun j => (f j)^2) +
        mass (m:=m) w (fun j => (h j-a)^2) + (2*e*a) * mass (m:=m) w f := by
  unfold mass
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  linarith only [mul_nonneg (Nat.cast_nonneg (w j) : (0:ℝ) ≤ w j)
    (sq_nonneg (e*f j - (h j-a)))]

private lemma path_finish {e M a B F F₂ H₂ R X : ℝ} (he : 0 < e) (hm : 0 < M)
    (hx : 0 ≤ X) (hr : R ≤ 8*X) (ha : M*a^2 ≤ H₂)
    (hb : 2*e*B ≤ e^2*F₂ + R + (2*e*a)*F) :
    B ≤ e/2 * (F₂ + H₂) + 1/(e*M) * F^2 + 10/e * X := by
  have mean : (2*e*a)*F ≤ e^2*H₂ + F^2/M := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left ha (sq_nonneg e)) le_rfl)
    rw [← sub_le_iff_le_add', le_div_iff₀ hm]
    linarith only [sq_nonneg (e*M*a-F)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*e by positivity)
  calc
    _ ≤ e^2*F₂ + 8*X + (e^2*H₂ + F^2/M) :=
      hb.trans (add_le_add (add_le_add le_rfl hr) mean)
    _ ≤ e^2*(F₂ + H₂) + 2*(F^2/M) + 20*X := by
      linarith only [hx, div_nonneg (sq_nonneg F) hm.le]
    _ = _ := by field_simp; ring

/-- Subtract the weighted mean of h before estimating the correlation.
The residual variance is bounded by the squared distance to the first vertex. -/
lemma path_bound {m M N P : ℕ} [NeZero M] [NeZero N] [NeZero P] {e : ℝ} (he : 0 < e)
    (w : ℕ → ℕ) (lo : ∀ j < m, N ≤ w j) (hi : ∀ j < m, w j ≤ 2*N) (tot : pos0 w m = M)
    (f h v : ℕ → ℝ) (nv : ∀ j < m, 0 ≤ v j)
    (d : ∀ j : ℕ, j+1 < m → (h (j+1)-h j)^2 ≤ 2*(P:ℝ)*(v j+v (j+1))) :
    mass (m:=m) w (fun j => f j * h j) ≤
    e/2 * (mass (m:=m) w (fun j => (f j)^2) + mass (m:=m) w (fun j => (h j)^2)) +
    1/(e*M) * (mass (m:=m) w f)^2 +
    (10*(m:ℝ)^2*P/e) * mass (m:=m) w v := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have wt : (∑ j ∈ range m, (w j:ℝ)) = (M:ℝ) := by
    unfold pos0 at tot
    exact_mod_cast tot
  let a := mass (m:=m) w h / (M:ℝ)
  have ha : mass (m:=m) w h = (M:ℝ)*a := (mul_div_cancel₀ _ hm.ne').symm
  have center := path_center w h wt ha
  have nn : 0 ≤ mass (m:=m) w (fun j => (h j-a)^2) :=
    sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have mean : (M:ℝ)*a^2 ≤ mass (m:=m) w (fun j => (h j)^2) := by
    have z := center 0
    simp only [sub_zero] at z
    exact (le_add_of_nonneg_left nn).trans_eq z
  have residual : mass (m:=m) w (fun j => (h j-a)^2) ≤ 8*((m:ℝ)^2*P*mass (m:=m) w v) := by
    refine le_trans ?_ (path_anchor w lo hi h v nv d)
    rw [← center (h 0)]
    exact le_add_of_nonneg_right (mul_nonneg hm.le (sq_nonneg _))
  have vn : 0 ≤ mass (m:=m) w v :=
    sum_nonneg fun j hj => mul_nonneg (Nat.cast_nonneg _) (nv j (mem_range.mp hj))
  refine (path_finish he hm (by positivity) residual mean (path_cross m w f h a e)).trans_eq ?_
  ring

end
end UFans

open Finset
open scoped BigOperators

namespace UFans
noncomputable section

private lemma mesh_bounds {k N : ℕ} (s : Fin k → Fin N) (j : ℕ) :
    N ≤ mW s j ∧ mW s j ≤ 2*N := by
  have aux (a : ℕ) (ha : a ≤ N) :
      N ≤ (if j % (k+2) = 0 then N+a else if j % (k+2) = k+1 then 2*N-a else N) ∧
      (if j % (k+2) = 0 then N+a else if j % (k+2) = k+1 then 2*N-a else N) ≤ 2*N := by
    split_ifs <;> omega
  refine aux (if h : j/(k+2) < k then (s ⟨j/(k+2), h⟩).val else 0) ?_
  split
  · exact (s _).isLt.le
  · exact Nat.zero_le _

lemma mW_lo {k N : ℕ} (s : Fin k → Fin N) (j : ℕ) : N ≤ mW s j :=
  (mesh_bounds s j).1

lemma mW_hi {k N : ℕ} (s : Fin k → Fin N) (j : ℕ) : mW s j ≤ 2*N :=
  (mesh_bounds s j).2

private lemma mesh_blocks {A : Type} [AddCommMonoid A] (k L : ℕ) (H : ℕ → A) :
    (∑ x ∈ range (k*L), H x) = ∑ i : Fin k, ∑ j ∈ range L, H (i.val*L+j) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range L, H (i*L+j)) k]
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]

private lemma mesh_ends {A : Type} [AddCommMonoid A] (k b : ℕ) (H : ℕ → A) :
    (∑ j ∈ range (k+2), H (b+j)) =
      H b + H (b+(k+1)) + ∑ j ∈ range k, H (b+(j+1)) := by
  rw [sum_range_succ _ (k+1), sum_range_succ' _ k, Nat.add_zero]
  ac_rfl

private lemma mesh_at {k N : ℕ} (s : Fin k → Fin N) (i : Fin k) (j : ℕ) (hj : j < k+2) :
    mW s (i.val*(k+2)+j) =
      if j = 0 then N+(s i).val else if j = k+1 then 2*N-(s i).val else N := by
  have md : (i.val*(k+2)+j) % (k+2) = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have dv : (i.val*(k+2)+j) / (k+2) = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < k+2),
      Nat.div_eq_of_lt hj, zero_add]
  have hi : (i.val*(k+2)+j) / (k+2) < k := by rw [dv]; exact i.isLt
  have idx : (⟨(i.val*(k+2)+j) / (k+2), hi⟩ : Fin k) = i := Fin.ext dv
  simp only [mW, md, dif_pos hi, idx]

private lemma mesh_left {k N : ℕ} (s : Fin k → Fin N) (i : Fin k) :
    mW s (i.val*(k+2)) = N+(s i).val := by
  simpa only [Nat.add_zero, if_true] using mesh_at s i 0 (by omega)

private lemma mesh_pair {k N : ℕ} (s : Fin k → Fin N) (i : Fin k) :
    mW s (i.val*(k+2)) + mW s (i.val*(k+2)+(k+1)) = 3*N := by
  rw [mesh_left, mesh_at s i (k+1) (by omega), if_neg (by omega : k+1 ≠ 0), if_pos rfl]
  have ha := (s i).isLt
  omega

private lemma mesh_middle {k N : ℕ} (s : Fin k → Fin N) (i : Fin k) (j : ℕ) (hj : j < k) :
    mW s (i.val*(k+2)+(j+1)) = N := by
  rw [mesh_at s i (j+1) (by omega), if_neg (by omega : j+1 ≠ 0),
    if_neg (by omega : j+1 ≠ k+1)]

private lemma mesh_run {k N : ℕ} (s : Fin k → Fin N) (i : Fin k) (t : ℕ) (ht : t ≤ k) :
    (∑ j ∈ range t, mW s (i.val*(k+2)+(j+1))) = t*N := by
  calc
    _ = ∑ _j ∈ range t, N :=
      sum_congr rfl fun j hj => mesh_middle s i j ((mem_range.mp hj).trans_le ht)
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]

private lemma mesh_start {k N : ℕ} (s : Fin k → Fin N) (n : ℕ) (hn : n ≤ k) :
    pos0 (mW s) (n*(k+2)) = n*((k+3)*N) := by
  have row (i : Fin k) : (∑ j ∈ range (k+2), mW s (i.val*(k+2)+j)) = (k+3)*N := by
    rw [mesh_ends, mesh_pair, mesh_run s i k le_rfl, Nat.add_mul k 3 N, add_comm]
  rw [pos0, mesh_blocks]
  calc
    _ = ∑ _i : Fin n, (k+3)*N := sum_congr rfl fun i _ => row ⟨i.val, i.isLt.trans_le hn⟩
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

lemma mW_sum {k N : ℕ} (s : Fin k → Fin N) : pos0 (mW s) (k*(k+2)) = k*((k+3)*N) :=
  mesh_start s k le_rfl

private lemma mesh_pos {k N : ℕ} (s : Fin k → Fin N) (i : Fin k) (j : ℕ) (hj : j < k) :
    pos0 (mW s) (i.val*(k+2)+(j+1)) = i.val*((k+3)*N) + ((j+1)*N + (s i).val) := by
  have base := mesh_start s i.val i.isLt.le
  unfold pos0 at base ⊢
  rw [sum_range_add _ (i.val*(k+2)) (j+1), base, sum_range_succ' _ j, Nat.add_zero (i.val*(k+2)),
    mesh_left, mesh_run s i j hj.le, Nat.add_mul j 1 N, one_mul]
  omega

private def meshEdge {k N : ℕ} (s : Fin k → Fin N) (h : ℕ → ℝ) (i : Fin k) : ℝ :=
  (mW s (i.val*(k+2)) : ℝ) * h (i.val*(k+2)) +
  (mW s (i.val*(k+2)+(k+1)) : ℝ) * h (i.val*(k+2)+(k+1))

private lemma mesh_mass {k N : ℕ} (s : Fin k → Fin N) (h : ℕ → ℝ) :
    mass (m := k*(k+2)) (mW s) h = (∑ i, meshEdge s h i) +
      (N : ℝ) * ∑ i : Fin k, ∑ j ∈ range k, h (i.val*(k+2)+(j+1)) := by
  rw [mass, mesh_blocks, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mesh_ends k (i.val*(k+2)) (fun j => (mW s j : ℝ) * h j), mul_sum]
  refine congrArg ((meshEdge s h i) + ·) (sum_congr rfl fun j hj => ?_)
  rw [mesh_middle s i j (mem_range.mp hj)]

-- The two end widths in every block have sum 3N, independently of the phase.
private lemma mesh_boundary {k N : ℕ} (s : Fin k → Fin N) (h : ℕ → ℝ) :
    (∑ i, meshEdge s h i)^2 ≤ 3*(k : ℝ)*N *
      mass (m := k*(k+2)) (mW s) (fun j => (h j)^2) := by
  let q (j : ℕ) := (h j)^2
  have cs (x y a b : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      (x*a+y*b)^2 ≤ (x+y)*(x*a^2+y*b^2) := by
    linarith only [mul_nonneg (mul_nonneg hx hy) (sq_nonneg (a-b))]
  have pair (i : Fin k) : (meshEdge s h i)^2 ≤ 3*(N : ℝ) * meshEdge s q i := by
    have p : (mW s (i.val*(k+2)) : ℝ) + (mW s (i.val*(k+2)+(k+1)) : ℝ) = 3*(N : ℝ) := by
      exact_mod_cast mesh_pair s i
    rw [← p]
    unfold meshEdge q
    exact cs _ _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have edges : (∑ i, meshEdge s q i) ≤ mass (m := k*(k+2)) (mW s) q := by
    rw [mesh_mass]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
      (sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _))
  have bound := sq_sum_le_card_mul_sum_sq (s := univ) (f := meshEdge s h)
  rw [card_univ, Fintype.card_fin] at bound
  calc
    _ ≤ (k : ℝ) * ∑ i, (meshEdge s h i)^2 := bound
    _ ≤ (k : ℝ) * ∑ i, 3*(N : ℝ) * meshEdge s q i :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => pair i) (Nat.cast_nonneg _)
    _ = 3*(k : ℝ)*N * ∑ i, meshEdge s q i := by rw [← mul_sum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left edges (by positivity)

private def meshInner {k N : ℕ} (W : ℕ) (f : ℕ → ℝ) (s : Fin k → Fin N) (r : ℕ) : ℝ :=
  ∑ i : Fin k, ∑ j ∈ range k, f (i.val*((k+3)*N) + ((j+1)*N + (s i).val + r/(W/N)))

private lemma mesh_point {k N : ℕ} (W : ℕ) (f : ℕ → ℝ) (s : Fin k → Fin N) (r : ℕ) :
    (mass (m := k*(k+2)) (mW s) (fun j => f (src0 (mW s) W j r)))^2 ≤
    6*(k : ℝ)*N * mass (m := k*(k+2)) (mW s) (fun j => (f (src0 (mW s) W j r))^2) +
    2*(N : ℝ)^2 * (meshInner W f s r)^2 := by
  let h (j : ℕ) := f (src0 (mW s) W j r)
  let A := ∑ i, meshEdge s h i
  let V := mass (m := k*(k+2)) (mW s) (fun j => (h j)^2)
  have inside : (∑ i : Fin k, ∑ j ∈ range k, h (i.val*(k+2)+(j+1))) = meshInner W f s r := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
    have lt := mem_range.mp hj
    unfold h src0
    rw [mesh_middle s i j lt, mesh_pos s i j lt, Nat.add_assoc]
  have ends : A^2 ≤ 3*(k : ℝ)*N * V := mesh_boundary s h
  have parts : mass (m := k*(k+2)) (mW s) h = A + (N : ℝ)*meshInner W f s r := by
    rw [mesh_mass, inside]
  change (mass (m := k*(k+2)) (mW s) h)^2 ≤
    6*(k : ℝ)*N * V + 2*(N : ℝ)^2 * (meshInner W f s r)^2
  rw [parts]
  linarith only [ends, sq_nonneg (A - (N : ℝ)*meshInner W f s r)]

private lemma mesh_interior {k N W : ℕ} [NeZero k] [NeZero N] [NeZero W]
    (nd : N ∣ W) (f : ℕ → ℝ) (hf : (∑ x ∈ range (k*((k+3)*N)), f x) = 0)
    (r : ℕ) (hr : r < W) :
    (𝔼 s : Fin k → Fin N, 2*(N : ℝ)^2 * (meshInner W f s r)^2) ≤
    32*(k : ℝ)*N * (∑ x ∈ range (k*((k+3)*N)), (f x)^2) := by
  have dp : 0 < W/N := Nat.div_pos (Nat.le_of_dvd (NeZero.pos W) nd) (NeZero.pos N)
  have lt : r/(W/N) < N := by
    apply (Nat.div_lt_iff_lt_mul dp).mpr
    rwa [Nat.mul_comm N, Nat.div_mul_cancel nd]
  let u : Fin N := ⟨r/(W/N), lt⟩
  let F (i : Fin k) (j : ℕ) := f (i.val*((k+3)*N)+j)
  have zero : (∑ i, ∑ j ∈ range ((k+3)*N), F i j) = 0 :=
    (mesh_blocks k ((k+3)*N) f).symm.trans hf
  have energy : (∑ i, ∑ j ∈ range ((k+3)*N), (F i j)^2) =
      ∑ x ∈ range (k*((k+3)*N)), (f x)^2 :=
    (mesh_blocks k ((k+3)*N) (fun x => (f x)^2)).symm
  have h := phase F zero u
  rw [energy] at h
  change (𝔼 s : Fin k → Fin N, (meshInner W f s r)^2) * (N : ℝ) ≤
    16*(k : ℝ)*(∑ x ∈ range (k*((k+3)*N)), (f x)^2) at h
  rw [← mul_expect]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) N)]

private lemma mesh_energy {k N W : ℕ} [NeZero N] [NeZero W]
    (dv : ∀ a : ℕ, 0 < a → a ≤ 2*N → a ∣ W)
    (f : ℕ → ℝ) (s : Fin k → Fin N) :
    (∑ r ∈ range W, mass (m := k*(k+2)) (mW s) (fun j => (f (src0 (mW s) W j r))^2)) =
    (W : ℝ) * (∑ x ∈ range (k*((k+3)*N)), (f x)^2) := by
  obtain ⟨Y, _, _, formula⟩ := pack (m := k*(k+2)) (N := N) (W := W) (mW s)
    (fun j _ => mW_lo s j)
    (fun j _ => dv _ ((NeZero.pos N).trans_le (mW_lo s j)) (mW_hi s j)) (mW_sum s)
  refine (formula (fun x _ => (f x)^2)).symm.trans ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun x => (f x)^2)]

lemma phase_total {k N W : ℕ} [NeZero k] [NeZero N] [NeZero W]
    (dv : ∀ a : ℕ, 0 < a → a ≤ 2*N → a ∣ W)
    (f : ℕ → ℝ) (hf : (∑ x ∈ range (k*((k+3)*N)), f x) = 0) :
    (𝔼 s : Fin k → Fin N, ∑ r ∈ range W,
      (mass (m:=k*(k+2)) (mW s) (fun j => f (src0 (mW s) W j r)))^2) ≤
    64 * (W:ℝ) * (↑((k+3)*N:ℕ) : ℝ) * (∑ x ∈ range (k*((k+3)*N)), (f x)^2) := by
  let E := ∑ x ∈ range (k*((k+3)*N)), (f x)^2
  have en : 0 ≤ E := sum_nonneg fun x _ => sq_nonneg _
  have nd : N ∣ W := dv N (NeZero.pos N) (by omega)
  have bound (s : Fin k → Fin N) :
      (∑ r ∈ range W, (mass (m := k*(k+2)) (mW s) (fun j => f (src0 (mW s) W j r)))^2) ≤
      6*(k : ℝ)*N * ((W : ℝ)*E) + ∑ r ∈ range W, 2*(N : ℝ)^2 * (meshInner W f s r)^2 := by
    refine (sum_le_sum (s := range W) (fun r _ => mesh_point W f s r)).trans_eq ?_
    rw [sum_add_distrib, ← mul_sum, mesh_energy dv f s]
  have h := expect_le_expect (s := univ) (fun s _ => bound s)
  rw [expect_add_distrib, Fintype.expect_const] at h
  refine h.trans ?_
  rw [expect_sum_comm]
  have rest := sum_le_sum (s := range W) (fun r hr =>
    mesh_interior nd f hf r (mem_range.mp hr))
  rw [sum_const, card_range, nsmul_eq_mul] at rest
  refine (add_le_add le_rfl rest).trans ?_
  change 6*(k : ℝ)*N * ((W : ℝ)*E) + W*(32*(k : ℝ)*N*E) ≤
      64 * (W : ℝ) * (↑((k+3)*N : ℕ) : ℝ) * E
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  have nn : 0 ≤ (W : ℝ)*N*E := mul_nonneg (by positivity) en
  linarith only [nn, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) nn]

end
end UFans

open Finset
open scoped BigOperators
namespace UFans
noncomputable section
variable {B : Type} [Fintype B] [Nonempty B]
    {m M N W P : ℕ} [NeZero M] [NeZero N] [NeZero W] [NeZero P]

def avg (c : B → ℕ) (W : ℕ) (g : ℕ → ℝ) (z : ℕ) : ℝ := 𝔼 b, g (z+c b*W)
def var0 (c : B → ℕ) (W : ℕ) (g : ℕ → ℝ) (z : ℕ) : ℝ :=
  𝔼 b, (g (z+c b*W) - avg c W g z)^2
def sq0 (c : B → ℕ) (W : ℕ) (g : ℕ → ℝ) (z : ℕ) : ℝ :=
  𝔼 b, (g (z+c b*W))^2

lemma point_cost {c : B → ℕ} (hc : Rich P c) (W : ℕ) (g : ℕ → ℝ) (z i : ℕ) (hi : i ≤ 1) :
    (g (z+i*W) - avg c W g z)^2 ≤ (P:ℝ) * var0 c W g z := by
  have a := mul_le_mul_of_nonneg_right (hc.2 i hi) (sq_nonneg (g (z+i*W) - avg c W g z))
  rw [one_mul, mul_assoc, expect_mul] at a
  refine a.trans (mul_le_mul_of_nonneg_left (expect_le_expect ?_) (Nat.cast_nonneg P))
  intro b _
  split_ifs with h
  · rw [h,one_mul]
  rw [zero_mul]
  exact sq_nonneg _

lemma near {c : B → ℕ} (hc : Rich P c) (W : ℕ) (g : ℕ → ℝ) (r j : ℕ) :
    (avg c W g ((j+1)*W+r) - avg c W g (j*W+r))^2 ≤
      2*(P:ℝ)*(var0 c W g (j*W+r) + var0 c W g ((j+1)*W+r)) := by
  have a := point_cost hc W g (j*W+r) 1 le_rfl
  have b := point_cost hc W g ((j+1)*W+r) 0 (by decide)
  rw [show j*W+r+1*W=(j+1)*W+r by ring] at a
  rw [zero_mul, add_zero] at b
  nlinarith only [a,b,sq_nonneg ((g ((j+1)*W+r) - avg c W g (j*W+r)) +
    (g ((j+1)*W+r) - avg c W g ((j+1)*W+r)))]

lemma runseq {e : ℝ} (he : 0 < e) {c : B → ℕ} (hc : Rich P c)
    (w : ℕ → ℕ) (lo : ∀ j < m, N ≤ w j) (hi : ∀ j < m, w j ≤ 2*N)
    (tot : pos0 w m = M) (f g : ℕ → ℝ) (r W : ℕ) :
    mass (m:=m) w (fun j => f (src0 w W j r) * avg c W g (j*W+r)) ≤
    e/2 * (mass (m:=m) w (fun j => (f (src0 w W j r))^2) +
      mass (m:=m) w (fun j => sq0 c W g (j*W+r))) +
    1/(e*M) * (mass (m:=m) w (fun j => f (src0 w W j r)))^2 +
    (10*(m:ℝ)^2*P/e) * mass (m:=m) w (fun j => var0 c W g (j*W+r)) := by
  refine (path_bound (P:=P) he w lo hi tot (fun j => f (src0 w W j r))
    (fun j => avg c W g (j*W+r)) (fun j => var0 c W g (j*W+r))
    (fun _ _ => expect_nonneg fun _ _ => sq_nonneg _) (fun j _ => near hc W g r j)).trans ?_
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ?_) (by positivity)) le_rfl) le_rfl
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (jensen (fun b => g (j*W+r+c b*W))) (Nat.cast_nonneg _)

def score (Y : Fin M → Fin W → ℕ) (c : B → ℕ) (x : Fin M) (b : Fin W × B) :=
  Y x b.1 + c b.2 * W

lemma var_mean (c : B → ℕ) (g : ℕ → ℝ) (Y : Fin M → Fin W → ℕ) (x : Fin M) :
    (𝔼 a, var0 c W g (Y x a)) ≤ 𝔼 b, (g (score Y c x b) - 𝔼 u, g (score Y c x u))^2 := by
  let t := 𝔼 u, g (score Y c x u)
  change _ ≤ 𝔼 b, (g (score Y c x b) - t)^2
  rw [eprod]
  apply expect_le_expect
  intro a _
  let z := Y x a
  let f (b : B) := g (z + c b * W)
  let u := 𝔼 b, f b
  change (𝔼 b, (f b - u)^2) ≤ 𝔼 b, (f b - t)^2
  simp only [sub_sq, expect_add_distrib, expect_sub_distrib, Fintype.expect_const,
    ← expect_mul, ← mul_expect]
  unfold u
  linarith only [sq_nonneg ((𝔼 b, f b) - t)]

lemma gridavg (f : Fin M → Fin W → ℝ) :
    (𝔼 x, 𝔼 a, f x a) * ((M:ℝ)*W) = ∑ x, ∑ a, f x a := by
  simp only [expect_eq_sum_div_card,card_univ,Fintype.card_fin,← sum_div]
  have mp := Nat.pos_of_ne_zero (NeZero.ne M)
  have wp := Nat.pos_of_ne_zero (NeZero.ne W)
  field_simp

lemma raw_link {e : ℝ} (he : 0 < e) {c : B → ℕ} (hc : Rich P c)
    (w : ℕ → ℕ) (lo : ∀ j < m, N ≤ w j) (hi : ∀ j < m, w j ≤ 2*N)
    (tot : pos0 w m = M) (f g : ℕ → ℝ) (Y : Fin M → Fin W → ℕ)
    (packY : ∀ F : ℕ → ℕ → ℝ, (∑ x, ∑ a, F x.val (Y x a)) =
        ∑ r ∈ range W, mass (m:=m) w (fun j => F (src0 w W j r) (j*W+r))) :
    (𝔼 x, 𝔼 b, f x.val * g (score Y c x b)) * ((M:ℝ)*W) ≤
      (e/2 * ((𝔼 x : Fin M, (f x.val)^2) + (𝔼 x, 𝔼 b, (g (score Y c x b))^2))) * ((M:ℝ)*W) +
      1/(e*M) * (∑ r ∈ range W, (mass (m:=m) w (fun j => f (src0 w W j r)))^2) +
      (10*(m:ℝ)^2*P/e) * (𝔼 x, 𝔼 b, (g (score Y c x b) - 𝔼 u, g (score Y c x u))^2) * ((M:ℝ)*W) := by
  have a := sum_le_sum (s := range W) (fun r _ => runseq he hc w lo hi tot f g r W)
  simp only [sum_add_distrib, ← mul_sum] at a
  rw [← packY (fun i z => f i * avg c W g z), ← packY (fun i _ => (f i)^2),
    ← packY (fun _ z => sq0 c W g z), ← packY (fun _ z => var0 c W g z)] at a
  rw [← gridavg, ← gridavg, ← gridavg, ← gridavg] at a
  have vd := expect_le_expect (s := univ) fun x _ => var_mean c g Y x
  have cr (x : Fin M) : (𝔼 a, f x.val * avg c W g (Y x a)) =
      𝔼 b, f x.val * g (score Y c x b) := by
    rw [eprod]
    simp only [avg,mul_expect,score]
  have ss (x : Fin M) : (𝔼 a, sq0 c W g (Y x a)) = 𝔼 b, (g (score Y c x b))^2 := by
    rw [eprod]
    rfl
  simp only [cr,ss,Fintype.expect_const] at a
  refine a.trans (add_le_add (le_of_eq (by ring)) ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left vd (by positivity)) (by positivity)

lemma close_link {k R W : ℕ} {e : ℝ} (he : 0 < e) (hk : 128 ≤ e^2*k)
    (mp : 0 < M) (wp : 0 < W) (size : M = k*R)
    {a b d v l z : ℝ} (bn : 0 ≤ b) (dn : 0 ≤ d)
    (err : z ≤ 64 * W * R * ((M:ℝ)*b))
    (raw : a * ((M:ℝ)*W) ≤ (e/2 * (b+d)) * ((M:ℝ)*W) + 1/(e*M)*z + l*v*((M:ℝ)*W)) :
    a ≤ e*(b+d)+l*v := by
  have e0 : 1/(e*M)*z ≤ (e/2*b)*((M:ℝ)*W) := by
    rw [one_div, inv_mul_le_iff₀ (by positivity : 0 < e * M)]
    refine err.trans ?_
    have t := mul_le_mul_of_nonneg_right hk (show 0 ≤ (W:ℝ)*R*M*b by positivity)
    have q : (M:ℝ) = (k:ℝ)*R := by exact_mod_cast size
    have r := congrArg (fun m : ℝ => e^2*W*M*b*m) q
    linarith only [t,r]
  apply le_of_mul_le_mul_right _ (show 0 < (M:ℝ)*W by positivity)
  linarith only [e0,raw,show 0 ≤ e*d*((M:ℝ)*W) by positivity]

lemma use_link {e : ℝ} {k : ℕ} [NeZero k] (he : 0 < e) (hk : 128 ≤ e^2*k)
    (dv : ∀ a : ℕ, 0 < a → a ≤ 2*N → a ∣ W)
    (size : M = k*((k+3)*N)) (hm : m = k*(k+2))
    {c : B → ℕ} (hc : Rich P c)
    (Y : (Fin k → Fin N) → Fin M → Fin W → ℕ)
    (packY : ∀ s, ∀ F : ℕ → ℕ → ℝ, (∑ x, ∑ a, F x.val (Y s x a)) =
        ∑ r ∈ range W, mass (m:=m) (mW s) (fun j => F (src0 (mW s) W j r) (j*W+r))) :
    Cost (fun s => score (Y s) c) e (10*(m:ℝ)^2*P/e) := by
  subst m
  intro f hf g
  let G (j : ℕ) := if h : j < M then f ⟨j,h⟩ else 0
  have eq (x : Fin M) : G x.val = f x := by simp [G]
  have count (p : ℝ → ℝ) : (∑ i ∈ range (k*((k+3)*N)), p (G i)) =
      (M:ℝ) * (𝔼 x, p (f x)) := by
    rw [← size,← Fin.sum_univ_eq_sum_range (fun i => p (G i))]
    simp only [eq]
    simpa only [Fintype.card_fin] using (Fintype.card_mul_expect (fun x => p (f x))).symm
  have zero : (∑ i ∈ range (k*((k+3)*N)), G i) = 0 := by
    simpa only [hf,mul_zero] using count (fun a => a)
  have err := phase_total dv G zero
  rw [count (fun a => a^2)] at err
  have t := expect_le_expect (s := univ) fun s _ =>
    raw_link he hc (mW s) (fun j _ => mW_lo s j) (fun j _ => mW_hi s j)
      ((mW_sum s).trans size.symm) G (g s) (Y s) (packY s)
  simp only [eq,expect_add_distrib,← expect_mul,← mul_expect,Fintype.expect_const] at t
  refine close_link he hk (Nat.pos_of_ne_zero (NeZero.ne M))
    (Nat.pos_of_ne_zero (NeZero.ne W)) size (expect_nonneg fun _ _ => sq_nonneg _)
    (expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _) err ?_
  simpa only [← mul_expect] using t
end
end UFans

open UFans

theorem ulam_trace_phases {e : ℝ} (he : 0 < e) (P : ℕ) [NeZero P] :
    ∃ k : ℕ, 0 < k ∧ ∃ L : ℝ, 0 ≤ L ∧
      ∀ N : ℕ, [NeZero N] →
      ∃ W : ℕ, ∃ _ : NeZero W,
      ∃ Y : (Fin k → Fin N) → Fin (k*((k+3)*N)) → Fin W → ℕ,
        (∀ s, ∀ x z, x < z → ∀ a b, Y s x a < Y s z b) ∧
        ∀ {B : Type} [Fintype B] [Nonempty B] (c : B → ℕ), Rich P c →
          Cost (fun s => score (Y s) c) e L := by
  obtain ⟨k,hk⟩ := exists_nat_gt (128/e^2)
  have kpos : 0 < k := by exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 128/e^2) hk)
  haveI : NeZero k := ⟨kpos.ne'⟩
  let m := k*(k+2)
  refine ⟨k,kpos,10*(m:ℝ)^2*P/e,by positivity,?_⟩
  intro N hN
  let W := (2*N).factorial
  have pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  haveI : NeZero W := ⟨(Nat.factorial_pos _).ne'⟩
  haveI : NeZero (k*((k+3)*N)) := ⟨by positivity⟩
  have dv (a : ℕ) (ha : 0 < a) (au : a ≤ 2*N) : a ∣ W := Nat.dvd_factorial ha au
  have d (s : Fin k → Fin N) (j : ℕ) (_ : j < m) : mW s j ∣ W :=
    dv _ (pos.trans_le (mW_lo s j)) (mW_hi s j)
  choose Y hy using fun s : Fin k → Fin N =>
    pack (mW s) (fun j _ => mW_lo s j) (d s) (mW_sum s)
  refine ⟨W,inferInstance,Y,fun s => (hy s).1,?_⟩
  intro B _ _ c hr
  have enough : 128 ≤ e^2*k := by
    rw [mul_comm]
    exact ((div_lt_iff₀ (by positivity : 0 < e^2)).mp hk).le
  exact use_link he enough dv rfl rfl hr Y (fun s => (hy s).2.2)
