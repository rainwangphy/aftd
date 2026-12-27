import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013LocalLatticeComparison
import AFTD.Kb.Tcs.Op3013CalibratedWindowComparison
import AFTD.Kb.Tcs.Op3013BooleanWindowComparison
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013ReflectionDelayCover
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.LanguageMemSingleton

/-!
# op_3013_calibrated_residual

Topic: automata   Node: 8800a307d5bb

Provenance: helper lemma. OP-3013, arXiv:2612.05989, Theorem 4.1 and Section 5. General residual case of the calibrated upper bound. See the campaign scales.md for the grouping, memory and counting arguments.

For d<n and an advancing counter with letter labels, a family of at most 1000000100000000 n (floor(log₂ n)+1) admissible languages jointly excludes all prepared words satisfying the terminal trigger condition.
-/

namespace GateWidth

def depth (m x h : ℕ) := min ((m-x)/2) ((x-24-h)/2)
def cluster (m x h : ℕ) := 2^depth m x h
def freq (M X k i : ℕ) := X*k + (M/k)*(i+12)^2

end GateWidth

namespace GateWidth
open Finset

set_option maxHeartbeats 600000

theorem freq_bound (M : ℕ) (hm : 1 ≤ M) (m : ℕ) (he : m = Nat.log 2 M) :
    (∑ x ∈ range (m+1), ∑ h ∈ range (m+1),
      if h+24 ≤ x then freq M (2^x) (cluster m x h) (depth m x h) else 0) ≤
      1000000 * M * (m+1) := by
  let W (i : ℕ) := (M / 2^i) * ((i+12)^2+1)
  -- The bound W has a geometric tail even with integer quotients.
  have decay (i : ℕ) : 4 * W (i+1) ≤ 3 * W i := by
    have coef : 2 * ((i+1+12)^2+1) ≤ 3 * ((i+12)^2+1) := by
      calc
        _ ≤ 2 * ((i+1+12)^2+1) + (i^2 + 20*i + 95) := Nat.le_add_right _ _
        _ = _ := by ring
    have div : 2 * (M / 2^(i+1)) ≤ M / 2^i := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      exact Nat.mul_div_le _ _
    calc
      _ = (2 * (M / 2^(i+1))) * (2 * ((i+1+12)^2+1)) := by unfold W; ring
      _ ≤ (M / 2^i) * (3 * ((i+12)^2+1)) := Nat.mul_le_mul div coef
      _ = _ := by unfold W; ring
  have series (n : ℕ) : (∑ i ∈ range n, W i) + 4 * W n ≤ 580 * M := by
    induction n with
    | zero => norm_num [W]; omega
    | succ n ih =>
      rw [sum_range_succ]
      have h := decay n
      omega
  have pairs (n : ℕ) : (∑ i ∈ range (2*n), W (i/2)) = 2 * ∑ i ∈ range n, W i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2*n.succ = 2*n+1+1 by omega, sum_range_succ, sum_range_succ, ih,
        show (2*n+1)/2=n by omega, show (2*n)/2=n by omega, sum_range_succ]
      omega
  have line (n : ℕ) : (∑ i ∈ range (n+1), W ((n-i)/2)) ≤ 1160*M := by
    calc
      _ = ∑ i ∈ range (n+1), W (i/2) := sum_range_reflect (fun i => W (i/2)) (n+1)
      _ ≤ ∑ i ∈ range (2*(n+1)), W (i/2) :=
        sum_le_sum_of_subset (range_mono (by omega))
      _ ≤ _ := by rw [pairs]; have h := series (n+1); omega
  let F (x h : ℕ) :=
    if h+24 ≤ x then freq M (2^x) (cluster m x h) (depth m x h) else 0
  -- Bound a pair by the two possible values of the minimum in its depth.
  have cost (x h : ℕ) (hx : x ≤ m) :
      F x h ≤ W ((m-x)/2) + W ((x-24-h)/2) := by
    unfold F
    split
    · let i := depth m x h
      have di : i ≤ (m-x)/2 := min_le_left _ _
      have pw : 2^x * 2^i ≤ M / 2^i := by
        apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^i)).mpr
        rw [← pow_add, ← pow_add]
        refine (Nat.pow_le_pow_right Nat.zero_lt_two (show x+i+i ≤ m by omega)).trans ?_
        rw [he]
        exact Nat.pow_log_le_self 2 (by omega)
      refine le_trans (b := W i) ?_ ?_
      · change 2^x * 2^i + M / 2^i * (i+12)^2 ≤ M / 2^i * ((i+12)^2+1)
        rw [Nat.mul_add, Nat.mul_one]
        omega
      unfold i depth
      rcases le_total ((m-x)/2) ((x-24-h)/2) with a|a
      · rw [min_eq_left a]; exact Nat.le_add_right _ _
      rw [min_eq_right a]; exact Nat.le_add_left _ _
    exact Nat.zero_le _
  have row (x : ℕ) (hx : x ∈ range (m+1)) :
      (∑ h ∈ range (m+1), F x h) ≤ (m+1)*W ((m-x)/2) + 1160*M := by
    have xm : x ≤ m := Nat.le_of_lt_succ (mem_range.mp hx)
    calc
      _ = ∑ h ∈ range (x-24+1), F x h := by
        symm
        refine sum_subset (range_mono (by omega)) ?_
        intro h _ out
        rw [mem_range] at out
        exact if_neg (by omega : ¬ h+24 ≤ x)
      _ ≤ ∑ h ∈ range (x-24+1), (W ((m-x)/2) + W ((x-24-h)/2)) :=
        sum_le_sum fun h _ => cost x h xm
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (line (x-24))
  change (∑ x ∈ range (m+1), ∑ h ∈ range (m+1), F x h) ≤ _
  refine le_trans (sum_le_sum row) ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul]
  calc
    _ ≤ (m+1)*(1160*M) + (m+1)*(1160*M) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (line m)) le_rfl
    _ = 2320*M*(m+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2320 ≤ 1000000))

end GateWidth

namespace GateWidth

set_option maxHeartbeats 1000000

lemma far_edges (M W : ℕ) (hw : 1 ≤ W) (hm : 16*W ≤ M) :
    ∃ E : Finset (ℕ × ℕ), E.card ≤ M/W ∧
      (∀ ab ∈ E, W ≤ ab.2 ∧ ab.2 ≤ 2*W ∧ 4*W ≤ ab.1 ∧
        (ab.1+ab.2+W ≤ M ∨ ab.1+ab.2 = M)) ∧
      ∀ P : ℕ → Prop, P M → (∀ s l, (s,l) ∈ E → P (s+l) → P s) → P (4*W) := by
  let Steps (s N : ℕ) : Prop :=
    ∃ E : Finset (ℕ × ℕ), E.card ≤ N ∧
      (∀ ab ∈ E, W ≤ ab.2 ∧ ab.2 ≤ 2*W ∧ 4*W ≤ ab.1 ∧
        (ab.1+ab.2+W ≤ M ∨ ab.1+ab.2 = M)) ∧
      ∀ P : ℕ → Prop, P M → (∀ i l, (i,l) ∈ E → P (i+l) → P i) → P s
  have extend (s l N : ℕ) (hl : W ≤ l) (hl' : l ≤ 2*W) (hs : 4*W ≤ s)
      (hc : s+l+W ≤ M ∨ s+l = M) (tail : Steps (s+l) N) : Steps s (N+1) := by
    obtain ⟨E,size,valid,chain⟩ := tail
    refine ⟨insert (s,l) E,(Finset.card_insert_le _ _).trans (Nat.succ_le_succ size),?_,?_⟩
    · intro ab hab
      rcases Finset.mem_insert.mp hab with rfl|h
      · exact ⟨hl,hl',hs,hc⟩
      exact valid _ h
    intro P endP step
    exact step s l (Finset.mem_insert_self _ _)
      (chain P endP fun i k hik => step i k (Finset.mem_insert_of_mem hik))
  have route (k s : ℕ) (hs : 4*W ≤ s) (room : s+W ≤ M)
      (budget : M < s+(k+1)*W) : Steps s k := by
    induction k generalizing s with
    | zero => simp only [zero_add,one_mul] at budget; omega
    | succ k ih =>
      by_cases close : M ≤ s+2*W
      · have finish : Steps (s+(M-s)) k := by
          refine ⟨∅,by simp,by simp,?_⟩
          intro P endP _
          rwa [show s+(M-s)=M by omega]
        exact extend s (M-s) k (by omega) (by omega) hs (by omega) finish
      have smaller : M < s+W+(k+1)*W := by rw [Nat.succ_mul] at budget; omega
      exact extend s W k le_rfl (by omega) hs (by omega) (ih _ (by omega) (by omega) smaller)
  exact route (M/W) (4*W) le_rfl (by omega)
    (by have z := Nat.lt_mul_div_succ M hw; rw [Nat.mul_comm] at z; omega)

variable {α : Type}

def testOne (i : ℕ × Bool) (v : ℕ) : Prop := v.testBit i.1 = i.2

def testSet (b : ℕ) := Finset.range (b+12) ×ˢ (Finset.univ : Finset Bool)

lemma test_pick (b k x y : ℕ) (hk : k = 2^b) (hx : x ≤ k+32) (hy : y ≤ k+32) (ne : x ≠ y) :
    ∃ i ∈ testSet b, testOne i x ∧ ¬testOne i y := by
  have h : Nat.log 2 (k+32) < b+12 := by
    apply (Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega : k+32 ≠ 0)).2
    rw [pow_add, ← hk]
    have : 1 ≤ k := by rw [hk]; exact Nat.two_pow_pos _
    norm_num
    omega
  obtain ⟨i,hi,c,cx,cy⟩ := distinguishing_bit _ _ _ hx hy ne
  exact ⟨(i,c),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_univ c⟩,cx,cy⟩

lemma view_limit (v : α → ℕ) (w : List α) (z H m : ℕ) (lim : ∀ x, v x ≤ m) :
    viewAt v w z H ≤ m := by
  unfold viewAt
  apply Finset.sup_le
  intro i _
  split
  · apply lim
  · exact Nat.zero_le _


def consistent (f : ℕ → α → ℕ) (t : α → ℕ) (g c : α → ℕ) (ret : ℕ → ℕ)
    (n d R W H T a b : ℕ) (C : ℕ → Prop) (s : ℕ) (w : List α) : Prop :=
  ∀ (e r D y p : ℕ), Ready f t w n d e r D → r ≤ y → y+2*W ≤ d →
    trigger t w d R p → aligned c C w p (e+1+y) H T a b →
    ret (viewAt g w (n+D+(y-r)) H) = y →
    viewAt g w (e+1+y+s) H = viewAt g w (n+D+(y-r)) H

lemma far_chain {f : ℕ → α → ℕ} {t : α → ℕ} {n d : ℕ}
    (hd : d < n) (hf : ∀ q x, q+1 ≤ f q x) (phase : PhaseRule f t n d)
    (M W H k i R T a b : ℕ) (m : d+1+M=n) (hm : 16*W ≤ M)
    (hh : 1 ≤ H) (hw : 1048576*(k*k*H) ≤ W) (hk : k = 2^i)
    (ht : T ≤ (k+32)*H) (ha : 1 ≤ a) (ha' : a ≤ 128*H)
    (hb : 16*H ≤ b) (hb' : b ≤ 17*H)
    (g c : α → ℕ) (C : ℕ → Prop) (ret : ℕ → ℕ)
    (hg : ∀ x, g x ≤ k+32) (hc : ∀ x, c x ≤ k+32) :
    Forces f n d ((M/W)*((i+12)*2))
      (consistent f t g c ret n d R W H T a b C (4*W)) := by
  have kp : 1 ≤ k := by rw [hk]; exact Nat.two_pow_pos _
  have kh : H ≤ k*H := by simpa using Nat.mul_le_mul_right H kp
  have kk : k*H ≤ k*k*H := Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul_left k kp)
  have cap : a+1+(T+4*H)*(k+32) ≤ W := by
    calc
      _ ≤ 128*H+H+((k+32)*H+4*H)*(k+32) := by gcongr
      _ = k*k*H + 68*(k*H) + 1281*H := by ring
      _ ≤ W := by omega
  obtain ⟨E,ce,ve,chain⟩ := far_edges M W (by omega) hm
  let U := E ×ˢ testSet i
  let P (u : (ℕ × ℕ) × ℕ × Bool) (w : List α) :=
    ∀ (e r D y p : ℕ), Ready f t w n d e r D → r ≤ y → y+2*W ≤ d →
      trigger t w d R p → aligned c C w p (e+1+y) H T a b →
      ret (viewAt g w (n+D+(y-r)) H) = y →
      testOne u.2 (viewAt g w (e+1+y+u.1.1) H) →
      testOne u.2 (viewAt g w (e+1+y+(u.1.1+u.1.2)) H)
  have each : ∀ u ∈ U, Forces f n d 1 (P u) := by
    rintro ⟨⟨s,l⟩,j⟩ hu
    obtain ⟨hl,hl',hs,hend⟩ := ve (s,l) (Finset.mem_product.mp hu).1
    dsimp at hl hl' hs hend
    rw [Nat.add_mul  k 32] at ht
    obtain ⟨K,ok,hit⟩ := phase R H (k+32) T a b s l g c (testOne j) C ret hd hf hg hc
      hh ha ha' hb hb' (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ⟨{K},by simp,by simpa using ok,?_⟩
    intro w h e r D y p ready ry yw tr al rr hfirst
    by_contra hsecond
    exact hit w e r D y p ready ry (by omega) tr al rr hfirst hsecond
      (h K (Finset.mem_singleton_self K))
  refine (Forces.allOf _ _ _ each).mono ?_ ?_
  · rw [Nat.mul_one]
    simp only [U,testSet,Finset.card_product,Finset.card_range,Finset.card_univ,
      Fintype.card_bool]
    exact Nat.mul_le_mul_right _ ce
  intro w h e r D y p ready ry yw tr al rr
  apply chain (fun s => viewAt g w (e+1+y+s) H = viewAt g w (n+D+(y-r)) H)
  · rw [show e+1+y+M=n+D+(y-r) by have := ready.eqn; omega]
  intro s l sl prev
  by_contra bad
  obtain ⟨j,hj,first,last⟩ := test_pick _ _ _ _ hk
    (view_limit g w _ _ _ hg) (view_limit g w _ _ _ hg) bad
  apply last
  rw [← prev]
  exact h ((s,l),j) (Finset.mem_product.mpr ⟨sl,hj⟩) e r D y p ready ry yw tr al rr first

end GateWidth

namespace GateWidth
variable {α : Type}

set_option maxHeartbeats 1000000

def unitLabel (t : α → ℕ) (d H : ℕ) (x : α) : ℕ :=
  if t x ≤ d then (t x + (H-1))/H else 0

def cutLabel (t : α → ℕ) (d H low k : ℕ) (x : α) :=
  min (k+32) (unitLabel t d H x - (low-1))

lemma cut_view (t : α → ℕ) (d H low k : ℕ) (w : List α) (z : ℕ) :
    viewAt (cutLabel t d H low k) w z H = min (k+32) (bucket t w d H z - (low-1)) := by
  change _ = min (k+32) (viewAt (unitLabel t d H) w z H - (low-1))
  let S := Finset.Ico (z+1-H) (z+1)
  let F (b : α → ℕ) (i : ℕ) := if h : i < w.length then b w[i] else 0
  let g (x : ℕ) := min (k+32) (x-(low-1))
  have eq (i : ℕ) : F (cutLabel t d H low k) i = g (F (unitLabel t d H) i) := by
    unfold F g
    split
    · rfl
    · simp
  change S.sup (F (cutLabel t d H low k)) = g (S.sup (F (unitLabel t d H)))
  have mono : Monotone g := by intro a b h; unfold g; omega
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro i hi
    rw [eq]
    exact mono (Finset.le_sup hi)
  by_cases hs : S.Nonempty
  · obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup S hs (F (unitLabel t d H))
    rw [he, ← eq]
    exact Finset.le_sup hi
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [g]

def startAt (u H : ℕ) := u*H+1-2*H

def Shared (f : ℕ → α → ℕ) (t : α → ℕ) (n d W H k l u : ℕ)
    (w : List α) : Prop :=
  ∀ (a b T gap : ℕ) (j : ℕ × Bool), 1 ≤ a → a ≤ 128*H →
    (b=16*H ∨ b=17*H) → (T=0 ∨ T=(k+32)*H) → gap ≤ 32 → j ∈ testSet l →
    consistent f t (cutLabel t d H u k) (cutLabel t d (2*H) (u/2) k)
      (fun v => (v+(u-1)-gap)*H) n d (startAt u H) W H T a b (testOne j) (4*W) w

lemma far_pool {f : ℕ → α → ℕ} {t : α → ℕ} {n d : ℕ}
    (hd : d < n) (hf : ∀ q x, q+1 ≤ f q x) (phase : PhaseRule f t n d)
    (M W H k l u : ℕ) (m : d+1+M=n) (hm : 16*W ≤ M)
    (hh : 1 ≤ H) (hw : 1048576*(k*k*H) ≤ W) (hk : k = 2^l) :
    Forces f n d (67584*H*(M/W)*(l+12)^2) (Shared f t n d W H k l u) := by
  classical
  let U := Finset.Icc 1 (128*H) ×ˢ ({16*H,17*H} : Finset ℕ) ×ˢ
    ({0,(k+32)*H} : Finset ℕ) ×ˢ Finset.range 33 ×ˢ testSet l
  let P (v : ℕ × ℕ × ℕ × ℕ × ℕ × Bool) :=
    consistent f t (cutLabel t d H u k) (cutLabel t d (2*H) (u/2) k)
      (fun x => (x+(u-1)-v.2.2.2.1)*H) n d (startAt u H) W H v.2.2.1 v.1 v.2.1
      (testOne v.2.2.2.2) (4*W)
  have each : ∀ v ∈ U, Forces f n d ((M/W)*((l+12)*2)) (P v) := by
    rintro ⟨a,b,T,gap,j⟩ hv
    simp only [U,Finset.mem_product,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton] at hv
    exact far_chain hd hf phase M W H k l (startAt u H) T a b m hm hh hw hk
      (by omega) (by omega) (by omega) (by omega) (by omega)
      _ _ _ _ (fun _ => min_le_left ..) (fun _ => min_le_left ..)
  refine (Forces.allOf U _ _ each).mono ?_ ?_
  · have pair (x y : ℕ) : ({x,y} : Finset ℕ).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    have card : U.card ≤ (128*H)*(2*(2*(33*((l+12)*2)))) := by
      simp only [U,testSet,Finset.card_product,Finset.card_range,Finset.card_univ,
        Fintype.card_bool,Nat.card_Icc,Nat.add_sub_cancel]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (pair _ _) (Nat.mul_le_mul (pair _ _) le_rfl))
    apply (Nat.mul_le_mul_right _ card).trans
    exact le_of_eq (by ring)
  intro w h a b T gap j ha ha' hb ht hg hj
  exact h (a,b,T,gap,j) (by
    simp only [U,Finset.mem_product,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_range]
    exact ⟨⟨ha,ha'⟩,hb,ht,by omega,hj⟩)

end GateWidth

namespace GateWidth
variable {α : Type}
set_option maxHeartbeats 1400000

lemma bucket_bound {t : α → ℕ} {w : List α} {d H z j : ℕ} (hh : 1 ≤ H)
    (h : ∀ i, ∀ hi : i < w.length, i ≤ z → z < i+H → t w[i] ≤ d → t w[i] ≤ j*H) :
    bucket t w d H z ≤ j := by
  unfold bucket viewAt
  apply Finset.sup_le
  intro i hi
  obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hi
  split
  next hw =>
    dsimp only
    split
    next hd =>
      have := h i hw (by omega) (by omega) hd
      apply Nat.lt_succ_iff.mp
      rw [Nat.div_lt_iff_lt_mul hh, Nat.succ_mul]
      omega
    · exact Nat.zero_le _
  · exact Nat.zero_le _

lemma bucket_low {t : α → ℕ} {w : List α} {d H z j : ℕ} (hh : 1 ≤ H)
    (i : ℕ) (hi : i < w.length) (h1 : i ≤ z) (h2 : z < i+H) (hd : t w[i] ≤ d)
    (hb : bucket t w d H z ≤ j) : t w[i] ≤ j*H := by
  change viewAt (unitLabel t d H) w z H ≤ j at hb
  unfold viewAt at hb
  have hm : i ∈ Finset.Ico (z+1-H) (z+1) := Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  have hc := (Finset.le_sup hm).trans hb
  simp only [dif_pos hi,unitLabel,if_pos hd] at hc
  have ht := (Nat.div_lt_iff_lt_mul hh).mp (Nat.lt_succ_of_le hc)
  rw [Nat.succ_mul] at ht
  omega

lemma choose_anchor {f : ℕ → α → ℕ} {t : α → ℕ} {n d e r D : ℕ} {w : List α}
    (ready : Ready f t w n d e r D) (H k l u i p : ℕ)
    (hh : 1 ≤ H) (hk : k = 2^l) (hi : 1 ≤ i)
    (hu : u ≤ i) (hk' : i < u+k) (_ry : r ≤ i*H)
    (tr : trigger t w d (startAt u H) p) (early : p < e+1+i*H)
    (prev : 32 ≤ k → ∃ j k' U, (j*(2*H)=i*H ∨ j*(2*H)=i*H+H) ∧
      k ≤ 2*k' ∧ j ≤ U ∧ WindowEq t w d e (2*H) j k' U) :
    ∃ a b T v, 1 ≤ a ∧ a ≤ 128*H ∧ (b=16*H ∨ b=17*H) ∧
      (T=0 ∨ T=(k+32)*H) ∧ v ∈ testSet l ∧
      aligned (cutLabel t d (2*H) (u/2) k) (testOne v) w p (e+1+i*H) H T a b := by
  obtain ⟨pw,dp,pr,pd,_⟩ := tr
  let Y := e+1+i*H
  have vp : Y ≤ p + (k+2)*H := by
    have pl := (ready.letters _ pw).2
    have il : i*H ≤ (u+k)*H := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul] at il ⊢
    unfold startAt at pr
    unfold Y
    omega
  by_cases short : Y < p+64*H
  · exact ⟨Y-p,16*H,0,(0,false),by unfold Y; omega,by omega,Or.inl rfl,Or.inl rfl,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_univ _⟩,
      Or.inl ⟨rfl,by unfold Y; omega⟩⟩
  have big : 32 ≤ k := by
    by_contra! bad
    have := Nat.mul_le_mul_right H (show k+2 ≤ 34 by omega)
    omega
  obtain ⟨j,k',U,shift,kk,ju,ub,sites⟩ := prev big
  have ij : i = 2*j ∨ i+1=2*j := by
    rw [← Nat.mul_assoc] at shift
    have cancel {a b : ℕ} (he : a*H=b*H) : a=b := Nat.eq_of_mul_eq_mul_right hh he
    rcases shift with eq|eq
    · left; apply cancel; rw [mul_comm 2 j,eq]
    · right; apply cancel; rw [Nat.succ_mul,mul_comm 2 j,eq]
  let b := if i = 2*j then 16*H else 17*H
  have bs : b = 16*H ∨ b = 17*H := by unfold b; split <;> simp
  have bv : Y+b = e+1+j*(2*H)+8*(2*H) := by
    unfold Y b
    split
    next he => rw [he]; ring
    next he =>
      have eq := congrArg (fun a => a*H) (show i+1=2*j by omega)
      rw [Nat.succ_mul] at eq
      rw [show j*(2*H) = 2*j*H by ring]
      omega
  let Z := Y+b-64*H
  have low : bucket t w d (2*H) Z ≤ j-1 := by
    have de := ready.eqn
    apply bucket_bound (by omega)
    intro q hq qz zq tq
    have letter := (ready.letters q hq).2
    have eq : (j-1)*(2*H)+2*H = j*(2*H) := by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ j)]
    unfold Z Y at *
    omega
  let c := cutLabel t d (2*H) (u/2) k
  let x := viewAt c w Z (2*H)
  let y := U-(u/2-1)
  have yl : y ≤ k+32 := by unfold y; omega
  have ne : x ≠ y := by
    unfold x c y
    rw [cut_view]
    omega
  obtain ⟨v,hv,cx,cy⟩ := test_pick l k x y hk
    (view_limit _ _ _ _ _ fun _ => min_le_left ..) yl ne
  let a := 64*H+(Y-p)%(64*H)
  have ha : 64*H ≤ a := Nat.le_add_right _ _
  have hb : a ≤ 128*H := by
    have := Nat.mod_lt (Y-p) (show 0 < 64*H by omega)
    unfold a
    omega
  have pa : p+a ≤ Y := by
    have := Nat.mod_add_div (Y-p) (64*H)
    have hq : 1 ≤ (Y-p)/(64*H) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hz := Nat.mul_le_mul_left (64*H) hq
    unfold a
    omega
  refine ⟨a,b,(k+32)*H,v,by omega,hb,bs,Or.inr rfl,hv,
    Or.inr ⟨ha,pa,?_,?_,fun _ => cx,?_⟩⟩
  · change Y ≤ _
    rw [Nat.add_mul] at vp
    rw [Nat.add_mul k 32]
    omega
  · change 64*H ∣ Y-(p+a)
    rw [show Y-(p+a)=((Y-p)-(Y-p)%(64*H))-64*H by unfold a; omega]
    apply Nat.dvd_sub _ (dvd_refl _)
    refine ⟨(Y-p)/(64*H),?_⟩
    have := Nat.mod_add_div (Y-p) (64*H)
    omega
  intro z hz
  have zk : z ≤ k' := by
    by_contra! bad
    have : (k+33)*H ≤ z*(64*H) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul] at this hz
    omega
  change ¬ testOne v (viewAt c w (Y+b+z*(64*H)) (2*H))
  rw [bv,show 64*H=32*(2*H) by ring]
  unfold c
  rw [cut_view, sites z zk, min_eq_right yl]
  exact cy

def level_prior (t : α → ℕ) (w : List α) (d e i H k : ℕ) : Prop :=
  2 ≤ k → ∃ j k' U, (j*(2*H)=i*H ∨ j*(2*H)=i*H+H) ∧
    k ≤ 2*k' ∧ j ≤ U ∧ WindowEq t w d e (2*H) j k' U

lemma cap_law {t : α → ℕ} {w : List α} {d e i H k u z : ℕ}
    (hh : 1 ≤ H) (hi : 1 ≤ i) (hu : u ≤ i) (hk' : i < u+k)
    (lo : i ≤ bucket t w d H (e+1+i*H+z))
    (pr : 2 ≤ k → ∃ j, (j*(2*H)=i*H ∨ j*(2*H)=i*H+H) ∧
      bucket t w d (2*H) (e+1+j*(2*H)+z) ≤ j+8) :
    let v := viewAt (cutLabel t d H u k) w (e+1+i*H+z) H
    i ≤ v+(u-1) ∧ v+(u-1) ≤ i+32 := by
  intro v
  dsimp only [v]
  rw [cut_view]
  refine ⟨by omega,?_⟩
  by_cases hsmall : k ≤ 1
  · omega
  obtain ⟨j,shift,hb⟩ := pr (by omega)
  have upper : bucket t w d H (e+1+i*H+z) ≤ i+17 := by
    apply bucket_bound hh
    intro q hq qz zq tq
    have aux := bucket_low (by omega) q hq (by omega) (by omega) tq hb
    rw [Nat.add_mul] at aux ⊢
    omega
  omega

end GateWidth

namespace GateWidth
variable {α : Type}
set_option maxHeartbeats 1800000

def terminal (t : α → ℕ) (w : List α) (d e i H M : ℕ) :=
  bucket t w d H (e+1+i*H+M)

def prior (t : α → ℕ) (w : List α) (d e i H k M : ℕ) : Prop :=
  ∃ j k', (j*(2*H)=i*H ∨ j*(2*H)=i*H+H) ∧ k ≤ 2*k' ∧
    j ≤ terminal t w d e j (2*H) M ∧ WindowEq t w d e (2*H) j k'
      (terminal t w d e j (2*H) M)

lemma pool_agreement {f : ℕ → α → ℕ} {t : α → ℕ} {n d e r D : ℕ} {w : List α}
    (ready : Ready f t w n d e r D) (M W H k l u i p : ℕ)
    (m : d+1+M=n) (hh : 1 ≤ H) (hk : k = 2^l) (hi : 1 ≤ i)
    (hu : u ≤ i) (hk' : i < u+k) (ry : r ≤ i*H) (yd : i*H+2*W ≤ d)
    (tr : trigger t w d (startAt u H) p) (early : p < e+1+i*H)
    (prev : 2 ≤ k → prior t w d e i H k M)
    (low : i ≤ terminal t w d e i H M)
    (pool : Shared f t n d W H k l u w) :
    min (i+9) (bucket t w d H (e+1+i*H+4*W)) = min (i+9) (terminal t w d e i H M) := by
  obtain ⟨a,b,T,v,ha,ha',vb,vt,hv,al⟩ :=
    choose_anchor ready H k l u i p hh hk hi hu hk' ry tr early (by
      intro large
      obtain ⟨j,k',he,kk,ju,pj⟩ := prev (by omega)
      exact ⟨j,k',_,he,kk,ju,pj⟩)
  have cap := cap_law (t:=t) (w:=w) (d:=d) (e:=e) (z:=M) hh hi hu hk' low (by
    intro huge
    obtain ⟨j,k',he,_,_,uj,_⟩ := prev huge
    exact ⟨j,he,uj⟩)
  let g := cutLabel t d H u k
  let val := viewAt g w (e+1+i*H+M) H
  change i ≤ val+(u-1) ∧ val+(u-1) ≤ i+32 at cap
  let gap := val+(u-1)-i
  have link : n+D+(i*H-r) = e+1+i*H+M := by have := ready.eqn; omega
  have get : (viewAt g w (n+D+(i*H-r)) H+(u-1)-gap)*H = i*H := by
    rw [link]
    change (val+(u-1)-gap)*H = _
    congr 1
    unfold gap
    omega
  have eq := pool a b T gap v ha ha' vb vt (by unfold gap; omega) hv e r D
    (i*H) p ready ry yd tr al get
  rw [link,cut_view,cut_view] at eq
  unfold terminal at low ⊢
  omega

def nearPred (f : ℕ → α → ℕ) (t : α → ℕ) (n d W H k i : ℕ) (w : List α) :=
  ∀ (e r D p U : ℕ), Ready f t w n d e r D → r ≤ i*H → i ≤ U →
    trigger t w d (i*H+1-2*H) p → p < e+1+i*H →
    min (i+9) (bucket t w d H (e+1+i*H+4*W)) = min (i+9) U →
    WindowEq t w d e H i k U

def preparedAt (f : ℕ → α → ℕ) (t : α → ℕ) (n d _M W H k l u i J : ℕ) (w : List α) :=
  Shared f t n d W H k l u w ∧ nearPred f t n d W H k i w ∧
    noLate f t n d (i*H) (startAt u H) J w ∧ noLate f t n d (i*H) (i*H+1-2*H) J w

lemma invoke_level {f : ℕ → α → ℕ} {t : α → ℕ} {n d e r D : ℕ} {w : List α}
    (ready : Ready f t w n d e r D) (M W H k l u i J : ℕ)
    (m : d+1+M=n) (hh : 1 ≤ H) (hk : k = 2^l) (hi : 1 ≤ i) (hm : 32*H ≤ M)
    (hu : u ≤ i) (hk' : i < u+k) (ry : r ≤ i*H) (yr : i*H < r+H)
    (yd : i*H+4*W ≤ d) (hw : n+D < w.length) (rT : r ≤ t w[n+D]) (Td : t w[n+D] ≤ d)
    (prev : (k=1 ∧ J=M) ∨ (J=18*H ∧ prior t w d e i H k M))
    (pool : preparedAt f t n d M W H k l u i J w) :
    i ≤ terminal t w d e i H M ∧ WindowEq t w d e H i k (terminal t w d e i H M) := by
  have hd := ready.hd
  have eqn := ready.eqn
  have low : i ≤ terminal t w d e i H M := by
    by_contra! h
    have he := bucket_low hh (n+D) hw (by omega) (by omega) Td
      (show bucket t w d H (e+1+i*H+M) ≤ i-1 from Nat.le_sub_one_of_lt h)
    have he' : (i-1)*H + H = i*H := by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hi]
    omega
  have src : ∃ Q, ∃ hQ : Q < w.length, d < Q ∧ i*H+1-2*H ≤ t w[Q] ∧
      t w[Q] ≤ d ∧ Q ≤ e+1+i*H+J ∧ Q ≤ n+D+(i*H-r) := by
    rcases prev with ⟨_,jm⟩|⟨jh,j,k',shift,_,ju,_,site⟩
    · exact ⟨n+D,hw,by omega,by omega,Td,by omega,by omega⟩
    have pos : 1 ≤ j := by by_contra! h; rw [show j=0 by omega,zero_mul] at shift; have := Nat.mul_le_mul_right H hi; omega
    let z := e+1+j*(2*H)+8*(2*H)
    have hge : j ≤ bucket t w d (2*H) z := by
      have eq := site 0 (Nat.zero_le _)
      simp only [Nat.zero_mul,Nat.add_zero] at eq
      exact ju.trans_eq eq.symm
    by_contra! fail
    have bad : bucket t w d (2*H) z ≤ j-1 := by
      apply bucket_bound (by omega)
      intro Q hQ qz zq td
      have hj : (j-1)*(2*H)+2*H=j*(2*H) := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel pos]
      unfold z at *
      by_contra! big
      have badq := fail Q hQ (by omega) (by omega) td (by omega)
      omega
    omega
  obtain ⟨Q,hQ,qD,bq,td,qj,qm⟩ := src
  have get (B : ℕ) (bb : B ≤ t w[Q]) (nl : noLate f t n d (i*H) B J w) :
      ∃ p, trigger t w d B p ∧ p < e+1+i*H := by
    obtain ⟨p,hp,dp,rp,pl,ep,no⟩ := nl e r D Q ready ry hQ qD bb (by omega) qj qm
    exact ⟨p,⟨hp,dp,rp,by omega,no⟩,ep⟩
  obtain ⟨shared,near,nl,ns⟩ := pool
  have bu : startAt u H ≤ t w[Q] := by
    have := Nat.mul_le_mul_right H hu
    unfold startAt
    omega
  obtain ⟨p,tr,early⟩ := get _ bu nl
  obtain ⟨p',tr',early'⟩ := get _ bq ns
  exact ⟨low,near e r D p' _ ready ry low tr' early' (pool_agreement ready M W H k l u i p
    m hh hk hi hu hk' ry (by omega) tr early (by
      intro h; rcases prev with ⟨a,_⟩|⟨_,b⟩; omega; exact b) low shared)⟩

end GateWidth

namespace GateWidth
variable {α : Type}
set_option maxHeartbeats 1500000

def blockCount (X k H : ℕ) := 2*X/(k*H)+2
def blockCost (M W k H l J : ℕ) :=
  67584*H*(M/W)*(l+12)^2 + k*(64*(k+1)*H+((J+1)+(J+1)))

lemma price (M X W k H l J : ℕ) (hx : X=16*W) (hm : X ≤ M)
    (hw : 1048576*(k*k*H) ≤ W) (hk : 1 ≤ k) (hh : 1 ≤ H)
    (hj : J=18*H ∨ (J=M ∧ W=1048576*H ∧ k=1)) :
    blockCount X k H * blockCost M W k H l J ≤ 1000000000 * freq M X k l := by
  let N := blockCount X k H
  have kh : H ≤ k*H := by simpa using Nat.mul_le_mul_right H hk
  have kk : k*H ≤ k*k*H := Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul_left k hk)
  have nw : N*(k*H) ≤ 4*X := by
    unfold N blockCount
    rw [Nat.add_mul]
    have := Nat.div_mul_le_self (2*X) (k*H)
    omega
  have nprice : N*H*(M/W) ≤ 128*(M/k) := by
    have raw : N*H*(M/W)*k ≤ 64*M := by
      calc
        _ = N*(k*H)*(M/W) := by ring
        _ ≤ (4*X)*(M/W) := Nat.mul_le_mul_right _ nw
        _ = 64*(W*(M/W)) := by rw [hx]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    have floor : M < k*(M/k+1) := Nat.lt_mul_div_succ _ hk
    have fit : k ≤ M := by
      have : k ≤ k*H := by simpa using Nat.mul_le_mul_left k hh
      omega
    have q : 1 ≤ M/k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
    have tight : N*H*(M/W)*k ≤ (64*(M/k)+64)*k := by
      rw [Nat.add_mul,Nat.mul_assoc 64]
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm k] at floor
      omega
    have weak := Nat.le_of_mul_le_mul_right tight hk
    omega
  have p1 : N*(67584*H*(M/W)*(l+12)^2) ≤ 9000000*(M/k*(l+12)^2) := by
    calc
      _ = 67584*(N*H*(M/W))*(l+12)^2 := by ring
      _ ≤ 67584*(128*(M/k))*(l+12)^2 := by gcongr
      _ = 8650752*(M/k*(l+12)^2) := by ring
      _ ≤ _ := by omega
  have p2 : N*(k*(64*(k+1)*H)) ≤ 512*(X*k) := by
    calc
      _ = 64*(N*(k*H))*(k+1) := by ring
      _ ≤ 64*(4*X)*(2*k) := by gcongr; omega
      _ = _ := by ring
  have p3 : N*(k*((J+1)+(J+1))) ≤ 140000000*(X*k + M/k*(l+12)^2) := by
    have xk : X ≤ X*k := by simpa using Nat.mul_le_mul_left X hk
    rcases hj with h|⟨h,w,hk⟩
    · calc
        _ ≤ N*(k*(38*H)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        _ = 38*(N*(k*H)) := by ring
        _ ≤ _ := by omega
    · subst k
      simp only [Nat.one_mul] at nw ⊢
      have small : N ≤ 67108864 := by
        apply Nat.le_of_mul_le_mul_right _ hh
        omega
      have tall : M ≤ M*(l+12)^2 := by
        simpa using Nat.mul_le_mul_left M (show 1 ≤ (l+12)^2 from Nat.pow_pos (by omega))
      rw [Nat.div_one]
      have t := Nat.mul_le_mul_right (J+1+(J+1)) small
      have me : M ≤ M*(l+12)^2 := tall
      nlinarith
  change N * _ ≤ _
  unfold blockCost freq
  rw [Nat.mul_add N, Nat.mul_add k, Nat.mul_add N]
  omega

def Points (f : ℕ → α → ℕ) (t : α → ℕ) (n d M W H k l J u : ℕ) (w : List α) :=
  ∀ i, u ≤ i → i < u+k → i*H+4*W ≤ d → preparedAt f t n d M W H k l u i J w

lemma get_block {f : ℕ → α → ℕ} {t : α → ℕ} {n d : ℕ}
    (hd : d < n) (hf : ∀ q x, q+1 ≤ f q x) (phase : PhaseRule f t n d)
    (near : LocalRule f t n d) (M W H k l J u : ℕ) (m : d+1+M=n) (hm : 16*W ≤ M)
    (hh : 1 ≤ H) (hw : 1048576*(k*k*H) ≤ W) (hk : k = 2^l) :
    Forces f n d (blockCost M W k H l J) (Points f t n d M W H k l J u) := by
  have kp : 1 ≤ k := by rw [hk]; exact Nat.two_pow_pos _
  have kk : k*H ≤ k*k*H := Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul_left k kp)
  let P (i : ℕ) (w : List α) := i*H+4*W ≤ d →
    nearPred f t n d W H k i w ∧ noLate f t n d (i*H) (startAt u H) J w ∧
      noLate f t n d (i*H) (i*H+1-2*H) J w
  have each (j : ℕ) (_ : j < k) :
      Forces f n d (64*(k+1)*H+((J+1)+(J+1))) (P (u+j)) := by
    by_cases good : (u+j)*H+4*W ≤ d
    · have a := near M (16*W) (4*W) H (u+j) k hd hf m hm hh kp (by omega) (by omega) good
      exact (a.joint ((noLate_force f t n d ((u+j)*H) (startAt u H) J hd (by omega) hf).joint
        (noLate_force f t n d ((u+j)*H) ((u+j)*H+1-2*H) J hd (by omega) hf))).mono
          le_rfl fun _ h _ => h
    exact Forces.pure fun _ h => False.elim (good h)
  refine ((far_pool hd hf phase M W H k l u m hm hh hw hk).joint
    (Forces.ranged k _ (fun j => P (u+j)) each)).mono le_rfl ?_
  intro w h i ui ik id
  have need := h.2 (i-u) (by omega)
  rw [Nat.add_sub_of_le ui] at need
  exact ⟨h.1,need id⟩

end GateWidth

namespace GateWidth
variable {α : Type}
set_option maxHeartbeats 1500000

def groupOf (d k H j : ℕ) := (d/(k*H)-j)*k

lemma get_group (d X H k i : ℕ) (hh : 1 ≤ H) (hk : 1 ≤ k) (hy : i*H ≤ d)
    (hw : d ≤ i*H+2*X) :
    ∃ j < blockCount X k H, groupOf d k H j ≤ i ∧ i < groupOf d k H j+k := by
  have kp := Nat.mul_pos hk hh
  let v := d/(k*H)
  have hi := Nat.div_mul_le_self i k
  have hiv : i/k ≤ v := by
    apply (Nat.le_div_iff_mul_le kp).mpr
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ hi).trans hy
  have ih : i < i/k*k+k := by
    have h := Nat.lt_mul_div_succ i hk
    rwa [Nat.mul_add,Nat.mul_one,Nat.mul_comm k] at h
  refine ⟨v-i/k,?_,?_⟩
  · have vl : v*(k*H) ≤ d := Nat.div_mul_le_self d _
    have il := Nat.mul_le_mul_right H ih.le
    rw [Nat.add_mul,Nat.mul_assoc (i/k)] at il
    unfold blockCount
    have h : (v-i/k-1)*(k*H) ≤ 2*X := by
      rw [Nat.sub_mul,Nat.sub_mul,Nat.one_mul]
      omega
    have := (Nat.le_div_iff_mul_le kp).mpr h
    omega
  unfold groupOf
  change (v-(v-i/k))*k ≤ _ ∧ _ < (v-(v-i/k))*k+k
  rw [Nat.sub_sub_self hiv]
  exact ⟨hi,ih⟩

def rangeJ (M x h : ℕ) := if x = h+24 then M else 18*(2^h)
def widthW (x : ℕ) := 2^(x-4)
def request (f : ℕ → α → ℕ) (t : α → ℕ) (n d M m x h : ℕ) (w : List α) :=
  h+24 ≤ x → x ≤ m →
    ∀ i, i*(2^h)+4*widthW x ≤ d → d ≤ i*(2^h)+2*2^x →
      ∃ u, u ≤ i ∧ i < u+cluster m x h ∧
        preparedAt f t n d M (widthW x) (2^h) (cluster m x h) (depth m x h)
          u i (rangeJ M x h) w

def fee (M m x h : ℕ) :=
  if h+24 ≤ x then freq M (2^x) (cluster m x h) (depth m x h) else 0

lemma wproperties (m x h : ℕ) (hx : h+24 ≤ x) :
    2^x=16*widthW x ∧ 1048576*(cluster m x h*cluster m x h*2^h) ≤ widthW x := by
  unfold widthW
  constructor
  · rw [show (16:ℕ) = 2^4 by decide, ← pow_add]
    congr 1
    omega
  · unfold cluster depth
    rw [show (1048576:ℕ) = 2^20 by decide, ← pow_add, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

lemma obtain_request {f : ℕ → α → ℕ} {t : α → ℕ} {n d : ℕ}
    (hd : d < n) (hf : ∀ q x, q+1 ≤ f q x) (phase : PhaseRule f t n d)
    (near : LocalRule f t n d) (M m x h : ℕ) (mn : d+1+M=n) (mp : 2^m ≤ M) :
    Forces f n d (1000000000*fee M m x h) (request f t n d M m x h) := by
  by_cases hv : h+24 ≤ x ∧ x ≤ m
  swap
  · exact Forces.pure fun _ h h' => False.elim (hv ⟨h,h'⟩)
  let X := 2^x
  let W := widthW x
  let H := 2^h
  let k := cluster m x h
  let l := depth m x h
  let J := rangeJ M x h
  obtain ⟨hx,hw⟩ := wproperties m x h hv.1
  have hm : X ≤ M := (Nat.pow_le_pow_right (by decide : 0 < 2) hv.2).trans mp
  have hk : 1 ≤ k := Nat.two_pow_pos _
  have hh : 1 ≤ H := Nat.two_pow_pos _
  have hj : J=18*H ∨ (J=M ∧ W=1048576*H ∧ k=1) := by
    unfold J rangeJ
    split
    next e =>
      right
      refine ⟨rfl,?_,?_⟩
      · unfold W widthW H
        rw [show (1048576:ℕ) = 2^20 by decide, ← pow_add,show x-4=20+h by omega]
      · unfold k cluster depth
        rw [show x-24-h=0 by omega]
        simp
    · exact Or.inl rfl
  have each (j : ℕ) (_ : j < blockCount X k H) :=
    get_block hd hf phase near M W H k l J (groupOf d k H j) mn (hx ▸ hm) hh hw rfl
  refine (Forces.ranged _ _ _ each).mono ?_ ?_
  · unfold fee
    rw [if_pos hv.1]
    exact price M X W k H l J hx hm hw hk hh hj
  intro w o _ _ i hy hi
  obtain ⟨j,jb,ui,ik⟩ := get_group d X H k i hh hk (le_trans (Nat.le_add_right _ _) hy) hi
  exact ⟨_,ui,ik,o j jb i ui ik hy⟩

lemma Forces.budget {f : ℕ → α → ℕ} {n d : ℕ} (r : ℕ) (C : ℕ → ℕ)
    (P : ℕ → List α → Prop) (h : ∀ i, i < r → Forces f n d (C i) (P i)) :
    Forces f n d (∑ i ∈ Finset.range r, C i) (fun w => ∀ i, i < r → P i w) := by
  induction r with
  | zero => exact Forces.pure (by simp)
  | succ r ih =>
    rw [Finset.sum_range_succ]
    refine ((ih (fun i hi => h i (by omega))).joint (h r (by omega))).mono le_rfl ?_
    intro w a i hi
    by_cases e : i=r
    · exact e.symm ▸ a.2
    exact a.1 i (by omega)

end GateWidth

namespace GateWidth
variable {α : Type}
set_option maxHeartbeats 1800000

def oracle (f : ℕ → α → ℕ) (t : α → ℕ) (n d M m : ℕ) (w : List α) :=
  ∀ x, x < m+1 → ∀ h, h < m+1 → request f t n d M m x h w

lemma bulk {f : ℕ → α → ℕ} {t : α → ℕ} {n d : ℕ}
    (hd : d < n) (hf : ∀ q x, q+1 ≤ f q x) (phase : PhaseRule f t n d)
    (near : LocalRule f t n d) (M m : ℕ) (mn : d+1+M=n) (hp : 1 ≤ M) (lg : m=Nat.log 2 M) :
    Forces f n d (1000000000000000*M*(m+1)) (oracle f t n d M m) := by
  have mp : 2^m ≤ M := by rw [lg]; exact Nat.pow_log_le_self _ (by omega)
  have rows (x : ℕ) (_ : x < m+1) :=
    Forces.budget (m+1) (fun h => 1000000000*fee M m x h)
      (fun h => request f t n d M m x h)
      (fun h _ => obtain_request hd hf phase near M m x h mn mp)
  refine (Forces.budget _ _ _ rows).mono ?_ (fun _ h => h)
  simp only [← Finset.mul_sum]
  have bd : (∑ x ∈ Finset.range (m+1), ∑ h ∈ Finset.range (m+1), fee M m x h) ≤
      1000000*M*(m+1) := freq_bound M hp m lg
  exact (Nat.mul_le_mul_left 1000000000 bd).trans (le_of_eq (by ring))

lemma half_ceil (r H : ℕ) (hr : 1 ≤ r) (hh : 1 ≤ H) :
    let i := (r-1)/H+1
    let j := (r-1)/(2*H)+1
    (r ≤ i*H ∧ i*H < r+H) ∧ (j*(2*H) = i*H ∨ j*(2*H) = i*H+H) := by
  dsimp
  have hi := Nat.div_mul_le_self (r-1) H
  have hi' := Nat.lt_mul_div_succ (r-1) hh
  rw [Nat.mul_comm H] at hi'
  constructor
  · rw [Nat.succ_mul] at hi' ⊢
    omega
  rw [Nat.mul_comm 2 H,← Nat.div_div_eq_div_mul, Nat.mul_comm H 2,← Nat.mul_assoc]
  rcases (show ((r-1)/H/2+1)*2=(r-1)/H+1 ∨ ((r-1)/H/2+1)*2=(r-1)/H+1+1 by omega) with h|h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h,Nat.succ_mul ((r-1)/H+1)])

lemma crush {f : ℕ → α → ℕ} {t : α → ℕ} {n d e r D : ℕ} {w : List α}
    (ready : Ready f t w n d e r D)
    (M m x : ℕ) (mn : d+1+M=n) (mp : 2^m ≤ M)
    (low : 24 ≤ x) (xm : x ≤ m) (xr : 2^x ≤ d-r) (rx : d-r < 2*2^x)
    (hw : n+D < w.length) (rT : r ≤ t w[n+D]) (td : t w[n+D] ≤ d) (rp : 1 ≤ r)
    (data : oracle f t n d M m w) :
    r ≤ terminal t w d e r 1 M ∧ WindowEq t w d e 1 r (cluster m x 0)
      (terminal t w d e r 1 M) := by
  have all (j h : ℕ) (eq : j+h+24=x) :
      let i := (r-1)/(2^h)+1
      i ≤ terminal t w d e i (2^h) M ∧ WindowEq t w d e (2^h) i (cluster m x h)
        (terminal t w d e i (2^h) M) := by
    induction j generalizing h with
    | _ =>
      let H := 2^h
      let i := (r-1)/H+1
      let k := cluster m x h
      have kp : 1 ≤ k := Nat.two_pow_pos _
      have hh : 1 ≤ H := Nat.two_pow_pos _
      obtain ⟨hx,hw'⟩ := wproperties m x h (by omega)
      have hw'' : 1048576*(k*k*H) ≤ widthW x := hw'
      have kh : H ≤ k*H := by simpa using Nat.mul_le_mul_right H kp
      have kk : k*H ≤ k*k*H := Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul_left k kp)
      have mX := (Nat.pow_le_pow_right (by decide : 0 < 2) xm).trans mp
      obtain ⟨⟨ry,yr⟩,sh⟩ := half_ceil r H rp hh
      change r ≤ i*H at ry
      change i*H < r+H at yr
      have hy : i*H+4*widthW x ≤ d := by omega
      have align : i*H=i*2^h := rfl
      obtain ⟨u,ui,ik,atPt⟩ := data x (by omega) h (by omega) (by omega) xm i hy (by omega)
      apply invoke_level ready M (widthW x) H k (depth m x h) u i (rangeJ M x h)
        mn hh rfl (Nat.succ_pos _) (by omega) ui ik ry yr hy hw rT td _ atPt
      first
      | exact Or.inl ⟨by unfold k cluster depth; rw [show x-24-h=0 by omega]; simp,
          by unfold rangeJ; rw [if_pos (by omega)]⟩
      | rename_i j ih
        have prev := ih (h+1) (by omega)
        rw [pow_succ'] at prev
        have kc : k ≤ 2*cluster m x (h+1) := by
          unfold k cluster
          rw [← pow_succ']
          apply Nat.pow_le_pow_right (by decide : 0 < 2)
          unfold depth
          omega
        exact Or.inr ⟨by unfold rangeJ; rw [if_neg (by omega)],_,_,sh,kc,prev⟩
  have z := all (x-24) 0 (by omega)
  simpa only [pow_zero,Nat.div_one,Nat.sub_add_cancel rp] using z

end GateWidth

namespace GateWidth
variable {α : Type}
set_option maxHeartbeats 1500000

lemma marginal {f : ℕ → α → ℕ} {n d : ℕ} (t : α → ℕ)
    (hd : d < n) (hf : ∀ q b, q+1 ≤ f q b) :
    Forces f n d (40000000*n) (fun w => noLate f t n d 0 0 n w ∧
      ∀ r ≤ d, noLate f t n d r r 16777216 w ∧
        (d-r < 16777216 → noLate f t n d r r (n-(d+1)) w)) := by
  have first (r) (hr : r < d+1) := noLate_force f t n d r r 16777216 hd (by omega) hf
  have second (i) (_ : i < 16777216) := noLate_force f t n d (d-i) (d-i) (n-(d+1))
    hd (by omega) hf
  refine ((noLate_force f t n d 0 0 n hd (by omega) hf).joint
    ((Forces.ranged _ _ _ first).joint (Forces.ranged _ _ _ second))).mono ?_ ?_
  · omega
  exact fun w h => ⟨h.1,fun r hr => ⟨h.2.1 r (by omega),fun h' => by
    simpa only [Nat.sub_sub_self hr] using h.2.2 (d-r) h'⟩⟩

lemma last_gate {f : ℕ → α → ℕ} {t : α → ℕ} {n d : ℕ}
    (hd : d < n) (hf : ∀ q x, q+1 ≤ f q x) (phase : PhaseRule f t n d)
    (near : LocalRule f t n d) (simple : SpanRule f t n d) :
    Forces f n d (1000000100000000*n*(Nat.log 2 n+1))
      (fun w => ∀ e r D, Ready f t w n d e r D →
        (D=0 ∨ ∃ hw : n+D < w.length, r ≤ t w[n+D]) → False) := by
  let M := n-(d+1)
  have mn : d+1+M=n := by unfold M; omega
  let m := Nat.log 2 M
  have cp : m ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
  have main : Forces f n d (1000000000000000*n*(Nat.log 2 n+1))
      (fun w => 1 ≤ M → oracle f t n d M m w) := by
    by_cases mp : 1 ≤ M
    · exact (bulk hd hf phase near M m mn mp rfl).mono
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)) (fun _ p _ => p)
    exact Forces.pure fun _ h => False.elim (mp h)
  refine (main.joint ((force_band hd hf simple M (2^m) mn).joint
    ((marginal t hd hf).joint ((no_cut f t n d hd hf).joint (large_label f t n d hd))))).mono ?_ ?_
  · unfold digit
    have : n ≤ n*(Nat.log 2 n+1) := by
      simpa using Nat.mul_le_mul_left n (show 1 ≤ Nat.log 2 n+1 by omega)
    nlinarith
  intro w h e r D ready cut
  obtain ⟨data,thick,⟨zero,short⟩,no,top⟩ := h
  rcases cut with h0|⟨hw,rT⟩
  · subst D
    exact no e r ready
  have td := top e r D ready hw
  have hr := ready.hr
  have he := ready.eqn
  have contradict (J Q : ℕ) (q : Q < w.length) (dq : d < Q) (rq : r ≤ t w[Q])
      (tq : t w[Q] ≤ d) (qJ : Q ≤ e+1+r+J) (qM : Q ≤ n+D)
      (nl : noLate f t n d r r J w) : False := by
    obtain ⟨p,pw,_,pr,pt,early,_⟩ :=
      nl e r D Q ready le_rfl q dq rq (by omega) qJ (by omega)
    omega
  by_cases rz : r=0
  · subst r
    exact contradict n (n+D) hw (by omega) rT td.le (by omega) le_rfl zero
  by_cases hx : d-r < 16777216
  · exact contradict M (n+D) hw (by omega) rT td.le (by omega) le_rfl ((short r hr).2 hx)
  by_cases hm : M < 16777216
  · exact contradict 16777216 (n+D) hw (by omega) rT td.le (by omega) le_rfl (short r hr).1
  have mp : 2^m ≤ M := Nat.pow_log_le_self 2 (by omega)
  have hm' : 24 ≤ m :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega : M ≠ 0)).mpr (by norm_num; omega)
  by_cases big : M ≤ d-r
  · have upper : M < 2*2^m := by
      rw [← pow_succ']
      exact Nat.lt_pow_succ_log_self Nat.one_lt_two _
    have lo : 128 ≤ 2^m := by omega
    have hi : d-r ≤ radius d (2^m) M := by unfold radius; split <;> omega
    obtain ⟨i,q,qi,iq,ri,ti⟩ := thick lo mp e r D ready (by omega) hi hw rT td.le
    exact contradict 16777216 i q (by omega) (by omega) ti (by omega) (by omega) (short r hr).1
  let x := Nat.log 2 (d-r)
  have xm : x ≤ m := Nat.log_mono_right (by omega)
  have low : 24 ≤ x :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega : d-r ≠ 0)).mpr (by norm_num; omega)
  have xp : 2^x ≤ d-r := Nat.pow_log_le_self _ (by omega)
  have xr : d-r < 2*2^x := by
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two _
  obtain ⟨ge,_,eq⟩ := crush ready M m x mn mp low xm xp xr hw rT td.le (by omega) (data (by omega))
  have hv := eq 0 (Nat.zero_le _)
  have hq : e+1+r+8 < w.length := by have := ready.len; omega
  simp only [Nat.mul_one,Nat.zero_mul,Nat.add_zero] at hv
  have lb : r ≤ bucket t w d 1 (e+1+r+8) := ge.trans_eq hv.symm
  have v : r ≤ t w[e+1+r+8] ∧ t w[e+1+r+8] ≤ d := by
    by_contra! bad
    have ub : bucket t w d 1 (e+1+r+8) ≤ r-1 := by
      apply bucket_bound le_rfl
      intro i hi ih hi' hd'
      have : i=e+1+r+8 := by omega
      subst i
      rw [Nat.mul_one]
      by_contra! fail
      exact (Nat.not_lt_of_ge hd') (bad (by omega))
    omega
  exact contradict 16777216 _ hq (by omega) v.1 v.2 (by omega) (by omega) (short r hr).1

end GateWidth

theorem op_3013_calibrated_residual {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ)
    (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) :
    ∃ S : Finset (Language α), S.card ≤ 1000000100000000*n*(Nat.log 2 n+1) ∧
    (∀ K ∈ S, GateWidth.admissible f n d K) ∧
    ∀ (w : List α) (e r D : ℕ), GateWidth.Ready f t w n d e r D →
      (D=0 ∨ ∃ hw : n+D < w.length, r ≤ t w[n+D]) → ∃ K ∈ S, w ∉ K := by
  obtain ⟨S,c,v,hit⟩ := GateWidth.last_gate hd hf (t:=t)
    (op_3013_calibrated_window_comparison f t n d) (op_3013_local_lattice_comparison f t n d)
    (op_3013_boolean_window_comparison f t n d)
  refine ⟨S,c,v,?_⟩
  intro w e r D h cut
  by_contra! h'
  exact hit w h' e r D h cut
