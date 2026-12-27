import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MonotoneConsensusExpBound
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.CommonRankBelowTopEfxEnvyFreeable

/-!
# sparse_fractional_consensus_rounding

Topic: fair_division   Node: 7f580e542586

Provenance: original. Related work: OP-4563. Conditional on sparse continuous equipartition. Compare arXiv:2608.04340 Theorem 3(1) and Corollary 2, arXiv:2509.09252 Section 4, and arXiv:2509.16802. The continuous splitting premise is explicit here. For prime-power n, the interval guarantee in Theorem 3(1) suggests q = 2n via at most two endpoint goods per interval. This implication from continuous splitting is not formalized here.

Let n and q be positive natural numbers and m,c natural numbers with c squared at least 4q times the natural logarithm of 4n squared. Suppose for any n continuous real functions on real vectors indexed by the m goods one can divide each good fractionally among n slots, using at most q strictly fractional shares per slot, so that each of the functions takes the same value on every slot vector. Then for any n nonnegative monotone real valuations of sets of goods there is a complete allocation admitting nonnegative envy-eliminating subsidies, and for every valuation and every ordered pair of bundles one can delete at most c goods from the first to make it worth at most the second.
-/

set_option maxHeartbeats 1800000
namespace QuantMenu
open Finset
variable {m n : ℕ}
abbrev SetG (m : ℕ) := Finset (Fin m)
abbrev Menu (n m : ℕ) := Fin m → Fin n
noncomputable def rank (v : SetG m → ℝ) (S : SetG m) : ℕ :=
  (univ.filter fun T => v T < v S).card
noncomputable def wt (p : Fin m → Fin n → ℝ) (A : Menu n m) := ∏ g, p g (A g)

noncomputable def law (x : Fin m → ℝ) (S : SetG m) :=
  ∏ g, if g ∈ S then x g else 1 - x g

lemma continuous_law : Continuous (law (m := m)) := by
  apply continuous_pi
  intro S
  unfold law
  apply continuous_finsetProd
  intro g _
  by_cases h : g ∈ S
  · simp only [if_pos h]
    exact continuous_apply g
  · simp only [if_neg h]
    exact continuous_const.sub (continuous_apply g)

lemma wt_sum (p : Fin m → Fin n → ℝ) (total : ∀ g, ∑ i, p g i = 1) :
    ∑ A, wt p A = 1 := by
  unfold wt
  rw [← Fintype.prod_sum (κ := fun _ : Fin m => Fin n) p]
  simp [total]

lemma marginal (p : Fin m → Fin n → ℝ) (total : ∀ g, ∑ i, p g i = 1)
    (j : Fin n) (U : Finset (SetG m)) :
    ∑ A ∈ univ.filter (fun A => allocation_bundle A j ∈ U), wt p A =
      ∑ S ∈ U, law (fun g => p g j) S := by
  rw [← Finset.sum_fiberwise_eq_sum_filter (univ : Finset (Menu n m)) U
    (fun A => allocation_bundle A j) (wt p)]
  apply sum_congr rfl
  intro S _
  let q := fun (g : Fin m) (i : Fin n) => if (i = j ↔ g ∈ S) then p g i else 0
  have row (g : Fin m) : (∑ i, q g i) = if g ∈ S then p g j else 1 - p g j := by
    by_cases hg : g ∈ S
    · simp [q, hg]
    · rw [if_neg hg, eq_sub_iff_add_eq]
      calc
        _ = (∑ i, q g i) + (∑ i, if i = j then p g i else 0) := by simp
        _ = ∑ i, p g i := by
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro i _
          by_cases hi : i = j <;> simp [q, hg, hi]
        _ = 1 := total g
  rw [Finset.sum_filter, law]
  simp_rw [← row]
  rw [Fintype.prod_sum (κ := fun _ : Fin m => Fin n) q]
  apply sum_congr rfl
  intro A _
  have h : (∀ g, A g = j ↔ g ∈ S) ↔ allocation_bundle A j = S := by
    simp only [Finset.ext_iff, allocation_bundle, mem_filter, mem_univ, true_and]
  simp only [q, Fintype.prod_ite_zero, h, wt]

noncomputable def stat (v : SetG m → ℝ) (a : ℝ) (p : SetG m → ℝ) : ℝ :=
  ∑ l ∈ range (Fintype.card (SetG m) + 1),
    min 1 (max 0 ((2*a - ∑ S ∈ univ.filter (fun S => rank v S ≤ l), p S) / a))

lemma continuous_stat (v : SetG m → ℝ) (a : ℝ) : Continuous (stat v a) := by
  unfold stat
  refine continuous_finsetSum _ fun l _ => ?_
  have mass : Continuous (fun p : SetG m → ℝ =>
      ∑ S ∈ univ.filter (fun S => rank v S ≤ l), p S) :=
    continuous_finsetSum _ fun S _ => continuous_apply S
  exact continuous_const.min
    (continuous_const.max ((continuous_const.sub mass).div_const a))

lemma quantiles (v : SetG m → ℝ) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (p : SetG m → ℝ) (nn : ∀ S, 0 ≤ p S) (total : ∑ S, p S = 1) :
    (∑ S ∈ univ.filter (fun S => rank v S < ⌊stat v a p⌋₊), p S) ≤ 2*a ∧
      a ≤ (∑ S ∈ univ.filter (fun S => rank v S ≤ ⌊stat v a p⌋₊), p S) := by
  let N := Fintype.card (SetG m) + 1
  let F (l : ℕ) := ∑ S ∈ univ.filter (fun S => rank v S ≤ l), p S
  let w (l : ℕ) := min 1 (max 0 ((2*a - F l) / a))
  have monoF : Monotone F := by
    intro j l h
    unfold F
    apply sum_le_sum_of_subset_of_nonneg
    · intro S hs
      exact mem_filter.mpr ⟨mem_univ _, le_trans (mem_filter.mp hs).2 h⟩
    · exact fun S _ _ => nn S
  have pos (l : ℕ) : 0 ≤ w l := le_min zero_le_one (le_max_left _ _)
  have tpos : 0 ≤ stat v a p := by
    change 0 ≤ ∑ l ∈ range N, w l
    exact sum_nonneg (fun l _ => pos l)
  have upper (j : ℕ) (hj : 2*a ≤ F j) : stat v a p ≤ (j : ℝ) := by
    let L := (range N).filter (fun l => l < j)
    have sub : L ⊆ range j := fun l hl => mem_range.mpr (mem_filter.mp hl).2
    calc
      stat v a p = ∑ l ∈ L, w l := by
        change (∑ l ∈ range N, w l) = _
        symm
        apply sum_subset (filter_subset _ _)
        intro l hl out
        have h : j ≤ l := le_of_not_gt (fun lt => out (mem_filter.mpr ⟨hl,lt⟩))
        have neg : (2*a - F l) / a ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hj.trans (monoF h))) ha.le
        unfold w
        rw [max_eq_left neg,min_eq_right zero_le_one]
      _ ≤ ∑ _l ∈ L, (1 : ℝ) := sum_le_sum (fun _ _ => min_le_left _ _)
      _ ≤ ∑ _l ∈ range j, (1 : ℝ) :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => zero_le_one)
      _ = (j : ℝ) := by simp
  have lower (j : ℕ) (hj : F j < a) : (j : ℝ) + 1 ≤ stat v a p := by
    have bound : j + 1 ≤ N := by
      apply Nat.succ_le_succ
      by_contra! h
      have all : univ.filter (fun S => rank v S ≤ j) = univ := by
        apply filter_true_of_mem
        intro S _
        have small : rank v S ≤ Fintype.card (SetG m) := by
          unfold rank
          exact card_le_univ _
        exact small.trans h.le
      unfold F at hj
      rw [all,total] at hj
      exact hj.not_ge ha1
    calc
      (j : ℝ) + 1 = ∑ _l ∈ range (j+1), (1 : ℝ) := by simp
      _ ≤ ∑ l ∈ range (j+1), w l := by
        apply sum_le_sum
        intro l hl
        have lt := (monoF (Nat.le_of_lt_succ (mem_range.mp hl))).trans_lt hj
        apply le_min le_rfl
        exact le_max_of_le_right ((le_div_iff₀ ha).mpr (by linarith only [lt]))
      _ ≤ stat v a p := by
        change _ ≤ ∑ l ∈ range N, w l
        exact sum_le_sum_of_subset_of_nonneg (range_mono bound) (fun l _ _ => pos l)
  constructor
  · have low := Nat.floor_le tpos
    cases h : ⌊stat v a p⌋₊ with
    | zero =>
      simpa using (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) ha.le)
    | succ j =>
      rw [h,Nat.cast_succ] at low
      simp only [Nat.lt_succ_iff]
      change F j ≤ 2*a
      exact le_of_not_gt fun g => (by linarith only [low,upper j g.le] : False)
  · exact le_of_not_gt fun h => (Nat.lt_floor_add_one (stat v a p)).not_ge
      (lower ⌊stat v a p⌋₊ h)



lemma rank_le {v : SetG m → ℝ} {S T : SetG m} (h : rank v S ≤ rank v T) :
    v S ≤ v T := by
  classical
  by_contra! bad
  let below (X : SetG m) := univ.filter fun Y => v Y < v X
  have strict : below T ⊂ below S := by
    constructor
    · intro X hx
      exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hx).2).trans bad⟩
    intro rev
    have ht : T ∈ below S := mem_filter.mpr ⟨mem_univ _,bad⟩
    exact (lt_irrefl (v T)) (mem_filter.mp (rev ht)).2
  exact (card_lt_card strict).not_ge h

lemma trimScore (v : SetG m → ℝ) (hv : is_monotone_valuation v) (k : ℕ) :
    ∃ f : SetG m → ℝ,
      (∀ S T, ∀ g, (∀ i, i ≠ g → (i ∈ S ↔ i ∈ T)) → |f S - f T| ≤ 1) ∧
      (∀ S, rank v S ≤ k → f S = 0) ∧
      ∀ (c : ℕ) S, f S < (c : ℝ)+1 → ∃ R ⊆ S, R.card ≤ c ∧ rank v (S \ R) ≤ k := by
  classical
  have monoRank {X Y : SetG m} (xy : X ⊆ Y) : rank v X ≤ rank v Y := by
    unfold rank
    apply card_le_card
    intro U hu
    exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hu).2).trans_le (hv.2 _ _ xy)⟩
  have zero : rank v ∅ = 0 := by
    unfold rank
    have empty : (univ.filter fun U => v U < v ∅) = ∅ := by
      ext U
      simp [not_lt.mpr (hv.2 ∅ U (empty_subset _))]
    rw [empty,card_empty]
  have best (S : SetG m) : ∃ R : SetG m, R ⊆ S ∧ rank v (S \ R) ≤ k ∧
      ∀ U ⊆ S, rank v (S \ U) ≤ k → R.card ≤ U.card := by
    let L := S.powerset.filter fun U => rank v (S \ U) ≤ k
    have all : S ∈ L := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,by simp [zero]⟩
    obtain ⟨R,hR,lo⟩ := exists_min_image L card ⟨S,all⟩
    obtain ⟨sub,good⟩ := mem_filter.mp hR
    exact ⟨R,mem_powerset.mp sub,good,fun U su hu =>
      lo U (mem_filter.mpr ⟨mem_powerset.mpr su,hu⟩)⟩
  choose R sub good least using best
  have step (S T : SetG m) (g : Fin m) (near : ∀ i, i ≠ g → (i ∈ S ↔ i ∈ T)) :
      ((R S).card : ℝ) ≤ ((R T).card : ℝ) + 1 := by
    let U := S ∩ insert g (R T)
    have incl : S \ U ⊆ T \ R T := by
      intro i hi
      obtain ⟨si,nu⟩ := mem_sdiff.mp hi
      have ni : i ∉ insert g (R T) := fun h => nu (mem_inter.mpr ⟨si,h⟩)
      have ne : i ≠ g := fun e => ni (mem_insert.mpr (.inl e))
      exact mem_sdiff.mpr ⟨(near i ne).mp si,fun h => ni (mem_insert_of_mem h)⟩
    have sz : (R S).card ≤ (R T).card + 1 :=
      (least S U (inter_subset_left) ((monoRank incl).trans (good T))).trans
        ((card_le_card inter_subset_right).trans (card_insert_le _ _))
    exact_mod_cast sz
  refine ⟨fun S => ((R S).card : ℝ),?_,?_,?_⟩
  · intro S T g h
    exact abs_sub_le_iff.mpr ⟨by linarith only [step S T g h],
      by linarith only [step T S g (fun i ne => (h i ne).symm)]⟩
  · intro S h
    have z := least S ∅ (empty_subset _) (by simpa using h)
    have eq : (R S).card = 0 := Nat.eq_zero_of_le_zero (by simpa only [card_empty] using z)
    simp [eq]
  intro c S h
  change ((R S).card:ℝ) < (c:ℝ)+1 at h
  have lt : (R S).card < c + 1 := by exact_mod_cast h
  exact ⟨R S,sub S,Nat.le_of_lt_succ lt,good S⟩



lemma wt_nn {p : Fin m → Fin n → ℝ} (nn : ∀ g i, 0 ≤ p g i) (A) : 0 ≤ wt p A :=
  prod_nonneg fun _ _ => nn _ _

noncomputable def moment (p : Fin m → Fin n → ℝ) (t : ℝ)
    (f : Menu n m → Menu n m → ℝ) : ℝ :=
  ∑ A, ∑ B, wt p A * wt p B * Real.exp (f A B * t)

def Shift (x : Fin m) (A B : Menu n m) := ∀ g, g ≠ x → A g = B g
def Control (j : Fin n) (f : Menu n m → Menu n m → ℝ) : Prop :=
  ∀ x A B C D, Shift x A C → Shift x B D →
    |f A B - f C D| ≤ 2 ∧ ((A x = j ↔ C x = j) → (B x = j ↔ D x = j) → f A B = f C D)

lemma moment_cons (p : Fin (m+1) → Fin n → ℝ) (t : ℝ)
    (f : Menu n (m+1) → Menu n (m+1) → ℝ) :
    moment p t f =
      ∑ i, ∑ j, p 0 i * p 0 j *
        moment (fun g : Fin m => p g.succ) t (fun A B => f (Fin.cons i A) (Fin.cons j B)) := by
  let e := Fin.consEquiv (fun _ : Fin (m+1) => Fin n)
  have decomp (g : Menu n (m+1) → ℝ) :
      ∑ A, g A = ∑ i, ∑ B : Menu n m, g (Fin.cons i B) := by
    rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
    rfl
  unfold moment
  simp_rw [decomp]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro A _
  rw [mul_sum]
  apply sum_congr rfl
  intro B _
  simp only [wt,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  ring

lemma moment_pair (p : Fin m → Fin n → ℝ) (nn : ∀ g i, 0 ≤ p g i) (t : ℝ)
    (f h : Menu n m → Menu n m → ℝ) (w : ℝ)
    (pair : ∀ A B, Real.exp (f A B * t) + Real.exp (h A B*t) ≤
      2*w*Real.exp (((f A B + h A B)/2)*t)) :
    moment p t f + moment p t h ≤ 2*w*moment p t (fun A B => (f A B + h A B)/2) := by
  unfold moment
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum ?_
  intro A _
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum ?_
  intro B _
  rw [← mul_add,mul_left_comm (2*w)]
  exact mul_le_mul_of_nonneg_left (pair A B) (mul_nonneg (wt_nn nn _) (wt_nn nn _))

lemma deterministic {w : Fin n → ℝ} (nn : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    {i k j} (hi : 0 < w i) (hk : 0 < w k) (h : ¬ (0 < w j ∧ w j < 1)) :
    i = j ↔ k = j := by
  have strict (a b) (ne : a ≠ b) (hb : 0 < w b) : w a < 1 := by
    have s : ∑ i ∈ ({a,b} : Finset (Fin n)), w i ≤ ∑ i, w i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => nn y)
    rw [sum_pair ne,total] at s
    linarith only [s,hb]
  constructor
  · rintro rfl
    exact Classical.byContradiction (fun e => h ⟨hi,strict i k (Ne.symm e) hk⟩)
  rintro rfl
  exact Classical.byContradiction (fun e => h ⟨hk,strict k i (Ne.symm e) hi⟩)

lemma boundedMoment (p : Fin m → Fin n → ℝ)
    (nn : ∀ g i, 0 ≤ p g i) (total : ∀ g, ∑ i, p g i = 1)
    (t : ℝ) (ht : 0 < t) (j : Fin n) (f : Menu n m → Menu n m → ℝ)
    (rev : ∀ A B, f A B = -f B A) (ctl : Control j f) :
    moment p t f ≤ ∏ g, if 0 < p g j ∧ p g j < 1 then Real.exp (t^2/2) else 1 := by
  classical
  induction m with
  | zero =>
    have z (A B : Menu n 0) : f A B = 0 := by
      rw [Subsingleton.elim B A]
      linarith only [rev A A]
    simp [moment,z,wt]
  | succ m ih =>
    let q := fun x : Fin m => p x.succ
    let F := fun i k (A B : Menu n m) => f (Fin.cons i A) (Fin.cons k B)
    let c := fun x => if 0 < p x j ∧ p x j < 1 then Real.exp (t^2/2) else 1
    let d := ∏ x : Fin m, c x.succ
    let W := fun i k => p 0 i * p 0 k * moment q t (F i k)
    have c0 : 0 ≤ c 0 := by unfold c; split <;> positivity
    have rest (i k) : Control j (F i k) := by
      intro x A B C D ac bd
      have lift (u : Fin n) (Y Z : Menu n m) (e : Shift x Y Z) :
          Shift x.succ (Fin.cons u Y) (Fin.cons u Z) := by
        intro g
        cases g using Fin.cases with
        | zero => simp
        | succ g => simpa using e g
      simpa only [F,Fin.cons_succ] using ctl x.succ _ _ _ _ (lift i A C ac) (lift k B D bd)
    have pair (i k) : W i k + W k i ≤ p 0 i * p 0 k * (2*c 0*d) := by
      unfold W
      rw [mul_comm (p 0 k) (p 0 i),← mul_add]
      rcases (nn 0 i).eq_or_lt with hi|hi
      · rw [← hi]; simp
      rcases (nn 0 k).eq_or_lt with hk|hk
      · rw [← hk]; simp
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hi.le hk.le)
      let H := fun A B => (F i k A B + F k i A B)/2
      have anti (A B) : H A B = -H B A := by
        have e (u w) : F u w A B = -F w u B A := rev _ _
        unfold H
        rw [e i k,e k i]; ring
      have lip : Control j H := by
        intro x A B C D ac bd
        obtain ⟨h,u⟩ := rest i k x _ _ _ _ ac bd
        obtain ⟨l,v⟩ := rest k i x _ _ _ _ ac bd
        unfold H
        refine ⟨?_,fun a b => by rw [u a b,v a b]⟩
        obtain ⟨h₁,h₂⟩ := abs_le.mp h
        obtain ⟨l₁,l₂⟩ := abs_le.mp l
        apply abs_le.mpr
        constructor <;> linarith only [h₁,h₂,l₁,l₂]
      have lower : moment q t H ≤ d :=
        ih q (fun g => nn g.succ) (fun g => total g.succ) H anti lip
      refine le_trans (moment_pair q (fun g => nn g.succ) t _ _ (c 0) ?_)
        (mul_le_mul_of_nonneg_left lower (mul_nonneg (by norm_num) c0))
      intro A B
      have flip (u w : Fin n) (X : Menu n m) :
          Shift (0 : Fin (m+1)) (Fin.cons u X) (Fin.cons w X) := by
        intro g
        cases g using Fin.cases <;> simp
      have e := ctl 0 _ _ _ _ (flip i k A) (flip k i B)
      unfold c
      split
      · exact (MenuBound.expPair ht.le e.1).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq t) (by norm_num)) (Real.exp_pos _).le)
      · rename_i no
        have h := deterministic (nn 0) (total 0) hi hk no
        have eq : F i k A B = F k i A B := e.2 (by simpa using h) (by simpa using h.symm)
        rw [eq,show (F k i A B+F k i A B)/2 = F k i A B by ring]
        ring_nf
        exact le_rfl
    rw [moment_cons,Fin.prod_univ_succ]
    change ∑ i, ∑ k, W i k ≤ c 0 * d
    have h := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun k _ => pair i k))
    simp_rw [sum_add_distrib,← sum_mul,← mul_sum,total] at h
    simp only [mul_one,total,one_mul] at h
    have flip : ∑ i, ∑ k, W k i = ∑ i, ∑ k, W i k := sum_comm
    linarith only [h,flip]


lemma singleTail {p : Fin m → Fin n → ℝ} (nn : ∀ g i, 0 ≤ p g i)
    (tot : ∀ g, ∑ i, p g i = 1)
    (j : Fin n) {q c : ℕ} (few : (univ.filter fun g => 0 < p g j ∧ p g j < 1).card ≤ q)
    (t : ℝ) (ht : 0 < t) (a : ℝ) (ha : 0 < a)
    (cost : Real.exp (q*(t^2/2)) ≤ a*a*Real.exp (((c:ℝ)+1)*t))
    (f : SetG m → ℝ)
    (lip : ∀ S T, ∀ g, (∀ i, i ≠ g → (i ∈ S ↔ i ∈ T)) → |f S - f T| ≤ 1)
    (V : Finset (Menu n m)) (mass : a ≤ ∑ A ∈ V, wt p A)
    (zero : ∀ A ∈ V, f (allocation_bundle A j) = 0) :
    (∑ A ∈ univ.filter (fun A => (c:ℝ)+1 ≤ f (allocation_bundle A j)), wt p A) ≤ a := by
  classical
  let F := fun A : Menu n m => f (allocation_bundle A j)
  let G := fun A B => F A - F B
  have ctl : Control j G := by
    intro x A B C D ac bd
    have aux (X Y : Menu n m) (e : Shift x X Y) :
        |F X-F Y| ≤ 1 ∧ ((X x = j ↔ Y x = j) → F X = F Y) := by
      refine ⟨lip _ _ x (fun i h => by simp [allocation_bundle,e i h]),?_⟩
      intro h
      unfold F
      congr 1
      ext i
      by_cases l : i = x
      · simpa [allocation_bundle,l] using h
      simp [allocation_bundle,e i l]
    obtain ⟨l,e⟩ := aux A C ac
    obtain ⟨r,g⟩ := aux B D bd
    obtain ⟨l₁,l₂⟩ := abs_le.mp l
    obtain ⟨r₁,r₂⟩ := abs_le.mp r
    unfold G
    refine ⟨abs_le.mpr ⟨?_,?_⟩,fun u v => by rw [e u,g v]⟩ <;>
      linarith only [l₁,l₂,r₁,r₂]
  have U : moment p t G ≤ Real.exp (q*(t^2/2)) := by
    refine (boundedMoment p nn tot t ht j G (fun A B => (neg_sub _ _).symm) ctl).trans ?_
    rw [prod_ite,prod_const_one,mul_one,prod_const,← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast few) (by positivity)
  let H := univ.filter (fun A : Menu n m => (c:ℝ)+1 ≤ F A)
  let E := Real.exp (((c:ℝ)+1)*t)
  have pos : 0 < E := Real.exp_pos _
  have prod : (∑ A ∈ H, wt p A) * (∑ A ∈ V, wt p A) * E ≤ moment p t G := by
    unfold moment
    rw [sum_mul,sum_mul]
    have extend {α : Type} [Fintype α] (S : Finset α) (u w : α → ℝ)
        (h : ∀ x ∈ S, u x ≤ w x) (g : ∀ x, 0 ≤ w x) : ∑ x ∈ S, u x ≤ ∑ x, w x :=
      (sum_le_sum h).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => g x))
    refine extend H _ _ ?_ (fun A => sum_nonneg (fun B _ =>
      mul_nonneg (mul_nonneg (wt_nn nn A) (wt_nn nn B)) (Real.exp_pos _).le))
    intro A hA
    rw [mul_sum,sum_mul]
    refine extend V _ _ ?_ (fun B =>
      mul_nonneg (mul_nonneg (wt_nn nn A) (wt_nn nn B)) (Real.exp_pos _).le)
    intro B hB
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (wt_nn nn A) (wt_nn nn B))
    apply Real.exp_le_exp.mpr
    have z : F B = 0 := zero B hB
    unfold G
    rw [z,sub_zero]
    exact mul_le_mul_of_nonneg_right (mem_filter.mp hA).2 ht.le
  change (∑ A ∈ H, wt p A) ≤ a
  apply (mul_le_mul_iff_left₀ ha).mp
  apply (mul_le_mul_iff_left₀ pos).mp
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mass
    (sum_nonneg fun A _ => wt_nn nn A)) pos.le).trans (prod.trans (U.trans cost))

lemma oneEvent {p : Fin m → Fin n → ℝ} (nn : ∀ g i, 0 ≤ p g i)
    (tot : ∀ g, ∑ i, p g i = 1)
    (j : Fin n) {q c : ℕ} (few : (univ.filter fun g => 0 < p g j ∧ p g j < 1).card ≤ q)
    (t : ℝ) (ht : 0 < t) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (cost : Real.exp (q*(t^2/2)) ≤ a*a*Real.exp (((c:ℝ)+1)*t))
    (v : SetG m → ℝ) (hv : is_monotone_valuation v)
    (k : ℕ) (ek : k = ⌊stat v a (law (fun g => p g j))⌋₊) :
    ∃ w : Menu n m → ℝ, (∀ A, 0 ≤ w A) ∧ (∑ A, w A) ≤ 3*a ∧
      ∀ A, w A < wt p A → k ≤ rank v (allocation_bundle A j) ∧
        ∃ R ⊆ allocation_bundle A j, R.card ≤ c ∧ rank v (allocation_bundle A j \ R) ≤ k := by
  classical
  let b := law (fun g => p g j)
  have nb (S) : 0 ≤ b S := by
    have h := marginal p tot j {S}
    rw [sum_singleton] at h
    unfold b
    rw [← h]
    exact sum_nonneg (fun A _ => wt_nn nn A)
  have tb : ∑ S, b S = 1 := by
    have h := marginal p tot j univ
    simpa [wt_sum p tot,b] using h.symm
  have h := quantiles v a ha ha1 b nb tb
  change k = ⌊stat v a b⌋₊ at ek
  rw [← ek] at h
  let L := univ.filter (fun A : Menu n m => rank v (allocation_bundle A j) < k)
  let V := univ.filter (fun A : Menu n m => rank v (allocation_bundle A j) ≤ k)
  have ml : (∑ A ∈ L, wt p A) ≤ 2*a := by
    have e := marginal p tot j (univ.filter fun S => rank v S < k)
    simpa [L] using e.trans_le h.1
  have mv : a ≤ ∑ A ∈ V, wt p A := by
    have e := marginal p tot j (univ.filter fun S => rank v S ≤ k)
    simpa [V] using h.2.trans_eq e.symm
  obtain ⟨f,lip,zero,trim⟩ := trimScore v hv k
  have mh := singleTail nn tot j few t ht a ha cost f lip V mv
    (fun A hA => zero _ (mem_filter.mp hA).2)
  let w := fun A : Menu n m =>
    (if rank v (allocation_bundle A j) < k then wt p A else 0) +
    (if (c:ℝ)+1 ≤ f (allocation_bundle A j) then wt p A else 0)
  refine ⟨w,?_,?_,?_⟩
  · intro A
    have g := wt_nn nn A
    unfold w
    split_ifs <;> linarith only [g]
  · unfold w
    rw [sum_add_distrib,← sum_filter,← sum_filter]
    exact (add_le_add ml mh).trans_eq (by ring)
  intro A small
  have g := wt_nn nn A
  have l : k ≤ rank v (allocation_bundle A j) := by
    by_contra! lt
    unfold w at small
    rw [if_pos lt] at small
    split at small <;> linarith only [g,small]
  refine ⟨l,trim _ _ ?_⟩
  by_contra! ge
  unfold w at small
  rw [if_pos ge] at small
  split at small <;> linarith only [g,small]


lemma parameters {q c n : ℕ} (hn : 0 < n) (hq : 0 < q)
    (cost : 4 * (q:ℝ) * Real.log (4*(n:ℝ)^2) ≤ (c:ℝ)^2) :
    ∃ a t : ℝ, 0 < a ∧ a ≤ 1 ∧ (n:ℝ)^2 * (3*a) < 1 ∧ 0 < t ∧
      Real.exp (q*(t^2/2)) ≤ a*a*Real.exp (((c:ℝ)+1)*t) := by
  let u := 4 * (n:ℝ)^2
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have u1 : 1 ≤ u := by unfold u; nlinarith only [n1]
  have up : 0 < u := lt_of_lt_of_le zero_lt_one u1
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  let t := ((c:ℝ)+1)/q
  have tp : 0 < t := by unfold t; positivity
  refine ⟨u⁻¹,t,by positivity,inv_le_one_of_one_le₀ u1,?_,tp,?_⟩
  · rw [← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ up,one_mul]
    unfold u
    nlinarith only [n1]
  rw [← Real.exp_log (inv_pos.mpr up),Real.log_inv,← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have eq : q*t = (c:ℝ)+1 := by unfold t; field_simp
  have rel : (q:ℝ)*t*(q*t) = ((c:ℝ)+1)^2 := by rw [eq,pow_two]
  change 4 * (q:ℝ) * Real.log u ≤ (c:ℝ)^2 at cost
  apply (mul_le_mul_iff_right₀ qp).mp
  have l : 0 ≤ (c:ℝ) := by positivity
  have e := congrArg (fun z : ℝ => z*((q:ℝ)*t)) eq
  linarith only [cost,rel,l,e]

end QuantMenu

open Finset QuantMenu

theorem sparse_fractional_consensus_rounding {m n q c : ℕ} (hn : 0 < n) (hq : 0 < q)
    (cost : 4 * (q:ℝ) * Real.log (4*(n:ℝ)^2) ≤ (c:ℝ)^2)
    (split : ∀ U : Fin n → (Fin m → ℝ) → ℝ, (∀ i, Continuous (U i)) →
      ∃ p : Fin m → Fin n → ℝ, (∀ g i, 0 ≤ p g i) ∧ (∀ g, ∑ i, p g i = 1) ∧
        (∀ j, (univ.filter fun g => 0 < p g j ∧ p g j < 1).card ≤ q) ∧
        ∀ i j k, U i (fun g => p g j) = U i (fun g => p g k))
    (v : Fin n → Finset (Fin m) → ℝ) (hv : ∀ i, is_monotone_valuation (v i)) :
    ∃ A : Fin m → Fin n, allocation_is_envy_freeable v A ∧
      ∀ (i j k : Fin n), ∃ R ⊆ allocation_bundle A j, R.card ≤ c ∧
        v i (allocation_bundle A j \ R) ≤ v i (allocation_bundle A k) := by
  classical
  obtain ⟨a,t,ha,ha1,lim,ht,pay⟩ := QuantMenu.parameters hn hq cost
  let U := fun i => (stat (v i) a) ∘ law
  obtain ⟨p,nn,tot,few,same⟩ := split U
    (fun i => (continuous_stat _ _).comp continuous_law)
  let z : Fin n := ⟨0,hn⟩
  let k := fun i => ⌊U i (fun g => p g z)⌋₊
  have eq (i j) : k i = ⌊stat (v i) a (law (fun g => p g j))⌋₊ :=
    congrArg Nat.floor (same i z j)
  have test (x : Fin n × Fin n) := oneEvent nn tot x.2 (few _) t ht a ha ha1 pay
    (v x.1) (hv _) (k x.1) (eq _ _)
  choose W good low works using test
  have ex : ∃ B, ∀ x, W x B < wt p B := by
    by_contra! no
    have all (A) : wt p A ≤ ∑ x, W x A := by
      obtain ⟨x,h⟩ := no A
      exact h.trans (single_le_sum (f:=fun x => W x A)
        (fun y _ => good y A) (mem_univ x))
    apply lim.not_ge
    calc
      1 = ∑ A, wt p A := (wt_sum p tot).symm
      _ ≤ ∑ A, ∑ x, W x A := sum_le_sum fun A _ => all A
      _ = ∑ x, ∑ A, W x A := sum_comm
      _ ≤ ∑ _x : Fin n × Fin n, 3*a := sum_le_sum fun x _ => low x
      _ = _ := by simp [pow_two]
  obtain ⟨B,win⟩ := ex
  obtain ⟨π,r,nonneg,safe⟩ := PersonalTop.reassign B v
  let A := π.symm ∘ B
  have fiber (i) : allocation_bundle A i = allocation_bundle B (π i) := by
    ext; simp [allocation_bundle,A,Equiv.symm_apply_eq]
  refine ⟨A,⟨r,nonneg,?_⟩,?_⟩
  · intro i j
    rw [fiber,fiber]; exact safe i j
  intro i j l
  rw [fiber,fiber]
  obtain ⟨R,sub,count,ok⟩ := (works (i,π j) B (win _)).2
  exact ⟨R,sub,count,QuantMenu.rank_le (ok.trans (works (i,π l) B (win _)).1)⟩
