import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTraceBias
import AFTD.Kb.Tcs.UlamRiffleExpansion
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamTracePhases
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamTransitiveChartCount

/-!
# ulam_trace_isoperimetry

Topic: combinatorics   Node: 7f8d48dd5eae

Provenance: original. Related work: IN-3904, OP-4544. Uniform stability for triple-sharing permutations, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Theorem 1.2 and Section 6. See state/campaigns/ulam_three_anticode/stability.md and mixing.md. Uses the two-list argument in the same campaign.

For every positive integer P there exists a real ε>0 such that the following holds for every n and every family H of permutations of n labels, of density h among all n! permutations. Take any nonempty finite type B and a function c from B to the natural numbers taking values in zero and one only, with each color having probability at least 1/P under uniform input. Independently choose a uniform permutation w and independent uniform elements b(i) of B for the labels. The probability that every permutation preserving both relative orders within colors c(b(i)) of w belongs to H, plus ε h (1−h), is at most h.
-/

open Finset UBound UFans
open scoped BigOperators Classical
namespace UVote
noncomputable section
variable {n M P r : ℕ} {B : Type} [Fintype B] [Nonempty B]

def density (H : Fam n) : ℝ := H.card / (n.factorial:ℝ)
def pass (H : Fam n) (c : B → ℕ) (v : Word n) : ℝ :=
  𝔼 b : Fin n → B, mark (Forced H (pos v) fun i => c (b i))
def accepted (H : Fam n) (c : B → ℕ) : ℝ :=
  𝔼 v : Word n, pass H c v

lemma average_mem (H : Fam n) :
    (𝔼 v : Word n, mark (v ∈ H)) = density H := by
  have count : (∑ v : Word n, mark (v ∈ H)) = (H.card : ℝ) := by
    calc
      _ = ∑ v ∈ H, mark (v ∈ H) := by
        symm
        exact sum_subset (subset_univ H) fun v _ hv => by simp [mark, hv]
      _ = ∑ _v ∈ H, (1 : ℝ) := sum_congr rfl fun v hv => by simp [mark, hv]
      _ = _ := by simp
  rw [Fintype.expect_eq_sum_div_card, count]
  simp only [density,Word, Fintype.card_perm, Fintype.card_fin]

lemma bounds (H : Fam n) (c : B → ℕ) :
    0 ≤ accepted H c ∧ accepted H c ≤ density H ∧ density H ≤ 1 := by
  refine ⟨expect_nonneg fun _ _ => expect_nonneg fun _ _ => mark_nn _,?_,?_⟩
  · rw [← average_mem]
    refine expect_le_expect fun v _ => expect_le univ_nonempty fun b _ => ?_
    unfold mark
    split_ifs with h t
    · exact le_rfl
    · exact (t (h.2 _ fun _ _ _ => Iff.rfl)).elim
    all_goals norm_num
  · rw [← average_mem]
    refine expect_le univ_nonempty fun v _ => ?_
    unfold mark
    split <;> norm_num

omit [Nonempty B] in
lemma mesh [NeZero M] (H : Fam n) (c : B → ℕ) :
    (𝔼 x : Fin n → Fin M, mark (Function.Injective x)) * accepted H c ≤
    𝔼 x, prob M H c x := by
  let a (σ : Word n) (x : Fin n → Fin M) (i : Fin n) := x (σ.symm i)
  have orbit (x : Fin n → Fin M) :
      mark (Function.Injective x) * accepted H c ≤
        𝔼 σ : Word n, prob M H c (a σ x) := by
    by_cases h : Function.Injective x
    · obtain ⟨v,ord⟩ := UChart.order_of_positions (fun i => (x i).val)
        (fun _ _ e => h (Fin.ext e))
      let e : Word n ≃ Word n :=
        { toFun := fun σ => v.trans σ
          invFun := fun σ => v.symm.trans σ
          left_inv := fun σ => by apply Equiv.ext; intro i; simp
          right_inv := fun σ => by apply Equiv.ext; intro i; simp }
      rw [show mark (Function.Injective x) = 1 by simp [mark,h], one_mul]
      apply le_of_eq
      symm
      refine Fintype.expect_equiv e _ _ fun σ => ?_
      refine expect_congr rfl fun b _ => ?_
      have same (i j) : pos (e σ) i < pos (e σ) j ↔
          (a σ x i).val < (a σ x j).val := ord (σ.symm i) (σ.symm j)
      have left : Function.Injective (fun i => (a σ x i).val) :=
        fun _ _ f => σ.symm.injective (h (Fin.ext f))
      have right : Function.Injective (pos (e σ)) := fun _ _ f => pos_inj _ f
      simp only [Forced,left,right,same]
    rw [show mark (Function.Injective x) = 0 by simp [mark,h],zero_mul]
    exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => mark_nn _
  have uniform (σ : Word n) :
      (𝔼 x : Fin n → Fin M, prob M H c (a σ x)) = 𝔼 x, prob M H c x :=
    Fintype.expect_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin M))) _ _ fun x => rfl
  rw [expect_mul]
  refine le_trans (expect_le_expect fun x _ => orbit x) ?_
  rw [expect_comm]
  simp only [uniform,Fintype.expect_const,le_refl]

lemma small (P : ℕ) [NeZero P] :
    ∃ a : ℝ, 0 < a ∧ ∀ {n : ℕ} (H : Fam n), density H ≤ a →
    ∀ {B : Type} [Fintype B] [Nonempty B] (c : B → ℕ), Rich P c →
    2*accepted H c ≤ density H := by
  obtain ⟨a,ap,m,mp,bias⟩ := ulam_trace_bias (show (0:ℝ) < 1/64 by norm_num) P
  refine ⟨a/2,by positivity,?_⟩
  intro n H thin B _ _ c hc
  rcases (bounds H c).1.eq_or_lt with h|h
  · rw [← h,mul_zero]; unfold density; positivity
  have hd := h.trans_le (bounds H c).2.1
  obtain ⟨M,zm,dv,size⟩ := multiple m mp ((n:ℝ)^2) (min (density H) (1/2)) (by positivity)
  obtain ⟨x,y⟩ := le_min_iff.mp size
  have p : 1/2 ≤ 𝔼 x : Fin n → Fin M, mark (Function.Injective x) :=
    UFans.half (ι:=Fin n) (A:=Fin M) (by simpa only [Fintype.card_fin] using y)
  have b := bias M dv H (show density H + (n:ℝ)^2/M ≤ a by linarith only [thin,x]) c hc
  have t := (mesh (M:=M) H c).trans b
  unfold density at *
  linarith only [x,t,mul_le_mul_of_nonneg_right p h.le]
end
end UVote

open Finset UBound UFans
open scoped BigOperators Classical
namespace UVote
noncomputable section
variable {n r : ℕ} {B : Type} [Fintype B] [Nonempty B]

lemma avg_prod {A : Type} [Fintype A] (f : Fin r → A → ℝ) :
    (𝔼 x : Fin r → A, ∏ j, f j (x j)) = ∏ j, 𝔼 a, f j a := by
  simp only [Fintype.expect_eq_sum_div_card,prod_div_distrib,Fintype.prod_sum,
    prod_const,card_univ,Fintype.card_fin,Fintype.card_fun,Nat.cast_pow]

def atSlot (j : Fin r) (i : Fin n) := finProdFinEquiv (j,i)
lemma asc {j : Fin r} : Function.Injective (@atSlot n r j) := by
  intro i k e
  exact (Prod.mk.inj (finProdFinEquiv.injective e)).2

lemma wordExists (w : Word (r*n)) (j : Fin r) :
    ∃ v : Word n, ∀ i l, pos v i < pos v l ↔ pos w (atSlot j i) < pos w (atSlot j l) :=
  UChart.order_of_positions _ (fun _ _ h => asc (pos_inj w h))

def subword (w : Word (r*n)) (j : Fin r) : Word n := (wordExists w j).choose
lemma sub_lt (w : Word (r*n)) (j : Fin r) (i l : Fin n) :
    pos (subword w j) i < pos (subword w j) l ↔
    pos w (atSlot j i) < pos w (atSlot j l) :=
  (wordExists w j).choose_spec i l

def relabel (σ : Fin r → Word n) : Word (r*n) where
  toFun p := atSlot (finProdFinEquiv.symm p).1
    (σ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
  invFun p := atSlot (finProdFinEquiv.symm p).1
    ((σ (finProdFinEquiv.symm p).1).symm (finProdFinEquiv.symm p).2)
  left_inv p := by simp only [atSlot,Equiv.symm_apply_apply,Equiv.apply_symm_apply,Prod.mk.eta]
  right_inv p := by simp only [atSlot,Equiv.symm_apply_apply,Equiv.apply_symm_apply,Prod.mk.eta]

lemma sub_action (w : Word (r*n)) (σ : Fin r → Word n) (j : Fin r) :
    subword (w.trans (relabel σ)) j = (subword w j).trans (σ j) := by
  have eq (i : Fin n) : (relabel σ).symm (atSlot j i) = atSlot j ((σ j).symm i) := by
    simp only [relabel,Equiv.coe_fn_symm_mk,atSlot,Equiv.symm_apply_apply]
  refine UBound.fill _ _ ∅ ?_ (by simp)
  intro i _ l _
  rw [sub_lt]
  simp only [pos,Equiv.symm_trans_apply,eq]
  exact (sub_lt w j ((σ j).symm i) ((σ j).symm l)).symm

def actR (v : Word n) : Word n ≃ Word n where
  toFun w := w.trans v
  invFun w := w.trans v.symm
  left_inv w := by apply Equiv.ext; intro i; simp
  right_inv w := by apply Equiv.ext; intro i; simp

def actL (v : Word n) : Word n ≃ Word n where
  toFun w := v.trans w
  invFun w := v.symm.trans w
  left_inv w := by apply Equiv.ext; intro i; simp
  right_inv w := by apply Equiv.ext; intro i; simp

lemma block_av (r : ℕ) (f : Word n → ℝ) :
    (𝔼 w : Word (r*n), ∏ j : Fin r, f (subword w j)) = (𝔼 v, f v)^r := by
  let test (w : Word (r*n)) := ∏ j : Fin r, f (subword w j)
  have same (σ : Fin r → Word n) :
      (𝔼 w : Word (r*n), test (w.trans (relabel σ))) = 𝔼 w, test w :=
    Fintype.expect_equiv (actR (relabel σ)) _ _ fun _ => rfl
  have at_w (w : Word (r*n)) :
      (𝔼 σ : Fin r → Word n, test (w.trans (relabel σ))) = (𝔼 v, f v)^r := by
    simp only [test,sub_action]
    rw [avg_prod (fun j u => f ((subword w j).trans u))]
    have eq (j : Fin r) :
        (𝔼 u : Word n, f ((subword w j).trans u)) = 𝔼 v, f v :=
      Fintype.expect_equiv (actL (subword w j)) _ _ fun _ => rfl
    simp only [eq,prod_const,card_univ,Fintype.card_fin]
  have h := expect_comm univ univ
    (fun (w : Word (r*n)) (σ : Fin r → Word n) => test (w.trans (relabel σ)))
  simp only [at_w,same,Fintype.expect_const] at h
  exact h.symm

def bundle (H : Fam n) (r : ℕ) : Fam (r*n) :=
  univ.filter (fun w => ∀ j : Fin r, subword w j ∈ H)

lemma size (H : Fam n) (r : ℕ) : density (bundle H r) = density H ^ r := by
  rw [← average_mem,← average_mem,← block_av]
  refine expect_congr rfl fun w _ => ?_
  by_cases h : ∀ j : Fin r, subword w j ∈ H
  · simp [mark,bundle,h]
  obtain ⟨j,hj⟩ := not_forall.mp h
  have e : w ∉ bundle H r := fun m => hj ((mem_filter.mp m).2 j)
  rw [show mark (w ∈ bundle H r) = 0 by simp [mark,e]]
  exact (prod_eq_zero (mem_univ j) (by simp [mark,hj])).symm

end
end UVote

open Finset UBound UFans
open scoped BigOperators Classical
namespace UVote
noncomputable section
variable {n r : ℕ} {B : Type} [Fintype B] [Nonempty B]

def flatten : (Fin r → Fin n → B) ≃ (Fin (r*n) → B) where
  toFun b i := b (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  invFun b j i := b (atSlot j i)
  left_inv b := by funext j i; simp only [atSlot,Equiv.symm_apply_apply]
  right_inv b := by funext i; simp only [atSlot,Prod.mk.eta,Equiv.apply_symm_apply]

omit [Fintype B] [Nonempty B] in
lemma passes (H : Fam n) (c : B → ℕ) (w : Word (r*n)) (b : Fin r → Fin n → B)
    (hit : ∀ j, Forced H (pos (subword w j)) (fun i => c (b j i))) :
    Forced (bundle H r) (pos w) (fun i => c (flatten b i)) := by
  refine ⟨fun _ _ e => pos_inj _ e,?_⟩
  intro v good
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro j
  refine (hit j).2 (subword v j) ?_
  intro i l eq
  rw [sub_lt,sub_lt]
  exact good _ _ (by simpa only [flatten,Equiv.coe_fn_mk,atSlot,Equiv.symm_apply_apply] using eq)

lemma vote (H : Fam n) (c : B → ℕ) (r : ℕ) :
    accepted H c ^ r ≤ accepted (bundle H r) c := by
  unfold accepted
  rw [← block_av]
  refine expect_le_expect fun w _ => ?_
  let f (j : Fin r) (b : Fin n → B) :=
    mark (Forced H (pos (subword w j)) (fun i => c (b i)))
  change (∏ j, 𝔼 b, f j b) ≤ _
  rw [← avg_prod f]
  let g (b : Fin (r*n) → B) := mark (Forced (bundle H r) (pos w) (fun i => c (b i)))
  have eq : (𝔼 b, g (flatten b)) = pass (bundle H r) c w :=
    Fintype.expect_equiv flatten _ g fun _ => rfl
  rw [← eq]
  refine expect_le_expect fun b _ => ?_
  by_cases h : ∀ j, Forced H (pos (subword w j)) (fun i => c (b j i))
  · simp [f,g,mark,h,passes H c w b h]
  obtain ⟨j,hj⟩ := not_forall.mp h
  rw [prod_eq_zero (mem_univ j) (show f j (b j) = 0 by simp [f,mark,hj])]
  exact mark_nn _

lemma decay {a h : ℝ} (ap : 0 < a) (hp : 0 < h) (hl : h < 1) :
    ∃ r : ℕ, h ^ r ≤ a ∧ (r:ℝ)*(1-h) ≤ 1/a+1 := by
  let t := (1/a)/(1-h)
  let r := ⌊t⌋₊+1
  have ht : 0 ≤ t := div_nonneg (by positivity) (by linarith)
  have h₁ : t < (r:ℝ) := by simpa [r] using Nat.lt_floor_add_one t
  have h₂ : (r:ℝ) ≤ t+1 := by simp only [r,Nat.cast_add,Nat.cast_one]; linarith [Nat.floor_le ht]
  have a1 : 1/a < (r:ℝ)*(1-h) := (div_lt_iff₀ (by linarith : 0 < 1-h)).mp h₁
  have b := mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ 1-h)
  have bt : t*(1-h) = 1/a := div_mul_cancel₀ _ (by linarith : 1-h ≠ 0)
  refine ⟨r,?_,by linarith⟩
  have z : 0 ≤ 1/h-1 := by rw [le_sub_iff_add_le,zero_add,le_div_iff₀ hp]; linarith
  have z' : 1-h ≤ 1/h-1 := by
    rw [le_sub_iff_add_le,le_div_iff₀ hp]
    nlinarith [sq_nonneg (h-1)]
  have power := one_add_mul_le_pow (show -2 ≤ 1/h-1 by linarith) r
  rw [show 1+(1/h-1) = 1/h by ring,div_pow,one_pow] at power
  have f : 1/a ≤ 1/h^r := by
    linarith only [power,a1,mul_le_mul_of_nonneg_left z' (Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  exact (one_div_le_one_div ap (by positivity)).mp f

lemma charge {r : ℕ} {p h : ℝ} (pp : 0 ≤ p) (hp : 0 < h)
    (cr : 2*p^r ≤ h^r) : h ≤ 2*(r:ℝ)*(h-p) := by
  have v : -2 ≤ p/h-1 := by linarith [div_nonneg pp hp.le]
  have s := one_add_mul_le_pow v r
  rw [show 1+(p/h-1) = p/h by ring,div_pow] at s
  have b : p^r / h^r ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [cr]
  have step := mul_le_mul_of_nonneg_right (s.trans b) hp.le
  have eq : (p/h)*h = p := div_mul_cancel₀ _ hp.ne'
  linarith only [step,congrArg (fun x : ℝ => r*x) eq]
end
end UVote

open UVote

theorem ulam_trace_isoperimetry (P : ℕ) [NeZero P] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {n : ℕ} (H : UBound.Fam n)
      {B : Type} [Fintype B] [Nonempty B] (c : B → ℕ), UFans.Rich P c →
      let h := (H.card : ℝ) / n.factorial
      (𝔼 w : UBound.Word n, 𝔼 b : Fin n → B,
        UFans.mark (UFans.Forced H (UBound.pos w) fun i => c (b i))) +
          ε * h * (1-h) ≤ h := by
  obtain ⟨a,ap,bd⟩ := small P
  let L := 1/a+1
  have lp : 0 < L := by unfold L; positivity
  refine ⟨1/(2*L), by positivity,?_⟩
  intro n H B _ _ c hc h
  let p := accepted H c
  change p + _ ≤ _
  obtain ⟨pp,ph,hl⟩ := UVote.bounds H c
  change 0 ≤ p at pp
  change p ≤ h at ph
  change h ≤ 1 at hl
  rcases (pp.trans ph).eq_or_lt with e|hp
  · rw [← e]; linarith
  rcases hl.eq_or_lt with e|e
  · rw [e]; linarith
  obtain ⟨r,hr,t⟩ := decay ap hp e
  have v : 2 * p^r ≤ h^r := by
    have big := bd (bundle H r) ((size H r).le.trans hr) c hc
    rw [size] at big
    exact (mul_le_mul_of_nonneg_left (vote H c r) (by norm_num)).trans big
  have a₁ := mul_le_mul_of_nonneg_right (charge pp hp v) (by linarith : 0 ≤ 1-h)
  have a₂ := mul_le_mul_of_nonneg_right t (sub_nonneg.mpr ph)
  rw [← le_sub_iff_add_le',div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  unfold L
  linarith only [a₁,a₂]
