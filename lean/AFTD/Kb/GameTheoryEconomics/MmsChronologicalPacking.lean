import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsRepeatedBidPacking
import AFTD.Kb.GameTheoryEconomics.MmsBoxEscape
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsQuadraticClassPacking
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.CslibURMStateExt

/-!
# mms_chronological_packing

Topic: fair_division   Node: 7d8ce98676d6

Provenance: original. Related work: OP-4106, IN-3057. See state/campaigns/subadditive_one_quarter_mms/chronology.md. Uses the mirroring bid of mms_repeated_bid_packing (compare arXiv:2612.31277 §3.1) with a reverse chronological count in place of mms_box_escape.

Let n, m and d be natural numbers, n positive and 9*n < 2*d. Each of n agents has an upward closed predicate on subsets of m goods and d pairwise disjoint classes. For each agent, each of their classes C and every set S of goods, either C intersected with S or C minus S satisfies the predicate. There exist pairwise disjoint sets, one per agent, each satisfying its own agent’s predicate.
-/

set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
namespace MmsBack
open Finset MmsBids
open scoped Classical
noncomputable section
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

def massOf (p : I → X → ℝ) (E : (I → X) → Prop) :=
  ∑ x : I → X, (∏ j, p j (x j)) * ind (E x)

def agrees (R : Finset I) (a x : I → X) := ∀ i, i ∉ R → x i = a i

def ev (E : (I → X) → Prop) (R : Finset I) (a : I → X) (G : I → Finset X) (x : I → X) :=
  E x ∧ agrees R a x ∧ ∀ j ∈ R, x j ∉ G j

def coef (p : I → X → ℝ) (q : I → ℝ) (R : Finset I) (a : I → X) (G : I → Finset X) :=
  ∏ j, if j ∈ R then q j - ∑ b ∈ G j, p j b else p j (a j)

lemma split (p : I → X → ℝ) (p0 : ∀ i b, 0 ≤ p i b)
    (E : (I → X) → Prop) (R : Finset I) (a : I → X) (G : I → Finset X)
    {i : I} (hi : i ∈ R) (H : Finset X) :
    massOf p (ev E R a G) ≤ massOf p (ev E R a (Function.update G i H)) +
      ∑ b ∈ H \ G i, massOf p (ev E (R.erase i) (Function.update a i b) G) := by
  unfold massOf
  rw [sum_comm (s := H \ G i), ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => p0 _ _)
  have nn (b : X) (_ : b ∈ H \ G i) := ind_nonneg (ev E (R.erase i) (Function.update a i b) G x)
  by_cases e : ev E R a G x
  swap
  · rw [show ind (ev E R a G x) = 0 by simp [ind,e]]
    exact add_nonneg (ind_nonneg _) (sum_nonneg nn)
  rw [ind_true e]
  by_cases u : x i ∈ H
  · have ex : ev E (R.erase i) (Function.update a i (x i)) G x := by
      refine ⟨e.1,fun j hj => ?_, fun j hj => e.2.2 _ (mem_erase.mp hj).2⟩
      by_cases ji : j = i
      · subst j; simp
      rw [Function.update_of_ne ji]
      exact e.2.1 j fun hj' => hj (mem_erase.mpr ⟨ji,hj'⟩)
    exact le_add_of_nonneg_of_le (ind_nonneg _) ((ind_true ex).symm.le.trans
      (single_le_sum nn (mem_sdiff.mpr ⟨u,e.2.2 i hi⟩)))
  have ex : ev E R a (Function.update G i H) x := by
    refine ⟨e.1,e.2.1,fun j hj => ?_⟩
    by_cases ji : j = i
    · subst j; simpa using u
    rw [Function.update_of_ne ji]
    exact e.2.2 _ hj
  exact le_add_of_le_of_nonneg (ind_true ex).symm.le (sum_nonneg nn)

omit [Fintype X] in
lemma by_cost (p : I → X → ℝ) (q : I → ℝ) (R : Finset I) (a : I → X) (G : I → Finset X)
    {i : I} (hi : i ∈ R) (H : Finset X) (inc : G i ⊆ H) :
    coef p q R a (Function.update G i H) +
      (∑ b ∈ H \ G i, coef p q (R.erase i) (Function.update a i b) G) = coef p q R a G := by
  let K := ∏ j ∈ univ.erase i, if j ∈ R then q j - ∑ b ∈ G j, p j b else p j (a j)
  have one (F : I → Finset X) (h : ∀ j, j ≠ i → F j = G j) :
      coef p q R a F = (q i - ∑ b ∈ F i, p i b) * K := by
    unfold coef
    rw [← mul_prod_erase _ _ (mem_univ i), if_pos hi]
    exact congrArg (_ * ·) (prod_congr rfl fun j hj => by rw [h j (ne_of_mem_erase hj)])
  have two (b : X) :
      coef p q (R.erase i) (Function.update a i b) G = p i b * K := by
    unfold coef
    rw [← mul_prod_erase _ _ (mem_univ i), if_neg (notMem_erase _ _), Function.update_self]
    refine congrArg (p i b * ·) (prod_congr rfl fun j hj => ?_)
    have ne : j ≠ i := ne_of_mem_erase hj
    simp [mem_erase,ne]
  rw [one _ (fun j ne => Function.update_of_ne ne _ _),Function.update_self,one G (fun _ _ => rfl)]
  simp_rw [two]
  rw [← sum_mul, sum_sdiff_eq_sub inc]
  ring

lemma peel (p : I → X → ℝ) (p0 : ∀ i b, 0 ≤ p i b) (E : (I → X) → Prop)
    (q : I → ℝ) (_q0 : ∀ i, 0 ≤ q i)
    (D : Finset I → (I → X) → I → Finset X)
    (more : ∀ R S a x, S ⊆ R → agrees R a x → ∀ i ∈ S, D R a i ⊆ D S x i)
    (small : ∀ R x, E x → ∀ i ∈ R, ∑ b ∈ D R x i, p i b ≤ q i)
    (step : ∀ R : Finset I, R.Nonempty → ∀ x, E x → ∃ i ∈ R, x i ∈ D R x i)
    (R : Finset I) (a : I → X) (G : I → Finset X)
    (sub : ∀ i ∈ R, G i ⊆ D R a i) (fit : ∀ i ∈ R, ∑ b ∈ G i, p i b ≤ q i) :
    massOf p (ev E R a G) ≤ coef p q R a G := by
  induction R using Finset.strongInductionOn generalizing a G with
  | _ R ih =>
    by_cases er : R = ∅
    · subst R
      unfold massOf coef
      rw [sum_eq_single a]
      · simp only [notMem_empty, if_false]
        exact mul_le_of_le_one_right (prod_nonneg fun _ _ => p0 _ _) (by unfold ind; split <;> norm_num)
      · intro b _ ne
        have nb : ¬ ev E ∅ a G b := fun h => ne (funext fun j => h.2.1 j (notMem_empty _))
        simp [ind,nb]
      · simp
    have pos : 0 ≤ coef p q R a G := prod_nonneg fun j _ => by
      split
      · exact sub_nonneg.mpr (fit _ ‹_›)
      · exact p0 _ _
    by_cases ok : ∃ x, E x ∧ agrees R a x
    swap
    · have no (x) : ¬ ev E R a G x := fun h => ok ⟨x,h.1,h.2.1⟩
      simpa [massOf,ind,no] using pos
    obtain ⟨x,hx,ex⟩ := ok
    have eq (y) (ey : agrees R a y) (i) (hi : i ∈ R) : D R a i = D R y i :=
      Subset.antisymm (more R R a y Subset.rfl ey i hi)
        (more R R y a Subset.rfl (fun j hj => (ey j hj).symm) i hi)
    have bound (i) (hi : i ∈ R) : ∑ b ∈ D R a i, p i b ≤ q i := by
      rw [eq x ex i hi]
      exact small R x hx i hi
    suffices ∀ T : Finset I, T ⊆ R → ∀ F : I → Finset X,
        (∀ i ∈ R, F i ⊆ D R a i) → (∀ i ∈ R, i ∉ T → F i = D R a i) →
        massOf p (ev E R a F) ≤ coef p q R a F from
      this R Subset.rfl G sub (fun _ hi h => (h hi).elim)
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ F _ frozen
      have no (y) : ¬ ev E R a F y := by
        intro hy
        obtain ⟨i,hi,b⟩ := step R (nonempty_iff_ne_empty.mpr er) y hy.1
        apply hy.2.2 i hi
        rwa [frozen i hi (notMem_empty _), eq y hy.2.1 i hi]
      have z : 0 ≤ coef p q R a F := prod_nonneg fun j _ => by
        split
        · rename_i hj
          rw [frozen j hj (notMem_empty _)]
          exact sub_nonneg.mpr (bound _ hj)
        · exact p0 _ _
      simpa [massOf,ind,no] using z
    | @insert i T hi recT =>
      intro hT F subF frozen
      have ir := hT (mem_insert_self i T)
      refine (split p p0 E R a F ir (D R a i)).trans ?_
      rw [← by_cost p q R a F ir (D R a i) (subF i ir)]
      refine add_le_add (recT ((subset_insert _ _).trans hT) _ ?_ ?_) (sum_le_sum ?_)
      · intro j hj
        by_cases ji : j = i
        · subst j; simp
        rw [Function.update_of_ne ji]
        exact subF _ hj
      · intro j hj nj
        by_cases ji : j = i
        · subst j; simp
        rw [Function.update_of_ne ji]
        exact frozen j hj (by simp [nj,ji])
      · intro b _
        refine ih (R.erase i) (erase_ssubset ir) (Function.update a i b) F ?_ ?_
        · intro j hj
          refine (subF _ (mem_erase.mp hj).2).trans
            (more R (R.erase i) a _ (erase_subset _ _) ?_ j hj)
          exact fun k hk => Function.update_of_ne (show k ≠ i by rintro rfl; exact hk ir) _ _
        · intro j hj
          have jr := (mem_erase.mp hj).2
          exact (sum_le_sum_of_subset_of_nonneg (subF j jr) fun _ _ _ => p0 _ _).trans (bound j jr)

lemma all_cells (p : I → X → ℝ) (p0 : ∀ i b, 0 ≤ p i b) (E : (I → X) → Prop)
    (q : I → ℝ) (q0 : ∀ i, 0 ≤ q i)
    (D : Finset I → (I → X) → I → Finset X)
    (more : ∀ R S a x, S ⊆ R → agrees R a x → ∀ i ∈ S, D R a i ⊆ D S x i)
    (small : ∀ R x, E x → ∀ i ∈ R, ∑ b ∈ D R x i, p i b ≤ q i)
    (step : ∀ R : Finset I, R.Nonempty → ∀ x, E x → ∃ i ∈ R, x i ∈ D R x i) :
    massOf p E ≤ ∏ i, q i := by
  by_cases h : Nonempty (I → X)
  · have e : ev E univ h.some (fun _ => ∅) = E := by
      funext x
      simp [ev,agrees]
    have := peel p p0 E q q0 D more small step univ h.some (fun _ => ∅)
      (fun _ _ => empty_subset _) (fun j _ => by simpa using q0 j)
    simpa [e,coef] using this
  rw [not_nonempty_iff] at h
  exact le_trans (le_of_eq (show massOf p E = 0 by simp [massOf])) (prod_nonneg fun _ _ => q0 _)
end
end MmsBack


namespace MmsBack
open Finset MmsBids MmsRetryBox
open scoped Classical
noncomputable section
variable {n T : ℕ} {X : Type} [Fintype X] [DecidableEq X]

def seen (c : State n T) : Finset (Cell n T) := univ.filter fun s => s.2 ≤ c s.1

lemma seenCard (c : State n T) : (seen c).card = numUsed c + n := by
  rw [show (seen c).card = ∑ _s ∈ seen c, 1 by simp]
  unfold seen numUsed
  rw [sum_filter, Fintype.sum_prod_type]
  have e (i : Fin n) :
      (∑ t : Fin (T+1), if t ≤ c i then 1 else 0 : ℕ) = (c i : ℕ) + 1 := by
    rw [← sum_filter,show (univ.filter fun t => t ≤ c i) = Iic (c i) by ext; simp]
    simp [Fin.card_Iic]
  simp only [e,sum_add_distrib]
  simp

def History (B : Fin n → (Fin n → X) → Prop) (x : Cell n T → X) (c : State n T) :=
  ∀ R ⊆ used c, R.Nonempty → ∃ s ∈ R, ∃ y, B s.1 y ∧ x s = y s.1 ∧
    ∀ j, j ≠ s.1 → ∃ u ∈ seen c, u ∉ R ∧ u.1 = j ∧ x u = y j

def Adapted (f : (Cell n T → X) → State n T) :=
  ∀ x y, (∀ u ∈ seen (f x), x u = y u) → f x = f y

omit [Fintype X] [DecidableEq X] in
lemma path (B : Fin n → (Fin n → X) → Prop) (no : ∀ y, ∃ i, B i y) (k : ℕ) (hk : k ≤ T) :
    ∃ f : (Cell n T → X) → State n T, Adapted f ∧
      ∀ x, numUsed (f x) = k ∧ History B x (f x) := by
  choose pick hp using no
  induction k with
  | zero =>
    refine ⟨fun _ _ => 0, fun _ _ _ => rfl, fun x => ⟨by simp [numUsed], ?_⟩⟩
    intro R sub ne
    obtain ⟨s,hs⟩ := ne
    simpa [used] using sub hs
  | succ k ih =>
    obtain ⟨g,ag,ok⟩ := ih (by omega)
    let y (x : Cell n T → X) (j : Fin n) := x (j, g x j)
    let i (x) := pick (y x)
    have lt (x) : (g x (i x) : ℕ) < T := by
      have b := (single_le_sum (f := fun j => (g x j : ℕ)) (fun _ _ => Nat.zero_le _)
        (mem_univ (i x))).trans_eq (ok x).1
      omega
    let f (x) := Function.update (g x) (i x) (⟨(g x (i x) : ℕ)+1, Nat.succ_lt_succ (lt x)⟩ : Fin (T+1))
    have same (x j) (ne : j ≠ i x) : f x j = g x j := Function.update_of_ne ne _ _
    have raised (x) : (f x (i x) : ℕ) = (g x (i x) : ℕ) + 1 := by simp [f]
    have inc (x j) : g x j ≤ f x j := by
      by_cases ne : j = i x
      · subst j; exact Fin.le_def.mpr (by rw [raised]; omega)
      exact (same x j ne).symm.le
    have sub (x) : seen (g x) ⊆ seen (f x) := by
      intro s hs
      exact mem_filter.mpr ⟨mem_univ _, le_trans (mem_filter.mp hs).2 (inc x _)⟩
    have cur (x j) : (j,g x j) ∈ seen (f x) := sub x (mem_filter.mpr ⟨mem_univ _,le_rfl⟩)
    refine ⟨f,?_,fun x => ⟨?_,?_⟩⟩
    · intro x z h
      have gz := ag x z (fun u hu => h u (sub x hu))
      have iz : i x = i z := congrArg pick (funext fun j => (h _ (cur x j)).trans (by
        change z (j,g x j) = z (j,g z j)
        rw [gz]))
      funext j
      by_cases ji : j = i x
      · subst j
        apply Fin.ext
        rw [raised, iz, raised, gz]
      rw [same x j ji, same z j (by rwa [← iz]), gz]
    · have b := (ok x).1
      unfold numUsed at b ⊢
      rw [← add_sum_erase _ _ (mem_univ (i x))] at b ⊢
      rw [raised, sum_congr rfl (g := fun j => (g x j : ℕ))
        (fun j hj => by rw [same x j (ne_of_mem_erase hj)])]
      omega
    intro R rs rn
    by_cases last : (i x, g x (i x)) ∈ R
    · refine ⟨_,last, y x,hp _,rfl, fun j ji => ⟨_,cur x j,?_,rfl,rfl⟩⟩
      intro hj
      have ne : j ≠ i x := ji
      have bad : g x j < f x j := (mem_filter.mp (rs hj)).2
      rw [same x j ne] at bad
      exact lt_irrefl _ bad
    have old : R ⊆ used (g x) := by
      rintro ⟨j,t⟩ hj
      have lower : t < f x j := (mem_filter.mp (rs hj)).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      change t < g x j
      by_cases ne : j = i x
      · subst j
        apply lt_of_le_of_ne
        · rw [Fin.lt_def,raised] at lower
          exact Fin.le_def.mpr (by omega)
        intro e
        rw [e] at hj
        exact last hj
      rwa [same x j ne] at lower
    obtain ⟨s,hs,z,b,eq,w⟩ := (ok x).2 R old rn
    refine ⟨s,hs,z,b,eq,fun j ji => ?_⟩
    obtain ⟨u,hu,h⟩ := w j ji
    exact ⟨u,sub x hu,h⟩

omit [DecidableEq X] in
lemma expense {I : Type} [Fintype I] [DecidableEq I] (p : I → X → ℝ)
    (p0 : ∀ i a, 0 ≤ p i a) (pn : ∀ i, ∑ a, p i a = 1)
    (g : I → X → ℝ) (b : ℝ) (cheap : ∀ i, ∑ a, p i a * g i a ≤ b)
    (S : (I → X) → Finset I)
    (ad : ∀ x y, (∀ i ∈ S x, x i = y i) → S x = S y)
    (K : ℕ) (size : ∀ x, (S x).card = K) :
    ∑ x : I → X, (∏ j, p j (x j)) * (∑ i ∈ S x, g i (x i)) ≤ K * b := by
  let F (i : I) (x : I → X) := if i ∈ S x then g i (x i) - b else 0
  have one (i : I) : ∑ x : I → X, (∏ j, p j (x j)) * F i x ≤ 0 := by
    refine resample p p0 pn i (F i) 0 (fun x => ?_)
    have eq (a) : i ∈ S (Function.update x i a) ↔ i ∈ S x := by
      constructor
      · intro h
        by_contra k
        exact k ((ad x (Function.update x i a) (fun j hj =>
          (Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) a x).symm)).symm ▸ h)
      · intro h
        by_contra k
        have e := ad (Function.update x i a) x fun j hj =>
          Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) a x
        exact k (e.symm ▸ h)
    by_cases h : i ∈ S x
    · simpa only [F,eq,h,ite_true,Function.update_self,mul_sub,sum_sub_distrib,
        ← sum_mul,pn,one_mul,sub_nonpos] using
        (show ∑ a, p i a * (g i a - b) ≤ 0 by
          rw [show (∑ a, p i a * (g i a - b)) = (∑ a, p i a * g i a) - b by
            simp only [mul_sub,sum_sub_distrib,← sum_mul,pn,one_mul]]
          exact sub_nonpos.mpr (cheap i))
    simp [F,eq,h]
  have total := sum_nonpos (s := univ) fun i _ => one i
  rw [sum_comm] at total
  have eq (x : I → X) : ∑ i, F i x = (∑ i ∈ S x, g i (x i)) - K * b := by
    unfold F
    rw [← sum_filter,show (univ.filter fun i => i ∈ S x) = S x by ext; simp,
      sum_sub_distrib,sum_const,size,nsmul_eq_mul]
  simp_rw [← mul_sum,eq] at total
  simp only [mul_sub,sum_sub_distrib,← sum_mul,mass p pn,one_mul,sub_nonpos] at total
  exact total

end
end MmsBack


namespace MmsBack
open Finset MmsBids MmsRepeat MmsRetryBox
open scoped Classical
noncomputable section

variable {n T m L : ℕ} {X : Type} [Fintype X] [DecidableEq X]

def actual (b : Fin n → X → Fin m → Fin (L+2)) (y : Fin n → X) := fun j => b j (y j)

def spent (b : Fin n → X → Fin m → Fin (L+2)) (x : Cell n T → X) (c : State n T) :=
  ∑ u ∈ seen c, cost (b u.1 (x u))

omit [Fintype X] [DecidableEq X] in
lemma ceiling (b : Fin n → X → Fin m → Fin (L+2)) (x : Cell n T → X)
    (c : State n T) (hl : spent b x c ≤ L) :
    ∃ y : Fin m → Fin (L+1), cap y = y ∧
      ∀ u ∈ seen c, ∀ e, (b u.1 (x u) e : ℕ) ≤ (y e : ℕ) := by
  let z (e : Fin m) := ∑ u ∈ seen c, (b u.1 (x u) e : ℕ)
  have tot : ∑ e, (z e : ℝ) ≤ L := by
    simp only [z,Nat.cast_sum]
    rw [sum_comm]
    exact hl
  have bound (e) : z e ≤ L := by
    have := (single_le_sum (f:=fun j => (z j : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ e)).trans tot
    exact_mod_cast this
  let y (e) : Fin (L+1) := ⟨z e,Nat.lt_succ_of_le (bound e)⟩
  refine ⟨y,if_pos (show cost y ≤ L from tot),fun u hu e => ?_⟩
  exact single_le_sum (f:= fun t : Cell n T => (b t.1 (x t) e : ℕ)) (fun _ _ => Nat.zero_le _) hu

lemma cheap_history (p : Fin n → X → ℝ) (p0 : ∀ i a, 0 ≤ p i a)
    (pn : ∀ i, ∑ a, p i a = 1)
    {W : Fin n → Finset (Fin m) → Prop} (mono : ∀ i S T, S ⊆ T → W i S → W i T)
    (b : Fin n → X → Fin m → Fin (L+2))
    (hm : ∀ i y, ∑ a, p i a * miss (W i) (b i a) y ≤ 1/2)
    (c : State n T) :
    massOf (fun u : Cell n T => p u.1) (fun x =>
      spent b x c ≤ L ∧ History (fun i y => ¬ W i (share (actual b y) i)) x c) ≤
      (1/2:ℝ)^numUsed c := by
  let B (i : Fin n) (y : Fin n → X) := ¬ W i (share (actual b y) i)
  let D (R : Finset (Cell n T)) (x : Cell n T → X) (s : Cell n T) :=
    univ.filter fun a : X => s ∉ used c ∨ ∃ y, B s.1 y ∧ a = y s.1 ∧
      ∀ j, j ≠ s.1 → ∃ u ∈ seen c, u ∉ R ∧ u.1 = j ∧ x u = y j
  let q (s : Cell n T) := if s ∈ used c then (1/2:ℝ) else 1
  have eq : (∏ s, q s) = (1/2:ℝ)^numUsed c := by
    unfold q
    rw [← prod_filter,show (univ.filter fun s => s ∈ used c) = used c by ext; simp,
      prod_const,usedCard]
  rw [← eq]
  refine all_cells _ (fun s => p0 s.1) _ q (fun s => by unfold q; split <;> norm_num) D ?_ ?_ ?_
  · intro R S a x sub same i _ v hv
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases (mem_filter.mp hv).2 with ni|⟨y,hy,ey,h⟩
    · exact .inl ni
    refine .inr ⟨y,hy,ey,fun j ji => ?_⟩
    obtain ⟨u,hu,nu,uj,au⟩ := h j ji
    exact ⟨u,hu,fun h => nu (sub h),uj,(same u nu).trans au⟩
  · intro R x hx i _
    by_cases ui : i ∈ used c
    swap
    · simp [q,D,ui,pn]
    obtain ⟨y,cy,dom⟩ := ceiling b x c hx.1
    rw [show q i = 1/2 from if_pos ui]
    refine le_trans ?_ (hm i.1 y)
    unfold D
    rw [sum_filter]
    refine sum_le_sum fun a _ => ?_
    split
    · rename_i h
      obtain ⟨z,hz,rfl,sel⟩ := h.resolve_left (not_not.mpr ui)
      have no : ¬ W i.1 (univ.filter fun e => (cap y e : ℕ) < b i.1 (z i.1) e) := by
        apply mt (mono i.1 _ _ ?_) hz
        intro e he
        have he' := (mem_filter.mp he).2
        rw [cy] at he'
        refine mem_filter.mpr ⟨mem_univ _,fun j ji => ?_⟩
        obtain ⟨u,hu,_,rfl,zu⟩ := sel j ji
        apply Fin.lt_def.mpr
        unfold actual
        rw [← zu]
        exact (dom u hu e).trans_lt he'
      simp [miss,ind_true no]
    · exact mul_nonneg (p0 _ _) (ind_nonneg _)
  · intro R ne x hx
    by_cases rs : R ⊆ used c
    · obtain ⟨s,hs,rest⟩ := hx.2 R rs ne
      exact ⟨s,hs,mem_filter.mpr ⟨mem_univ _,.inr rest⟩⟩
    obtain ⟨s,hs,ns⟩ := not_subset.mp rs
    exact ⟨s,hs,mem_filter.mpr ⟨mem_univ _,.inl ns⟩⟩

end
end MmsBack

namespace MmsBack
open Finset MmsRetryBox
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

lemma stars {n T : ℕ} :
    (∑ c ∈ (univ.filter fun c : State n T => numUsed c = T),
      (1/2:ℝ)^numUsed c) ≤ ((n + T - 1).choose T : ℝ) * (1/2:ℝ)^T := by
  let A := univ.filter fun c : State n T => numUsed c = T
  let f (c : ↥A) : Sym (Fin n) T :=
    (Sym.equivNatSumOfFintype (Fin n) T).symm
      ⟨fun i => (c.val i : ℕ), (mem_filter.mp c.property).2⟩
  have inj : Function.Injective f := by
    intro c e eq
    have h := (Sym.equivNatSumOfFintype (Fin n) T).symm.injective eq
    exact Subtype.ext (funext fun i => Fin.ext (congrFun (congrArg Subtype.val h) i))
  have le : A.card ≤ (n + T - 1).choose T := by
    simpa only [Fintype.card_coe,Sym.card_sym_eq_choose,Fintype.card_fin] using
      Fintype.card_le_of_injective _ inj
  calc
    _ = ∑ _c ∈ A, (1/2:ℝ)^T :=
      sum_congr rfl fun c hc => by rw [(mem_filter.mp hc).2]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by positivity)

def Fits (u t : ℕ) := (u+t+4) * (u+t).factorial <
    3 * 2^t * u.factorial * t.factorial

def Rise (u t : ℕ) :=
    (u+t+13) * ((u+t+1)*(u+t+2)*(u+t+3)*(u+t+4)*(u+t+5)*
      (u+t+6)*(u+t+7)*(u+t+8)*(u+t+9)) ≤
    (u+t+4) * (128 * ((u+1)*(u+2)) * ((t+1)*(t+2)*(t+3)*(t+4)*(t+5)*(t+6)*(t+7)))

lemma inc {u t : ℕ} (a : Fits u t) (b : Rise u t) : Fits (u+2) (t+7) := by
  unfold Fits at *
  unfold Rise at b
  have l := Nat.mul_le_mul_right (u+t).factorial b
  have h := Nat.mul_lt_mul_of_pos_right a
    (show 0 < 128 * ((u+1)*(u+2)) * ((t+1)*(t+2)*(t+3)*(t+4)*(t+5)*(t+6)*(t+7)) by positivity)
  rw [show u+2+(t+7) = u+t+9 by omega, pow_add]
  have e (x : ℕ) : (x+9).factorial =
      (x+1)*(x+2)*(x+3)*(x+4)*(x+5)*(x+6)*(x+7)*(x+8)*(x+9)*x.factorial := by
    simp only [Nat.factorial_succ]
    ring
  have e' (x : ℕ) : (x+7).factorial =
      (x+1)*(x+2)*(x+3)*(x+4)*(x+5)*(x+6)*(x+7)*x.factorial := by
    simp only [Nat.factorial_succ]
    ring
  rw [e,e',Nat.factorial_succ,Nat.factorial_succ]
  refine (le_trans (le_of_eq ?_) l).trans_lt (lt_of_eq_of_lt ?_ (lt_of_lt_of_eq h ?_)) <;> ring

lemma odds (k : ℕ) : Fits (10+2*k) (36+7*k) := by
  induction k with
  | zero => unfold Fits; decide +kernel
  | succ k ih =>
    rw [show 10+2*(k+1) = 10+2*k+2 by omega, show 36+7*(k+1) = 36+7*k+7 by omega]
    apply inc ih
    unfold Rise
    ring_nf
    gcongr <;> norm_num

lemma evens (k : ℕ) : Fits (9+2*k) (33+7*k) := by
  induction k with
  | zero => unfold Fits; decide +kernel
  | succ k ih =>
    rw [show 9+2*(k+1) = 9+2*k+2 by omega, show 33+7*(k+1) = 33+7*k+7 by omega]
    apply inc ih
    unfold Rise
    ring_nf
    gcongr <;> norm_num

lemma select (n : ℕ) (h : 5 ≤ n) : ∃ u t, n = u+1 ∧ 9*n/2+1 = n+t+3 ∧ Fits u t := by
  by_cases sm : n ≤ 9
  · interval_cases n
    · exact ⟨4,15,rfl,rfl,by unfold Fits; decide +kernel⟩
    · exact ⟨5,19,rfl,rfl,by unfold Fits; decide +kernel⟩
    · exact ⟨6,22,rfl,rfl,by unfold Fits; decide +kernel⟩
    · exact ⟨7,26,rfl,rfl,by unfold Fits; decide +kernel⟩
    · exact ⟨8,29,rfl,rfl,by unfold Fits; decide +kernel⟩
  by_cases e : n%2 = 0
  · exact ⟨_,_,by omega,by omega,evens ((n-10)/2)⟩
  exact ⟨_,_,by omega,by omega,odds ((n-11)/2)⟩

lemma sharp {n d : ℕ} (h : 5 ≤ n) (hd : 9*n < 2*d) :
    ∃ T : ℕ, ((T:ℝ)+n)/d + (∑ c ∈ (univ.filter fun c : State n T => numUsed c = T),
      (1/2:ℝ)^numUsed c) < 1 := by
  obtain ⟨u,t,rfl,eq,f⟩ := select n h
  have a : ((u+t).choose t)*(u+t+4) < 3*2^t := by
    have b := Nat.choose_mul_factorial_mul_factorial (show t ≤ u+t by omega)
    rw [Nat.add_sub_cancel] at b
    unfold Fits at f
    rw [← b] at f
    refine lt_of_mul_lt_mul_right ?_ (Nat.zero_le (t.factorial * u.factorial))
    refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq f ?_) <;> ring
  have dp : 0 < (u:ℝ)+t+4 := by positivity
  have q : ((t:ℝ)+(u+1:ℕ))/d ≤ ((t:ℝ)+(u+1:ℕ))/(u+t+4) :=
    div_le_div_of_nonneg_left (by positivity) dp (by exact_mod_cast (show u+t+4 ≤ d by omega))
  refine ⟨t,(add_le_add q stars).trans_lt ?_⟩
  rw [show u+1+t-1 = u+t by omega,one_div,inv_pow,← div_eq_mul_inv]
  have ar : ((u+t).choose t : ℝ) * (u+t+4) < 3*2^t := by exact_mod_cast a
  push_cast
  field_simp
  linarith only [ar]

end MmsBack

namespace MmsBack
open Finset MmsBids MmsRepeat MmsRetryBox
open scoped Classical
noncomputable section
variable {n m : ℕ}

lemma cheap_enough {d : ℕ} (_hn : 0 < n) (hd : 0 < d) (T : ℕ)
    (gap : ((T:ℝ)+n)/d + (∑ c ∈ (univ.filter fun c : State n T => numUsed c = T),
      (1/2:ℝ)^numUsed c) < 1)
    {W : Fin n → Finset (Fin m) → Prop} {C : Fin n → Fin d → Finset (Fin m)}
    (mono : ∀ i S U, S ⊆ U → W i S → W i U) (h : mms_cut_blocks W C) :
    ∃ S : Fin n → Finset (Fin m), (∀ i, W i (S i)) ∧ Pairwise fun i j => Disjoint (S i) (S j) := by
  classical
  let M := (Fintype.card (Fin m) : ℝ)
  let z := ∑ c ∈ (univ.filter fun c : State n T => numUsed c = T), (1/2:ℝ)^numUsed c
  have dr : 0 < (d:ℝ) := by exact_mod_cast hd
  obtain ⟨L,large⟩ := exists_nat_gt ((((T:ℝ)+n)*M/d)/(1-(((T:ℝ)+n)/d + z)))
  rw [div_lt_iff₀ (sub_pos.mpr gap)] at large
  choose p p0 pn cheap hm using fun i => strategy L hd (mono i) (h i).1 (h i).2
  let b := fun i => offer (C i) (L:=L)
  let X := Draw (Fin m) d L
  let B (i) (y : Fin n → X) := ¬ W i (share (actual b y) i)
  by_contra no
  have bad (y : Fin n → X) : ∃ i, B i y := by
    by_contra! all
    apply no
    refine ⟨share (actual b y),fun i => Classical.byContradiction (all i), fun i j ne => ?_⟩
    refine disjoint_left.mpr fun e hi hj => ?_
    exact (not_lt.mpr ((mem_filter.mp hi).2 j ne.symm).le) ((mem_filter.mp hj).2 i ne)
  obtain ⟨f,ad,ok⟩ := path (T:=T) B bad T le_rfl
  let P := fun u : Cell n T => p u.1
  let w := fun x : Cell n T → X => ∏ u, P u (x u)
  have w0 (x) : 0 ≤ w x := prod_nonneg fun _ _ => p0 _ _
  have w1 : ∑ x, w x = 1 := mass P (fun _ => pn _)
  have price : ∑ x, w x * spent b x (f x) ≤ ((T:ℝ)+n) * ((M+L)/d) := by
    rw [← Nat.cast_add]
    exact expense P (fun _ => p0 _) (fun _ => pn _) (fun u v => cost (b u.1 v)) _
      (fun _ => cheap _) (fun x => seen (f x)) (fun x y he => congrArg seen (ad x y he))
      (T+n) (fun x => (seenCard _).trans (by rw [(ok x).1]))
  let A := univ.filter fun c : State n T => numUsed c = T
  let E (c : State n T) (x : Cell n T → X) := spent b x c ≤ L ∧ History B x c
  have total : ∑ x, w x * ∑ c ∈ A, ind (E c x) ≤ z := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_le_sum fun c _ => cheap_history p p0 pn mono b hm c
  have cover (x) : (L:ℝ) ≤ spent b x (f x) + (∑ c ∈ A, ind (E c x)) * L := by
    by_cases sm : spent b x (f x) ≤ L
    · have good : E (f x) x := ⟨sm,(ok x).2⟩
      have low : 1 ≤ ∑ c ∈ A, ind (E c x) :=
        (ind_true good).symm.le.trans (single_le_sum (f:=fun c => ind (E c x))
          (fun _ _ => ind_nonneg _) (mem_filter.mpr ⟨mem_univ _,(ok x).1⟩))
      exact le_add_of_nonneg_of_le (sum_nonneg fun _ _ => cost_nonneg _)
        (le_mul_of_one_le_left (Nat.cast_nonneg _) low)
    exact le_add_of_le_of_nonneg (le_of_not_ge sm)
      (mul_nonneg (sum_nonneg fun _ _ => ind_nonneg _) (Nat.cast_nonneg _))
  have high := sum_le_sum (s:=univ) fun x _ => mul_le_mul_of_nonneg_left (cover x) (w0 x)
  simp only [mul_add,← mul_assoc,sum_add_distrib,← sum_mul] at high
  have norm : (∑ x : Cell n T → X, w x) * (L:ℝ) = L := by rw [w1,one_mul]
  rw [norm] at high
  have gt := high.trans (add_le_add price (mul_le_mul_of_nonneg_right total (Nat.cast_nonneg L)))
  change ((T:ℝ)+n)*M/d < L*(1-(((T:ℝ)+n)/d+z)) at large
  simp only [div_eq_mul_inv] at gt large
  linarith only [gt,large]

end
end MmsBack

theorem mms_chronological_packing {n m d : ℕ} (hn : 0 < n) (hd : 9*n < 2*d)
    {W : Fin n → Finset (Fin m) → Prop} {C : Fin n → Fin d → Finset (Fin m)}
    (mono : ∀ i S U, S ⊆ U → W i S → W i U) (h : mms_cut_blocks W C) :
    ∃ S : Fin n → Finset (Fin m), (∀ i, W i (S i)) ∧ Pairwise fun i j => Disjoint (S i) (S j) := by
  by_cases small : n ≤ 4
  · exact mms_quadratic_class_packing (by interval_cases n <;> simp_all <;> omega) mono h
  obtain ⟨T,gap⟩ := MmsBack.sharp (by omega) hd
  exact MmsBack.cheap_enough hn (by omega) T gap mono h
