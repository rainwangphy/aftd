import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeTwoIntervalsOrderedFieldCriterion
import AFTD.Kb.GameTheoryEconomics.CondorcetRankCubeZero
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cake_secretive_field_partition

Topic: fair_division   Node: 50cf066c7fa0

Provenance: original. Related work: OP-4191, IN-2663, session 6. See https://arxiv.org/abs/1811.10859 for secretive allocation on real cakes. The real robust matching argument is classical. The contribution here is simultaneous exactness for a prescribed valuation type and an unrestricted first chooser in a connected partition over arbitrary ordered fields. Uses condorcet_rank_cube_zero and cake_two_intervals_ordered_field_criterion.

For any positive natural numbers n and m, any linearly ordered field K and any n order automorphisms A_i of K fixing 0 and 1, there are nondecreasing marks t(0)=0 through t(n+1)=1 in K. For every s in Fin (n+1), there is an injection f from Fin n into Fin (n+1) avoiding s. For every i and every j in Fin (n+1), A_i(t(j+1)) minus A_i(t(j)) is at most A_i(t(f(i)+1)) minus A_i(t(f(i))) plus 4/m. If A_i is the identity then the length of cell j is at most the length of cell f(i), without the error term. The marks are chosen before s.
-/

set_option maxHeartbeats 1400000

namespace CakeGuest
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {n : ℕ}
abbrev P (n : ℕ) := Fin (n+1)
abbrev V (n : ℕ) := P n → ℝ

def Simple (x : V n) := (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

lemma balance (hn : 0 < n) (D : V n → V n) (h : Continuous D)
    (mass : ∀ x, ∑ j, D x j = (n:ℝ))
    (van : ∀ x, Simple x → ∀ i, x i = 0 → D x i = 0) :
    ∃ x, Simple x ∧ ∀ i, D x i = (n:ℝ)/(n+1) := by
  let q : ℝ := (n:ℝ)/(n+1)
  let w (x : V n) (i : P n) := x i + q - D x i + max 0 (1 - ∑ j, x j)
  let u (x : V n) (i : P n) := max 0 (w x i)
  let s (x : V n) := ∑ i, u x i
  let F (x : V n) (i : P n) := u x i - x i * s x
  have hw (i) : Continuous fun x => w x i := by
    unfold w
    have d := (continuous_apply i).comp h
    fun_prop
  have hu (i) : Continuous fun x => u x i := continuous_const.max (hw i)
  have hs : Continuous s := continuous_finsetSum _ fun j _ => hu j
  have f : Continuous F :=
    continuous_pi fun i => (hu i).sub ((continuous_apply i).mul hs)
  obtain ⟨x,b,e⟩ := condorcet_rank_cube_zero _ F f (by
    intro x _ i a
    simp only [F,a,zero_mul,sub_zero]
    exact le_max_left _ _) (by
      intro x _ i a
      simp only [F,a,one_mul,sub_nonpos]
      exact single_le_sum (f:=u x) (fun j _ => le_max_left _ _) (mem_univ i))
  have eq (i) : u x i = x i * s x := sub_eq_zero.mp (congrFun e i)
  have qq : ((n:ℝ)+1)*q = n := by
    unfold q
    field_simp
  have sumw : ∑ j, w x j = (∑ j, x j) + ((n:ℝ)+1)*max 0 (1-∑ j,x j) := by
    simp only [w,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_add,Nat.cast_one,qq,mass]
    ring
  have low : 1 ≤ s x := by
    have m := sum_le_sum (s:=univ) (fun j _ => le_max_right 0 (w x j))
    rw [sumw] at m
    apply le_trans _ m
    nlinarith [le_max_right (0:ℝ) (1-∑ j, x j),le_max_left (0:ℝ) (1-∑ j,x j),
      Nat.cast_nonneg (α:=ℝ) n]
  have a : (∑ i, x i) = 1 := by
    have t : s x = (∑ i,x i) * s x := by
      rw [sum_mul]
      exact sum_congr rfl (fun j _ => eq j)
    exact mul_right_cancel₀ (show s x ≠ 0 by linarith) (by rw [one_mul]; exact t.symm)
  have simpX : Simple x := ⟨fun j => b.1 j,a⟩
  have wu (i) : w x i = u x i := by
    have t : 0 < x i := by
      rcases (simpX.1 i).eq_or_lt with z|z
      · have pos : 0 < q := by unfold q; positivity
        have r := le_max_right 0 (w x i)
        change w x i ≤ u x i at r
        rw [eq,show w x i = q by simp [w,z.symm,van x simpX i z.symm,a],←z,zero_mul] at r
        linarith
      exact z
    have g : 0 < u x i := by rw [eq]; exact mul_pos t (by linarith)
    have hwi : 0 ≤ w x i := by
      by_contra! k
      exact g.ne (max_eq_left k.le).symm
    exact (max_eq_right hwi).symm
  have se : s x = 1 := by
    simp only [wu,a,sub_self,max_self,mul_zero,add_zero] at sumw
    exact sumw
  refine ⟨x,simpX,fun i => ?_⟩
  have y := (wu i).trans (eq i)
  simp only [w,a,sub_self,max_self,add_zero,se,mul_one] at y
  change D x i = q
  linarith

lemma assign (p : Fin n → P n → ℝ) (nn : ∀ i j, 0 ≤ p i j)
    (row : ∀ i, ∑ j, p i j = 1) (col : ∀ j, ∑ i, p i j < 1) (s : P n) :
    ∃ f : Fin n → P n, Function.Injective f ∧ (∀ i, f i ≠ s) ∧ ∀ i, 0 < p i (f i) := by
  let t (i : Fin n) := (univ.filter fun j => 0 < p i j).erase s
  have h (A : Finset (Fin n)) : A.card ≤ (A.biUnion t).card := by
    let B := insert s (A.biUnion t)
    have ub (j) : ∑ i ∈ A, p i j < 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nn i j)).trans_lt (col j)
    have tot (i) (hi : i ∈ A) : ∑ j ∈ B, p i j = 1 := by
      rw [← row i]
      refine sum_subset (subset_univ _) ?_
      intro j _ hj
      by_contra e
      apply hj
      by_cases u : j=s
      · exact mem_insert.mpr (.inl u)
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨i,hi,mem_erase.mpr
        ⟨u,mem_filter.mpr ⟨mem_univ _,(nn i j).lt_of_ne (Ne.symm e)⟩⟩⟩)
    have r : (∑ j ∈ B, ∑ i ∈ A, p i j) < ∑ _j ∈ B, (1:ℝ) :=
      sum_lt_sum_of_nonempty (insert_nonempty _ _) (fun j _ => ub j)
    rw [sum_comm,sum_congr rfl tot] at r
    simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_lt] at r
    exact Nat.le_of_lt_succ (lt_of_lt_of_le r (card_insert_le _ _))
  obtain ⟨f,hf,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp h
  exact ⟨f,hf,fun i => (mem_erase.mp (ok i)).1,fun i => (mem_filter.mp (mem_erase.mp (ok i)).2).2⟩

def cut (x : V n) (k : ℕ) := ∑ i : P n, if i.val < k then x i else 0
lemma limits (x : V n) (h : Simple x) : cut x 0 = 0 ∧ cut x (n+1) = 1 := by
  constructor
  · simp [cut]
  unfold cut
  simp only [Fin.isLt,if_true,h.2]

lemma jump (x : V n) (j : P n) : cut x (j.val+1) = cut x j + x j := by
  unfold cut
  conv_rhs => rhs; rw [show x j = ∑ i : P n, if i=j then x i else 0 by simp]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | ring

lemma moves (x : V n) (h : Simple x) : ∀ j < n+1, cut x j ≤ cut x (j+1) := by
  intro j hj
  change cut x j ≤ cut x ((⟨j,hj⟩ : P n).val+1)
  rw [jump x ⟨j,hj⟩]
  exact le_add_of_nonneg_right (h.1 _)

variable (E : Fin n → ℝ → ℝ)
def utility (x : V n) (i : Fin n) (j : P n) :=
  E i (cut x (j.val+1)) - E i (cut x j)
def best (x : V n) (i : Fin n) := univ.sup' univ_nonempty (utility E x i)
def bid (d : ℝ) (x : V n) (i : Fin n) (j : P n) :=
  max 0 (utility E x i j + d - best E x i)
def vote (d : ℝ) (x : V n) (i : Fin n) (j : P n) :=
  bid E d x i j / (∑ k, bid E d x i k)

lemma util_cont (c : ∀ i, Continuous (E i)) (i : Fin n) (j : P n) :
    Continuous fun x => utility E x i j := by
  have h (r : ℕ) : Continuous fun x : V n => cut x r := by
    apply continuous_finsetSum
    intro s _
    by_cases e : s.val < r <;> simp [e] <;> fun_prop
  exact ((c i).comp (h _)).sub ((c i).comp (h _))

lemma best_le (x : V n) (i : Fin n) (j : P n) :
    utility E x i j ≤ best E x i := le_sup' (utility E x i) (mem_univ _)

lemma winner (d : ℝ) (hd : 0 < d) (x : V n) (i : Fin n) : 0 < ∑ j, bid E d x i j := by
  obtain ⟨j,hj,u⟩ := exists_mem_eq_sup' univ_nonempty (utility E x i)
  apply sum_pos' (fun _ _ => le_max_left _ _)
  refine ⟨j,hj,?_⟩
  unfold best
  rw [u]
  exact lt_of_lt_of_le (by linarith : (0:ℝ) < utility E x i j + d - utility E x i j) (le_max_right _ _)

lemma robust (hn : 0 < n) (c : ∀ i, Continuous (E i))
    (fixed : ∀ i, E i 0 = 0 ∧ E i 1 = 1)
    (d : ℝ) (hd : 0 < d) (bd : (n+1:ℝ)*d ≤ 1) :
    ∃ x : V n, Simple x ∧ ∀ s : P n,
      ∃ f : Fin n → P n, Function.Injective f ∧ (∀ i, f i ≠ s) ∧
        ∀ i j, utility E x i j ≤ utility E x i (f i)+d := by
  let p := vote E d
  let D (x : V n) (j : P n) := ∑ i, p x i j
  have cb (i j) : Continuous fun x => bid E d x i j := by
    have h : Continuous fun x => best E x i :=
      Continuous.finset_sup'_apply univ_nonempty fun k _ => util_cont E c i k
    exact continuous_const.max (((util_cont E c i j).add continuous_const).sub h)
  have cont : Continuous D := by
    apply continuous_pi
    intro j
    apply continuous_finsetSum
    intro i _
    exact (cb i j).div (continuous_finsetSum _ fun k _ => cb i k)
      (fun x => (winner E d hd x i).ne')
  have row (x) (i) : ∑ j, p x i j = 1 := by
    unfold p vote
    rw [← Finset.sum_div,div_self (winner E d hd x i).ne']
  have tot (x) : ∑ j, D x j = (n:ℝ) := by
    unfold D
    rw [sum_comm]
    simp [row]
  have zero (x) (sx : Simple x) (j : P n) (h : x j = 0) : D x j = 0 := by
    apply sum_eq_zero
    intro i _
    have u : ∑ k, utility E x i k = 1 := by
      obtain ⟨a,b⟩ := limits _ sx
      unfold utility
      rw [Fin.sum_univ_eq_sum_range (fun l => E i (cut x (l+1)) - E i (cut x l)) (n+1),
        sum_range_sub (fun l => E i (cut x l)),a,b,(fixed i).1,(fixed i).2,sub_zero]
    have mx := sum_le_sum (s:=univ) (fun k _ => best_le E x i k)
    rw [u,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at mx
    have l : d ≤ best E x i := le_of_mul_le_mul_left (bd.trans mx) (by positivity)
    have uj : utility E x i j = 0 := by simp [utility,jump,h]
    simp [p,vote,bid,uj,max_eq_left (sub_nonpos.mpr l)]
  obtain ⟨x,sx,b⟩ := balance hn D cont tot zero
  have less (j) : ∑ i, p x i j < 1 := by
    change D x j < 1
    rw [b]
    exact (div_lt_one (by positivity : (0:ℝ)<n+1)).mpr (by linarith)
  refine ⟨x,sx,fun s => ?_⟩
  obtain ⟨f,hf,a,z⟩ := assign (p x)
    (fun i j => div_nonneg (le_max_left _ _) (winner E d hd x i).le) (row x) less s
  refine ⟨f,hf,a,fun i j => ?_⟩
  have y := z i
  unfold p vote bid at y
  by_contra! g
  have le : utility E x i (f i) + d - best E x i ≤ 0 := by linarith [best_le E x i j]
  rw [max_eq_left le,zero_div] at y
  exact lt_irrefl _ y


lemma real_guest (hn : 0 < n) (c : ∀ i, Continuous (E i))
    (fixed : ∀ i, E i 0 = 0 ∧ E i 1 = 1) :
    ∃ t : ℕ → ℝ, t 0 = 0 ∧ t (n+1) = 1 ∧ (∀ j < n+1, t j ≤ t (j+1)) ∧
      ∀ s : P n, ∃ f : Fin n → P n, Function.Injective f ∧ (∀ i, f i ≠ s) ∧
        ∀ i (j : P n), E i (t (j.val+1)) - E i (t j) ≤ E i (t ((f i).val+1)) - E i (t (f i)) := by
  classical
  let d (k : ℕ) : ℝ := 1/((k:ℝ)+1)/(n+1)
  have b (k : ℕ) : ((n:ℝ)+1)*d k ≤ 1 := by
    unfold d
    rw [mul_div_cancel₀ _ (by positivity : (n:ℝ)+1 ≠ 0)]
    exact (div_le_one (by positivity : (0:ℝ)<k+1)).mpr (by simp)
  choose a ha bests using (fun k => robust E hn c fixed (d k) (by unfold d; positivity) (b k))
  have cp : IsCompact (Set.Icc (0:V n) (fun _ => 1)) := isCompact_Icc
  have mem (k) : a k ∈ Set.Icc (0 : V n) (fun _ => 1) :=
    ⟨(ha k).1,fun i => (single_le_sum (f:=a k) (fun j _ => (ha k).1 j) (mem_univ i)).trans_eq (ha k).2⟩
  obtain ⟨x,hx,σ,m,t⟩ := cp.tendsto_subseq mem
  have lim : Tendsto (fun k => d (σ k)) atTop (𝓝 0) := by
    have r : Tendsto (fun k => (1:ℝ)/((σ k:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp m.tendsto_atTop
    simpa [d] using r.div_const ((n:ℝ)+1)
  have sx : Simple x := by
    have y : Continuous (fun u : V n => ∑ i, u i) := by fun_prop
    have e := (y.tendsto x).comp t
    simp only [Function.comp_def,(ha _).2] at e
    exact ⟨hx.1,tendsto_nhds_unique e tendsto_const_nhds⟩
  obtain ⟨r,o⟩ := limits _ sx
  refine ⟨cut x,r,o,moves x sx,fun s => ?_⟩
  change ∃ f : Fin n → P n, Function.Injective f ∧ (∀ i, f i ≠ s) ∧
    ∀ i j, utility E x i j ≤ utility E x i (f i)
  by_contra! h
  have bad : ∀ᶠ k in atTop, ∀ f : Fin n → P n, Function.Injective f → (∀ i, f i ≠ s) →
      ∃ i j, utility E (a (σ k)) i (f i) + d (σ k) < utility E (a (σ k)) i j := by
    apply eventually_all.mpr
    intro f
    by_cases good : Function.Injective f ∧ (∀ i, f i ≠ s)
    case neg => exact Eventually.of_forall fun _ a b => (good ⟨a,b⟩).elim
    obtain ⟨i,j,e⟩ := h f good.1 good.2
    have r := (((util_cont E c i (f i)).tendsto x).comp t).add lim
    rw [add_zero] at r
    filter_upwards [r.eventually_lt (((util_cont E c i j).tendsto x).comp t) e]
      with k hk using fun _ _ => ⟨i,j,hk⟩
  obtain ⟨k,hk⟩ := bad.exists
  obtain ⟨f,hf,hg,b⟩ := bests (σ k) s
  obtain ⟨i,j,e⟩ := hk f hf hg
  exact e.not_ge (b i j)


lemma curve {ι : Type} (s : Finset ι) (u w : ι → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, u i ≤ u j → w i ≤ w j)
    (z : ∃ i ∈ s, u i = 0 ∧ w i = 0) (o : ∃ i ∈ s, u i = 1 ∧ w i = 1)
    (b : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) :
    ∃ g : ℝ → ℝ, Continuous g ∧ Monotone g ∧ g 0 = 0 ∧ g 1 = 1 ∧ ∀ i ∈ s, g (u i) = w i := by
  classical
  obtain ⟨i₀,h₀,u₀,w₀⟩ := z
  obtain ⟨i₁,h₁,u₁,w₁⟩ := o
  have hs : s.Nonempty := ⟨i₀,h₀⟩
  let L := max 0 ((s ×ˢ s).sup' (hs.product hs)
    fun p => (w p.1-w p.2)/(u p.1-u p.2))
  have lp : 0 ≤ L := le_max_left _ _
  let f (i : ι) (x : ℝ) := w i - L * max 0 (u i-x)
  let g (x : ℝ) := max 0 (s.sup' hs (fun i => f i x))
  have con : Continuous g := by
    apply continuous_const.max
    exact Continuous.finset_sup'_apply (f:=f) hs fun i _ => by unfold f; fun_prop
  have inc : Monotone g := by
    intro x y xy
    apply max_le_max le_rfl
    apply Finset.sup'_le
    intro i hi
    refine le_trans ?_ (Finset.le_sup' (fun i => f i y) hi)
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (sub_le_sub_left xy _)) lp) _
  have pass (j : ι) (hj : j ∈ s) : g (u j) = w j := by
    apply le_antisymm
    · refine max_le (b j hj).1 (Finset.sup'_le _ _ ?_)
      intro i hi
      unfold f
      rcases le_or_gt (u i) (u j) with ij|ij
      · exact (sub_le_self _ (mul_nonneg lp (le_max_left _ _))).trans (h i hi j hj ij)
      have a : (w i-w j)/(u i-u j) ≤ L :=
        le_trans (Finset.le_sup' (fun p : ι × ι => (w p.1-w p.2)/(u p.1-u p.2))
          (show (i,j) ∈ s ×ˢ s from Finset.mem_product.mpr ⟨hi,hj⟩)) (le_max_right _ _)
      rw [max_eq_right (sub_nonneg.mpr ij.le)]
      linarith [(div_le_iff₀ (sub_pos.mpr ij)).mp a]
    · refine le_trans ?_ (le_max_right _ _)
      have a := Finset.le_sup' (fun i => f i (u j)) hj
      exact le_trans (show w j ≤ f j (u j) by simp [f]) a
  have g0 : g 0 = 0 := by simpa only [u₀,w₀] using pass i₀ h₀
  have g1 : g 1 = 1 := by simpa only [u₁,w₁] using pass i₁ h₁
  exact ⟨g,con,inc,g0,g1,pass⟩

open CakeBack
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {m d : ℕ} {l : List (K × ℝ)}

lemma forward {ι : Type} (A : Finset ι) (f : ι → K) (h : Fits (d+A.card) l) :
    ∃ L : List (K × ℝ), l ⊆ L ∧ Fits d L ∧ ∃ u : ι → ℝ, ∀ i ∈ A, (f i,u i) ∈ L := by
  classical
  induction A using Finset.induction_on generalizing l with
  | empty => exact ⟨l,List.Subset.refl _,by simpa using h,fun _ => 0,by simp⟩
  | @insert i A hi ih =>
    rw [card_insert_of_notMem hi,←Nat.add_assoc] at h
    obtain ⟨b,hb⟩ := moreK h (f i)
    obtain ⟨L,sub,g,u,e⟩ := ih hb
    refine ⟨L,fun _ hx => sub (List.mem_cons_of_mem _ hx),g,Function.update u i b,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|h'
    · rw [Function.update_self]
      exact sub (by simp)
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi h')]
    exact e j h'

lemma backward (k : ℕ) (t : ℕ → ℝ) (h : Fits (d+k) l) :
    ∃ L : List (K × ℝ), l ⊆ L ∧ Fits d L ∧ ∃ u : ℕ → K, ∀ j < k, (u j,t j) ∈ L := by
  induction k generalizing l with
  | zero => exact ⟨l,List.Subset.refl _,by simpa using h,fun _ => 0,by simp⟩
  | succ k ih =>
    rw [←Nat.add_assoc] at h
    obtain ⟨b,hb⟩ := moreR h (t k)
    obtain ⟨L,sub,g,u,e⟩ := ih hb
    refine ⟨L,fun _ hx => sub (List.mem_cons_of_mem _ hx),g,Function.update u k b,?_⟩
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h'|rfl
    · rw [Function.update_of_ne h'.ne]
      exact e j h'
    rw [Function.update_self]
    exact sub (by simp)

def marks (A : K ≃o K) (m k : ℕ) : K := A.symm ((k:K)/m)
lemma exact_pair (h : Fits d l) {x : K} {a : ℝ} (b : (x,a) ∈ l)
    {y : K} {c : ℝ} (e : (y,c) ∈ l) (z : a=c) : x=y :=
  le_antisymm ((aligned h b e).mpr z.le) ((aligned h e b).mpr z.ge)
lemma exact_other (h : Fits d l) {x : K} {a : ℝ} (b : (x,a) ∈ l)
    {y : K} {c : ℝ} (e : (y,c) ∈ l) (z : x=y) : a=c :=
  le_antisymm ((aligned h b e).mp z.le) ((aligned h e b).mp z.ge)

lemma shadow (A : K ≃o K) (a0 : A 0 = 0) (a1 : A 1 = 1)
    (hm : 0 < m) (p : ℕ → ℝ) (h : Fits d l)
    (b : ∀ k ≤ m, (marks A m k,p k) ∈ l) (z : (0,0) ∈ l) (o : (1,1) ∈ l) :
    ∃ g : ℝ → ℝ, Continuous g ∧ Monotone g ∧ g 0 = 0 ∧ g 1 = 1 ∧
      ∀ k ≤ m, g (p k) = (k:ℝ)/m := by
  have mk : (0:K) < m := by exact_mod_cast hm
  have mr : (0:ℝ) < m := by exact_mod_cast hm
  have s : marks A m 0 = 0 := by apply A.injective; simp [marks,a0]
  have t : marks A m m = 1 := by apply A.injective; simp [marks,a1,div_self mk.ne']
  have zp := exact_other h (b 0 (Nat.zero_le _)) z s
  have op := exact_other h (b m le_rfl) o t
  obtain ⟨g,c,r,i,j,e⟩ := curve (range (m+1)) p (fun k => (k:ℝ)/m) (by
    intro i hi j hj u
    have v : marks A m i ≤ marks A m j :=
      (aligned h (b i (Nat.le_of_lt_succ (mem_range.mp hi)))
        (b j (Nat.le_of_lt_succ (mem_range.mp hj)))).mpr u
    have k : (i:K)/m ≤ (j:K)/m := by simpa [marks] using A.monotone v
    have d : i ≤ j := by exact_mod_cast (div_le_div_iff_of_pos_right mk).mp k
    exact (div_le_div_iff_of_pos_right mr).mpr (by exact_mod_cast d))
    ⟨0,by simp,zp,by simp⟩ ⟨m,by simp,op,div_self mr.ne'⟩ (by
      intro i hi
      exact ⟨by positivity,(div_le_one mr).mpr (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi))⟩)
  exact ⟨g,c,r,i,j,fun k hk => e _ (mem_range.mpr (Nat.lt_succ_of_le hk))⟩

def Bin (m : ℕ) (x : K) (y : ℝ) :=
  ∃ k : ℕ, (k:K) ≤ m*x ∧ m*x ≤ k+1 ∧ (k:ℝ) ≤ m*y ∧ m*y ≤ k+1

lemma bin (A : K ≃o K) (hm : 0 < m) (p : ℕ → ℝ)
    (h : Fits d l) (b : ∀ k ≤ m, (marks A m k,p k) ∈ l)
    (v : ℝ → ℝ) (mono : Monotone v) (pass : ∀ k ≤ m, v (p k) = (k:ℝ)/m)
    (x : K) (y : ℝ) (pair : (x,y) ∈ l)
    (lo : 0 ≤ A x) (hi : A x ≤ 1) (hy : v y ≤ 1) : Bin m (A x) (v y) := by
  have mk : (0:K) < m := by exact_mod_cast hm
  have mr : (0:ℝ) < m := by exact_mod_cast hm
  let S : Finset ℕ := (range (m+1)).filter fun k : ℕ => (k:K)/m ≤ A x
  have ne : S.Nonempty := ⟨0,by simp [S,lo]⟩
  let k := S.max' ne
  obtain ⟨hk,e⟩ := mem_filter.mp (show k ∈ S from S.max'_mem ne)
  have km := Nat.le_of_lt_succ (mem_range.mp hk)
  have px : p k ≤ y := (aligned h (b _ km) pair).mp (show marks A m k ≤ x by
    apply A.le_iff_le.mp; simpa [marks] using e)
  have left := mono px
  rw [pass _ km] at left
  refine ⟨k,by rw [mul_comm]; exact (div_le_iff₀ mk).mp e,?_,
    by rw [mul_comm]; exact (div_le_iff₀ mr).mp left,?_⟩
  · rcases km.eq_or_lt with a|a
    · rw [a]; nlinarith
    have j : A x < ((k+1:ℕ):K)/m := by
      by_contra! w
      have := S.le_max' _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le a),w⟩)
      exact (Nat.lt_succ_self k).not_ge this
    rw [mul_comm]
    simpa using (lt_div_iff₀ mk).mp j |>.le
  rcases km.eq_or_lt with a|a
  · rw [a]; nlinarith
  have j : A x < ((k+1:ℕ):K)/m := by
    by_contra! w
    have := S.le_max' _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le a),w⟩)
    exact (Nat.lt_succ_self k).not_ge this
  have yp : y ≤ p (k+1) := (aligned h pair (b _ a)).mp
    (show x ≤ marks A m (k+1) by apply A.le_iff_le.mp; simpa [marks] using j.le)
  have right := mono yp
  rw [pass _ a] at right
  rw [mul_comm]
  simpa using (le_div_iff₀ mr).mp right

lemma error {x y z w : K} {a b c d : ℝ} (hm : 0 < m)
    (h₁ : Bin m x a) (h₂ : Bin m y b) (h₃ : Bin m z c) (h₄ : Bin m w d)
    (h : a-b ≤ c-d) : x-y ≤ z-w + 4/(m:K) := by
  obtain ⟨i,i₁,i₂,i₃,i₄⟩ := h₁
  obtain ⟨j,j₁,j₂,j₃,j₄⟩ := h₂
  obtain ⟨k,k₁,k₂,k₃,k₄⟩ := h₃
  obtain ⟨r,r₁,r₂,r₃,r₄⟩ := h₄
  have q : (i:ℝ)+r ≤ (k:ℝ)+j+2 := by
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) m)]
  have q' : i + r ≤ k + j + 2 := by exact_mod_cast q
  have e : (i:K)+r ≤ (k:K)+j+2 := by exact_mod_cast q'
  have mk : (0:K) < m := by exact_mod_cast hm
  rw [←sub_le_iff_le_add',le_div_iff₀ mk]
  linarith


lemma field (hn : 0 < n) (hm : 0 < m) (A : Fin n → K ≃o K)
    (spec : ∀ i, A i 0 = 0 ∧ A i 1 = 1) :
    ∃ t : ℕ → K, t 0 = 0 ∧ t (n+1) = 1 ∧ (∀ j < n+1, t j ≤ t (j+1)) ∧
      ∀ s : P n, ∃ f : Fin n → P n, Function.Injective f ∧ (∀ i, f i ≠ s) ∧
        ∀ i (j : P n), A i (t (j.val+1)) - A i (t j) ≤
          A i (t ((f i).val+1)) - A i (t (f i)) + (if A i = OrderIso.refl K then 0 else 4/(m:K)) := by
  classical
  let S : Finset (Fin n × ℕ) := univ ×ˢ range (m+1)
  obtain ⟨l,h,fit,p,obs⟩ := forward S (fun x => marks (A x.1) m x.2)
    (d:=1+(n+2)) (CakeBack.start (A:=K) (B:=ℝ) _)
  have z : ((0:K),(0:ℝ)) ∈ l := h (by simp)
  have o : ((1:K),(1:ℝ)) ∈ l := h (by simp)
  have b (i) (k) (hk : k ≤ m) : (marks (A i) m k,p (i,k)) ∈ l :=
    obs (i,k) (mem_product.mpr ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le hk)⟩)
  choose u hu using fun i => shadow (A i) (spec i).1 (spec i).2 hm
    (fun k => p (i,k)) fit (b i) z o
  let E (i : Fin n) : ℝ → ℝ := if A i = OrderIso.refl K then id else u i
  have co (i) : Continuous (E i) := by
    unfold E
    split
    · exact continuous_id
    exact (hu i).1
  have fixe (i) : E i 0 = 0 ∧ E i 1 = 1 := by
    unfold E
    split
    · exact ⟨rfl,rfl⟩
    exact ⟨(hu i).2.2.1,(hu i).2.2.2.1⟩
  obtain ⟨t,tz,topT,mon,ok⟩ := real_guest E hn co fixe
  obtain ⟨L,sub,g,T,q⟩ := backward (n+2) t fit
  have q' (j) (hj : j ≤ n+1) : (T j,t j) ∈ L := q j (Nat.lt_succ_of_le hj)
  have q0 := q' 0 (Nat.zero_le _)
  have q1 := q' (n+1) le_rfl
  have Tz := exact_pair g q0 (sub z) tz
  have To := exact_pair g q1 (sub o) topT
  have tm (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n+1) : t i ≤ t j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (mon j hj)
  have ap (i) (j) (hj : j ≤ n+1) : Bin m (A i (T j)) (u i (t j)) := by
    have e := q' j hj
    have lo : T 0 ≤ T j := (aligned g q0 e).mpr (tm _ _ (Nat.zero_le _) hj)
    have hi : T j ≤ T (n+1) := (aligned g e q1).mpr (tm _ _ hj le_rfl)
    rw [Tz] at lo
    rw [To] at hi
    exact bin (A i) hm (fun k => p (i,k)) g (fun k hk => sub (b _ k hk))
      (u i) (hu i).2.1 (hu i).2.2.2.2 _ _ e
      ((spec i).1.symm.trans_le ((A i).monotone lo))
      (((A i).monotone hi).trans_eq (spec i).2)
      (((hu i).2.1 ((tm _ _ hj le_rfl).trans_eq topT)).trans_eq (hu i).2.2.2.1)
  refine ⟨T,Tz,To,fun j hj => (aligned g (q' _ hj.le) (q' _ hj)).mpr (mon _ hj),fun s => ?_⟩
  obtain ⟨f,a,c,v⟩ := ok s
  refine ⟨f,a,c,fun i j => ?_⟩
  have e := v i j
  by_cases eq : A i = OrderIso.refl K
  · simp only [E,if_pos eq,id_eq] at e
    rw [if_pos eq,eq,add_zero]
    simp only [OrderIso.refl_apply]
    have d (r : P n) : (T (r.val+1),t (r.val+1)) - (T r,t r) ∈ forms (coeff 1) L :=
      difference (form_mem 0 (q' _ r.isLt)) (form_mem 0 (q' _ r.isLt.le))
    exact (g _ (d j) _ (d (f i))).mpr e
  rw [if_neg eq]
  simp only [E,if_neg eq] at e
  exact error hm (ap i _ j.isLt) (ap i _ j.isLt.le) (ap i _ (f i).isLt) (ap i _ (f i).isLt.le) e

end
end CakeGuest

theorem cake_secretive_field_partition {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : Fin n → K ≃o K) (spec : ∀ i, A i 0 = 0 ∧ A i 1 = 1) :
    ∃ t : ℕ → K, t 0 = 0 ∧ t (n+1) = 1 ∧ (∀ j < n+1, t j ≤ t (j+1)) ∧
      ∀ s : Fin (n+1), ∃ f : Fin n → Fin (n+1), Function.Injective f ∧ (∀ i, f i ≠ s) ∧
        ∀ i (j : Fin (n+1)), A i (t (j.val+1)) - A i (t j) ≤
          A i (t ((f i).val+1)) - A i (t (f i)) + 4/(m:K) ∧
          (A i = OrderIso.refl K →
            t (j.val+1) - t j ≤ t ((f i).val+1) - t (f i)) := by
  obtain ⟨t,r,o,b,h⟩ := CakeGuest.field hn hm A spec
  refine ⟨t,r,o,b,fun s => ?_⟩
  obtain ⟨f,a,c,g⟩ := h s
  refine ⟨f,a,c,fun i j => ?_⟩
  have e := g i j
  by_cases eq : A i = OrderIso.refl K
  · rw [if_pos eq,eq,add_zero] at e
    rw [eq]
    exact ⟨le_trans e (le_add_of_nonneg_right (by positivity)),fun _ => e⟩
  rw [if_neg eq] at e
  exact ⟨e,fun h => (eq h).elim⟩
