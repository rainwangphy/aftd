import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeTwoPairFieldAllocation
import AFTD.Kb.GameTheoryEconomics.CakeCountableFieldReduction
import AFTD.Kb.GameTheoryEconomics.CakeCountableOrderAutomorphismCriterion
import AFTD.Kb.GameTheoryEconomics.CakeTwoIntervalsOrderedFieldCriterion
import AFTD.Kb.GameTheoryEconomics.BoundedEnvyFreeTwoIntervalsThree
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.RwCakeEnvyFreeIntervals
import AFTD.Kb.GameTheoryEconomics.CakePieceValue
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cake_four_affine_line_query_bound

Topic: fair_division   Node: c1dee36baac2

Provenance: original. Related work: OP-4191, session 7, IN-2682. Uses cake_two_pair_field_allocation and the countable field transfer of cake_countable_field_reduction and cake_countable_order_automorphism_criterion. Compare connected approximation for a bounded number of types at https://arxiv.org/abs/2208.08670 and for ordered density ratios at https://arxiv.org/abs/2006.00481. Here the endpoints are arbitrary atomless probabilities. Experiments 76486 and 76487.

There are a natural number T and a deterministic cake protocol p for four recipients whose query count on every path is at most T and which has the following guarantee for every cake profile μ of four atomless probability measures on the unit interval. Suppose there is a permutation r of Fin 4 and there are real numbers x,y with 0 ≤ x ≤ y ≤ 1 such that, for every real t, writing V_i for the value assigned to the closed interval [0,t] by recipient r(i), we have V_1 = (1−x)V_0 + x V_3 and V_2 = (1−y)V_0 + y V_3. Then for every legal sequence of query replies p gives a complete envy-free division with at most two intervals for each recipient. The same p works for all such profiles, permutations and coefficients.
-/

namespace CakeLine
open TwoIntervals Filter CakeField
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 2400
open scoped Classical
abbrev A := Fin 4
abbrev Order4 := Equiv.Perm A
abbrev M := Profile 4

def mix (x a b : ℝ) := (1-x)*a + x*b
def Between (μ : M) (r : Order4) :=
  ∃ x y : ℝ, 0 ≤ x ∧ x ≤ y ∧ y ≤ 1 ∧ ∀ t : ℝ,
    val μ (r 1) (0,t) = mix x (val μ (r 0) (0,t)) (val μ (r 3) (0,t)) ∧
    val μ (r 2) (0,t) = mix y (val μ (r 0) (0,t)) (val μ (r 3) (0,t))

lemma separate {a b c d x y : ℝ} (lo : 0 ≤ x) (gap : x < y) (hi : y ≤ 1)
    (h : mix x c d ≤ mix x a b) (g : mix y a b ≤ mix y c d) :
    c ≤ a ∧ b ≤ d := by
  have l := mul_le_mul_of_nonneg_left h (show 0 ≤ y by linarith)
  have r := mul_le_mul_of_nonneg_left g lo
  have p := mul_le_mul_of_nonneg_left h (show 0 ≤ 1-y by linarith)
  have q := mul_le_mul_of_nonneg_left g (show 0 ≤ 1-x by linarith)
  unfold mix at l r p q
  constructor
  · by_contra! bad
    linarith only [l,r,mul_pos (sub_pos.mpr gap) (sub_pos.mpr bad)]
  by_contra! bad
  linarith only [p,q,mul_pos (sub_pos.mpr gap) (sub_pos.mpr bad)]

def TwoTop (W : A → A → ℝ) :=
  (∀ j, W 1 j ≤ W 1 0) ∧ (∀ j, W 1 j ≤ W 1 1) ∧
  (∀ j, W 2 j ≤ W 2 2) ∧ (∀ j, W 2 j ≤ W 2 3)

lemma opposite (W : A → A → ℝ)
    (h : ∀ (i j : A), i.val < 2 → 2 ≤ j.val → W 0 j ≤ W 0 i ∧ W 3 i ≤ W 3 j)
    (g : TwoTop W) :
    ∃ r : Order4, ∀ i j, W i j ≤ W i (r i) := by
  let e : Order4 := if W 0 1 ≤ W 0 0 then Equiv.refl _ else Equiv.swap 0 1
  let f : Order4 := if W 3 2 ≤ W 3 3 then Equiv.refl _ else Equiv.swap 2 3
  have e0 : W 0 0 ≤ W 0 (e 0) ∧ W 0 1 ≤ W 0 (e 0) := by
    unfold e
    split <;> simp_all only [Equiv.refl_apply,Equiv.swap_apply_left,le_refl,and_true]
    linarith
  have f3 : W 3 2 ≤ W 3 (f 3) ∧ W 3 3 ≤ W 3 (f 3) := by
    unfold f
    split <;> simp_all only [Equiv.refl_apply,Equiv.swap_apply_right,le_refl,true_and,and_true]
    linarith
  have e1 : e 1 = 0 ∨ e 1 = 1 := by unfold e; split <;> simp
  have f2 : f 2 = 2 ∨ f 2 = 3 := by unfold f; split <;> simp
  have e2 : e 2 = 2 := by unfold e; split <;> simp [Equiv.swap_apply_def]
  have e3 : e 3 = 3 := by unfold e; split <;> simp [Equiv.swap_apply_def]
  have fe (i) (hi : i = (0:A) ∨ i = 1) : f i = i := by
    rcases hi with rfl|rfl <;> unfold f <;> split <;> simp [Equiv.swap_apply_def]
  refine ⟨e.trans f,?_⟩
  intro i j
  rw [Equiv.trans_apply]
  fin_cases i
  · change W 0 j ≤ W 0 (f (e 0))
    rw [fe (e 0) (by unfold e; split <;> simp)]
    fin_cases j
    · exact e0.1
    · exact e0.2
    · exact (h 0 2 (by decide) (by decide)).1.trans e0.1
    exact (h 0 3 (by decide) (by decide)).1.trans e0.1
  · change W 1 j ≤ W 1 (f (e 1))
    rw [fe _ e1]
    rcases e1 with l|l
    · rw [l]; exact g.1 j
    rw [l]; exact g.2.1 j
  · change W 2 j ≤ W 2 (f (e 2))
    rw [e2]
    rcases f2 with l|l
    · rw [l]; exact g.2.2.1 j
    rw [l]; exact g.2.2.2 j
  change W 3 j ≤ W 3 (f (e 3))
  rw [e3]
  fin_cases j
  · exact (h 0 3 (by decide) (by decide)).2.trans f3.2
  · exact (h 1 3 (by decide) (by decide)).2.trans f3.2
  · exact f3.1
  exact f3.2

lemma chooseAwards (W : A → A → ℝ) (g : TwoTop W)
    {x y : ℝ} (lo : 0 ≤ x) (gap : x ≤ y) (hi : y ≤ 1)
    (h : ∀ j, W 1 j = mix x (W 0 j) (W 3 j))
    (e : ∀ j, W 2 j = mix y (W 0 j) (W 3 j)) :
    ∃ r : Order4, ∀ i j, W i j ≤ W i (r i) := by
  rcases gap.eq_or_lt with rfl|lt
  · have both (j) : W 1 j = W 2 j := (h j).trans (e j).symm
    have top (i j) : W 1 j ≤ W 1 i := by
      fin_cases i
      · exact g.1 _
      · exact g.2.1 _
      · exact (both j).trans_le ((g.2.2.1 _).trans_eq (both 2).symm)
      exact (both j).trans_le ((g.2.2.2 _).trans_eq (both 3).symm)
    let d (j) := W 3 j - W 0 j
    let r := Tuple.sort d
    have ord : Monotone (d ∘ r) := Tuple.monotone_sort d
    refine ⟨r,?_⟩
    intro i j
    obtain ⟨k,rfl⟩ := r.surjective j
    fin_cases i
    · change W 0 (r k) ≤ W 0 (r 0)
      have le : d (r 0) ≤ d (r k) := ord (show (0:A) ≤ k from Fin.zero_le _)
      have a := (h _).symm.trans_le ((top (r 0) (r k)).trans_eq (h _))
      unfold d at le
      unfold mix at a
      linarith only [a,mul_le_mul_of_nonneg_left le lo]
    · exact top _ _
    · exact (both _).symm.trans_le ((top _ _).trans_eq (both _))
    change W 3 (r k) ≤ W 3 (r 3)
    have le : d (r k) ≤ d (r 3) := ord (show k ≤ (3:A) by omega)
    have a := (h _).symm.trans_le ((top (r 3) (r k)).trans_eq (h _))
    unfold d at le
    unfold mix at a
    linarith only [a,mul_le_mul_of_nonneg_left le (sub_nonneg.mpr hi)]
  apply opposite W _ g
  intro i j p q
  have l : W 1 j ≤ W 1 i := by
    rcases (show i=0 ∨ i=1 by fin_cases i <;> simp_all) with rfl|rfl
    · exact g.1 _
    exact g.2.1 _
  have r : W 2 i ≤ W 2 j := by
    rcases (show j=2 ∨ j=3 by fin_cases j <;> simp_all) with rfl|rfl
    · exact g.2.2.1 _
    exact g.2.2.2 _
  rw [h,h] at l
  rw [e,e] at r
  exact separate lo lt hi l r

open CakeStrict
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
def doubled {α : Type} (p q : α) (i : A) := if i.val < 2 then p else q

lemma doubleIso [Countable K] (p q : K ≃o K) (pl : p 0 = 0) (pr : p 1 = 1)
    (ql : q 0 = 0) (qr : q 1 = 1) : CakeBack.Solved (fun i => ⇑(doubled p q i)) := by
  let R := p.symm.trans q
  have l : p.symm 0 = 0 := p.symm_apply_eq.mpr pl.symm
  have r : p.symm 1 = 1 := p.symm_apply_eq.mpr pr.symm
  have f : R 0 = 0 := by change q (p.symm 0) = 0; rw [l,ql]
  have g : R 1 = 1 := by change q (p.symm 1) = 1; rw [r,qr]
  obtain ⟨m,t,o,z,u,inc,cnt,ef⟩ := cake_two_pair_field_allocation K R f g
  refine ⟨m,p.symm ∘ t,o,by simp only [Function.comp_apply,z,l],
    by simp only [Function.comp_apply,u,r],fun j hj => p.symm.monotone (inc j hj),cnt,?_⟩
  intro i j
  have e (w : K) : doubled p q i (p.symm w) = if i.val < 2 then w else R w := by
    unfold doubled
    split
    · exact p.apply_symm_apply w
    rfl
  simpa only [Function.comp_apply,e] using ef i j

lemma pairSolve [Countable K] (p q : K → K) (gp : Regular p) (gq : Regular q) :
    CakeBack.Solved (doubled p q) := by
  obtain ⟨P,pl,pr,pf⟩ := lift_map p gp
  obtain ⟨Q,ql,qr,qf⟩ := lift_map q gq
  let E := doubled P Q
  let F := doubled p q
  have a (i : A) : E i 0 = 0 := by unfold E doubled; split <;> assumption
  have b (i : A) : E i 1 = 1 := by unfold E doubled; split <;> assumption
  have p (i : A) (x : L K) (lo : 0 ≤ x) (hi : x ≤ 1) : st (E i x) = F i (st x) := by
    unfold E F doubled
    split
    · exact pf x lo hi
    exact qf x lo hi
  have sol : CakeBack.Solved (fun i => ⇑(E i)) := doubleIso P Q pl pr ql qr
  obtain ⟨m,t,o,z,u,inc,cnt,ef⟩ := sol
  have lo (j) (hj : j ≤ m) : 0 ≤ t j := by
    induction j with
    | zero => exact z.ge
    | succ j ih => exact (ih (by omega)).trans (inc j hj)
  have hi (j) (hj : j ≤ m) : t j ≤ 1 := by
    induction hj using Nat.decreasingInduction with
    | self => exact u.le
    | of_succ j h ih => exact (inc j h).trans ih
  refine ⟨m,fun j => st (t j),o,by simp [z],by simp [u,s1],?_,cnt,?_⟩
  · exact fun l h => smono (lo _ h.le) (inc l h) (hi _ h)
  intro i j
  let pay (q : Fin 4) := ∑ l : Fin m,
    if o l = q then E i (t (l.val+1)) - E i (t l.val) else 0
  have clean (j) (h : j ≤ m) : bare (E i (t j)) :=
    finite _ ((a i).symm.trans_le ((E i).monotone (lo j h)))
      (((E i).monotone (hi j h)).trans_eq (b i))
  have valid (q) : bare (pay q) := by
    intro k hk
    unfold pay
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro l _
    split
    · rw [map_sub,clean _ l.isLt k hk,clean _ l.isLt.le k hk,sub_zero]
    rw [map_zero]
  have pay_eq (q) : st (pay q) = ∑ l : Fin m,
      if o l=q then F i (st (t (l.val+1))) - F i (st (t l.val)) else 0 := by
    unfold pay
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro l _
    split
    · rw [map_sub,p i _ (lo _ l.isLt) (hi _ l.isLt),
        p i _ (lo _ l.isLt.le) (hi _ l.isLt.le)]
    rw [map_zero]
  rw [← pay_eq j,← pay_eq i]
  exact project (valid j) (valid i) (ef i j)

lemma historyFor {n : ℕ} (hn : 0 < n) (P : Profile n → Prop) (fail : ∀ d, ¬ Win P d) :
    ∃ (D : ℕ → Profile n → Prop) (v : ℕ → CakeField.Seq),
    (∀ k, ¬ Win (D k) 0) ∧ (∀ k μ, D k μ → P μ) ∧
    ∀ (a : CakeField.Op n) (i j : ℕ), ∃ l, Knows D
      (fun k μ => rel a (v i k) (v j k) (v l k) μ) := by
  classical
  obtain ⟨f,hf⟩ := exists_surjective_nat (CakeField.Task n)
  let cmd (d : ℕ) := f d.unpair.1
  let seed : CakeField.State n 0 := ⟨fun _ _ => 0,fun _ => P,by
    intro k _ w
    exact fail _ w⟩
  let s : (d : ℕ) → CakeField.State n d := Nat.rec seed
    (fun d s => (next_state hn (cmd d) s).choose)
  have step (d) : Goes (cmd d) (s d) (s (d+1)) :=
    (next_state hn (cmd d) (s d)).choose_spec
  have incl (d k l : ℕ) (hd : d ≤ l) (μ : Profile n) : (s l).p k μ → (s d).p k μ := by
    induction l,hd using Nat.le_induction with
    | base => exact id
    | succ r _ ih => exact fun w => ih ((step r).2.1 k μ w)
  let v (i : ℕ) := (s (i+1)).v i
  have stable (i d : ℕ) (e : i+1 ≤ d) : (s d).v i = v i := by
    induction d,e using Nat.le_induction with
    | base => rfl
    | succ r h ih => exact ((step r).1 i h).trans ih
  refine ⟨fun k => (s k).p k,v,?_,?_,?_⟩
  · intro k
    simpa using (s k).bad k le_rfl
  · exact fun k μ => incl 0 k k (Nat.zero_le k) μ
  intro a i j
  obtain ⟨r,hr⟩ := hf (a,i,j)
  let d := Nat.pair r (i+j+1)
  have hd : i+j+1 ≤ d := Nat.right_le_pair _ _
  have e : cmd d = (a,i,j) := by simp [cmd,d,hr]
  refine ⟨d,?_⟩
  unfold Knows
  filter_upwards [(eventually_gt_atTop d).filter_mono Nat.hyperfilter_le_atTop] with k hk
  intro μ _ hp
  have u := (step d).2.2 k hk μ (incl (d+1) k k hk μ hp)
  rw [e] at u
  dsimp only at u
  rw [stable i d (by omega),stable j d (by omega)] at u
  exact u

lemma payMix {m : ℕ} (o : Fin m → A) (s u v : ℕ → CakeField.Seq)
    (x : ℝ) (k : ℕ) (h : ∀ l ≤ m, s l k = mix x (u l k) (v l k)) (j : A) :
    pay o s j k = mix x (pay o u j k) (pay o v j k) := by
  unfold pay mix
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  split
  · rw [h _ l.isLt,h _ l.isLt.le]
    unfold mix
    ring
  ring

lemma relabel {m : ℕ} (o : Fin m → A) (t : ℕ → ℝ) (f : Order4) (μ : M) (i j : A) :
    cake_piece_value μ m t (f.symm ∘ o) i j = cake_piece_value μ m t o i (f j) := by
  simp only [cake_piece_value,Function.comp_apply,Equiv.symm_apply_eq]

lemma exclude {D : ℕ → M → Prop} {S : Subfield Hyperreal} {F : A → S → S}
    (bad : ∀ k, ¬ Win (D k) 0) (cap : Captures D S F) (r : Order4)
    (solution : CakeBack.Solved (doubled (F (r 1)) (F (r 2)))) :
    ∀ᶠ k in U, ∀ μ, is_cake_profile μ → D k μ → ¬ Between μ r := by
  obtain ⟨m,t,o,t0,t1,inc,cnt,ef⟩ := solution
  choose x hx using fun l => rep (t l)
  choose y hy using fun i l => rep (F i (t l))
  have eq0 : H (x 0) = H 0 := (hx 0).trans (by rw [t0]; rfl)
  have eq1 : H (x m) = H 1 := (hx m).trans (by rw [t1]; rfl)
  have order : ∀ᶠ k in U, ∀ l : Fin m, x l.val k ≤ x (l.val+1) k := by
    rw [eventually_all]
    intro l
    apply lev.mp
    rw [hx,hx]
    exact inc _ l.isLt
  have agree : ∀ᶠ k in U, ∀ (i : A) (l : Fin (m+1)), ∀ μ, is_cake_profile μ → D k μ →
      val μ i (0,x l.val k) = y i l.val k := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro l
    exact cap i _ _ _ (hx _) (hy i _)
  let w (k : ℕ) (i j : A) := pay o (y (r i)) j k
  have compare : ∀ᶠ k in U, TwoTop (w k) := by
    unfold TwoTop
    refine Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_))
    all_goals rw [eventually_all]; intro j
    all_goals
      unfold w
      apply lev.mp
      rw [pay_eq o _ _ (hy _),pay_eq o _ _ (hy _)]
    · exact ef 0 j
    · exact ef 1 j
    · exact ef 2 j
    exact ef 3 j
  filter_upwards [eqv.mp eq0,eqv.mp eq1,order,agree,compare] with k h0 h1 hinc ha hc
  rintro μ hm hp ⟨z,z',lo,gap,hi,B⟩
  have eqs (l : ℕ) (hl : l ≤ m) :
      y (r 1) l k = mix z (y (r 0) l k) (y (r 3) l k) ∧
      y (r 2) l k = mix z' (y (r 0) l k) (y (r 3) l k) := by
    have link (i : A) : val μ i (0,x l k) = y i l k := ha i ⟨l,by omega⟩ μ hm hp
    simp only [←link]
    exact B _
  obtain ⟨s,win⟩ := chooseAwards (w k) hc lo gap hi
    (payMix o _ _ _ z k (fun l hl => (eqs l hl).1))
    (payMix o _ _ _ z' k (fun l hl => (eqs l hl).2))
  let a (l : ℕ) := x l k
  have ht (l) (hl : l < m) : a l ≤ a (l+1) := hinc ⟨l,hl⟩
  have nonneg (l) (hl : l ≤ m) : 0 ≤ a l := by
    induction l with
    | zero => exact le_of_eq h0.symm
    | succ l ih => exact (ih (by omega)).trans (ht _ hl)
  let f : Order4 := r.symm.trans s
  apply bad k
  refine ⟨.leaf m a (f.symm ∘ o),by simp [rw_cake_queries_le],fun ν hv hq =>
    ⟨h0,h1,ht,?_,?_⟩⟩
  · intro i
    simpa only [Function.comp_apply,Equiv.symm_apply_eq] using cnt (f i)
  have e (i j : A) : cake_piece_value ν m a o (r i) j = w k i j := by
    unfold cake_piece_value w pay
    apply Finset.sum_congr rfl
    intro l _
    split
    · have b := splitval hv (r i) (nonneg l.val l.isLt.le) (ht _ l.isLt)
      have c : val ν (r i) (0,a l.val) = y (r i) l.val k := ha _ ⟨l.val,by omega⟩ ν hv hq
      have d : val ν (r i) (0,a (l.val+1)) = y (r i) (l.val+1) k := ha _ ⟨l.val+1,by omega⟩ ν hv hq
      rw [c,d] at b
      exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans b))
    rfl
  intro i j
  obtain ⟨i,rfl⟩ := r.surjective i
  rw [relabel,relabel,e,e,show f (r i) = s i by simp [f]]
  exact win _ _

lemma protocol : ∃ d : ℕ, Win (fun μ : M => ∃ r, Between μ r) d := by
  by_contra! fail
  obtain ⟨D,v,bad,sub,cl⟩ := historyFor (n:=4) (by decide) _ fail
  obtain ⟨S,eq⟩ := make_field v bad cl
  have : Countable S := by
    have a : (S : Set Hyperreal).Countable := by rw [eq]; exact Set.countable_range _
    exact a.to_subtype
  obtain ⟨F,cap⟩ := make_cdf eq cl
  have g := good bad cap
  have sur := onto bad cap eq cl
  have reg (i) : Regular (F i) := ⟨(g i).1,(g i).2.1,(g i).2.2,sur i⟩
  have all : ∀ᶠ k in U, ∀ r : Order4, ∀ μ, is_cake_profile μ → D k μ → ¬ Between μ r := by
    rw [eventually_all]
    intro r
    exact exclude bad cap r (pairSolve _ _ (reg _) (reg _))
  obtain ⟨k,none⟩ := all.exists
  obtain ⟨μ,hm,hp⟩ := possible bad k
  obtain ⟨r,h⟩ := sub k μ hp
  exact none r μ hm hp h
end
end CakeLine

theorem cake_four_affine_line_query_bound :
    ∃ (T : ℕ) (p : RwCakeProtocol 4), rw_cake_queries_le T p ∧
      ∀ μ : Fin 4 → MeasureTheory.Measure ℝ, is_cake_profile μ →
        (∃ (r : Equiv.Perm (Fin 4)) (x y : ℝ), 0 ≤ x ∧ x ≤ y ∧ y ≤ 1 ∧
          ∀ t : ℝ, let V (i : Fin 4) := (μ (r i)).real (Set.Icc 0 t);
                   V 1 = (1-x)*V 0 + x*V 3 ∧ V 2 = (1-y)*V 0 + y*V 3) →
        rw_cake_envy_free_intervals 2 μ p := by
  exact CakeLine.protocol
