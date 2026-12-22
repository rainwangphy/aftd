import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.GameTheoryEconomics.HalfBundleConfig
import AFTD.Kb.Tcs.M

/-!
# half_bundle_lottery_one_exception

Topic: fair_division   Node: cb58e00f056c

Provenance: original. Related work: OP-4146. Compare arXiv:2612.31277, Lemma 3.1 and Appendix A, on randomized half-share allocations. Here success is required conditional on every individual request.

For any finite numbers n of agents and m of goods with a distinguished agent j, let b be any nonnegative real. Each valuation is nonnegative, monotone and subadditive. Each agent has a prescribed probability distribution on bundles. For each good, the probability that j requests it is at most b, and the sum of its request probabilities over all other agents is at most 1−b. For every agent other than j, each nonempty positive-probability request contains a single good worth at least half the value of the request to that agent. Then a half-bundle lottery at rate c exists for every real c between zero and one inclusive satisfying either c(1−2b²) ≤ 1−b or b ≥ 1/2. A half-bundle lottery preserves the prescribed distributions, gives pairwise disjoint subsets of the requests and achieves half value with at least the stated conditional probability on every positive-mass request.
-/

noncomputable section
namespace HalfReserve
open Finset HalfMenus
set_option maxHeartbeats 1800000
set_option maxRecDepth 2000
variable {I : Type} [Fintype I] {m : ℕ}

def valid (a : I → Option (Fin m)) : Prop :=
  ∀ i j e, a i = some e → a j = some e → i = j

def worth (f : I → Fin m → ℝ) (i : I) : Option (Fin m) → ℝ
  | none => 0
  | some e => f i e

def score (f : I → Fin m → ℝ) (a : I → Option (Fin m)) :=
  ∑ i, worth f i (a i)

def revenue (f x : I → Fin m → ℝ) :=
  ∑ i, ∑ e, x i e * f i e

lemma round_pay (f x : I → Fin m → ℝ) (hx : ∀ i e, 0 ≤ x i e)
    (hr : ∀ i, ∑ e, x i e ≤ 1) (hc : ∀ e, ∑ i, x i e ≤ 1) :
    ∃ a, valid a ∧ revenue f x ≤ score f a := by
  classical
  let M : Matrix (I ⊕ Fin m) (I ⊕ Fin m) ℝ := Matrix.of fun i j =>
    match i,j with
    | .inl i,.inl j => if i = j then 1 - ∑ e, x i e else 0
    | .inl i,.inr e => x i e
    | .inr e,.inl i => x i e
    | .inr e,.inr d => if e = d then 1 - ∑ i, x i e else 0
  have hm : M ∈ doublyStochastic ℝ (I ⊕ Fin m) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨?_,?_,?_⟩
    · rintro (i|e) (j|d) <;> simp [M,hx] <;> split <;> simp [hr,hc]
    · rintro (i|e) <;> simp [Fintype.sum_sum_type,M]
    · rintro (i|e) <;> simp [Fintype.sum_sum_type,M]
  obtain ⟨w,hw,hw1,hwM⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hm
  let sel (σ : Equiv.Perm (I ⊕ Fin m)) (i : I) : Option (Fin m) :=
    match σ (.inl i) with
    | .inl _ => none
    | .inr e => some e
  have he (σ : Equiv.Perm (I ⊕ Fin m)) (i : I) :
      worth f i (sel σ i) = ∑ e, σ.permMatrix ℝ (.inl i) (.inr e) * f i e := by
    cases h : σ (.inl i) <;> simp [sel,h,worth,Equiv.toPEquiv_apply]
  have heq : ∑ σ, w σ * score f (sel σ) = revenue f x := by
    unfold score revenue
    simp_rw [he,mul_sum,← mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [← sum_mul]
    have h := congrArg (fun N : Matrix (I ⊕ Fin m) (I ⊕ Fin m) ℝ =>
      N (.inl i) (.inr e)) hwM
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at h
    rw [h]
    rfl
  obtain ⟨σ,_,hs⟩ := exists_max_image univ (fun σ => score f (sel σ)) univ_nonempty
  refine ⟨sel σ,?_,?_⟩
  · intro i j e hi hj
    have aux (k : I) (h : sel σ k = some e) : σ (.inl k) = .inr e := by
      unfold sel at h
      split at h
      · contradiction
      · rw [← Option.some.inj h]
        assumption
    exact Sum.inl.inj (σ.injective ((aux i hi).trans (aux j hj).symm))
  · have ht := sum_le_sum (s:=univ) (fun τ ht => mul_le_mul_of_nonneg_left
        (hs τ ht) (hw τ))
    rw [heq,← sum_mul,hw1,one_mul] at ht
    exact ht
end HalfReserve
end

noncomputable section
namespace HalfReserve
open Finset HalfMenus
set_option maxHeartbeats 2000000
variable {I : Type} [Fintype I] {m : ℕ}
variable {o a : I → Option (Fin m)}

inductive From (o a : I → Option (Fin m)) (e : Fin m) : I → Prop
  | start (i : I) (ho : o i = some e) (ha : ∀ j, a j ≠ some e) : From o a e i
  | next (i j : I) (d : Fin m) (p : From o a e i) (ha : a i = some d)
      (ho : o j = some d) : From o a e j

lemma From.unique (ha : valid a) {i : I} {e d : Fin m}
    (p : From o a e i) (q : From o a d i) : e = d := by
  induction p with
  | start i h g =>
    cases q with
    | start _ h' _ => exact Option.some.inj (h.symm.trans h')
    | next j _ _ _ h' g' => exact (g j (h'.trans (g'.symm.trans h))).elim
  | next i j t _ h g ih =>
    cases q with
    | start _ h' g' => exact (g' i (h.trans (g.symm.trans h'))).elim
    | next k _ _ r h' g' =>
      have hk := ha k i t (h'.trans (g'.symm.trans g)) h
      subst k
      exact ih r

lemma From.back (ha : valid a) {i j : I} {e d : Fin m}
    (h : a i = some d) (g : o j = some d) (q : From o a e j) : From o a e i := by
  cases q with
  | start _ h' g' => exact (g' i (h.trans (g.symm.trans h'))).elim
  | next k _ _ r h' g' =>
    have hk := ha k i d (h'.trans (g'.symm.trans g)) h
    exact hk ▸ r

def routed (o a : I → Option (Fin m)) (S : Bundle m) (i : I) :=
  ∃ e ∈ S, From o a e i

open scoped Classical in
def switch (o a : I → Option (Fin m)) (S : Bundle m) (i : I) :=
  if routed o a S i then a i else o i

lemma route_eq (ha : valid a) (S : Bundle m) {i j : I} {d : Fin m}
    (h : a i = some d) (g : o j = some d) :
    routed o a S i ↔ routed o a S j := by
  constructor
  · rintro ⟨e,he,p⟩
    exact ⟨e,he,From.next i j d p h g⟩
  · rintro ⟨e,he,p⟩
    exact ⟨e,he,p.back ha h g⟩

lemma switch_valid (ho : valid o) (ha : valid a) (S : Bundle m) :
    valid (switch o a S) := by
  classical
  intro i j e hi hj
  unfold switch at hi hj
  split at hi <;> split at hj
  · exact ha i j e hi hj
  · exact False.elim (by have := route_eq ha S hi hj; tauto)
  · exact False.elim (by have := route_eq ha S hj hi; tauto)
  · exact ho i j e hi hj

lemma switch_avoid (o a : I → Option (Fin m)) (S : Bundle m) (e : Fin m)
    (he : e ∈ S) (g : ∀ j, a j ≠ some e) (i : I) : switch o a S i ≠ some e := by
  classical
  intro h
  unfold switch at h
  split at h
  · exact g i h
  · rename_i hn
    exact hn ⟨e,he,From.start i h g⟩

def cost (f : I → Fin m → ℝ) (o a : I → Option (Fin m)) (S : Bundle m) :=
  score f o - score f (switch o a S)

lemma cost_sum (f : I → Fin m → ℝ) (o : I → Option (Fin m))
    (ha : valid a) (S : Bundle m) :
    cost f o a S = ∑ e ∈ S, cost f o a {e} := by
  classical
  unfold cost score
  simp only [← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : routed o a S i
  · obtain ⟨e,he,p⟩ := h
    rw [sum_eq_single_of_mem e he]
    · have h1 : routed o a S i := ⟨e,he,p⟩
      have h2 : routed o a {e} i := ⟨e,by simp,p⟩
      simp [switch,h1,h2]
    · intro d _ hne
      have h0 : ¬routed o a {d} i := by
        rintro ⟨b,hb,q⟩
        rw [mem_singleton] at hb
        exact hne (hb.symm.trans (q.unique ha p))
      simp [switch,h0]
  · rw [sum_eq_zero]
    · simp [switch,h]
    intro d hd
    have h0 : ¬routed o a {d} i := by
      rintro ⟨b,hb,q⟩
      rw [mem_singleton] at hb
      exact h ⟨b,hb.symm ▸ hd,q⟩
    simp [switch,h0]

lemma cost_le (f : I → Fin m → ℝ) (ho : valid o) (ha : valid a)
    (opt : ∀ t, valid t → score f t ≤ score f o) :
    cost f o a univ ≤ score f o - score f a := by
  classical
  let t : I → Option (Fin m) := fun i => if routed o a univ i then o i else a i
  have ht : valid t := by
    intro i j e hi hj
    unfold t at hi hj
    split at hi <;> split at hj
    · exact ho i j e hi hj
    · exact False.elim (by have := route_eq ha univ hj hi; tauto)
    · exact False.elim (by have := route_eq ha univ hi hj; tauto)
    · exact ha i j e hi hj
  have he : score f t + score f (switch o a univ) = score f o + score f a := by
    unfold score
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : routed o a univ i <;> simp [t,switch,h,add_comm]
  unfold cost
  linarith [opt t ht]
end HalfReserve
end

noncomputable section
namespace HalfReserve
open Finset HalfMenus
set_option maxHeartbeats 2000000
variable {I : Type} [Fintype I] {m : ℕ}

def apart (a d : I → Option (Fin m)) :=
  ∀ i j e, a i = some e → d j ≠ some e

def ticket (a : I → Option (Fin m)) (i : I) (e : Fin m) : ℝ :=
  if a i = some e then 1 else 0

lemma ticket_row (a : I → Option (Fin m)) (i : I) :
    ∑ e, ticket a i e ≤ 1 := by
  cases h : a i <;> simp [ticket,h]

lemma ticket_col {a : I → Option (Fin m)} (ha : valid a) (e : Fin m) :
    ∑ i, ticket a i e ≤ 1 := by
  classical
  by_cases h : ∃ j, a j = some e
  · obtain ⟨j,hj⟩ := h
    rw [sum_eq_single_of_mem j (mem_univ j)]
    · simp [ticket,hj]
    intro i _ hi
    exact if_neg (fun hx => hi (ha i j e hx hj))
  · push Not at h
    simp [ticket,h]

lemma paired (f x : I → Fin m → ℝ) {b t u : ℝ}
    (hx : ∀ i e, 0 ≤ x i e) (hr : ∀ i, ∑ e, x i e ≤ 1)
    (hc : ∀ e, ∑ i, x i e ≤ 1-b) {o : I → Option (Fin m)} (ho : valid o)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hs : t+u ≤ 1) (he : 2*(t*(1-b)+u) ≤ 1) :
    ∃ a d, valid a ∧ valid d ∧ apart a d ∧
      2 * (t * revenue f x + u * score f o) ≤ score f a + score f d := by
  let y : Bool × I → Fin m → ℝ := fun k e => t*x k.2 e + u*ticket o k.2 e
  have hy (k : Bool × I) (e : Fin m) : 0 ≤ y k e := by
    have hi : 0 ≤ ticket o k.2 e := by unfold ticket; split <;> norm_num
    exact add_nonneg (mul_nonneg ht (hx _ _)) (mul_nonneg hu hi)
  have hr' (k : Bool × I) : ∑ e, y k e ≤ 1 := by
    simp only [y,sum_add_distrib,← mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left (hr k.2) ht,
      mul_le_mul_of_nonneg_left (ticket_row o k.2) hu]
  have hc' (e : Fin m) : ∑ k, y k e ≤ 1 := by
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,y,sum_add_distrib,← mul_sum]
    linarith [mul_le_mul_of_nonneg_left (hc e) ht,
      mul_le_mul_of_nonneg_left (ticket_col ho e) hu]
  obtain ⟨a,ha,h⟩ := round_pay (fun k => f k.2) y hy hr' hc'
  refine ⟨fun i => a (true,i),fun i => a (false,i),?_,?_,?_,?_⟩
  · intro i j e hi hj
    exact (Prod.mk.inj (ha _ _ e hi hj)).2
  · intro i j e hi hj
    exact (Prod.mk.inj (ha _ _ e hi hj)).2
  · intro i j e hi hj
    exact Bool.noConfusion (Prod.mk.inj (ha _ _ e hi hj)).1
  have hv (i : I) : (∑ e, ticket o i e * f i e) = worth f i (o i) := by
    cases h : o i <;> simp [ticket,h,worth]
  have hp : (∑ i, ∑ e, (t*x i e + u*ticket o i e) * f i e) =
      t * revenue f x + u * score f o := by
    simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum,hv,revenue,score]
  have hw (k : Bool × I) (v : Option (Fin m)) :
      worth (fun j : Bool × I => f j.2) k v = worth f k.2 v := by cases v <;> rfl
  simp only [revenue,score,Fintype.sum_prod_type,Fintype.sum_bool,y,hw] at h
  rw [hp] at h
  rw [two_mul]
  exact h
end HalfReserve
end

noncomputable section
namespace HalfReserve
open Finset HalfMenus
set_option maxHeartbeats 2000000
variable {I : Type} [Fintype I] {m : ℕ}
variable {a d o : I → Option (Fin m)} {b W : ℝ}

def avoids (a : I → Option (Fin m)) (T : Bundle m) :=
  ∀ i e, e ∈ T → a i ≠ some e

lemma avg_cost (f : I → Fin m → ℝ) (ho : valid o) (ha : valid a)
    (opt : ∀ t, valid t → score f t ≤ score f o) (p : Price m)
    (hl : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b) (hb : 0 ≤ b) :
    (∑ S, cost f o a S * p S) ≤ b * (score f o - score f a) := by
  have hn (e : Fin m) : 0 ≤ cost f o a {e} :=
    sub_nonneg.mpr (opt _ (switch_valid ho ha _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cost_le f ho ha opt) hb)
  rw [cost_sum f o ha univ,mul_sum]
  have aux (S : Bundle m) : cost f o a S * p S =
      ∑ e, (if e ∈ S then p S else 0) * cost f o a {e} := by
    rw [cost_sum f o ha S,mul_comm,mul_sum]
    simp only [ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [aux]
  rw [sum_comm]
  exact sum_le_sum fun e _ => by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hl e) (hn e)

def ceiling (f : I → Fin m → ℝ) (g : Price m) (W : ℝ) :=
  ∀ a, valid a → ∀ T, avoids a T → score f a + g T ≤ W

lemma cover_price (f : I → Fin m → ℝ) (g : Price m)
    (ho : valid o) (ha : valid a) (hd : valid d) (had : apart a d)
    (opt : ∀ t, valid t → score f t ≤ score f o)
    (bound : ceiling f g W) {S : Bundle m} {z : ℝ} (hz : under g z S) :
    z ≤ W - score f o + cost f o a S + cost f o d S := by
  classical
  let part (t : I → Option (Fin m)) : Bundle m := S.filter fun e => ∀ j, t j ≠ some e
  have hcover : S ⊆ part a ∪ part d := by
    intro e he
    simp only [part,mem_union,mem_filter,he,true_and]
    by_cases h : ∀ j, a j ≠ some e
    · exact Or.inl h
    push Not at h
    obtain ⟨j,hj⟩ := h
    exact Or.inr fun i => had j i e hj
  have hs (t : I → Option (Fin m)) (ht : valid t) :
      g (part t) ≤ W - score f o + cost f o t S := by
    have h : avoids (switch o t S) (part t) := by
      intro i e he
      exact switch_avoid o t S e (mem_filter.mp he).1 (mem_filter.mp he).2 i
    unfold cost
    linarith only [bound _ (switch_valid ho ht S) _ h]
  have hn (t : I → Option (Fin m)) (ht : valid t) : 0 ≤ cost f o t S :=
    sub_nonneg.mpr (opt _ (switch_valid ho ht S))
  rcases hz _ _ hcover with h|h
  · linarith [hs a ha,hn d hd]
  · linarith [hs d hd,hn a ha]

lemma expected (f : I → Fin m → ℝ) (g u p : Price m)
    (ho : valid o) (ha : valid a) (hd : valid d) (had : apart a d)
    (opt : ∀ t, valid t → score f t ≤ score f o)
    (bound : ceiling f g W) (h : ∀ S, under g (u S) S)
    (hp : p ∈ Lottery ℝ (Bundle m))
    (hl : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b) (hb : 0 ≤ b) :
    (∑ S, u S * p S) ≤ W - score f o + b*(2*score f o - (score f a + score f d)) := by
  have ht := sum_le_sum (s:=univ) (fun S _ => mul_le_mul_of_nonneg_right
    (cover_price f g ho ha hd had opt bound (h S)) (hp.1 S))
  simp only [add_mul,sum_add_distrib,← mul_sum,hp.2,mul_one] at ht
  linarith only [ht,avg_cost f ho ha opt p hl hb,avg_cost f ho hd opt p hl hb]
end HalfReserve
end

noncomputable section
namespace HalfReserve
open Finset HalfMenus
set_option maxHeartbeats 2000000
variable {I : Type} [Fintype I] {m : ℕ}
variable {b W c : ℝ}

lemma factors (hb : 0 ≤ b) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hg : c * (1 - 2*b^2) ≤ 1-b ∨ 1/2 ≤ b) :
    ∃ t u : ℝ, 0 ≤ t ∧ 0 ≤ u ∧ t+u ≤ 1 ∧ 2*(t*(1-b)+u) ≤ 1 ∧
      2*b*t ≤ 1 ∧ c*(1+2*b*(1-u-t)) ≤ 1 := by
  rcases le_or_gt (1/2) b with h|h
  · have hb' : 0 < b := by linarith
    let t := 1/(2*b)
    have he : 2*b*t = 1 := by unfold t; field_simp
    have ht : 0 ≤ t := by unfold t; positivity
    have ht' : t ≤ 1 := by unfold t; rw [div_le_iff₀ (by positivity)]; linarith
    refine ⟨t,1-t,ht,by linarith,by linarith,by linarith,he.le,?_⟩
    simpa using hc1
  · have hb' : 0 < 1-b := by linarith
    let t := 1/(2*(1-b))
    have he : 2*(1-b)*t = 1 := by unfold t; field_simp
    have ht : 0 ≤ t := by unfold t; positivity
    have ht' : t ≤ 1 := by unfold t; rw [div_le_iff₀ (by positivity)]; linarith
    refine ⟨t,0,ht,le_rfl,by linarith,by linarith,by linarith,?_⟩
    apply le_of_mul_le_mul_right _ hb'
    have hh : (1+2*b*(1-0-t))*(1-b) = 1-2*b^2 := by
      linear_combination -b * he
    rw [mul_assoc,hh,one_mul]
    exact hg.resolve_right h.not_ge

lemma pack (f x : I → Fin m → ℝ) (g v p : Price m)
    (hx : ∀ i e, 0 ≤ x i e) (hr : ∀ i, ∑ e, x i e ≤ 1)
    (hc : ∀ e, ∑ i, x i e ≤ 1-b)
    (hg : 0 ≤ g ∅) (hv : ∀ S, under g (v S) S)
    (hp : p ∈ Lottery ℝ (Bundle m))
    (hl : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b) (hb : 0 ≤ b)
    (h0 : 0 ≤ c) (h1 : c ≤ 1) (h2 : c * (1-2*b^2) ≤ 1-b ∨ 1/2 ≤ b)
    (bound : ceiling f g W) :
    c * (revenue f x + ∑ S, v S * p S) ≤ W := by
  classical
  let D := univ.filter (valid (I:=I) (m:=m))
  have hD : D.Nonempty := ⟨fun _ => none,by simp [D,valid]⟩
  obtain ⟨o,ho',hopt⟩ := exists_max_image D (score f) hD
  have ho := (mem_filter.mp ho').2
  have opt : ∀ a, valid a → score f a ≤ score f o :=
    fun a ha => hopt a (mem_filter.mpr ⟨mem_univ _,ha⟩)
  have hx' : revenue f x ≤ score f o := by
    obtain ⟨a,ha,h⟩ := round_pay f x hx hr (fun e => (hc e).trans (by linarith))
    exact h.trans (opt a ha)
  have hU : score f o ≤ W :=
    le_trans (le_add_of_nonneg_right hg) (bound o ho ∅ (by simp [avoids]))
  have hn : 0 ≤ score f o := by
    simpa [score,worth] using opt (fun _ => none) (by simp [valid])
  obtain ⟨t,u,ht,hu,hs,he,ht',hcost⟩ := factors hb h0 h1 h2
  obtain ⟨a,d,ha,hd,had,hsum⟩ := paired f x hx hr hc ho ht hu hs he
  have hv' := expected f g v p ho ha hd had opt bound hv hp hl hb
  have key : revenue f x + (∑ S, v S*p S) ≤ W + 2*b*(1-u-t) * score f o := by
    linarith only [hv',mul_le_mul_of_nonneg_left hsum hb,
      mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr ht')]
  linarith only [mul_le_mul_of_nonneg_left key h0,
    mul_le_mul_of_nonneg_right hcost hn,
    mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hU)]
end HalfReserve
end

noncomputable section
namespace HalfReserve
open Finset HalfMenus
set_option maxHeartbeats 2000000
variable {n m : ℕ} {v p : Price m}

def bundle : Option (Fin m) → Bundle m
  | none => ∅
  | some e => {e}

lemma atomize (hv : is_monotone_valuation v) (hp : p ∈ Lottery ℝ (Bundle m))
    (hw : ∀ S, 0 < p S → S ≠ ∅ → ∃ e ∈ S, v S ≤ 2*v {e})
    (w : Bundle m → Bool → ℝ) :
    ∃ x : Fin m → ℝ, (∀ e, 0 ≤ x e) ∧ (∑ e, x e) ≤ 1 ∧
      (∀ e, x e ≤ ∑ S, if e ∈ S then p S else 0) ∧
      (∑ S, uplift v p w S * p S) ≤ ∑ e, x e * gain v w {e} := by
  classical
  have aux (S : Bundle m) : ∃ a : Option (Fin m), (∀ e, a = some e → e ∈ S) ∧
      uplift v p w S ≤ gain v w (bundle a) := by
    by_cases he : S = ∅
    · subst S
      exact ⟨none,by simp,by rw [uplift_zero hv]; exact gain_nn hv _ _⟩
    by_cases hs : 0 < p S
    · obtain ⟨e,he',h⟩ := hw S hs he
      have hi : S ∩ {e} = {e} := inter_eq_right.mpr (singleton_subset_iff.mpr he')
      have ha := paid v w {e} S (by rw [hi]; exact h)
      refine ⟨some e,?_,?_⟩
      · intro d hd
        rwa [← Option.some.inj hd]
      rw [uplift,if_pos hs]
      exact max_le (sub_le_sub ha (le_refl _)) (gain_nn hv _ _)
    exact ⟨none,by simp,by rw [uplift,if_neg hs]; exact gain_nn hv _ _⟩
  choose a ha hg using aux
  let x (e : Fin m) := ∑ S, if a S = some e then p S else 0
  refine ⟨x,fun e => sum_nonneg fun S _ => ?_,?_,?_,?_⟩
  · split
    · exact hp.1 S
    · exact le_rfl
  · unfold x
    rw [sum_comm,← hp.2]
    apply sum_le_sum
    intro S _
    cases h : a S <;> simp [hp.1]
  · intro e
    apply sum_le_sum
    intro S _
    by_cases he : a S = some e
    · simp [he,ha S e he]
    simp [he]
    split
    · exact hp.1 S
    · exact le_rfl
  · unfold x
    simp_rw [sum_mul]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun e S =>
      (if a S = some e then p S else 0) * gain v w {e})]
    refine sum_le_sum fun S _ => ?_
    have hh := mul_le_mul_of_nonneg_right (hg S) (hp.1 S)
    cases he : a S <;> simpa [he,bundle,gain,mul_comm] using hh

variable {I : Type} [Fintype I]

lemma realize (F : Fin n → Price m) (j : Fin n)
    (h0 : ∀ i, F i ∅ = 0)
    (a : {i // i ≠ j} → Option (Fin m)) (ha : valid a)
    (T : Bundle m) (ht : avoids a T) :
    ∃ X : Fin n → Bundle m, (∀ i k, i ≠ k → Disjoint (X i) (X k)) ∧
      score (fun i : {i // i ≠ j} => fun e => F i.val {e}) a + F j T =
        ∑ i, F i (X i) := by
  let X (i : Fin n) : Bundle m := if h : i ≠ j then bundle (a ⟨i,h⟩) else T
  have hj : X j = T := by simp [X]
  have hi (i : {i // i ≠ j}) : X i.val = bundle (a i) := by simp [X,i.property]
  have hmem (i : {i // i ≠ j}) (e : Fin m) (he : e ∈ X i.val) : a i = some e := by
    rw [hi] at he
    cases h : a i <;> simp_all only [bundle,mem_singleton,notMem_empty,Option.some.injEq]
  have he (i : Fin n) (h : i ≠ j) : Disjoint (X i) (X j) := by
    rw [hj,disjoint_left]
    exact fun e h1 h2 => ht ⟨i,h⟩ e h2 (hmem ⟨i,h⟩ e h1)
  refine ⟨X,?_,?_⟩
  · intro i k h
    by_cases h1 : i = j
    · subst i; exact (he k (Ne.symm h)).symm
    by_cases h2 : k = j
    · subst k; exact he i h1
    rw [disjoint_left]
    intro e hi' hk'
    exact h (congrArg Subtype.val (ha ⟨i,h1⟩ ⟨k,h2⟩ e
      (hmem ⟨i,h1⟩ e hi') (hmem ⟨k,h2⟩ e hk')))
  · rw [Fintype.sum_eq_add_sum_subtype_ne (fun i => F i (X i)) j,hj,add_comm]
    apply congrArg (F j T + ·)
    refine sum_congr rfl fun i _ => ?_
    rw [hi]
    cases a i <;> simp [worth,bundle,h0]
end HalfReserve
end

set_option maxHeartbeats 2200000
open Finset HalfMenus HalfReserve

theorem half_bundle_lottery_one_exception
    {n m : ℕ} (j : Fin n) (b : ℝ) (v p : Fin n → Finset (Fin m) → ℝ)
    (hb : 0 ≤ b)
    (hv : ∀ i, is_monotone_valuation (v i) ∧ ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (hp : ∀ i, p i ∈ Lottery ℝ (Finset (Fin m)))
    (hl : ∀ e, (∑ S, if e ∈ S then p j S else 0) ≤ b)
    (hr : ∀ e, (∑ i : {i // i ≠ j}, ∑ S, if e ∈ S then p i.val S else 0) ≤ 1-b)
    (hs : ∀ i, i ≠ j → ∀ S, 0 < p i S → S ≠ ∅ → ∃ e ∈ S, v i S ≤ 2 * v i {e})
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hg : c * (1-2*b^2) ≤ 1-b ∨ 1/2 ≤ b) :
    half_bundle_lottery v p c := by
  classical
  refine HalfMenus.access v p (fun i => (hv i).1) hp c hc hc1 ?_
  intro w
  let F (i : Fin n) := gain (v i) (w i)
  let G (i : Fin n) := uplift (v i) (p i) (w i)
  let f (i : {i // i ≠ j}) (e : Fin m) := F i.val {e}
  choose x hx hx1 hx2 hx3 using fun i : {i // i ≠ j} =>
    atomize (hv i.val).1 (hp i.val) (hs i.val i.property) (w i.val)
  let D := univ.filter fun X : Fin n → Bundle m =>
    ∀ i k, i ≠ k → Disjoint (X i) (X k)
  have hD : D.Nonempty := ⟨fun _ => ∅,by simp [D]⟩
  obtain ⟨X,hX,hmax⟩ := exists_max_image D (fun X => ∑ i, F i (X i)) hD
  let W := ∑ i, F i (X i)
  have bound : ceiling f (F j) W := by
    intro a ha T hT
    obtain ⟨Y,hY,he⟩ := realize F j (by simp [F,gain]) a ha T hT
    exact he.le.trans (hmax Y (mem_filter.mpr ⟨mem_univ _,hY⟩))
  have hxc (e : Fin m) : (∑ i, x i e) ≤ 1-b :=
    (sum_le_sum (fun i _ => hx2 i e)).trans (hr e)
  have h := pack f x (F j) (G j) (p j) hx hx1 hxc (gain_nn (hv j).1 _ _)
    (uplift_cover (hv j).1 (hv j).2 _ _) (hp j) hl hb hc hc1 hg bound
  refine ⟨X,(mem_filter.mp hX).2,le_trans (mul_le_mul_of_nonneg_left ?_ hc) h⟩
  change (∑ i, ∑ S, G i S * p i S) ≤ _
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun i => ∑ S, G i S * p i S) j,add_comm]
  exact add_le_add (sum_le_sum (fun i _ => hx3 i)) le_rfl
