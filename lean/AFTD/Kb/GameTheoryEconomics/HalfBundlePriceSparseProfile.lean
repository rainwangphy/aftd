import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact

/-!
# half_bundle_price_sparse_profile

Topic: fair_division   Node: 5b251044f987

Provenance: helper lemma. OP-4146. Reduction for the price formulation in universal_half_bundle_rate_iff_allocation_prices. Related to experiments 73503 and 73504.

With positive numbers n of agents and m of goods, choose nonnegative entitlements summing to one, request distributions with each item incidence bounded by the corresponding entitlement, and arbitrary real request prices. There are new entitlements and feasible distributions supported on the old supports with weakly larger total expected price and at most m positive entitlements. Except for one index j, every positive-entitlement row has no empty request of positive probability, and if it uses any set of size at least two, the combined mass of such sets is at least its entitlement. In each row any real perturbation supported on the new support and preserving the loads of all tight items must vanish, provided it also preserves total mass in row j and in rows with zero entitlement.
-/

noncomputable section
namespace HalfVertices
open Finset HalfMenus Filter Topology
set_option maxHeartbeats 2000000
variable {n m : ℕ}

abbrev Point (n m : ℕ) := Fin n → ℝ × Price m

def useAt (q : Price m) (e : Fin m) : ℝ :=
  ∑ S, if e ∈ S then q S else 0

def region (p : Fin n → Price m) : Set (Point n m) :=
  {x | (∑ i, (x i).1) = 1 ∧ ∀ i, 0 ≤ (x i).1 ∧
    (x i).2 ∈ Lottery ℝ (Bundle m) ∧
    (∀ e, useAt (x i).2 e ≤ (x i).1) ∧
    ∀ S, p i S = 0 → (x i).2 S = 0}

def cash (u : Fin n → Price m) (x : Point n m) : ℝ :=
  ∑ i, ∑ S, u i S * (x i).2 S

lemma compact_region (p : Fin n → Price m) : IsCompact (region p) := by
  let h : Point n m := fun _ => (1,fun _ => 1)
  refine (isCompact_Icc (a:=(0 : Point n m)) (b:=h)).of_isClosed_subset ?_ ?_
  · unfold region Lottery stdSimplex useAt
    simp only [Set.mem_setOf_eq,← sum_filter]
    simp only [Set.setOf_and,Set.setOf_forall]
    repeat' first | apply IsClosed.inter | (apply isClosed_iInter; intro) | apply isClosed_eq | apply isClosed_le
    all_goals fun_prop
  intro x hx
  constructor
  · intro i
    exact ⟨(hx.2 i).1,(hx.2 i).2.1.1⟩
  intro i
  constructor
  · exact (single_le_sum (f:=fun j => (x j).1) (fun j _ => (hx.2 j).1)
      (mem_univ i)).trans hx.1.le
  intro S
  exact (single_le_sum (f:=(x i).2) (fun T _ => (hx.2 i).2.1.1 T)
    (mem_univ S)).trans (hx.2 i).2.1.2.le

def drift (x : ℝ × Price m) (d : ℝ × Price m) : Prop :=
  (x.1 = 0 → d.1 = 0) ∧ (∀ S, x.2 S = 0 → d.2 S = 0) ∧
    (∑ S, d.2 S) = 0 ∧ ∀ e, useAt x.2 e = x.1 → useAt d.2 e = d.1

lemma use_add (q r : Price m) (c : ℝ) (e : Fin m) :
    useAt (q + c • r) e = useAt q e + c * useAt r e := by
  unfold useAt
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : e ∈ S <;> simp [h]

lemma move {p : Fin n → Price m} {x : Point n m} (hx : x ∈ region p)
    (d : Point n m) (hd : ∀ i, drift (x i) (d i)) (hs : ∑ i, (d i).1 = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, x + t • d ∈ region p := by
  have small (a b : ℝ) (h : 0 ≤ a) (h0 : a = 0 → b = 0) :
      ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ a + t*b := by
    rcases h.eq_or_lt with ha|ha
    · simp [h0 ha.symm,← ha]
    have hh : ContinuousAt (fun t : ℝ => a+t*b) 0 := by fun_prop
    exact hh.eventually (le_mem_nhds (by simpa using ha))
  have ht (i) : ∀ᶠ t : ℝ in 𝓝 0,
      (0 ≤ (x i).1 + t*(d i).1) ∧ (∀ S, 0 ≤ (x i).2 S + t*(d i).2 S) ∧
      (∀ e, 0 ≤ ((x i).1 - useAt (x i).2 e) + t*((d i).1 - useAt (d i).2 e)) := by
    refine (small _ _ (hx.2 i).1 (hd i).1).and (Eventually.and ?_ ?_)
    · exact eventually_all.mpr fun S => small _ _ ((hx.2 i).2.1.1 S) ((hd i).2.1 S)
    exact eventually_all.mpr fun e => small _ _ (sub_nonneg.mpr ((hx.2 i).2.2.1 e))
      (fun h => sub_eq_zero.mpr ((hd i).2.2.2 e (sub_eq_zero.mp h).symm).symm)
  filter_upwards [eventually_all.mpr ht] with t ht
  constructor
  · change ∑ i, ((x i).1+t*(d i).1) = 1
    rw [sum_add_distrib,← mul_sum,hs,hx.1,mul_zero,add_zero]
  intro i
  refine ⟨(ht i).1,⟨(ht i).2.1,?_⟩,?_,?_⟩
  · change ∑ S, ((x i).2 S + t*(d i).2 S) = 1
    rw [sum_add_distrib,← mul_sum,(hd i).2.2.1,(hx.2 i).2.1.2,mul_zero,add_zero]
  · intro e
    change useAt ((x i).2 + t • (d i).2) e ≤ (x i).1 + t*(d i).1
    rw [use_add]
    linarith only [(ht i).2.2 e]
  intro S h
  have he := (hx.2 i).2.2.2 S h
  change (x i).2 S + t*(d i).2 S = 0
  rw [he,(hd i).2.1 S he,mul_zero,add_zero]
end HalfVertices
end

noncomputable section
namespace HalfVertices
open Finset HalfMenus Filter Topology
set_option maxHeartbeats 2200000
variable {n m : ℕ}

def rigid (x : Point n m) : Prop :=
  ∀ d : Point n m, (∀ i, drift (x i) (d i)) → (∑ i, (d i).1) = 0 → d = 0

lemma maximize (u p : Fin n → Price m) {y : Point n m} (hy : y ∈ region p) :
    ∃ x ∈ region p, cash u y ≤ cash u x ∧ rigid x := by
  let K := region p
  have hc := compact_region p
  have hu : Continuous (cash u) := by unfold cash; fun_prop
  obtain ⟨z,hz,hz'⟩ := hc.exists_isMaxOn ⟨y,hy⟩ hu.continuousOn
  let M := {x ∈ K | cash u x = cash u z}
  have hm : IsCompact M := hc.inter_right (isClosed_eq hu continuous_const)
  obtain ⟨x,hx,ex⟩ := hm.extremePoints_nonempty ⟨z,hz,rfl⟩
  refine ⟨x,hx.1,(hz' hy).trans hx.2.ge,?_⟩
  intro d hd hs
  have hh := move hx.1 d hd hs
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x:=(0:ℝ))).tendsto
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • d ∈ K ∧ x + (-t) • d ∈ K :=
    (hh.and (hneg.eventually hh)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,⟨h₁,h₂⟩,ht⟩ := (ht.and self_mem_nhdsWithin).exists
  have lin (r : ℝ) : cash u (x + r • d) = cash u x + r * cash u d := by
    unfold cash
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun S _ => ?_
    change u i S * ((x i).2 S + r * (d i).2 S) = _
    ring
  have hu₁ : cash u (x + t • d) ≤ cash u z := hz' h₁
  have hu₂ : cash u (x + (-t) • d) ≤ cash u z := hz' h₂
  have hu₃ : cash u x = cash u z := hx.2
  have h₃ : x + t • d ∈ M := ⟨h₁,by
    linarith only [hu₁,hu₂,hu₃,lin t,lin (-t)]⟩
  have h₄ : x + (-t) • d ∈ M := ⟨h₂,by
    linarith only [hu₁,hu₂,hu₃,lin t,lin (-t)]⟩
  have he : x + t • d = x := ex h₃ h₄
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by module⟩
  exact (smul_eq_zero.mp (add_left_cancel (he.trans (add_zero x).symm))).resolve_left
    (ne_of_gt (show 0 < t from ht))

lemma scale {x d : ℝ × Price m} (h : drift x d) (c : ℝ) : drift x (c • d) := by
  refine ⟨fun e => show c*d.1 = 0 by rw [h.1 e,mul_zero],
    fun S e => show c*d.2 S = 0 by rw [h.2.1 S e,mul_zero],?_,?_⟩
  · change ∑ S, c*d.2 S = 0
    rw [← mul_sum,h.2.2.1,mul_zero]
  intro e he
  have h' := use_add 0 d.2 c e
  rw [zero_add,h.2.2.2 e he,show useAt 0 e = 0 from by simp [useAt],zero_add] at h'
  exact h'

lemma zero_drift (x : ℝ × Price m) : drift x 0 := by simp [drift,useAt]

lemma local_zero {x : Point n m} (hr : rigid x) (i : Fin n) (d : ℝ × Price m)
    (hd : drift (x i) d) (h : d.1 = 0) : d = 0 := by
  have hh := hr (fun k => if k=i then d else 0) (by
    intro k; split
    · next he => subst k; exact hd
    exact zero_drift _) (sum_eq_zero fun k _ => by split; exact h; rfl)
  simpa using congrFun hh i

lemma independent {x : Point n m} (hr : rigid x) (hn : 0 < n) :
    ∃ j, ∀ i, i ≠ j → ∀ d, drift (x i) d → d = 0 := by
  classical
  by_cases h : ∃ j d, drift (x j) d ∧ d ≠ 0
  · obtain ⟨j,e,he,hne⟩ := h
    refine ⟨j,?_⟩
    intro i hij d hd
    have he' : e.1 ≠ 0 := fun h => hne (local_zero hr j e he h)
    let D : Point n m := fun k => if k=i then e.1 • d else if k=j then (-d.1) • e else 0
    have hg (k) : drift (x k) (D k) := by
      unfold D
      split
      · next h => subst k; exact scale hd _
      split
      · next h => subst k; exact scale he _
      exact zero_drift _
    have hu (k) : (D k).1 = (if k=i then e.1*d.1 else 0) +
        (if k=j then (-d.1)*e.1 else 0) := by
      by_cases h : k=i
      · subst k; simp [D,hij]
      by_cases h' : k=j <;> simp [D,h,h',hij.symm]
    have hs : ∑ k, (D k).1 = 0 := by
      simp only [hu,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
      ring
    have heq : e.1 • d = 0 := by simpa [D] using congrFun (hr D hg hs) i
    exact (smul_eq_zero.mp heq).resolve_left he'
  refine ⟨⟨0,hn⟩,fun i _ d hd => ?_⟩
  exact by_contra fun h' => h ⟨i,d,hd,h'⟩
end HalfVertices
end

noncomputable section
namespace HalfVertices
open Finset HalfMenus
set_option maxHeartbeats 1800000
variable {n m : ℕ}

def kernel (x : ℝ × Price m) (a : Price m) : Prop :=
  (∀ S, x.2 S = 0 → a S = 0) ∧ ∀ e, useAt x.2 e = x.1 → useAt a e = 0

lemma row {x : ℝ × Price m} (h : ∀ d, drift x d → d = 0)
    (hb : 0 < x.1) (hp : x.2 ∈ Lottery ℝ (Bundle m)) :
    ∀ a, kernel x a → a = 0 := by
  intro a ha
  let c := -(∑ S, a S)
  let d : ℝ × Price m := (c * x.1,a + c • x.2)
  have hd : drift x d := by
    refine ⟨fun h => (hb.ne' h).elim,?_,?_,?_⟩
    · intro S hS
      change a S + c * x.2 S = 0
      rw [ha.1 S hS,hS,mul_zero,add_zero]
    · change ∑ S, (a S + c * x.2 S) = 0
      rw [sum_add_distrib,← mul_sum,hp.2,mul_one]
      exact add_neg_cancel _
    intro e he
    change useAt (a + c • x.2) e = c*x.1
    rw [use_add,he,ha.2 e he,zero_add]
  have hc : c * x.1 = 0 := congrArg Prod.fst (h d hd)
  have hh : a + c • x.2 = 0 := congrArg Prod.snd (h d hd)
  simpa [(mul_eq_zero.mp hc).resolve_right hb.ne'] using hh

lemma full {x : ℝ × Price m} (h : ∀ a, kernel x a → a = 0) : x.2 ∅ = 0 := by
  by_contra hn
  let a : Price m := fun S => if S=∅ then 1 else 0
  have ha : kernel x a := by
    refine ⟨fun S hS => if_neg (show S ≠ ∅ from fun he => hn (he ▸ hS)),?_⟩
    intro e _
    refine sum_eq_zero fun S _ => ?_
    by_cases h' : S = ∅ <;> simp [h',a]
  have := congrFun (h a ha) ∅
  simp [a] at this

def hard (p : Price m) := ∑ S, if 2 ≤ S.card then p S else 0

lemma heavy {x : ℝ × Price m} (hp : x.2 ∈ Lottery ℝ (Bundle m))
    (h : ∀ a, kernel x a → a = 0)
    (S : Bundle m) (hS : 2 ≤ S.card) (hs : 0 < x.2 S) : x.1 ≤ hard x.2 := by
  by_contra! hh
  have ht (e) (he : useAt x.2 e = x.1) : x.2 {e} ≠ 0 := by
    intro hz
    refine hh.not_ge (he.ge.trans (sum_le_sum fun T _ => ?_))
    by_cases h₁ : e ∈ T
    · rw [if_pos h₁]
      split
      · exact le_rfl
      · next hn =>
          have hc := card_pos.mpr (show T.Nonempty from ⟨e,h₁⟩)
          obtain ⟨d,rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
          have := mem_singleton.mp h₁
          subst d
          exact hz.le
    rw [if_neg h₁]
    split
    · exact hp.1 _
    exact le_rfl
  let a : Price m := fun T => (if T = S then 1 else 0) -
    (if T.card = 1 ∧ T ⊆ S ∧ x.2 T ≠ 0 then 1 else 0)
  have ha : kernel x a := by
    constructor
    · intro T hT
      have hne : T ≠ S := by intro h'; subst T; exact hs.ne' hT
      simp [a,hne,hT]
    intro e he
    have he' := ht e he
    have aux (T : Bundle m) : (if e ∈ T then a T else 0) =
        (if T = S then (if e ∈ S then 1 else 0) else 0) -
        (if T = {e} then (if e ∈ S then 1 else 0) else 0) := by
      by_cases hu : T = S
      · subst T
        have hx : S ≠ {e} := by intro hx; rw [hx,card_singleton] at hS; omega
        simp [a,hx,show S.card ≠ 1 by omega]
      by_cases hw : T = {e}
      · subst T; simp [a,hu,he']
      have h' : e ∈ T → T.card ≠ 1 := by
        intro hem hone
        obtain ⟨j,rfl⟩ := card_eq_one.mp hone
        exact hw (by rw [mem_singleton.mp hem])
      by_cases h₁ : e ∈ T
      · simp [a,h₁,h' h₁,hu,hw]
      simp [h₁,hu,hw]
    unfold useAt
    simp only [aux,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,sub_self]
  have := congrFun (h a ha) S
  simp [a,show S.card ≠ 1 by omega] at this

lemma volume {x : ℝ × Price m} (hp : x.2 ∈ Lottery ℝ (Bundle m))
    (hl : ∀ e, useAt x.2 e ≤ x.1) (h0 : x.2 ∅ = 0) :
    1 ≤ (m:ℝ) * x.1 := by
  have h1 : ∑ S, (S.card:ℝ)*x.2 S ≤ (m:ℝ)*x.1 := by
    calc
      _ = ∑ e, useAt x.2 e := by
        unfold useAt
        rw [sum_comm]
        refine sum_congr rfl fun S _ => ?_
        rw [← sum_filter]
        simp
      _ ≤ ∑ _e : Fin m, x.1 := sum_le_sum fun e _ => hl e
      _ = _ := by simp
  refine le_trans hp.2.ge ((sum_le_sum ?_).trans h1)
  intro S _
  rcases S.eq_empty_or_nonempty with he|he
  · simp [he,h0]
  exact le_mul_of_one_le_left (hp.1 _) (by exact_mod_cast card_pos.mpr he)

lemma count {x : Point n m} {p : Fin n → Price m} (hx : x ∈ region p)
    (j : Fin n) (hf : ∀ i, i ≠ j → 0 < (x i).1 → (x i).2 ∅ = 0) (hm : 0 < m) :
    (univ.filter fun i => 0 < (x i).1).card ≤ m := by
  let R := univ.filter fun i => 0 < (x i).1
  have h : ∀ i ∈ R.erase j, (1:ℝ) ≤ m * (x i).1 := by
    intro i hi
    obtain ⟨hne,hi'⟩ := mem_erase.mp hi
    exact volume (hx.2 i).2.1 (hx.2 i).2.2.1 (hf i hne (mem_filter.mp hi').2)
  have ht := sum_le_sum h
  rw [← mul_sum,sum_const,nsmul_eq_mul,mul_one] at ht
  have hall : ∑ i ∈ R, (x i).1 = 1 := by
    refine Eq.trans ?_ hx.1
    exact sum_subset (filter_subset _ _) fun i _ hi =>
      le_antisymm (not_lt.mp (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))) (hx.2 i).1
  change R.card ≤ m
  by_cases hj : j ∈ R
  · have hpos := (mem_filter.mp hj).2
    have hi := sum_erase_add (s:=R) (fun i => (x i).1) hj
    have hl : ∑ i ∈ R.erase j, (x i).1 < 1 := by linarith
    have hs := ht.trans_lt (mul_lt_mul_of_pos_left hl (show 0 < (m:ℝ) by positivity))
    rw [mul_one] at hs
    have hc : (R.erase j).card < m := by exact_mod_cast hs
    rw [card_erase_of_mem hj] at hc
    omega
  rw [erase_eq_of_notMem hj,hall,mul_one] at ht
  exact_mod_cast ht
end HalfVertices
end

open Finset
set_option maxHeartbeats 2200000

theorem half_bundle_price_sparse_profile
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (b : Fin n → ℝ)
    (p u : Fin n → Finset (Fin m) → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hs : (∑ i, b i) = 1)
    (hp : ∀ i, p i ∈ Lottery ℝ (Finset (Fin m)))
    (hl : ∀ i e, (∑ S, if e ∈ S then p i S else 0) ≤ b i) :
    ∃ (d : Fin n → ℝ) (q : Fin n → Finset (Fin m) → ℝ) (j : Fin n),
      (∀ i, 0 ≤ d i) ∧ (∑ i, d i) = 1 ∧
      (∀ i, q i ∈ Lottery ℝ (Finset (Fin m))) ∧
      (∀ i e, (∑ S, if e ∈ S then q i S else 0) ≤ d i) ∧
      (∀ i S, p i S = 0 → q i S = 0) ∧
      (∑ i, ∑ S, u i S * p i S) ≤ (∑ i, ∑ S, u i S * q i S) ∧
      (univ.filter fun i => 0 < d i).card ≤ m ∧
      (∀ i, i ≠ j → 0 < d i → q i ∅ = 0 ∧
        ∀ S : Finset (Fin m), 2 ≤ S.card → 0 < q i S → d i ≤ ∑ T : Finset (Fin m), if 2 ≤ T.card then q i T else 0) ∧
      ∀ i (a : Finset (Fin m) → ℝ), (∀ S, q i S = 0 → a S = 0) →
        (∀ e, (∑ S, if e ∈ S then q i S else 0) = d i →
          (∑ S, if e ∈ S then a S else 0) = 0) →
        (i = j ∨ d i = 0 → (∑ S, a S) = 0) → a = 0 := by
  let y : HalfVertices.Point n m := fun i => (b i,p i)
  have hy : y ∈ HalfVertices.region p :=
    ⟨hs,fun i => ⟨hb i,hp i,hl i,fun _ h => h⟩⟩
  obtain ⟨x,hx,hcost,hr⟩ := HalfVertices.maximize u p hy
  obtain ⟨j,hj⟩ := HalfVertices.independent hr hn
  have hrow (i) (hi : i ≠ j) (hb : 0 < (x i).1) :=
    HalfVertices.row (hj i hi) hb (hx.2 i).2.1
  refine ⟨fun i => (x i).1,fun i => (x i).2,j,fun i => (hx.2 i).1,hx.1,
    fun i => (hx.2 i).2.1,fun i => (hx.2 i).2.2.1,fun i => (hx.2 i).2.2.2,
    hcost,HalfVertices.count hx j (fun i h h' => HalfVertices.full (hrow i h h')) hm,?_,?_⟩
  · intro i hi h
    exact ⟨HalfVertices.full (hrow i hi h),HalfVertices.heavy (hx.2 i).2.1 (hrow i hi h)⟩
  intro i a ha he hsum
  by_cases h : i = j ∨ (x i).1 = 0
  · have hd : HalfVertices.drift (x i) (0,a) := ⟨fun _ => rfl,ha,hsum h,he⟩
    exact congrArg Prod.snd (HalfVertices.local_zero hr i (0,a) hd rfl)
  push Not at h
  exact hrow i h.1 (lt_of_le_of_ne (hx.2 i).1 h.2.symm) a ⟨ha,he⟩
