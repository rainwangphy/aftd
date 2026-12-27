import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeBudgetGuarantee
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.CakeCommonOrderedReplay
import AFTD.Kb.Optimization.EconCSLibLinearAlgebraTheoremOfAlternative
import AFTD.Kb.Optimization.EconCSLibLinearAlgebraRowEval
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Optimization.EconCSLibLinearAlgebraIsCertificate
import AFTD.Kb.Optimization.EconCSLibLinearAlgebraHasCertificate
import AFTD.Kb.Optimization.EconCSLibLinearAlgebraIsFeasible
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cake_real_common_certificate_of_protocol

Topic: fair_division   Node: cb34995e191c

Provenance: helper lemma. step towards cake_common_query_curve

From a single deterministic protocol p satisfying cake_budget_guarantee ε ⊤ true μ p for all cake profiles, with at most T total queries on every run on equal-measure profiles, one obtains t ≤ T queries, m cells with 1 ≤ m ≤ t+1, an owner map on cells, query agent and endpoint maps, and real cell weights v ≥ 0 summing to 1, such that every interior boundary is a new right endpoint, every query starts at a known boundary, and for each new right endpoint the prefix demand is real-linearly covered, and for all i j the envy demand 1_{o=j} − 1_{o=i} is real-linearly covered by all t queries with bound ε.
-/

namespace CakePrice
open Finset EconCSLib.LinearAlgebra

lemma center {m t : ℕ} (A : Fin t → Fin m → ℝ) (v d : Fin m → ℝ) (u : ℝ)
    (hv : ∑ l, v l = 1)
    (bound : ∀ x : Fin m → ℝ, (∀ l, 0 ≤ x l) → (∑ l, x l) = 1 →
      (∀ g, ∑ l, x l * A g l = ∑ l, v l * A g l) → ∑ l, x l * d l ≤ u) :
    ∃ (z : ℝ) (a : Fin t → ℝ), (∀ l, d l ≤ z + ∑ g, A g l * a g) ∧
      ∑ l, v l * (z + ∑ g, A g l * a g) ≤ u := by
  let e := fun g => ∑ l, v l * A g l
  let B := fun l g => A g l - e g
  have ok : IsFeasible B (fun l => d l - u) := by
    by_contra bad
    obtain ⟨x,hx,heq,hpos⟩ := (theorem_of_alternative _ _).mp bad
    let M := ∑ l, x l
    have hm : 0 < M := by
      by_contra! h
      have hz : ∀ l, x l = 0 := by
        intro l
        exact le_antisymm ((single_le_sum (f:=x) (fun i _ => hx i) (mem_univ l)).trans h) (hx l)
      simp [hz] at hpos
    have heq' : ∀ g, ∑ l, (x l / M) * A g l = ∑ l, v l * A g l := by
      intro g
      have h := heq g
      simp only [B,mul_sub,sum_sub_distrib,← sum_mul] at h
      simp_rw [div_mul_eq_mul_div]
      rw [← sum_div,div_eq_iff hm.ne',mul_comm]
      exact sub_eq_zero.mp h
    have w := bound (fun l => x l / M) (fun l => div_nonneg (hx l) hm.le)
      (by rw [← sum_div]; exact div_self hm.ne') heq'
    simp_rw [div_mul_eq_mul_div] at w
    rw [← sum_div,div_le_iff₀ hm] at w
    simp only [mul_sub,sum_sub_distrib,← sum_mul] at hpos
    exact (not_lt_of_ge (w.trans_eq (mul_comm u M))) (sub_pos.mp hpos)
  obtain ⟨a,ha⟩ := ok
  let z := u - ∑ g, e g * a g
  refine ⟨z,a,?_,?_⟩
  · intro l
    have h := ha l
    simp only [rowEval,B,sub_mul,sum_sub_distrib] at h
    unfold z
    linarith only [h]
  have H : (∑ l, v l * ∑ g, A g l * a g) = ∑ g, e g * a g := by
    simp_rw [mul_sum]
    rw [sum_comm]
    simp only [e,sum_mul,mul_assoc]
  simp only [mul_add, sum_add_distrib]
  rw [H,← sum_mul,hv,one_mul]
  unfold z
  exact le_of_eq (sub_add_cancel _ _)

end CakePrice

theorem cake_interval_real_prices_of_replay {n m t : ℕ}
    (who : Fin t → Fin n) (lo hi : Fin t → ℕ) (v : Fin m → ℝ) (i : Fin n) (r : ℕ)
    (d : Fin m → ℤ) (u : ℝ) (hv : ∑ l, v l = 1)
    (bound : ∀ x : Fin m → ℝ, (∀ l, 0 ≤ x l) → (∑ l, x l) = 1 →
      (∀ g : Fin t, g.val < r → who g = i →
        (∑ l : Fin m, if lo g ≤ l.val ∧ l.val < hi g then x l else 0) =
        ∑ l : Fin m, if lo g ≤ l.val ∧ l.val < hi g then v l else 0) →
      ∑ l, x l * (d l : ℝ) ≤ u) :
    ∃ z : ℝ, ∃ a : Fin t → ℝ,
        (∀ l : Fin m, (d l : ℝ) ≤ z + ∑ g : Fin t,
          if (g : ℕ) < r ∧ who g = i ∧ lo g ≤ l.val ∧ l.val < hi g
          then a g else 0) ∧
        (∑ l : Fin m, v l * (z + ∑ g : Fin t,
          if (g : ℕ) < r ∧ who g = i ∧ lo g ≤ l.val ∧ l.val < hi g
          then a g else 0)) ≤ u := by
  let A := fun (g : Fin t) (l : Fin m) =>
    if g.val < r ∧ who g = i ∧ lo g ≤ l.val ∧ l.val < hi g then (1:ℝ) else 0
  have h : ∀ x : Fin m → ℝ, (∀ l, 0 ≤ x l) → (∑ l, x l) = 1 →
      (∀ g, ∑ l, x l * A g l = ∑ l, v l * A g l) → ∑ l, x l * (d l : ℝ) ≤ u := by
    intro x hx he hA
    apply bound x hx he
    intro g hg hw
    simpa [A,hg,hw,mul_ite] using hA g
  obtain ⟨z,a,hz⟩ := CakePrice.center A v (fun l => d l) u hv h
  exact ⟨z,a,by simpa only [A,ite_mul,one_mul,zero_mul] using hz⟩

namespace CakeCompressed
open Finset
noncomputable section

variable {m t k n : ℕ}

def cum (z w : Fin m → ℝ) (x : ℝ) := ∑ l, if z l ≤ x then w l else 0

def span (z w : Fin m → ℝ) (a b : ℝ) :=
  ∑ l, if a < z l ∧ z l ≤ b then w l else 0

lemma diff {z w : Fin m → ℝ} {a b : ℝ} (h : a ≤ b) :
    cum z w b - cum z w a = span z w a b := by
  unfold cum span
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  by_cases e : z l ≤ a
  · simp [e,e.trans h,not_lt.mpr e]
  · simp [e,lt_of_not_ge e]

lemma mono (z w : Fin m → ℝ) (hw : ∀ l, 0 ≤ w l) : Monotone (cum z w) := by
  intro a b h
  apply sub_nonneg.mp
  rw [diff h]
  exact sum_nonneg fun l _ => by split <;> simp [hw]

def rank (z : Fin m → ℝ) (x : ℝ) := (univ.filter fun l => z l ≤ x).card

lemma rank_self {z : Fin m → ℝ} (hz : StrictMono z) (l : Fin m) :
    rank z (z l) = l.val+1 := by
  have he : (univ.filter fun j => z j ≤ z l) = Iic l := by
    ext j
    simp [hz.le_iff_le]
  rw [rank,he,Fin.card_Iic]

structure Grid (z : Fin m → ℝ) (b : Fin t → ℝ) : Prop where
  inc : StrictMono z
  pos : ∀ l, 0 < z l
  le : ∀ l, z l ≤ 1
  surj : ∀ x, (∃ l, z l = x) ↔ (x = 1 ∨ ∃ h, b h = x)

variable {z : Fin m → ℝ} {b : Fin t → ℝ}

lemma create (b : Fin t → ℝ) (hb : ∀ h, 0 < b h ∧ b h ≤ 1) :
    ∃ m, 1 ≤ m ∧ m ≤ t+1 ∧ ∃ z : Fin m → ℝ, Grid z b := by
  let S := insert (1:ℝ) (univ.image b)
  let z := S.orderEmbOfFin rfl
  have hs (x : ℝ) : (∃ l, z l = x) ↔ x = 1 ∨ ∃ h, b h = x := by
    change x ∈ Set.range (S.orderEmbOfFin rfl) ↔ _
    rw [range_orderEmbOfFin]
    simp [S]
  have e (l : Fin S.card) : 0 < z l ∧ z l ≤ 1 := by
    rcases (hs _).mp ⟨l,rfl⟩ with h|⟨i,h⟩
    · rw [h]; simp
    · rw [← h]; exact hb _
  refine ⟨S.card,card_pos.mpr ⟨1,by simp [S]⟩,?_,z,z.strictMono,fun l => (e l).1,
    fun l => (e l).2,hs⟩
  exact (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans (by simp : (univ : Finset (Fin t)).card ≤ t)) _)

variable (g : Grid z b)
include g

lemma bottom : rank z 0 = 0 := by
  simp [rank,not_le.mpr (g.pos _)]

lemma top : rank z 1 = m := by
  simp [rank,g.le]

lemma index (x : ℝ) (l : Fin m) : z l ≤ x ↔ l.val < rank z x := by
  constructor
  · intro h
    have hsub : (univ.filter fun k => z k ≤ z l) ⊆ (univ.filter fun k => z k ≤ x) :=
      fun _ hw => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2.trans h⟩
    have e : rank z (z l) ≤ rank z x := card_le_card hsub
    rw [rank_self g.inc] at e
    exact e
  · intro h
    by_contra! hn
    have hsub : (univ.filter fun k => z k ≤ x) ⊆ Iio l := fun j hj =>
      mem_Iio.mpr (g.inc.lt_iff_lt.mp ((mem_filter.mp hj).2.trans_lt hn))
    have e : rank z x ≤ (Iio l).card := card_le_card hsub
    rw [Fin.card_Iio] at e
    exact h.not_ge e

lemma interval (w : Fin m → ℝ) (a c : ℝ) :
    span z w a c = ∑ l : Fin m, if rank z a ≤ l.val ∧ l.val < rank z c then w l else 0 := by
  refine sum_congr rfl fun l _ => ?_
  simp only [← not_le (a:=z l) (b:=a),index g,not_lt]

lemma row (w : Fin m → ℝ) (h : ∀ l, 0 ≤ w l) (hw : ∑ l, w l = 1) :
    Monotone (cum z w) ∧ cum z w 0 = 0 ∧ cum z w 1 = 1 := by
  have hn (l : Fin m) : ¬z l ≤ 0 := (g.pos l).not_ge
  exact ⟨mono _ _ h,by simp [cum,hn],by simp [cum,g.le,hw]⟩

lemma hits (j : ℕ) (hp : 0 < j) (hl : j < m) : ∃ h, rank z (b h) = j := by
  let l : Fin m := ⟨j-1,by omega⟩
  have eq : rank z (z l) = j := by rw [rank_self g.inc]; simp [l,Nat.sub_add_cancel hp]
  rcases (g.surj _).mp ⟨l,rfl⟩ with h|⟨i,h⟩
  · rw [h,top g] at eq; omega
  · exact ⟨i,by rwa [h]⟩

def boundary (b : Fin t → ℝ) (x : ℝ) := x = 0 ∨ x = 1 ∨ ∃ j, b j = x

lemma idx (x : ℝ) (hx : boundary b x) : rank z x ≤ m := by
  exact (card_filter_le _ _).trans (by simp)

lemma masses :
    ∃ v : Fin m → ℝ, (∀ l, 0 ≤ v l) ∧ (∑ l, v l) = 1 ∧
      ∀ x, boundary b x → cum z v x = x := by
  let V : ℕ → ℝ := fun j => if h : 0 < j ∧ j ≤ m then z ⟨j-1,by omega⟩ else 0
  have vz : V 0 = 0 := by simp [V]
  have vl (l : Fin m) : V (l.val+1) = z l := by
    simp [V,show l.val+1 ≤ m from l.isLt]
  let v : Fin m → ℝ := fun l => V (l.val+1) - V l.val
  have nn (l : Fin m) : 0 ≤ v l := by
    dsimp [v]
    rw [vl]
    apply sub_nonneg.mpr
    unfold V
    split
    · apply g.inc.monotone
      exact Nat.sub_le _ _
    · exact (g.pos _).le
  have initial (j : ℕ) (hj : j ≤ m) :
      (∑ l : Fin m, if l.val < j then v l else 0) = V j := by
    induction j with
    | zero => simp [vz]
    | succ j ih =>
      let a : Fin m := ⟨j,hj⟩
      have e (l : Fin m) : (if l.val < j+1 then v l else 0) =
          (if l.val < j then v l else 0) + (if l = a then v a else 0) := by
        by_cases he : l = a
        · subst l; simp [a]
        · have ne : l.val ≠ j := fun h => he (Fin.ext h)
          simp [he,show l.val < j+1 ↔ l.val < j by omega]
      simp_rw [e]
      rw [sum_add_distrib,ih (by omega)]
      simp [v,a]
  have eq (x : ℝ) (hx : boundary b x) : cum z v x = x := by
    unfold cum
    simp_rw [index g]
    rw [initial _ (idx g x hx)]
    rcases hx with rfl|h
    · rw [bottom g,vz]
    obtain ⟨l,rfl⟩ := (g.surj _).mpr h
    rw [rank_self g.inc,vl]
  exact ⟨v,nn,by simpa [cum,g.le] using eq 1 (Or.inr (Or.inl rfl)),eq⟩

lemma strict {x y : ℝ} (hy : boundary b y) (h : x < y) (hp : 0 ≤ x) :
    rank z x < rank z y := by
  rcases hy with h0|h1
  · linarith
  obtain ⟨l,rfl⟩ := (g.surj _).mpr h1
  have := not_lt.mp (mt (index g x l).mpr h.not_ge)
  rw [rank_self g.inc]
  omega

omit g
lemma between {x : ℕ → ℝ} (hm : ∀ j < k, x j ≤ x (j+1))
    {i j : ℕ} (hi : i ≤ j) (hj : j ≤ k) : x i ≤ x j := by
  induction j,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (hm j hj)

include g
lemma unique_cell {x : ℕ → ℝ} (hz : x 0 = 0) (ho : x k = 1)
    (hm : ∀ j < k, x j ≤ x (j+1)) (l : Fin m) :
    ∃ a : Fin k, (x a.val < z l ∧ z l ≤ x (a.val+1)) ∧
      ∀ j : Fin k, x j.val < z l ∧ z l ≤ x (j.val+1) → j = a := by
  have e : ∃ j : ℕ, z l ≤ x j := ⟨k,by rw [ho]; exact g.le l⟩
  let j := Nat.find e
  have hj : z l ≤ x j := Nat.find_spec e
  have ju : j ≤ k := Nat.find_min' e (by rw [ho]; exact g.le l)
  have jp : 0 < j := Nat.pos_of_ne_zero (fun h => by rw [h,hz] at hj; exact (g.pos l).not_ge hj)
  have jl : x (j-1) < z l := lt_of_not_ge (Nat.find_min e (show j-1 < j by omega))
  let a : Fin k := ⟨j-1,by omega⟩
  refine ⟨a,⟨jl,by change z l ≤ x (j-1+1); rwa [Nat.sub_add_cancel jp]⟩,?_⟩
  rintro i ⟨hl,hr⟩
  have ha : j ≤ i.val+1 := Nat.find_min' e hr
  have hh : i.val < j := lt_of_not_ge fun h => hl.not_ge (hj.trans (between hm h i.isLt.le))
  apply Fin.ext
  change i.val = j-1
  omega

lemma regroup {x : ℕ → ℝ} (hz : x 0 = 0) (ho : x k = 1)
    (hm : ∀ j < k, x j ≤ x (j+1)) (o : Fin k → Fin n) :
    ∃ p : Fin m → Fin n, ∀ (w : Fin m → ℝ) (i : Fin n),
      (∑ j : Fin k, if o j = i then cum z w (x (j.val+1)) - cum z w (x j.val) else 0) =
      (∑ l : Fin m, if p l = i then w l else 0) := by
  choose a ha using unique_cell g hz ho hm
  refine ⟨fun l => o (a l),?_⟩
  intro w i
  let f := fun (j : Fin k) (l : Fin m) =>
    if o j = i then (if x j.val < z l ∧ z l ≤ x (j.val+1) then w l else 0) else 0
  trans ∑ j, ∑ l, f j l
  · refine sum_congr rfl fun j _ => ?_
    rw [diff (hm _ j.isLt)]
    by_cases h : o j = i <;> simp [f,h,span]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_eq_single (a l)]
  · simp [f,(ha l).1]
  · intro j _ hj
    have hh := mt ((ha l).2 j) hj
    simp [f,hh]
  · simp

end
end CakeCompressed

open CakeCompressed
set_option maxHeartbeats 1000000 in

/-- Forward extraction: common-profile-bounded protocol yields a real-weight common interval-cover certificate. -/
theorem cake_real_common_certificate_of_protocol (n T : ℕ) (hn : 2 ≤ n)
    (ε : ℝ) (he : 0 < ε)
    (h : ∃ p : RwCakeProtocol n, ∀ μ, is_cake_profile μ →
      cake_budget_guarantee ε ⊤ true μ p
        (fun q _ => (∀ i j, μ i = μ j) → q ≤ T)) :
    let RealCover := fun {m t : ℕ} (who : Fin t → Fin n) (lo hi : Fin t → ℕ)
        (v : Fin m → ℝ) (ii : Fin n) (r : ℕ) (d : Fin m → ℤ) (u : ℝ) =>
      ∃ z : ℝ, ∃ a : Fin t → ℝ,
        (∀ l : Fin m, (d l : ℝ) ≤ z + ∑ g : Fin t,
          if (g : ℕ) < r ∧ who g = ii ∧ lo g ≤ l.val ∧ l.val < hi g
          then a g else 0) ∧
        (∑ l : Fin m, v l * (z + ∑ g : Fin t,
          if (g : ℕ) < r ∧ who g = ii ∧ lo g ≤ l.val ∧ l.val < hi g
          then a g else 0)) ≤ u
    ∃ t m : ℕ, t ≤ T ∧ 1 ≤ m ∧ m ≤ t + 1 ∧
      ∃ (o : Fin m → Fin n) (who : Fin t → Fin n) (lo hi : Fin t → ℕ)
        (v : Fin m → ℝ),
        (∀ l, 0 ≤ v l) ∧ (∑ l, v l = 1) ∧
        (∀ b : ℕ, 0 < b → b < m → ∃ g : Fin t, hi g = b) ∧
        (∀ g : Fin t,
          lo g < hi g ∧ hi g ≤ m ∧
          (lo g = 0 ∨ lo g = m ∨ ∃ a : Fin t, a < g ∧ hi a = lo g) ∧
          (¬ (hi g = 0 ∨ hi g = m ∨ ∃ a : Fin t, a < g ∧ hi a = hi g) →
            RealCover who lo hi v (who g) g.val
              (fun l => if l.val < lo g then 1 else 0)
              (1 - ∑ l : Fin m,
                if lo g ≤ l.val ∧ l.val < hi g then v l else 0))) ∧
        ∀ i j : Fin n,
          RealCover who lo hi v i t
            (fun l => (if o l = j then 1 else 0) - if o l = i then 1 else 0)
            ε := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨t,who,a,b,ht,hl,k,x,o,hz,ho,hm,_,hf⟩ := cake_common_ordered_replay p hp
  have ba (j : Fin t) := (hl j).1
  have ab (j : Fin t) := (hl j).2.1
  obtain ⟨m,hm1,hmt,z,g⟩ := create b (fun j =>
    ⟨(ba j).trans_lt (ab j),(hl j).2.2.1⟩)
  obtain ⟨v,hv,hs,heq⟩ := masses g
  obtain ⟨owner,how⟩ := regroup g hz ho hm o
  let lo := rank z ∘ a
  let hi := rank z ∘ b
  have bk (j : Fin t) : boundary b (b j) := Or.inr (Or.inr ⟨j,rfl⟩)
  have ak (j : Fin t) : boundary b (a j) := by
    rcases (hl j).2.2.2.1 with e|e|⟨w,_,e⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨w,e⟩)
  have ve (j : Fin t) : (∑ l : Fin m, if lo j ≤ l.val ∧ l.val < hi j then v l else 0) =
      b j - a j := by
    rw [← heq (b j) (bk j), ← heq (a j) (ak j), diff (ab j).le,interval g] <;> rfl
  have replay (i : Fin n) (r : ℕ) (w : Fin m → ℝ)
      (h : ∀ j : Fin t, j.val < r → who j = i →
        (∑ l : Fin m, if lo j ≤ l.val ∧ l.val < hi j then w l else 0) =
          (∑ l : Fin m, if lo j ≤ l.val ∧ l.val < hi j then v l else 0)) :
      ∀ j : Fin t, j.val < r → who j = i →
        cum z w (b j) - cum z w (a j) = b j - a j := by
    intro j hj e
    rw [diff (ab j).le,interval g]
    exact (h j hj e).trans (ve j)
  have old (j : Fin t) (y : ℝ) (e : y = 0 ∨ y = 1 ∨ ∃ l : Fin t, l.val < j.val ∧ b l = y) :
      rank z y = 0 ∨ rank z y = m ∨ ∃ l : Fin t, l < j ∧ hi l = rank z y := by
    rcases e with rfl|rfl|⟨l,hj,rfl⟩
    · exact Or.inl (bottom g)
    · exact Or.inr (Or.inl (top g))
    · exact Or.inr (Or.inr ⟨l,hj,rfl⟩)
  refine ⟨t,m,ht,hm1,hmt,owner,who,lo,hi,v,hv,hs,hits g,?_,?_⟩
  · intro j
    refine ⟨strict g (bk j) (ab j) (ba j), idx g _ (bk j), old j _ (hl j).2.2.2.1,?_⟩
    intro hnew
    apply cake_interval_real_prices_of_replay who lo hi v (who j) j.val (fun l => if l.val < lo j then 1 else 0) _ hs
    intro w hw hw1 hc
    have e := (hl j).2.2.2.2 (fun h' => hnew (old j _ h')) (cum z w)
      (row g w hw hw1) (replay _ _ _ hc)
    rw [ve]
    simpa only [cum,index g,lo,Function.comp_apply,Int.cast_ite,Int.cast_one,Int.cast_zero,
      mul_ite,mul_one,mul_zero] using e
  · intro i j
    apply cake_interval_real_prices_of_replay who lo hi v i t
      (fun l => (if owner l = j then 1 else 0) - if owner l = i then 1 else 0) ε hs
    intro w hw hw1 hc
    have e := hf i j (cum z w) (row g w hw hw1) (replay _ _ _ hc)
    rw [how w j,how w i] at e
    simpa only [Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero,mul_sub,
      mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib,sub_le_iff_le_add',add_comm] using e
