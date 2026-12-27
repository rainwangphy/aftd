import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.Lottery

/-!
# half_bundle_four_agent_joint_service

Topic: fair_division   Node: 7c2d57fcecea

Provenance: original. Related work: OP-4146, experiment 81157. Compare arXiv:2612.31277 Lemma 3.1 and Appendix A for unconditional share guarantees. Tests the restriction to one large allocation at a time suggested by experiments 81131 and 81136.

There are prescribed request lotteries for four agents on six goods with inclusion probability 1/4 for each agent and each item, and total probability of requests with at least two goods equal to one when summed over agents. With cardinality valuations there exists a half-bundle lottery at rate one. In every finite half-bundle lottery at any real rate c for these same requests and valuations, if J is the probability that two distinct agents each receive at least two items, then 5c ≤ 4 + 2J.
-/

noncomputable section
namespace HalfCross
open Finset
set_option maxHeartbeats 1900000
abbrev I := Fin 4
abbrev G := Fin 6
abbrev B := Finset G
def L : B := {0,1,2}
def R : B := {3,4,5}
def small (i : I) : B := if i.val < 2 then L else R
def big (i : I) : B := if i.val < 2 then R else L

def draw (t i : I) : B :=
  if i.val < 2 then
    if i = 0 then ![R,{0},{1},{2}] t else ![{0},R,{2},{1}] t
  else
    if i = 2 then ![L,{3},{4},{5}] t else ![{3},L,{5},{4}] t

def give (t i : I) : B :=
  if draw t i = R then {4,5} else if draw t i = L then {1,2} else draw t i

def p (i : I) (S : B) : ℝ := ∑ t, if draw t i = S then (1:ℝ)/4 else 0
def price (i : I) (S : B) : ℕ :=
  if S = big i then 2 else if S ⊆ small i ∧ S.card = 1 then 1 else 0

lemma push (i : I) (g : B → ℝ) :
    ∑ S, g S * p i S = ∑ t, g (draw t i) * (1/4) := by
  unfold p
  simp_rw [mul_sum]
  rw [sum_comm]
  simp [mul_ite]

lemma prob (i) : p i ∈ Lottery ℝ B := by
  refine ⟨fun S => sum_nonneg fun t _ => ?_,?_⟩
  · split <;> norm_num
  · have h := push i (fun _ => 1)
    norm_num [I] at h
    exact h

lemma loads (i : I) (e : G) : (∑ S, if e ∈ S then p i S else 0) = 1/4 := by
  have h := push i (fun S => if e ∈ S then 1 else 0)
  simp only [ite_mul,one_mul,zero_mul] at h
  rw [h]
  have hc : ∀ (i : I) (e : G), (univ.filter fun t => e ∈ draw t i).card = 1 :=
    by decide +kernel
  rw [← sum_filter,sum_const,hc,one_smul]

lemma large : (∑ i, ∑ S : B, if 2 ≤ S.card then p i S else 0) = 1 := by
  have h (i : I) : (∑ S : B, if 2 ≤ S.card then p i S else 0) = 1/4 := by
    have h := push i (fun S => if 2 ≤ S.card then 1 else 0)
    simp only [ite_mul,one_mul,zero_mul] at h
    rw [h]
    have hc : ∀ i, (univ.filter fun t => 2 ≤ (draw t i).card).card = 1 :=
      by decide +kernel
    rw [← sum_filter,sum_const,hc,one_smul]
  norm_num [h,I]

lemma total : (∑ i, ∑ S, (price i S : ℝ) * p i S) = 5 := by
  have h (i : I) : (∑ S, (price i S : ℝ) * p i S) = 5/4 := by
    have hh : (∑ t, price i (draw t i)) = 5 :=
      (show ∀ i, (∑ t, price i (draw t i)) = 5 by decide +kernel) i
    rw [push i (fun S => (price i S : ℝ)),← sum_mul,← Nat.cast_sum,hh]
    norm_num
  norm_num [h,I]

lemma attain : half_bundle_lottery (fun _ S => (S.card:ℝ)) p 1 := by
  have sub : ∀ t i, give t i ⊆ draw t i := by decide +kernel
  have hd : ∀ t i j, i ≠ j → Disjoint (give t i) (give t j) := by decide +kernel
  have pay : ∀ t i, (draw t i).card ≤ 2 * (give t i).card := by decide +kernel
  refine ⟨I,inferInstance,fun _ => 1/4,draw,give,⟨by intro; norm_num,by norm_num [I]⟩,
    sub,hd,fun i S => ⟨rfl,?_⟩⟩
  rw [one_mul]
  refine sum_le_sum fun t _ => ?_
  by_cases h : draw t i = S
  · subst S
    have he : ((draw t i).card:ℝ) ≤ 2 * ((give t i).card:ℝ) := by exact_mod_cast pay t i
    simp [he]
  simp [h]

def worth (i : I) (A : B) : ℕ :=
  if 2 ≤ (A ∩ big i).card then 2 else if 1 ≤ (A ∩ small i).card then 1 else 0

lemma met (i : I) (A S : B) (h : A ⊆ S) (hv : (S.card:ℝ) ≤ 2 * (A.card:ℝ)) :
    price i S ≤ worth i A := by
  have hn : S.card ≤ 2 * A.card := by exact_mod_cast hv
  unfold price worth
  split
  · next he =>
      subst S
      have hh : (big i).card = 3 := (show ∀ j, (big j).card = 3 by decide +kernel) i
      rw [inter_eq_left.mpr h]
      rw [if_pos (by omega)]
  split
  · next hs =>
      rw [inter_eq_left.mpr (h.trans hs.1),if_pos (show 1 ≤ A.card by omega)]
      split <;> omega
  exact Nat.zero_le _

lemma cap3 (X : I → B) (hd : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (A : B) (ha : A.card = 3) (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (X i ∩ A).card + (X j ∩ A).card + (X k ∩ A).card ≤ 3 := by
  have d (a b) (h : a ≠ b) : Disjoint (X a ∩ A) (X b ∩ A) :=
    (hd a b h).mono inter_subset_left inter_subset_left
  rw [← card_union_of_disjoint (d i j hij),
    ← card_union_of_disjoint (disjoint_union_left.mpr ⟨d i k hik,d j k hjk⟩),← ha]
  exact card_le_card (union_subset (union_subset inter_subset_right inter_subset_right)
    inter_subset_right)

def both (X : I → B) := ∃ i j : I, i ≠ j ∧ 2 ≤ (X i).card ∧ 2 ≤ (X j).card
instance (X : I → B) : Decidable (both X) := by unfold both; infer_instance

lemma cap (X : I → B) (hd : ∀ i j, i ≠ j → Disjoint (X i) (X j)) :
    (∑ i, worth i (X i)) ≤ 4 + (if both X then 2 else 0) := by
  have sz (i) : worth i (X i) ≤ (X i).card := by
    have hb : (X i ∩ big i).card ≤ (X i).card := card_le_card inter_subset_left
    have hs : (X i ∩ small i).card ≤ (X i).card := card_le_card inter_subset_left
    unfold worth
    split_ifs <;> omega
  by_cases h : both X
  · rw [if_pos h]
    refine le_trans (sum_le_sum fun i _ => sz i) ?_
    rw [Fin.sum_univ_four,← card_union_of_disjoint (hd 0 1 (by decide)),
      ← card_union_of_disjoint (disjoint_union_left.mpr ⟨hd 0 2 (by decide),hd 1 2 (by decide)⟩),
      ← card_union_of_disjoint (disjoint_union_left.mpr
        ⟨disjoint_union_left.mpr ⟨hd 0 3 (by decide),hd 1 3 (by decide)⟩,hd 2 3 (by decide)⟩)]
    simpa [G] using card_le_univ (X 0 ∪ X 1 ∪ X 2 ∪ X 3)
  have low (i j : I) (hne : i ≠ j) (hi : 2 ≤ worth i (X i)) : worth j (X j) ≤ 1 := by
    by_contra! hh
    exact h ⟨i,j,hne,hi.trans (sz _),le_trans hh (sz _)⟩
  have turn (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (he : small j = big i) (he' : small k = big i)
      (hi : 2 ≤ worth i (X i)) : worth j (X j) + worth k (X k) ≤ 1 := by
    have hj := low i j hij hi
    have hk := low i k hik hi
    have hh := cap3 X hd (big i) ((show ∀ t, (big t).card = 3 by decide +kernel) i) i j k hij hik hjk
    have hb : 2 ≤ (X i ∩ big i).card := by
      unfold worth at hi
      split_ifs at hi <;> omega
    have lt (a : I) (ha : worth a (X a) ≤ 1) : worth a (X a) ≤ (X a ∩ small a).card := by
      unfold worth at ha ⊢
      split_ifs at ha ⊢ <;> omega
    have h₁ := lt j hj
    have h₂ := lt k hk
    rw [he] at h₁
    rw [he'] at h₂
    omega
  have top (i) : worth i (X i) ≤ 2 := by unfold worth; split_ifs <;> omega
  rw [if_neg h,Fin.sum_univ_four]
  by_cases h0 : 2 ≤ worth 0 (X 0)
  · have ht := turn 0 2 3 (by decide) (by decide) (by decide) rfl rfl h0
    have := low 0 1 (by decide) h0
    have := top 0
    omega
  by_cases h1 : 2 ≤ worth 1 (X 1)
  · have ht := turn 1 2 3 (by decide) (by decide) (by decide) rfl rfl h1
    have := top 1
    omega
  by_cases h2 : 2 ≤ worth 2 (X 2)
  · have ht := turn 2 0 1 (by decide) (by decide) (by decide) rfl rfl h2
    have := low 2 3 (by decide) h2
    have := top 2
    omega
  by_cases h3 : 2 ≤ worth 3 (X 3)
  · have ht := turn 3 0 1 (by decide) (by decide) (by decide) rfl rfl h3
    have := top 3
    omega
  omega

end HalfCross
end
open Finset

set_option maxHeartbeats 2200000 in
theorem half_bundle_four_agent_joint_service :
    ∃ p : Fin 4 → Finset (Fin 6) → ℝ,
      (∀ i, p i ∈ Lottery ℝ (Finset (Fin 6))) ∧
      (∀ i (e : Fin 6), (∑ S, if e ∈ S then p i S else 0) = 1/4) ∧
      (∑ i, ∑ S : Finset (Fin 6), if 2 ≤ S.card then p i S else 0) = 1 ∧
      half_bundle_lottery (fun _ S => (S.card : ℝ)) p 1 ∧
      ∀ (c : ℝ) (Ω : Type) [Fintype Ω] (q : Ω → ℝ) (B A : Ω → Fin 4 → Finset (Fin 6)),
        q ∈ Lottery ℝ Ω → (∀ ω i, A ω i ⊆ B ω i) →
        (∀ ω i j, i ≠ j → Disjoint (A ω i) (A ω j)) →
        (∀ i S, (∑ ω, if B ω i = S then q ω else 0) = p i S ∧
          c * p i S ≤ ∑ ω, if B ω i = S ∧ (S.card : ℝ) ≤ 2 * ((A ω i).card : ℝ)
            then q ω else 0) →
        5 * c ≤ 4 + 2 * ∑ ω, if ∃ i j : Fin 4, i ≠ j ∧
          2 ≤ (A ω i).card ∧ 2 ≤ (A ω j).card then q ω else 0 := by
  classical
  refine ⟨HalfCross.p,HalfCross.prob,HalfCross.loads,HalfCross.large,HalfCross.attain,?_⟩
  intro c Ω inst q B A hq hsub hd h
  let v := HalfCross.price
  let f := HalfCross.worth
  let Z (i : Fin 4) (S : Finset (Fin 6)) (ω : Ω) :=
    if B ω i = S ∧ (S.card : ℝ) ≤ 2 * ((A ω i).card : ℝ) then q ω else 0
  have h1 (i) (S) : c * ((v i S : ℝ) * HalfCross.p i S) ≤ ∑ ω, v i S * Z i S ω := by
    rw [← mul_sum,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h i S).2 (by positivity)
  have h2 (i ω) : (∑ S, (v i S : ℝ) * Z i S ω) ≤ q ω * f i (A ω i) := by
    rw [sum_eq_single_of_mem (B ω i) (mem_univ _)]
    · unfold Z
      split
      · next ht =>
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
            (HalfCross.met i _ _ (hsub ω i) ht.2)) (hq.1 ω)
      rw [mul_zero]
      exact mul_nonneg (hq.1 ω) (by positivity)
    intro S _ hne
    simp [Z,Ne.symm hne]
  have h3 : 5 * c ≤ ∑ ω, q ω * ∑ i, (f i (A ω i) : ℝ) := by
    rw [mul_comm,← HalfCross.total]
    simp only [mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    refine le_trans (sum_le_sum fun S _ => h1 i S) ?_
    rw [sum_comm]
    exact sum_le_sum fun ω _ => h2 i ω
  refine le_trans h3 ?_
  let z (ω : Ω) := if HalfCross.both (A ω) then q ω else 0
  have h4 (ω : Ω) : q ω * (∑ i, (f i (A ω i) : ℝ)) ≤ 4 * q ω + 2 * z ω := by
    have hc := HalfCross.cap (A ω) (hd ω)
    have he : (∑ i, (f i (A ω i) : ℝ)) ≤
        4 + (if HalfCross.both (A ω) then 2 else 0) := by
      split_ifs at hc ⊢ <;> exact_mod_cast hc
    refine (mul_le_mul_of_nonneg_left he (hq.1 ω)).trans ?_
    unfold z
    split_ifs <;> linarith
  have hf := sum_le_sum (s:=univ) (fun ω _ => h4 ω)
  rw [sum_add_distrib,← mul_sum,← mul_sum,hq.2,mul_one] at hf
  exact hf
