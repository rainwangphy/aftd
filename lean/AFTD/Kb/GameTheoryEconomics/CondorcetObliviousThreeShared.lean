import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousIndependent
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousGridGap
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousRestrict
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousMarker
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousCollision

/-!
# condorcet_oblivious_three_shared

Topic: social_choice   Node: 11c6f918a83c

Provenance: original. Related work: OP-4157, IN-2930. The independent sampling bounds of https://arxiv.org/pdf/2506.22133 and the exposition https://arxiv.org/pdf/2606.14666 motivate the one-voter obstruction question in state/campaigns/condorcet_oblivious_sampling_ceiling.md. An arbitrary rank coupling as in https://arxiv.org/pdf/1602.05807, Theorem 3, need not use one finite deterministic outsider rule at all queries.

For all real t and ε with t ≥ 0, 4t³ = 1 and ε > 0 there exist natural n,p ≥ 5 with p prime and a single function g from finite subsets of Fin n × T to Fin n × T, where T is the set of five-coordinate vectors over Z/p. It returns an element outside every set of size one to four. Draw x uniformly from functions Fin 4 → Fin n and independently y uniformly from functions Fin 4 → T. Define A as g of the set of the four pairs (x(i),y(i)). Define B as g of the set consisting of A and the original pairs at indices 0,1,2. For each real function on Fin n × T, its expectation on A and its expectation on B both equal its uniform expectation on Fin n × T. With probability at least 1−(t−t⁴)−ε, simultaneously every x(i) is strictly below the first coordinate of A and that coordinate is strictly below the first coordinate of B. The probability is the uniform mean of the indicator, with coincidences collapsed at both calls.
-/

open Finset
open scoped BigOperators
set_option maxHeartbeats 2000000

theorem condorcet_oblivious_three_shared (t ε : ℝ) (ht : 0 ≤ t) (hc : 4*t^3 = 1) (he : 0 < ε) :
    ∃ n p : ℕ, 5 ≤ n ∧ 5 ≤ p ∧ ∃ hp : p.Prime,
    letI : NeZero p := ⟨hp.ne_zero⟩
    let T := Fin 5 → ZMod p
    let K : Finset (Fin 4) := univ.erase 3
    ∃ g : Finset (Fin n × T) → Fin n × T,
      (∀ W : Finset (Fin n × T), 1 ≤ #W → #W ≤ 4 → g W ∉ W) ∧
      let A := fun (y : Fin 4 → T) (x : Fin 4 → Fin n) =>
        g (univ.image (fun i => (x i,y i)))
      let B := fun (y : Fin 4 → T) (x : Fin 4 → Fin n) =>
        g (insert (A y x) (K.image (fun i => (x i,y i))))
      (∀ f : Fin n × T → ℝ, (𝔼 y, 𝔼 x, f (A y x)) = 𝔼 a, 𝔼 b, f (b,a)) ∧
      (∀ f : Fin n × T → ℝ, (𝔼 y, 𝔼 x, f (B y x)) = 𝔼 a, 𝔼 b, f (b,a)) ∧
      1-(t-t^4)-ε ≤ (𝔼 y, 𝔼 x,
        if (∀ i, x i < (A y x).1) ∧ (A y x).1 < (B y x).1 then (1:ℝ) else 0) := by
  classical
  have he' : 0 < ε/10 := by positivity
  obtain ⟨n,hn,J,_,hJ⟩ := condorcet_oblivious_independent t (ε/10) ht hc he'
  have hn0 : 0 < n := by omega
  letI : NeZero n := ⟨by omega⟩
  let Y (x : Fin 4 → Fin n) := J (univ.image x)
  have H4 := hJ 4 (by decide) (by decide)
  obtain ⟨hgap,hY,hw⟩ := condorcet_oblivious_grid_gap n hn Y H4.1 t (ε/10) ht hc H4.2
  obtain ⟨G,hG1,hG⟩ := condorcet_oblivious_restrict n hn J
    (fun r h1 h2 => (hJ r h1 h2).1)
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (5+⌈160/ε⌉₊)
  have hp5 : 5 ≤ p := by omega
  letI : Fact p.Prime := ⟨hprime⟩
  have hp0 : 0 < p := by omega
  have hpR : (0:ℝ) < p := by positivity
  have herr : 80/(p:ℝ) ≤ ε/2 := by
    have h1 : 160/ε ≤ (p:ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈160/ε⌉₊ ≤ p by omega))
    rw [div_le_iff₀ hpR]
    linarith [(div_le_iff₀ he).mp h1]
  refine ⟨n,p,hn,hp5,hprime,?_⟩
  intro T K
  obtain ⟨h,b,hout,hfirst,hsecond,hb⟩ := condorcet_oblivious_marker p hp5
  let X (y : Fin 4 → T) := univ.image y
  let V (y : Fin 4 → T) := insert (h (X y)) (K.image y)
  let R (W : Finset (Fin n × T)) := W.image Prod.snd
  let L (W : Finset (Fin n × T)) (a : T) :=
    (W.filter (fun z => z.2 = a)).image Prod.fst
  let g (W : Finset (Fin n × T)) : Fin n × T :=
    (if b (R W) ∈ R W then G (L W (b (R W))) + 1 else J (W.image Prod.fst), h (R W))
  refine ⟨g, ?_, ?_⟩
  · intro W h1 h2 hh
    have hr : 1 ≤ #(R W) :=
      card_pos.mpr ((card_pos.mp h1).image Prod.snd)
    exact hout (R W) hr (card_image_le.trans h2) (mem_image_of_mem Prod.snd hh)
  intro A B
  let P (y : Fin 4 → T) (x : Fin 4 → Fin n) (i : Fin 4) := (x i,y i)
  let U (y : Fin 4 → T) (x : Fin 4 → Fin n) := univ.image (P y x)
  let W (y : Fin 4 → T) (x : Fin 4 → Fin n) := insert (A y x) (K.image (P y x))
  have r1 (y x) : R (U y x) = X y := by simp [R,U,P,X,image_image,Function.comp_def]
  have a2 (y x) : (A y x).2 = h (X y) := by
    change h (R (U y x)) = _
    rw [r1]
  have r2 (y x) : R (W y x) = V y := by
    simp [R,W,P,V,image_image,Function.comp_def,a2]
  have b2 (y x) : (B y x).2 = h (V y) := by
    change h (R (W y x)) = _
    rw [r2]
  have outside (y : Fin 4 → T) : h (X y) ∉ X y :=
    hout _ (card_pos.mpr ⟨y 0,mem_image_of_mem _ (mem_univ _)⟩) (card_image_le.trans (by simp))
  have g1 (y x) : (A y x).1 =
      if b (X y) ∈ X y then G (L (U y x) (b (X y))) + 1 else Y x := by
    change (if b (R (U y x)) ∈ R (U y x) then G (L (U y x) (b (R (U y x)))) + 1
      else J ((U y x).image Prod.fst)) = _
    rw [r1]
    simp [U,P,Y,image_image,Function.comp_def]
  have g2 (y x) : (B y x).1 = G (L (W y x) (b (V y))) + 1 := by
    change (if b (R (W y x)) ∈ R (W y x) then G (L (W y x) (b (R (W y x)))) + 1
      else J ((W y x).image Prod.fst)) = _
    rw [r2,if_pos (show b (V y) ∈ V y from (hb y).1)]
  have lookup₁ (I : Finset (Fin 4)) (y x a) :
      L (I.image (P y x)) a = (I.filter (fun i => y i = a)).image x := by
    simp only [L,filter_image,image_image,Function.comp_def,P]
  have absent (y x) : L (K.image (P y x)) (h (X y)) = ∅ := by
    rw [lookup₁]
    have hem : K.filter (fun i => y i = h (X y)) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro i _ hi
      exact outside y (mem_image.mpr ⟨i,mem_univ _,hi⟩)
    rw [hem,image_empty]
  have copy (y) (heq : b (V y) = h (X y)) (x) :
      (B y x).1 = (A y x).1 + 1 := by
    have hh : L (W y x) (h (X y)) = {(A y x).1} := by
      unfold W L
      rw [filter_insert,if_pos (a2 y x),image_insert,show
        (filter (fun z : Fin n × T => z.2 = h (X y)) (K.image (P y x))).image Prod.fst = ∅
          from absent y x]
      simp
    rw [g2,heq,hh,hG1]
  have plus (f : Fin n → ℝ) : (𝔼 a : Fin n, f (a+1)) = 𝔼 a, f a :=
    Fintype.expect_equiv (Equiv.addRight (1:Fin n)) _ _ (fun _ => rfl)
  have uni (I : Finset (Fin 4)) (y : Fin 4 → T) (a : T) (ha : a ∈ I.image y)
      (f : Fin n → ℝ) : (𝔼 x, f (G (L (I.image (P y x)) a)+1)) = 𝔼 r, f r := by
    obtain ⟨i,hi,hie⟩ := mem_image.mp ha
    simp_rw [lookup₁]
    exact (hG _ ⟨i,mem_filter.mpr ⟨hi,hie⟩⟩ (fun r => f (r+1))).trans (plus f)
  have u1 (y : Fin 4 → T) (f : Fin n → ℝ) : (𝔼 x, f (A y x).1) = 𝔼 a, f a := by
    simp_rw [g1]
    by_cases h0 : b (X y) ∈ X y
    · simp_rw [if_pos h0]
      exact uni univ y _ h0 f
    · simp_rw [if_neg h0]
      exact hY f
  have u2 (y : Fin 4 → T) (f : Fin n → ℝ) : (𝔼 x, f (B y x).1) = 𝔼 a, f a := by
    by_cases h0 : b (V y) = h (X y)
    · simp_rw [copy y h0]
      exact (u1 y (fun r => f (r+1))).trans (plus f)
    have hold := (mem_insert.mp (show b (V y) ∈ V y from (hb y).1)).resolve_left h0
    have hh (x) : L (W y x) (b (V y)) = L (K.image (P y x)) (b (V y)) := by
      have hne : (A y x).2 ≠ b (V y) := by rw [a2]; exact Ne.symm h0
      unfold W L
      rw [filter_insert,if_neg hne]
    simp_rw [g2,hh]
    exact uni K y _ hold f
  refine ⟨?_,?_,?_⟩
  · intro f
    trans 𝔼 y, 𝔼 a, f (a,h (X y))
    · refine expect_congr rfl fun y _ => ?_
      have e (x) : f (A y x) = f ((A y x).1,h (X y)) := by rw [← a2 y x]
      simp_rw [e]
      exact u1 y (fun a => f (a,h (X y)))
    exact hfirst (fun z => 𝔼 a, f (a,z))
  · intro f
    trans 𝔼 y, 𝔼 a, f (a,h (V y))
    · refine expect_congr rfl fun y _ => ?_
      have e (x) : f (B y x) = f ((B y x).1,h (V y)) := by rw [← b2 y x]
      simp_rw [e]
      exact u2 y (fun a => f (a,h (V y)))
    exact hsecond (fun z => 𝔼 a, f (a,z))

  · let bad (y : Fin 4 → T) : ℝ :=
      if ∀ i j : Fin 4, i ≠ j → ∀ k : Fin 5, y i k ≠ y j k then 0 else 1
    let top : Fin n := ⟨n-1,by omega⟩
    let wrap (r : Fin n) : ℝ := if r = top then 1 else 0
    have wrap_avg : (𝔼 x, wrap (Y x)) = 1/(n:ℝ) := by
      rw [hY, Fintype.expect_eq_sum_div_card]
      simp [wrap]
    let win (x : Fin 4 → Fin n) : ℝ := if ∀ i, x i < Y x then 1 else 0
    let both (y : Fin 4 → T) (x : Fin 4 → Fin n) : ℝ :=
      if (∀ i, x i < (A y x).1) ∧ (A y x).1 < (B y x).1 then 1 else 0
    have point (y : Fin 4 → T) (x : Fin 4 → Fin n) :
        win x - wrap (Y x) - bad y ≤ both y x := by
      have nn : 0 ≤ both y x := by unfold both; split <;> norm_num
      by_cases ok : ∀ i j : Fin 4, i ≠ j → ∀ k : Fin 5, y i k ≠ y j k
      · obtain ⟨ha,hb'⟩ := (hb y).2 ok
        have hyx : (A y x).1 = Y x := by rw [g1,if_neg ha]
        simp only [bad, if_pos ok, sub_zero]
        by_cases hx : Y x = top
        · simp only [wrap,if_pos hx]
          unfold win
          split <;> linarith
        have hy : (Y x).val + 1 < n := by
          have htop : (Y x).val ≠ n-1 := fun h => hx (Fin.ext h)
          omega
        have hlt : Y x < Y x + 1 := by
          apply Fin.lt_def.mpr
          rw [Fin.val_add_one_of_lt' hy]
          exact Nat.lt_succ_self _
        simp [both, win, wrap,hx,copy y hb' x, hyx, hlt]
      · simp only [bad,if_neg ok]
        unfold win wrap
        split_ifs <;> linarith
    have all : (𝔼 y, 𝔼 x, (win x - wrap (Y x) - bad y)) ≤ 𝔼 y, 𝔼 x, both y x :=
      expect_le_expect fun y _ => expect_le_expect fun x _ => point y x
    apply le_trans _ all
    simp only [expect_sub_distrib, Fintype.expect_const, wrap_avg]
    have hbad : (𝔼 y, bad y) ≤ ε/2 := (condorcet_oblivious_collision p).trans herr
    change 1-(t-t^4)-ε/10 ≤ 𝔼 x, win x at hw
    linarith only [hw,hgap,hbad]
