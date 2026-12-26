import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetEchoBound
import AFTD.Kb.GameTheoryEconomics.CondorcetFourOppositionOfRankCalibration
import AFTD.Kb.GameTheoryEconomics.IsCondorcetWinningSet
import AFTD.Kb.GameTheoryEconomics.CondorcetRankStrictRefinement
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.CondorcetRankForcedCone
import AFTD.Kb.GameTheoryEconomics.CondorcetRankLocalRadius

/-!
# condorcet_dimension_gt_four_of_echo_bound

Topic: social_choice   Node: 76df199cf95e

Provenance: helper lemma. Serves OP-4157 (IN-2737). Conditional reduction built on condorcet_four_opposition_of_rank_calibration.

Let N, n, c, l be natural numbers with c>0, n c<N and n<N, let delta>0 and beta>1/2+1/N. If the closure inequality condorcet_echo_bound N n c l delta beta holds for the calibrated echo rule, then there is an election with at least one voter in which no set of at most four candidates is a Condorcet winning set.
-/

open Finset
set_option maxHeartbeats 1000000
namespace EchoRank

/-- thresholds of the marks: marks below `Q y` are constants of rank at least `y`, marks below `T m` pass at `m` -/
structure Valid (N n : ℕ) (Q T : ℕ → ℕ) : Prop where
  last : Q (n+1) = 0
  step : ∀ y, 1 ≤ y → y ≤ n → Q (y+1) < Q y
  room : Q 1 < N
  low : ∀ y, 1 ≤ y → y ≤ n → Q y ≤ T y
  high : ∀ y ≤ n, T y ≤ N
  zero : T 0 = N

variable {N n : ℕ} {Q T : ℕ → ℕ}

lemma Valid.anti (h : Valid N n Q T) {a b : ℕ} (ha : 1 ≤ a) (ab : a ≤ b) (hb : b ≤ n+1) :
    Q b ≤ Q a := by
  induction b, ab using Nat.le_induction with
  | base => exact le_rfl
  | succ b ab ih => exact (h.step b (by omega) (by omega)).le.trans (ih (by omega))

lemma level_le (z : ℕ) : level n Q z ≤ n := Nat.findGreatest_le _

lemma le_level (h : Valid N n Q T) {j z : ℕ} (hj : 1 ≤ j) (jn : j ≤ n) :
    j ≤ level n Q z ↔ z < Q j := by
  constructor
  · intro a
    have ne : level n Q z ≠ 0 := by omega
    have s : z < Q (level n Q z) := Nat.findGreatest_of_ne_zero (P := fun y => z < Q y) rfl ne
    exact s.trans_le (h.anti hj a (by have := level_le (n:=n) (Q:=Q) z; omega))
  · intro a
    exact Nat.le_findGreatest (P := fun y => z < Q y) jn a

lemma level_eq (h : Valid N n Q T) {j z : ℕ} (hj : 1 ≤ j) (jn : j ≤ n)
    (a : Q (j+1) ≤ z) (b : z < Q j) : level n Q z = j := by
  have l := (le_level h hj jn).mpr b
  by_contra ne
  have k := (level_le (n:=n) (Q:=Q) z)
  have := (le_level h (j:=j+1) (z:=z) (by omega) (by omega)).mp (by omega)
  omega

lemma act_le {z m : ℕ} (hm : m ≤ n) : act n Q T z m ≤ n := by
  unfold act; split_ifs
  · exact level_le _
  · exact hm
  · exact Nat.zero_le _

lemma le_act (h : Valid N n Q T) {j z m : ℕ} (hj : 1 ≤ j) (jn : j ≤ n) (hm : m ≤ n) :
    j ≤ act n Q T z m ↔ if m < j then z < Q j else z < T m := by
  unfold act
  split_ifs with a b c d
  · exact le_level h hj jn
  · have := h.anti (a:=m) (b:=m+1) (by omega) (by omega) (by omega)
    have := h.low m (by omega) hm
    have l := (le_level h (j:=m+1) (z:=z))
    refine ⟨fun _ => by omega, fun _ => ?_⟩
    by_cases e : m+1 ≤ n
    · have := (l (by omega) e).mpr a; omega
    · have : m+1 = n+1 := by omega
      rw [this, h.last] at a; omega
  · have := h.anti (a:=m+1) (b:=j) (by omega) (by omega) (by omega)
    omega
  · constructor
    · intro; assumption
    · intro; omega
  · have := h.anti (a:=m+1) (b:=j) (by omega) (by omega) (by omega)
    omega
  · omega

/-- a finite colour: `none` ignores the children and uses constants only -/
abbrev Colour (N n : ℕ) := Option {p : (Fin (n+2) → Fin (N+1)) × (Fin (n+2) → Fin (N+1)) //
  Valid N n (fun y => if h : y < n+2 then (p.1 ⟨y,h⟩).val else 0)
    (fun y => if h : y < n+2 then (p.2 ⟨y,h⟩).val else 0)}

lemma seed_valid (N n c : ℕ) (hc : 0 < c) (hN : n*c < N) :
    Valid N n (seedQ n c) (fun _ => N) where
  last := by simp [seedQ]
  step y _ hy := by
    unfold seedQ
    exact Nat.mul_lt_mul_of_pos_right (by omega) hc
  room := by simpa [seedQ] using hN
  low y hy hn := by
    unfold seedQ
    exact (Nat.mul_le_mul_right c (by omega : n+1-y ≤ n)).trans hN.le
  high _ _ := le_rfl
  zero := rfl

def rank {N n : ℕ} (c : ℕ) : Colour N n → ℕ → ℕ → ℕ
  | none => fun z _ => level n (seedQ n c) z
  | some p => fun z m => act n (fun y => if h : y < n+2 then (p.1.1 ⟨y,h⟩).val else 0)
      (fun y => if h : y < n+2 then (p.1.2 ⟨y,h⟩).val else 0) z (min m n)

lemma ratio_small {N : ℕ} (hN : 0 < N) {A B : Finset (Fin N)} (h : B ⊂ A) :
    (B.card:ℝ) ≤ (1-1/(N:ℝ))*A.card := by
  have a : B.card + 1 ≤ A.card := card_lt_card h
  have b : A.card ≤ N := by simpa using card_le_univ A
  have a' : (B.card:ℝ)+1 ≤ A.card := by exact_mod_cast a
  have b' : (A.card:ℝ)/N ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hN)]; exact_mod_cast b
  have : (1-1/(N:ℝ))*A.card = A.card - A.card/N := by ring
  linarith

/-- marks eligible at rank `j` -/
def pick (N : ℕ) (Q T : ℕ → ℕ) (j : ℕ) : Finset (Fin N) :=
  univ.filter fun z => Q (j+1) ≤ z.val ∧ z.val < T j
/-- eligible marks that only echo -/
def soft (N : ℕ) (Q T : ℕ → ℕ) (j : ℕ) : Finset (Fin N) :=
  (pick N Q T j).filter fun z => j ≠ 0 ∧ Q j ≤ z.val

lemma soft_ssub (h : Valid N n Q T) {j : ℕ} (hj : j < n+1) :
    soft N Q T j ⊂ pick N Q T j := by
  apply filter_ssubset.mpr
  rcases Nat.eq_zero_or_pos j with rfl|p
  · exact ⟨⟨Q 1,h.room⟩,by simp [pick,h.zero],by simp⟩
  · have s := h.step j p (by omega)
    have l := h.low j p (by omega)
    have t := h.high j (by omega)
    exact ⟨⟨Q (j+1),by omega⟩,by simp [pick]; omega,by simp; omega⟩

noncomputable def rules (N n c : ℕ) (hc : 0 < c) (hN : n*c < N) :
    RankMenu.Rules (Colour N n) N (n+1) (1-1/(N:ℝ)) where
  base := none
  g k z m := rank c k z m
  A j k := match k with
    | none => pick N (seedQ n c) (fun y => if y = 0 then N else seedQ n c y) j
    | some p => pick N (fun y => if h : y < n+2 then (p.1.1 ⟨y,h⟩).val else 0)
      (fun y => if h : y < n+2 then (p.1.2 ⟨y,h⟩).val else 0) j
  B j k := match k with
    | none => ∅
    | some p => soft N (fun y => if h : y < n+2 then (p.1.1 ⟨y,h⟩).val else 0)
      (fun y => if h : y < n+2 then (p.1.2 ⟨y,h⟩).val else 0) j
  bounded k z m := by
    cases k with
    | none => exact Nat.lt_succ_of_le (level_le _)
    | some p =>
      simp only [rank]
      exact Nat.lt_succ_of_le (act_le (min_le_right m n))
  upper j hj k z m := by
    cases k with
    | none => rfl
    | some p =>
      have h := p.2
      generalize hq : (fun y => if h : y < n+2 then (p.1.1 ⟨y,h⟩).val else 0) = Q at h
      generalize ht : (fun y => if h : y < n+2 then (p.1.2 ⟨y,h⟩).val else 0) = T at h
      simp only [rank,hq,ht]
      have key : ∀ t, j < t → (t ≤ act n Q T z (min m n) ↔ t ≤ act n Q T z (min (max j m) n)) := by
        intro t ht
        by_cases tn : t ≤ n
        · rw [le_act h (by omega) tn (min_le_right _ _),le_act h (by omega) tn (min_le_right _ _)]
          by_cases a : min m n < t
          · rw [if_pos a,if_pos (by omega)]
          · rw [if_neg a,if_neg (by omega),show min (max j m) n = min m n by omega]
        · have a := act_le (Q:=Q) (T:=T) (z:=z) (min_le_right m n)
          have b := act_le (Q:=Q) (T:=T) (z:=z) (min_le_right (max j m) n)
          omega
      have a := key (act n Q T z (min m n))
      have b := key (act n Q T z (min (max j m) n))
      omega
  pass j hj k z hz := by
    cases k with
    | none =>
      have h := seed_valid N n c hc hN
      simp only [pick,mem_filter,mem_univ,true_and] at hz
      simp only [rank]
      rcases Nat.eq_zero_or_pos j with rfl|p
      · by_contra ne
        have := (le_level h (j:=1) (z:=z.val) le_rfl
          (by have := level_le (n:=n) (Q:=seedQ n c) z.val; omega)).mp (by omega)
        simp at hz; omega
      · rw [if_neg (by omega)] at hz
        exact level_eq h p (by omega) hz.1 hz.2
    | some p =>
      simp only [pick,mem_filter,mem_univ,true_and] at hz
      simp only [rank,act,show min j n = j by omega]
      rw [if_neg (by simpa using hz.1),if_pos hz.2]
  force j hj k z hz hb m hm := by
    cases k with
    | none =>
      have h := seed_valid N n c hc hN
      simp only [pick,mem_filter,mem_univ,true_and] at hz
      simp only [rank]
      rcases Nat.eq_zero_or_pos j with rfl|p
      · by_contra ne
        have := (le_level h (j:=1) (z:=z.val) le_rfl
          (by have := level_le (n:=n) (Q:=seedQ n c) z.val; omega)).mp (by omega)
        simp at hz; omega
      · rw [if_neg (by omega)] at hz
        exact level_eq h p (by omega) hz.1 hz.2
    | some p =>
      have h := p.2
      generalize hq : (fun y => if h : y < n+2 then (p.1.1 ⟨y,h⟩).val else 0) = Q at h
      generalize ht : (fun y => if h : y < n+2 then (p.1.2 ⟨y,h⟩).val else 0) = T at h
      simp only [hq,ht] at hz hb
      simp only [rank,hq,ht,show min m n = m by omega]
      have hz' := hz
      simp only [pick,mem_filter,mem_univ,true_and] at hz'
      by_cases e : m = j
      · subst e; rw [act,if_neg (by omega),if_pos hz'.2]
      have z0 : ¬(j ≠ 0 ∧ Q j ≤ z.val) := fun w => hb (mem_filter.mpr ⟨hz,w⟩)
      have zj : z.val < Q j := by omega
      have mono := h.anti (a:=m+1) (b:=j) (by omega) (by omega) (by omega)
      rw [act,if_pos (by omega)]
      exact level_eq h (by omega) (by omega) hz'.1 zj
  live j hj k := by
    cases k with
    | none =>
      have h := seed_valid N n c hc hN
      rcases Nat.eq_zero_or_pos j with rfl|p
      · exact ⟨⟨seedQ n c 1,h.room⟩,by simp [pick]⟩
      · have s := h.step j p (by omega)
        have l := h.low j p (by omega)
        exact ⟨⟨seedQ n c (j+1),by omega⟩,by simp [pick,show j ≠ 0 by omega]; omega⟩
    | some p =>
      obtain ⟨x,hx,_⟩ := exists_of_ssubset (soft_ssub p.2 hj)
      exact ⟨x,hx⟩
  small j hj k := by
    have np : 0 < N := by omega
    cases k with
    | none =>
      have : (1:ℝ)/N ≤ 1 := by
        rw [div_le_one (by exact_mod_cast np)]; exact_mod_cast np
      simp only [card_empty,Nat.cast_zero]
      exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
    | some p => exact ratio_small np (soft_ssub p.2 hj)
  changeAt j hj k z a b hab ha hb := by
    cases k with
    | none => exact absurd (hb.trans_lt ha) (lt_irrefl _)
    | some p =>
      have h := p.2
      generalize hq : (fun y => if h : y < n+2 then (p.1.1 ⟨y,h⟩).val else 0) = Q at h
      generalize ht : (fun y => if h : y < n+2 then (p.1.2 ⟨y,h⟩).val else 0) = T at h
      simp only [rank,hq,ht] at ha hb ⊢
      have j1 : 1 ≤ j := by omega
      rw [le_act h j1 (by omega) (min_le_right _ _)] at hb
      have ha' := (le_act h (z:=z.val) j1 (by omega) (min_le_right a n)).not.mp (by omega)
      by_cases bj : b < j
      · rw [if_pos (by omega)] at hb
        by_cases aj : a < j
        · rw [if_pos (by omega)] at ha'; omega
        · have : a = j := by omega
          subst this
          rw [if_neg (by omega),show min a n = a by omega] at ha'
          have := h.low a j1 (by omega)
          omega
      have aj : a < j := by
        by_contra q
        have : a = b := by omega
        subst this
        rw [if_neg (by omega)] at ha' hb; omega
      have bj' : b = j := by omega
      subst bj'
      rw [if_neg (by omega),show min b n = b by omega] at hb
      rw [if_pos (by omega)] at ha'
      refine ⟨aj,rfl,?_⟩
      have := h.anti (a:=b) (b:=b+1) j1 (by omega) (by omega)
      simp only [pick,mem_filter,mem_univ,true_and]
      omega

end EchoRank

namespace EchoRank
section plan
variable {N n c : ℕ} (f : ℕ → ℝ)

lemma fill_le (hn : n < N) : ∀ k ≤ n, fill N n c f k ≤ N-(n+1-k) := by
  intro k hk
  cases k with
  | zero => simp [fill]
  | succ k =>
    rw [fill]
    exact (min_le_left _ _).trans (by omega)

lemma fill_lt (hn : n < N) (k : ℕ) (hk : k < n) : fill N n c f k < fill N n c f (k+1) := by
  have a := fill_le (c:=c) f hn k hk.le
  rw [fill]
  refine lt_min (by omega) ?_
  exact Nat.lt_add_of_pos_right (lt_of_lt_of_le Nat.one_pos (le_max_left _ _))

lemma fresh_le (hn : n < N) (y : ℕ) : fresh N n c f y ≤ N := by
  unfold fresh
  rcases Nat.lt_or_ge n (n+1-y) with a|a
  · have : n+1-y = n+1 := by omega
    rw [this,fill]
    exact (min_le_left _ _).trans (by omega)
  · exact (fill_le (c:=c) f hn _ a).trans (by omega)

lemma plan_valid (hn : n < N) : Valid N n (fresh N n c f) (echo N n c f) := by
  have fl := fresh_le (c:=c) f hn
  constructor
  · simp [fresh,fill]
  · intro y h1 h2
    unfold fresh
    have := fill_lt (c:=c) f hn (n+1-(y+1)) (by omega)
    rwa [show n+1-(y+1)+1 = n+1-y by omega] at this
  · unfold fresh
    have := fill_le (c:=c) f hn n le_rfl
    simp only [Nat.add_sub_cancel]
    omega
  · intro y h1 h2
    unfold echo
    rw [if_neg (by omega)]
    split_ifs
    · exact fl y
    · exact le_max_left _ _
  · intro y hy
    unfold echo
    split_ifs with a b
    · exact le_rfl
    · exact le_rfl
    · refine max_le (fl y) ?_
      have q := fl (y+1)
      have q' : (0:ℝ) ≤ (N:ℝ)-fresh N n c f (y+1) := by
        have : (fresh N n c f (y+1):ℝ) ≤ N := by exact_mod_cast q
        linarith
      push Not at b
      have fp : 0 < f y := by
        by_contra w
        have := mul_nonpos_of_nonneg_of_nonpos q' (not_lt.mp w)
        have : (0:ℝ) ≤ c := Nat.cast_nonneg _
        linarith
      have : (c:ℝ)/f y ≤ ((N-fresh N n c f (y+1) : ℕ):ℝ) := by
        rw [div_le_iff₀ fp,Nat.cast_sub q]; exact b.le
      have := Nat.floor_le_of_le this
      omega
  · simp [echo]

/-- the planned pass threshold loses little when the law is only approximately known -/
lemma echo_lower (hc : 0 < c) (hn : n < N) (F : ℕ → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (y : ℕ)
    (near : |f y - F y| ≤ δ) (nonneg : 0 ≤ F y) :
    (if y = 0 ∨ N*F y ≤ c then (1:ℝ) else c/(N*F y)) - (N*δ/c+1/N) ≤ (echo N n c f y:ℝ)/N := by
  have cp : (0:ℝ) < c := by exact_mod_cast hc
  have np : (0:ℝ) < N := by exact_mod_cast (Nat.zero_le n).trans_lt hn
  have e0 : 0 ≤ N*δ/c+1/(N:ℝ) := by positivity
  have le1 : (if y = 0 ∨ N*F y ≤ c then (1:ℝ) else c/(N*F y)) ≤ 1 := by
    split_ifs with h
    · exact le_rfl
    · push Not at h
      exact (div_le_one (by linarith)).mpr h.2.le
  unfold echo
  by_cases a : y = 0
  · rw [if_pos (Or.inl a),if_pos a,div_self np.ne']; linarith
  rw [if_neg a]
  by_cases b : ((N:ℝ)-fresh N n c f (y+1))*f y ≤ c
  · rw [if_pos b,div_self np.ne']; linarith
  rw [if_neg b]
  · push Not at b
    have fp : 0 < f y := by
      by_contra w
      have q' : (0:ℝ) ≤ (N:ℝ)-fresh N n c f (y+1) := by
        have : (fresh N n c f (y+1):ℝ) ≤ N := by exact_mod_cast fresh_le (c:=c) f hn (y+1)
        linarith
      have := mul_nonpos_of_nonneg_of_nonpos q' (not_lt.mp w)
      linarith
    have fl : (c:ℝ)/f y - 1 ≤ ((max (fresh N n c f y) (fresh N n c f (y+1) + ⌊(c:ℝ)/f y⌋₊) : ℕ):ℝ) := by
      have h1 := Nat.lt_floor_add_one ((c:ℝ)/f y)
      have h2 : (⌊(c:ℝ)/f y⌋₊ : ℕ) ≤ max (fresh N n c f y) (fresh N n c f (y+1) + ⌊(c:ℝ)/f y⌋₊) :=
        le_max_of_le_right (Nat.le_add_left _ _)
      have h3 : ((⌊(c:ℝ)/f y⌋₊ : ℕ):ℝ) ≤ _ := Nat.cast_le.mpr h2
      linarith
    have up : f y ≤ F y+δ := by linarith [(abs_le.mp near).2]
    have g : (c:ℝ)/(N*(F y+δ)) - 1/N ≤ ((max (fresh N n c f y) (fresh N n c f (y+1) + ⌊(c:ℝ)/f y⌋₊) : ℕ):ℝ)/N := by
      rw [le_div_iff₀ np]
      have : (c:ℝ)/(F y+δ) ≤ c/f y := div_le_div_of_nonneg_left cp.le fp up
      have e : ((c:ℝ)/(N*(F y+δ)) - 1/N)*N = c/(F y+δ) - 1 := by
        have : F y+δ ≠ 0 := by linarith
        field_simp
      rw [e]; linarith
    refine le_trans ?_ g
    have Dp : 0 < F y+δ := by linarith
    by_cases h : y = 0 ∨ N*F y ≤ c
    · rw [if_pos h]
      have h : N*F y ≤ c := h.resolve_left a
      have : 1 - N*δ/c ≤ (c:ℝ)/(N*(F y+δ)) := by
        rw [le_div_iff₀ (by positivity)]
        have w : 0 ≤ N*δ/(c:ℝ) := by positivity
        have e : N*δ/(c:ℝ)*c = N*δ := by field_simp
        by_cases s : 0 ≤ 1 - N*δ/(c:ℝ)
        · calc _ ≤ (1-N*δ/(c:ℝ))*(c+N*δ) := mul_le_mul_of_nonneg_left (by linarith) s
            _ ≤ c := by nlinarith [mul_nonneg w (by positivity : 0 ≤ N*δ)]
        · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans cp.le
      linarith
    · rw [if_neg h]
      push Not at h
      have h := h.2
      have Fp : 0 < F y := by
        by_contra w
        have : N*F y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos np.le (not_lt.mp w)
        linarith
      have : (c:ℝ)/(N*F y) - c/(N*(F y+δ)) ≤ N*δ/c := by
        rw [div_sub_div _ _ (by positivity) (by positivity),div_le_div_iff₀ (by positivity) cp]
        have z : (c:ℝ)*c ≤ (N*F y)*(N*(F y+δ)) :=
          mul_le_mul h.le (h.le.trans (mul_le_mul_of_nonneg_left (by linarith) np.le)) cp.le (by positivity)
        have := mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ N*δ)
        nlinarith
      linarith
end plan
end EchoRank

namespace EchoRank
open RankMenu RankForcing

noncomputable def pack {N n : ℕ} (Q T : ℕ → ℕ) (h : Valid N n Q T) : Colour N n :=
  some ⟨(fun y => Fin.ofNat (N+1) (Q y), fun y => Fin.ofNat (N+1) (T y)), by
    have q (y : ℕ) (h1 : 1 ≤ y) (h2 : y < n+2) : Q y % (N+1) = Q y := by
      apply Nat.mod_eq_of_lt
      have := h.anti le_rfl h1 (by omega)
      have := h.room
      omega
    have t (y : ℕ) (h2 : y ≤ n) : T y % (N+1) = T y :=
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le (h.high y h2))
    constructor
    · simp only [Fin.ofNat]; rw [dif_pos (by omega)]; simp [h.last]
    · intro y h1 h2
      simp only [Fin.ofNat]
      rw [dif_pos (by omega),dif_pos (by omega),q _ (by omega) (by omega),q _ h1 (by omega)]
      exact h.step y h1 h2
    · simp only [Fin.ofNat]; rw [dif_pos (by omega),q _ le_rfl (by omega)]; exact h.room
    · intro y h1 h2
      simp only [Fin.ofNat]
      rw [dif_pos (by omega),dif_pos (by omega),q _ h1 (by omega),t _ h2]
      exact h.low y h1 h2
    · intro y h2
      simp only [Fin.ofNat]
      rw [dif_pos (by omega),t _ h2]; exact h.high y h2
    · simp only [Fin.ofNat]; rw [dif_pos (by omega),t _ (by omega)]; exact h.zero⟩

lemma act_congr {n : ℕ} {Q Q' T T' : ℕ → ℕ} (hQ : ∀ y, 1 ≤ y → y < n+2 → Q y = Q' y)
    (hT : ∀ y ≤ n, T y = T' y) (z m : ℕ) (hm : m ≤ n) :
    act n Q T z m = act n Q' T' z m := by
  unfold act
  rw [hQ (m+1) (by omega) (by omega),hT m hm]
  have : level n Q z = level n Q' z := by
    unfold level
    apply le_antisymm
    · by_cases e : Nat.findGreatest (fun y => z < Q y) n = 0
      · omega
      · refine Nat.le_findGreatest (Nat.findGreatest_le _) ?_
        rw [← hQ _ (by omega) (by have := Nat.findGreatest_le (P := fun y => z < Q y) n; omega)]
        exact Nat.findGreatest_of_ne_zero (P := fun y => z < Q y) rfl e
    · by_cases e : Nat.findGreatest (fun y => z < Q' y) n = 0
      · omega
      · refine Nat.le_findGreatest (Nat.findGreatest_le _) ?_
        rw [hQ _ (by omega) (by have := Nat.findGreatest_le (P := fun y => z < Q' y) n; omega)]
        exact Nat.findGreatest_of_ne_zero (P := fun y => z < Q' y) rfl e
  rw [this]

lemma rank_pack {N n c : ℕ} {Q T : ℕ → ℕ} (h : Valid N n Q T) (z m : ℕ) (hm : m ≤ n) :
    rank c (pack Q T h) z m = act n Q T z m := by
  simp only [rank,pack,min_eq_left hm]
  refine act_congr ?_ ?_ z m hm
  · intro y h1 h2
    simp only [Fin.ofNat]
    rw [dif_pos h2]
    apply Nat.mod_eq_of_lt
    have := h.anti le_rfl h1 (by omega)
    have := h.room
    omega
  · intro y h2
    simp only [Fin.ofNat]
    rw [dif_pos (by omega)]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (h.high y h2))

noncomputable def freq {X : Type} [Fintype X] [DecidableEq X] {N : ℕ} (F : (X → Fin N) → ℕ) (y : ℕ) : ℝ :=
  ((univ.filter fun u => F u = y).card:ℝ) / Fintype.card (X → Fin N)

noncomputable def chooser (N n c : ℕ) (hn : n < N) : Selector (Colour N n) N :=
  fun _ _ _ F => pack _ _ (plan_valid (c:=c) (freq F) hn)

variable {X : Type} [Fintype X] [DecidableEq X] {N n : ℕ}

lemma freq_near (F G : (X → Fin N) → ℕ) (δ : ℝ) (hN : 0 < N)
    (h : ((mismatch F G).card:ℝ) ≤ δ*Fintype.card (X → Fin N)) (y : ℕ) :
    |freq F y - freq G y| ≤ δ := by
  have : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have p : (0:ℝ) < Fintype.card (X → Fin N) := by exact_mod_cast Fintype.card_pos
  have a (F G : (X → Fin N) → ℕ) (h : ((mismatch F G).card:ℝ) ≤ δ*Fintype.card (X → Fin N)) :
      freq F y - freq G y ≤ δ := by
    unfold freq
    rw [← sub_div,div_le_iff₀ p]
    have : (univ.filter fun u => F u = y) ⊆ (univ.filter fun u => G u = y) ∪ mismatch F G := by
      intro u hu
      simp only [mismatch,mem_union,mem_filter,mem_univ,true_and] at hu ⊢
      by_cases e : F u = G u
      · left; rw [← e]; exact hu
      · right; exact e
    have : ((univ.filter fun u => F u = y).card:ℝ) ≤ (univ.filter fun u => G u = y).card + (mismatch F G).card := by
      exact_mod_cast (card_le_card this).trans (card_union_le _ _)
    linarith
  have s : mismatch G F = mismatch F G := by
    ext u; simp [mismatch,ne_comm]
  have b := a G F (by rw [s]; exact h)
  rw [abs_le]; constructor <;> linarith [a F G h]

/-- the rate of a rule, as a kernel on ranks at most `n` -/
noncomputable def kern (n : ℕ) (g : X → Fin N → ℕ → ℕ) (v : X) (m y : ℕ) : ℝ :=
  ((univ.filter fun z : Fin N => min (g v z m) n = y).card:ℝ)/N

lemma rate_eq (g : ℕ → ℕ) (y : ℕ) :
    rate N g y = ((univ.filter fun z : Fin N => g z.val = y).card:ℝ)/N := by
  unfold rate
  congr 2
  refine (card_bij (fun (z : Fin N) _ => z.val) ?_ ?_ ?_).symm
  · intro z hz; simpa using hz
  · intro a _ b _ h; exact Fin.ext h
  · intro z hz
    simp only [mem_filter,mem_range] at hz
    exact ⟨⟨z,hz.1⟩,by simpa using hz.2,rfl⟩

variable {r : ℝ}

lemma law_eq (hN : 0 < N) (P : System X (Fin N) (n+1) r) (S : Finset X) (y : ℕ) :
    law n P.C (kern n P.g) S y = freq (fun u => S.sup (P.S u)) y := by
  classical
  have np : (0:ℝ) < N := by exact_mod_cast hN
  let enc : (X → Fin N) → (X → Fin (n+1)) := fun u v => ⟨P.S u v,P.bounded u v⟩
  have fib (s : X → Fin (n+1)) :
      (univ.filter fun u => enc u = s) =
        Fintype.piFinset fun v => univ.filter fun z : Fin N => min (P.g v z (top (P.C v) s)) n = (s v).val := by
    ext u
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · rintro rfl v
      have a : P.g v (u v) (top (P.C v) (enc u)) = P.S u v := (P.gate u v).symm
      rw [a]
      exact min_eq_left (Nat.lt_succ_iff.mp (P.bounded u v))
    · intro h
      have all : ∀ k, ∀ v, P.height v < k → P.S u v = (s v).val := by
        intro k
        induction k with
        | zero => intro v hv; omega
        | succ k ih =>
          intro v hv
          have a : (P.C v).sup (P.S u) = top (P.C v) s :=
            Finset.sup_congr rfl fun i hi => ih i (by have := P.dag v i hi; omega)
          rw [← h v,← a,← P.gate u v]
          exact (min_eq_left (Nat.lt_succ_iff.mp (P.bounded u v))).symm
      funext v
      exact Fin.ext (all _ v (Nat.lt_succ_self _))
  have mass_eq (s : X → Fin (n+1)) : mass P.C (kern n P.g) s =
      ((univ.filter fun u => enc u = s).card:ℝ)/Fintype.card (X → Fin N) := by
    rw [fib s,Fintype.card_piFinset]
    simp only [mass,kern,prod_div_distrib,Nat.cast_prod,Fintype.card_fun,Fintype.card_fin,
      prod_const,card_univ,Nat.cast_pow]
  unfold law freq
  rw [show (univ.filter fun u => S.sup (P.S u) = y).card =
    ∑ s : X → Fin (n+1), ((univ.filter fun u => S.sup (P.S u) = y).filter fun u => enc u = s).card from
      card_eq_sum_card_fiberwise (fun _ _ => mem_univ _),Nat.cast_sum,sum_div]
  refine sum_congr rfl fun s _ => ?_
  have e : ∀ u, enc u = s → S.sup (P.S u) = top S s := by
    rintro u rfl; rfl
  by_cases h : top S s = y
  · rw [if_pos h,mass_eq]
    congr 3
    ext u
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun q => ⟨(e u q).trans h,q⟩,fun q => q.2⟩
  · rw [if_neg h]
    have : ((univ.filter fun u => S.sup (P.S u) = y).filter fun u => enc u = s) = ∅ := by
      ext u
      simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
      rintro ⟨a,b⟩
      exact h ((e u b).symm.trans a)
    rw [this]; simp

lemma untouched (P : System X (Fin N) (n+1) r) (x : X) (u : X → Fin N) (z : Fin N) :
    ∀ k, ∀ v, P.height v < k → P.height v < P.height x →
      P.S (Function.update u x z) v = P.S u v := by
  intro k
  induction k with
  | zero => intro v hv; omega
  | succ k ih =>
    intro v hv hx
    rw [P.gate,P.gate,Function.update_of_ne (by rintro rfl; omega)]
    congr 1
    exact Finset.sup_congr rfl fun i hi => ih i (by have := P.dag v i hi; omega)
      ((P.dag v i hi).trans hx)

lemma split_mark (M : (X → Fin N) → ℕ) (x : X)
    (inv : ∀ u z, M (Function.update u x z) = M u) (y t : ℕ) (ht : t ≤ N) :
    N*(univ.filter fun u : X → Fin N => M u = y ∧ (u x).val < t).card =
      t*(univ.filter fun u : X → Fin N => M u = y).card := by
  have ct : (univ.filter fun z : Fin N => z.val < t).card = t := by
    rw [Fin.card_filter_val_lt,min_eq_right ht]
  have : ((univ.filter fun u : X → Fin N => M u = y ∧ (u x).val < t) ×ˢ (univ : Finset (Fin N))).card =
      ((univ.filter fun u : X → Fin N => M u = y) ×ˢ (univ.filter fun z : Fin N => z.val < t)).card := by
    refine card_nbij' (fun p => (Function.update p.1 x p.2,p.1 x))
      (fun p => (Function.update p.1 x p.2,p.1 x)) ?_ ?_ ?_ ?_
    · rintro ⟨u,z⟩ h
      simp only [coe_product,Set.mem_prod,mem_coe,mem_filter,mem_univ,true_and,and_true] at h ⊢
      exact ⟨(inv _ _).trans h.1,h.2⟩
    · rintro ⟨u,z⟩ h
      simp only [coe_product,Set.mem_prod,mem_coe,mem_filter,mem_univ,true_and,and_true,
        Function.update_self] at h ⊢
      exact ⟨(inv _ _).trans h.1,h.2⟩
    · rintro ⟨u,z⟩ _; simp [Function.update_idem]
    · rintro ⟨u,z⟩ _; simp [Function.update_idem]
  rw [card_product,card_product,ct,card_univ,Fintype.card_fin] at this
  linarith
end EchoRank

namespace EchoRank
open RankMenu RankForcing
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X] {N n c : ℕ} {r : ℝ}

lemma recent_anti (R : Rules (Colour N n) N (n+1) r) (ch : Selector (Colour N n) N) (δ : ℝ)
    (P : System X (Fin N) (n+1) r) : ∀ a, ∀ v, recent R ch δ P (a+1) v → recent R ch δ P a v := by
  intro a
  induction a with
  | zero => intro v _; trivial
  | succ a ih => intro v h; exact ⟨h.1,fun y hy => ih y (h.2 y hy)⟩

lemma recent_mono (R : Rules (Colour N n) N (n+1) r) (ch : Selector (Colour N n) N) (δ : ℝ)
    (P : System X (Fin N) (n+1) r) (v : X) {a b : ℕ} (h : a ≤ b)
    (hb : recent R ch δ P b v) : recent R ch δ P a v := by
  induction b, h using Nat.le_induction with
  | base => exact hb
  | succ b _ ih => exact ih (recent_anti R ch δ P b v hb)

lemma credited_marks (hc : 0 < c) (hN : n*c < N) (hn : n < N)
    (P : System X (Fin N) (n+1) (1-1/(N:ℝ))) (x : X) (f : ℕ → ℝ)
    (m : matchesAt (rules N n c hc hN) P x (pack _ _ (plan_valid (c:=c) f hn)))
    (u : X → Fin N) (y : ℕ) (hy : y < n) (top : (P.C x).sup (P.S u) = y)
    (lo : (u x).val < min (echo N n c f y) (echo N n c f (y+1))) :
    credit P.C P.A P.S (n+1) u x := by
  have V := plan_valid (c:=c) f hn
  have g : P.S u x = act n (fresh N n c f) (echo N n c f) (u x).val y := by
    rw [P.gate,m.1,top]
    exact rank_pack (c:=c) V _ _ hy.le
  have below : ∀ i ∈ P.C x, P.S u i ≤ y := fun i hi => top ▸ Finset.le_sup (f := P.S u) hi
  by_cases q : (u x).val < fresh N n c f (y+1)
  · left
    intro i hi
    refine (below i hi).trans_lt ?_
    have : y+1 ≤ P.S u x := by
      rw [g,act,if_pos q]
      exact (le_level V (by omega) (by omega)).mpr q
    omega
  · right
    have e : P.S u x = y := by
      rw [g,act,if_neg q,if_pos (by omega)]
    rw [e]
    refine ⟨by omega,⟨by omega,?_⟩,below⟩
    rw [m.2 (y+1)]
    have := V.step (y+1) (by omega) (by omega)
    change u x ∈ pick N _ _ (y+1)
    simp only [pick,mem_filter,mem_univ,true_and,Fin.ofNat]
    rw [dif_pos (by omega)]
    have h1 : fresh N n c f (y+1+1) % (N+1) = fresh N n c f (y+1+1) := Nat.mod_eq_of_lt (by have := V.high; have := fresh_le (c:=c) f hn (y+1+1); omega)
    have h2 : echo N n c f (y+1) % (N+1) = echo N n c f (y+1) := Nat.mod_eq_of_lt (by have := V.high (y+1) (by omega); omega)
    rw [dif_pos (by omega),h1,h2]
    omega

lemma kern_seed (hc : 0 < c) (hN : n*c < N) (P : System X (Fin N) (n+1) (1-1/(N:ℝ))) (v : X)
    (m : matchesAt (rules N n c hc hN) P v none) (a y : ℕ) :
    kern n P.g v a y = seedRate N n c a y := by
  unfold seedRate
  rw [rate_eq]
  unfold kern
  rw [m.1]
  have : ∀ z : Fin N, min ((rules N n c hc hN).g none z a) n = level n (seedQ n c) z.val :=
    fun z => min_eq_left (level_le _)
  simp only [this]

lemma kern_echo (hc : 0 < c) (hN : n*c < N) (hn : n < N)
    (P : System X (Fin N) (n+1) (1-1/(N:ℝ))) (v : X) (f : ℕ → ℝ)
    (m : matchesAt (rules N n c hc hN) P v (pack _ _ (plan_valid (c:=c) f hn)))
    (a : ℕ) (ha : a ≤ n) (y : ℕ) :
    kern n P.g v a y = echoRate N n c f a y := by
  unfold echoRate
  rw [rate_eq]
  unfold kern
  rw [m.1]
  have : ∀ z : Fin N, min ((rules N n c hc hN).g (pack _ _ (plan_valid (c:=c) f hn)) z a) n =
      act n (fresh N n c f) (echo N n c f) z.val a := fun z => by
    have e : (rules N n c hc hN).g (pack _ _ (plan_valid (c:=c) f hn)) z a =
      act n (fresh N n c f) (echo N n c f) z.val a := rank_pack (c:=c) (plan_valid (c:=c) f hn) _ _ ha
    rw [e]; exact min_eq_left (act_le ha)
  simp only [this]

lemma kern_nonneg (g : X → Fin N → ℕ → ℕ) (v : X) (m y : ℕ) : 0 ≤ kern n g v m y := by
  unfold kern; positivity

lemma kern_sum (hN : 0 < N) (g : X → Fin N → ℕ → ℕ) (v : X) (m : ℕ) :
    ∑ y ∈ range (n+1), kern n g v m y = 1 := by
  unfold kern
  rw [← sum_div,← Nat.cast_sum,
    ← card_eq_sum_card_fiberwise (f := fun z => min (g v z m) n) (s := univ) (t := range (n+1))
      (fun z _ => by simp)]
  simp only [card_univ,Fintype.card_fin]
  exact div_self (by exact_mod_cast hN.ne')

lemma credit_near (hc : 0 < c) (hn : n < N) (f F : ℕ → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (near : ∀ y, |f y - F y| ≤ δ) (pos : ∀ y, 0 ≤ F y) (tot : ∑ y ∈ range n, F y ≤ 1) :
    payoff N n c F - (N*δ/c+1/N) ≤
      ∑ y ∈ range n, F y * ((min (echo N n c f y) (echo N n c f (y+1)) : ℕ):ℝ)/N := by
  have e0 : 0 ≤ N*δ/c+1/(N:ℝ) := by positivity
  have np : (0:ℝ) < N := by exact_mod_cast (Nat.zero_le n).trans_lt hn
  have b := fun y => echo_lower (c:=c) f hc hn F δ hδ y (near y) (pos y)
  have : payoff N n c F ≤ ∑ y ∈ range n, (F y * ((min (echo N n c f y) (echo N n c f (y+1)) : ℕ):ℝ)/N
      + F y*(N*δ/c+1/N)) := by
    unfold payoff
    refine sum_le_sum fun y _ => ?_
    rw [mul_div_assoc,← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (pos y)
    have a1 := b y
    have a2 := b (y+1)
    rw [Nat.cast_min,← min_div_div_right np.le]
    rcases le_total ((echo N n c f y:ℝ)/N) ((echo N n c f (y+1):ℝ)/N) with h|h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith)
  rw [sum_add_distrib,← sum_mul] at this
  have := mul_le_mul_of_nonneg_right tot e0
  linarith

lemma freq_nonneg (F : (X → Fin N) → ℕ) (y : ℕ) : 0 ≤ freq F y := by unfold freq; positivity

lemma freq_sum (hN : 0 < N) (F : (X → Fin N) → ℕ) (k : ℕ) : ∑ y ∈ range k, freq F y ≤ 1 := by
  have : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have p : (0:ℝ) < Fintype.card (X → Fin N) := by exact_mod_cast Fintype.card_pos
  unfold freq
  rw [← sum_div,div_le_one p,← Nat.cast_sum]
  have : ∑ y ∈ range k, (univ.filter fun u => F u = y).card =
      ((range k).biUnion fun y => univ.filter fun u => F u = y).card := by
    rw [card_biUnion]
    intro a _ b _ h
    exact disjoint_left.mpr fun u h1 h2 => h ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  rw [this]
  exact_mod_cast card_le_univ _

theorem adequate_of_bound (l : ℕ) (δ δ' β : ℝ) (hc : 0 < c) (hN : n*c < N) (hn : n < N)
    (hδ : 0 ≤ δ') (dd : δ' ≤ δ) (B : condorcet_echo_bound N n c l δ β) :
    adequate (rules N n c hc hN) (chooser N n c hn) δ' l (β-(N*δ'/c+1/N)) := by
  intro X _ _ P x cal rec
  let R := rules N n c hc hN
  let ch := chooser N n c hn
  have N0 : 0 < N := (Nat.zero_le n).trans_lt hn
  have np : (0:ℝ) < N := by exact_mod_cast N0
  have : Nonempty (Fin N) := ⟨⟨0,N0⟩⟩
  have p : (0:ℝ) < Fintype.card (X → Fin N) := by exact_mod_cast Fintype.card_pos
  let age : X → ℕ := fun v => Nat.findGreatest (fun a => recent R ch δ' P a v) l
  have ager (v : X) : recent R ch δ' P (age v) v :=
    Nat.findGreatest_spec (P := fun a => recent R ch δ' P a v) (Nat.zero_le l) trivial
  have key := B X P.C P.height age (kern n P.g) P.dag P.degree
    (fun v m hm => ⟨fun y => kern_nonneg _ _ _ _,
      kern_sum N0 _ v m⟩)
    (by
      intro v i hi
      by_contra h
      push Not at h
      have r1 : recent R ch δ' P (age i+1+1) v := recent_mono R ch δ' P v h (ager v)
      have : age i + 1 ≤ age i := Nat.le_findGreatest
        (by have : age v ≤ l := Nat.findGreatest_le _; omega) (r1.2 i hi)
      omega)
    (by
      intro v hv
      obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
      have r1 := ager v
      rw [ha] at r1
      rcases r1.1 with b|⟨ne,pred,close,mt⟩
      · exact Or.inl fun m _ y _ => kern_seed hc hN P v b m y
      · refine Or.inr ⟨ne,freq pred,fun y => ?_,fun m hm y _ => kern_echo hc hN hn P v _ mt m hm y⟩
        rw [law_eq N0]
        exact (freq_near _ _ _ N0 close y).trans dd)
    (P.C x) (P.degree x)
    (fun i hi => Nat.le_findGreatest le_rfl (rec.2 i hi))
  obtain ⟨_,pred,close,mt⟩ := cal
  let f := freq pred
  let M := fun u : X → Fin N => (P.C x).sup (P.S u)
  have lawM : law n P.C (kern n P.g) (P.C x) = freq M := funext fun y => law_eq N0 P _ y
  rw [lawM] at key
  have cn := credit_near hc hn f (freq M) δ' hδ (freq_near _ _ _ N0 close)
    (freq_nonneg M) (freq_sum N0 M n)
  have inv : ∀ u z, M (Function.update u x z) = M u := fun u z =>
    Finset.sup_congr rfl fun i hi =>
      EchoRank.untouched (n:=n) P x u z (P.height i+1) i (Nat.lt_succ_self _) (P.dag x i hi)
  let t := fun y => min (echo N n c f y) (echo N n c f (y+1))
  let W := fun y => univ.filter fun u : X → Fin N => M u = y ∧ (u x).val < t y
  have V := plan_valid (c:=c) f hn
  have cardW (y : ℕ) (hy : y ∈ range n) : ((W y).card:ℝ) =
      freq M y * (t y:ℝ)/N * Fintype.card (X → Fin N) := by
    have hy := mem_range.mp hy
    have := split_mark M x inv y (t y) ((min_le_left _ _).trans (V.high y hy.le))
    have : (N:ℝ)*(W y).card = t y * (univ.filter fun u : X → Fin N => M u = y).card := by exact_mod_cast this
    unfold freq
    field_simp
    linarith
  have disj : ((range n).biUnion W).card = ∑ y ∈ range n, (W y).card := by
    apply card_biUnion
    intro a _ b _ h
    exact disjoint_left.mpr fun u h1 h2 => h ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
  have sub : (range n).biUnion W ⊆ univ.filter fun u : X → Fin N => credit P.C P.A P.S (n+1) u x := by
    intro u hu
    obtain ⟨y,hy,hw⟩ := mem_biUnion.mp hu
    obtain ⟨h1,h2⟩ := (mem_filter.mp hw).2
    rw [mem_filter]
    exact ⟨mem_univ _,credited_marks hc hN hn P x f mt u y (mem_range.mp hy) h1 h2⟩
  have cs : ((univ.filter fun u : X → Fin N => credit P.C P.A P.S (n+1) u x).card:ℝ) ≥
      ∑ y ∈ range n, ((W y).card:ℝ) := by
    rw [← Nat.cast_sum,← disj]
    exact_mod_cast card_le_card sub
  rw [sum_congr rfl cardW,← sum_mul] at cs
  refine le_trans (mul_le_mul_of_nonneg_right ?_ p.le) cs
  linarith

end EchoRank

theorem condorcet_dimension_gt_four_of_echo_bound (N n c l : ℕ) (δ β : ℝ)
    (hc : 0 < c) (hN : n*c < N) (hn : n < N) (hδ : 0 < δ) (hβ : 1/2+1/(N:ℝ) < β)
    (B : condorcet_echo_bound N n c l δ β) :
    ∃ (v m : ℕ) (P : Fin v → Equiv.Perm (Fin m)), 0 < v ∧
      ∀ S : Finset (Fin m), S.card ≤ 4 → ¬ is_condorcet_winning_set P S := open EchoRank in by
  classical
  have N0 : 0 < N := (Nat.zero_le n).trans_lt hn
  have np : (0:ℝ) < N := by exact_mod_cast N0
  have cp : (0:ℝ) < c := by exact_mod_cast hc
  let gap := β-1/2-1/(N:ℝ)
  have gp : 0 < gap := by unfold gap; linarith
  let D : ℝ := N/c+2
  have Dp : 0 < D := by positivity
  let δ' := min δ (gap/(2*D))
  have dp : 0 < δ' := lt_min hδ (by positivity)
  have dl : δ'*D ≤ gap/2 := by
    calc _ ≤ gap/(2*D)*D := mul_le_mul_of_nonneg_right (min_le_right _ _) Dp.le
      _ = _ := by field_simp
  let β' := β-(N*δ'/c+1/N)
  have mar : 1/2 + gap/2 ≤ β'-5*(δ'/4) := by
    have e : δ'*D = N*δ'/c + 2*δ' := by unfold D; field_simp
    unfold β'
    have : gap = β-1/2-1/(N:ℝ) := rfl
    linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (1/gap)
  have kp : (0:ℝ) < k := (by positivity : (0:ℝ) < 1/gap).trans hk
  have k0 : 0 < k := by exact_mod_cast kp
  have kg : 1 < k*gap := by rwa [div_lt_iff₀ gp] at hk
  have r0 : (0:ℝ) ≤ 1-1/N := by
    have : (1:ℝ)/N ≤ 1 := by rw [div_le_one np]; exact_mod_cast N0
    linarith
  have r1 : (1:ℝ)-1/N < 1 := by
    have : (0:ℝ) < 1/N := by positivity
    linarith
  obtain ⟨v,m,P,hv,h⟩ := condorcet_four_opposition_of_rank_calibration k (2*k) l N (n+1)
    k0 (by omega) N0 (1-1/(N:ℝ)) (δ'/4) β' r0 r1 (by positivity) (rules N n c hc hN)
    (chooser N n c hn) (by
      rw [show 4*(δ'/4) = δ' by ring]
      exact adequate_of_bound l δ δ' β hc hN hn dp.le (min_le_left _ _) B)
    (by
      push_cast
      have := mul_le_mul_of_nonneg_left mar (by positivity : (0:ℝ) ≤ 2*k)
      nlinarith)
  refine ⟨v,m,P,hv,fun S hS w => ?_⟩
  obtain ⟨x,xs,hx⟩ := h S hS
  have a := w x xs
  have b := Nat.le_of_mul_le_mul_left (hx.trans_eq (by rw [mul_comm 2 k,mul_assoc])) k0
  refine absurd a (not_lt.mpr ?_)
  refine b.trans (le_of_eq ?_)
  congr!
