import AFTD.Prelude

/-!
# condorcet_rank_shared_floor_obstruction

Topic: social_choice   Node: 234e94805ec2

Provenance: helper lemma. OP-4157, harvest IN-2926. IN-2651, experiments 76143–45, section 7 of state/campaigns/condorcet_four_tools/capped_schedule.md. Finite witnesses for the shared rank floor test.

At cutoffs 3/5 and 29/40 two nested mask laws of weight 20000 meet the product lower bounds at both cutoffs except for the lower-cutoff test on mask 60, where the required masses are 2000 and 2592 respectively. For every floor r between 1/10 and (3/5)^4 a mixture attains mass at least 20000r there and bounds the sum of the union and intersection counts in the shared triple test by 4500 + 20000r − 14.
-/

namespace RankRepeat
abbrev Law := List (ℕ × ℕ × ℕ)
def mass : Law → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | (l,h,w)::t, a,b =>
    (if a &&& l = a ∧ b &&& h = b then w else 0) + mass t a b
def bits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, s => s%2 + bits n (s/2)

def counts (D : Law) (r s : ℕ) :=
  (s = 60 ∨ 20000*3^(bits 6 s) ≤ 5^(bits 6 s)*mass D s 0) ∧
  20000*29^(bits 6 s) ≤ 40^(bits 6 s)*mass D 0 s ∧
  (s = 60 → r ≤ mass D s 0)

def Good (D : Law) (r : ℕ) :=
  mass D 0 0 = 20000 ∧
  (∀ t ∈ D, t.2.1 < 64 ∧ (t.1 &&& t.2.1) = t.1) ∧
  (∀ i : Fin 6, mass D (2^i.val) 0=12000 ∧ mass D 0 (2^i.val)=14500) ∧
  (∀ i : Fin 64, counts D r i.val) ∧
  mass D 7 0 + mass D 0 60 + mass D 63 0 + 14 ≤ 4500 + r + mass D 7 60

def first : Law := [
  (0,3,834),(0,59,853),(3,3,679),(3,7,1),(4,28,12),
  (4,44,12),(4,52,12),(5,5,749),(6,6,749),(7,7,1),
  (7,63,748),(27,31,833),(28,28,357),(28,31,271),(29,29,507),
  (30,30,507),(31,63,875),(43,47,833),(44,44,357),(44,47,271),
  (45,45,507),(46,46,507),(47,63,875),(51,55,833),(52,52,357),
  (52,55,271),(53,53,507),(54,54,507),(55,63,875),(56,56,1513),
  (59,59,1621),(61,61,610),(62,62,610),(63,63,946)]

def last : Law := [
  (0,3,833),(0,59,854),(3,3,680),(3,7,1),(4,4,1),
  (4,28,7),(4,44,7),(4,52,7),(5,5,871),(6,6,871),
  (7,63,731),(27,31,833),(28,28,378),(28,31,271),(29,29,377),
  (30,30,377),(31,63,901),(43,47,833),(44,44,378),(44,47,271),
  (45,45,377),(46,46,377),(47,63,901),(51,55,833),(52,52,378),
  (52,55,271),(53,53,377),(54,54,377),(55,63,901),(56,56,1513),
  (59,59,1620),(61,61,829),(62,62,829),(63,63,935)]


set_option maxRecDepth 5000
set_option maxHeartbeats 3000000
lemma low : Good first 2000 := by
  unfold Good counts
  decide +kernel
lemma high : Good last 2592 := by
  unfold Good counts
  decide +kernel

noncomputable def mix (A B : Law) (t : ℝ) (i j : ℕ) : ℝ :=
  (1-t)*(mass A i j : ℝ)+t*(mass B i j : ℝ)
end RankRepeat

theorem condorcet_rank_shared_floor_obstruction :
    ∃ A B : RankRepeat.Law, RankRepeat.Good A 2000 ∧ RankRepeat.Good B 2592 ∧
      ∀ r : ℝ, 1/10 ≤ r → r ≤ (3/5)^4 →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        20000*r ≤ RankRepeat.mix A B t 60 0 ∧
        RankRepeat.mix A B t 7 0 + RankRepeat.mix A B t 0 60 +
          RankRepeat.mix A B t 63 0 + 14 ≤
          4500 + 20000*r + RankRepeat.mix A B t 7 60 := by
  refine ⟨RankRepeat.first,RankRepeat.last,RankRepeat.low,RankRepeat.high,?_⟩
  intro r rp rh
  let t := (20000*r-2000)/592
  have tp : 0 ≤ t := by unfold t; linarith only [rp]
  have th : t ≤ 1 := by unfold t; linarith only [rh]
  have eq : 20000*r = (1-t)*2000+t*2592 := by unfold t; ring
  refine ⟨t,tp,th,?_,?_⟩
  · have a : (2000:ℝ) ≤ RankRepeat.mass RankRepeat.first 60 0 := by
      exact_mod_cast ((RankRepeat.low.2.2.2.1 ⟨60,by decide⟩).2.2 rfl)
    have b : (2592:ℝ) ≤ RankRepeat.mass RankRepeat.last 60 0 := by
      exact_mod_cast ((RankRepeat.high.2.2.2.1 ⟨60,by decide⟩).2.2 rfl)
    rw [eq]
    exact add_le_add (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr th))
      (mul_le_mul_of_nonneg_left b tp)
  · have e (D : RankRepeat.Law) (n : ℕ) (h : RankRepeat.Good D n) :
        (RankRepeat.mass D 7 0 : ℝ)+RankRepeat.mass D 0 60+RankRepeat.mass D 63 0+14 ≤
        4500+(n:ℝ)+RankRepeat.mass D 7 60 := by exact_mod_cast h.2.2.2.2
    have a := e _ _ RankRepeat.low
    have b := e _ _ RankRepeat.high
    norm_num at a b
    unfold RankRepeat.mix
    linarith only [eq,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr th),
      mul_le_mul_of_nonneg_left b tp]
