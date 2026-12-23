import AFTD.Prelude

/-!
# mms_cross_intersection_reveal

Topic: fair_division   Node: 7aef537a8caa

Provenance: helper lemma. OP-4106, session 4 of subadditive_half_mms. Derived here for the protected loss argument in state/campaigns/subadditive_half_mms/session4.md. Compare arXiv:2612.31277 §4, arXiv:1904.02595 and arXiv:2610.29044 on direct products and arXiv:2203.13379 on spread families.

For words of length r on q symbols let Q be a property of a set of remaining coordinates and a family of words. Assume whenever Q holds and both sets are nonempty we can pick a remaining coordinate whose every symbol slice contains at most a p fraction of the family and still satisfies Q with that coordinate removed, for 0 ≤ p ≤ 1/2. Suppose Q holds for S,G. Suppose F is contained in G and every F,H pair agrees somewhere in S. For each coordinate in S, each symbol used by F there is used by at most B words in H there, with B nonnegative. Then (1−2p)^|S| times |F||H| is at most 8B|F| times the difference of the natural logs of |G| and |F|, with log zero interpreted as zero.
-/

set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
namespace MmsReveal
noncomputable section
open Finset Real
open scoped BigOperators

def pot (g f : ℝ) := f * (log g - log f)

lemma tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x*(log x - log y) - x + y ≥ 0 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have e := (le_div_iff₀ hx).mp (show log y - log x + 1 ≤ y/x by linarith)
  linarith only [e]

lemma tangent_heavy {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (high : 2*y ≤ x) :
    x ≤ 8 * (x*(log x - log y) - x + y) := by
  have e := tangent hx (show 0 < 2*y by positivity)
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hy.ne'] at e
  have h : (5:ℝ)/8 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  linarith only [e,high,mul_le_mul_of_nonneg_left h hx.le]

lemma step {m u g f h b p t : ℝ}
    (hm : 0 < m) (hu : 0 < u) (hg : 0 ≤ g) (hf : 0 ≤ f) (hh : 0 ≤ h)
    (hb : 0 ≤ b) (hp : 0 ≤ p) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (small : g ≤ p*u) (sub : f ≤ g) (lim : 0 < f → h ≤ b) :
    t*(f*h) + 8*b*pot g f ≤
      t*(2*p*m*h) + 8*b*(f*(log u - log m) - f + (m/u)*g) := by
  by_cases e : f = 0
  · rw [e]
    simp only [pot,zero_mul,mul_zero,sub_zero,add_zero,zero_add]
    positivity
  have fp := lt_of_le_of_ne hf (Ne.symm e)
  have gp := fp.trans_le sub
  let y := (m/u)*g
  have yp : 0 < y := by unfold y; positivity
  have lg : log y = log m - log u + log g := by
    unfold y
    rw [Real.log_mul (by positivity) gp.ne',Real.log_div hm.ne' hu.ne']
  let cost := f*(log f - log y) - f + y
  have balance : f*(log u-log m)-f+(m/u)*g = pot g f + cost := by
    unfold pot cost
    rw [lg]
    unfold y
    ring
  rw [balance]
  have lo : 0 ≤ cost := tangent fp yp
  by_cases high : 2*y ≤ f
  · have fee : f ≤ 8*cost := tangent_heavy fp yp high
    have z := mul_le_mul fee (lim fp) hh (by positivity)
    have a' := mul_le_mul_of_nonneg_right ht' (mul_nonneg hf hh)
    linarith only [a',z,show 0 ≤ t*(2*p*m*h) by positivity]
  have yb : y ≤ p*m := by
    have v := mul_le_mul_of_nonneg_left small (show 0 ≤ m/u by positivity)
    unfold y
    exact v.trans_eq (by field_simp)
  have fb : f ≤ 2*p*m := by linarith
  have z := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right fb hh) ht
  linarith only [z,mul_nonneg hb lo]

variable {q : ℕ} {r : Type} [Fintype r] [DecidableEq r]
abbrev Word (q : ℕ) (r : Type) := r → Fin q
abbrev Words (q : ℕ) (r : Type) := Finset (Word q r)

def slice (U : Words q r) (i : r) (a : Fin q) := U.filter fun x => x i = a
def avoid (U : Words q r) (i : r) (a : Fin q) := U.filter fun x => x i ≠ a
def wt (U : Words q r) : ℝ := U.card

lemma split_sum (U : Words q r) (i : r) :
    ∑ a, wt (slice U i a) = wt U := by
  have e : U.card = ∑ a, (U.filter fun x => x i = a).card :=
    card_eq_sum_card_fiberwise (f := fun x : Word q r => x i) (fun _ _ => mem_univ _)
  unfold wt slice
  exact_mod_cast e.symm

lemma split_one (U : Words q r) (i : r) (a : Fin q) :
    wt (avoid U i a) = wt U - wt (slice U i a) := by
  have e : (slice U i a).card + (avoid U i a).card = U.card :=
    card_filter_add_card_filter_not _
  rw [eq_sub_iff_add_eq,add_comm]
  unfold wt
  exact_mod_cast e

lemma nonneg (F : Words q r) : 0 ≤ wt F := by unfold wt; positivity

lemma pos {F : Words q r} (h : F.Nonempty) : 0 < wt F := by
  unfold wt
  exact_mod_cast card_pos.mpr h

lemma cost_nonneg {F G : Words q r} (sub : F ⊆ G) : 0 ≤ pot (wt G) (wt F) := by
  rcases F.eq_empty_or_nonempty with e|e
  · simp [e,pot,wt]
  exact mul_nonneg (nonneg _) (sub_nonneg.mpr (Real.log_le_log (pos e)
    (by unfold wt; exact_mod_cast card_le_card sub)))

lemma expose {p b : ℝ} (hp : 0 ≤ p) (p2 : 2*p ≤ 1) (hb : 0 ≤ b)
    (Q : Finset (r) → Words q r → Prop)
    (split : ∀ S G, Q S G → S.Nonempty → G.Nonempty →
      ∃ i ∈ S, ∀ a, wt (slice G i a) ≤ p * wt G ∧ Q (S.erase i) (slice G i a))
    (S : Finset (r)) (F G H : Words q r) (root : Q S G) (sub : F ⊆ G)
    (cross : ∀ x ∈ F, ∀ y ∈ H, ∃ i ∈ S, x i = y i)
    (lim : ∀ i ∈ S, ∀ x ∈ F, wt (slice H i (x i)) ≤ b) :
    (1 - 2*p)^S.card * (wt F * wt H) ≤ 8*b*pot (wt G) (wt F) := by
  induction S using Finset.strongInductionOn generalizing F G H with
  | _ S ih =>
    have rhs := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hb) (cost_nonneg sub)
    rcases F.eq_empty_or_nonempty with e|e
    · simp [wt,e,pot]
    rcases H.eq_empty_or_nonempty with v|v
    · rw [show wt H = 0 by simp [wt,v],mul_zero,mul_zero]; exact rhs
    obtain ⟨x,hx⟩ := id e
    obtain ⟨y,hy⟩ := v
    obtain ⟨j,hj,_⟩ := cross _ hx _ hy
    obtain ⟨i,hi,good⟩ := split S G root ⟨j,hj⟩ (e.mono sub)
    let t := (1-2*p)^(S.erase i).card
    have nt : 0 ≤ t := pow_nonneg (sub_nonneg.mpr p2) _
    have lt : t ≤ 1 := pow_le_one₀ (sub_nonneg.mpr p2) (by linarith)
    have line (a : Fin q) :
        t * (wt (slice F i a) * wt H) ≤
        t * (2*p*wt F * wt (slice H i a)) +
        8*b*(wt (slice F i a) * (log (wt G) - log (wt F)) - wt (slice F i a) +
          (wt F / wt G) * wt (slice G i a)) := by
      have se : slice F i a ⊆ slice G i a :=
        fun _ h => mem_filter.mpr ⟨sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩
      have prior : t * (wt (slice F i a) * wt (avoid H i a)) ≤
          8*b*pot (wt (slice G i a)) (wt (slice F i a)) := by
        apply ih (S.erase i) (erase_ssubset hi) _ _ _ (good a).2 se
        · intro u hu w hw
          obtain ⟨k,hk,z⟩ := cross _ (mem_filter.mp hu).1 _ (mem_filter.mp hw).1
          exact ⟨k,mem_erase.mpr ⟨fun d => (mem_filter.mp hw).2
            (by subst k; exact z.symm.trans (mem_filter.mp hu).2),hk⟩,z⟩
        intro k hk w hw
        have le : slice (avoid H i a) k (w k) ⊆ slice H k (w k) :=
          fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
        exact le_trans (show wt _ ≤ wt _ by unfold wt; exact_mod_cast card_le_card le)
          (lim _ (mem_of_mem_erase hk) _ (mem_filter.mp hw).1)
      have cap : 0 < wt (slice F i a) → wt (slice H i a) ≤ b := by
        intro pa
        obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (slice F i a).card by unfold wt at pa; exact_mod_cast pa)
        rw [← (mem_filter.mp hw).2]
        exact lim i hi w (mem_filter.mp hw).1
      have inc : wt (slice F i a) ≤ wt (slice G i a) := by
        unfold wt
        exact_mod_cast card_le_card se
      have h := step (pos e) (pos (e.mono sub)) (nonneg _) (nonneg _) (nonneg _)
        hb hp nt lt (good a).1 inc cap
      rw [split_one] at prior
      linarith only [prior,h]
    have all := sum_le_sum (s := univ) fun a _ => line a
    simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul,split_sum] at all
    rw [div_mul_cancel₀ _ (pos (e.mono sub)).ne'] at all
    rw [←card_erase_add_one hi,pow_succ]
    change t * (1 - 2*p) * (wt F * wt H) ≤ _
    unfold pot
    linarith only [all]

end
end MmsReveal

theorem mms_cross_intersection_reveal {r q : ℕ} (p B : ℝ)
    (hp : 0 ≤ p) (p2 : 2*p ≤ 1) (hb : 0 ≤ B)
    (Q : Finset (Fin r) → Finset (Fin r → Fin q) → Prop)
    (split : ∀ S G, Q S G → S.Nonempty → G.Nonempty →
      ∃ i ∈ S, ∀ a, ((G.filter fun x => x i = a).card:ℝ) ≤ p * G.card ∧
        Q (S.erase i) (G.filter fun x => x i = a))
    (S : Finset (Fin r)) (F G H : Finset (Fin r → Fin q)) (root : Q S G) (sub : F ⊆ G)
    (cross : ∀ x ∈ F, ∀ y ∈ H, ∃ i ∈ S, x i = y i)
    (lim : ∀ i ∈ S, ∀ x ∈ F, ((H.filter fun y => y i = x i).card:ℝ) ≤ B) :
    (1 - 2*p)^S.card * ((F.card:ℝ) * H.card) ≤
      8*B*(F.card * (Real.log G.card - Real.log F.card)) := by
  exact MmsReveal.expose hp p2 hb Q split S F G H root sub cross lim
