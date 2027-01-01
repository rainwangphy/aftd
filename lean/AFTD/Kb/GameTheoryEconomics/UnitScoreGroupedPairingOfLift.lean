import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.UnitScorePairSection
import AFTD.Kb.GameTheoryEconomics.UnitScorePairSectionBase
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# unit_score_grouped_pairing_of_lift

Topic: social_choice   Node: babe7f4b0d45

Provenance: helper lemma. OP-3476, Section 10, Conjecture 1 of arXiv:2612.15764, https://arxiv.org/pdf/2612.15764#page=17. Helper in a proposed induction for unit_score_grouped_pairing, which suffices for three ballots by unit_ballots_of_grouped_pairing.

For fixed n, suppose on every interval a strictly positive interior prefix slack list with zero total slack can inherit a pair section from an admissible list formed by moving one score point from one of its first two entries to one of its last two. Both lists must be nondecreasing with no gap of two at a boundary where n minus the second index is divisible by three. Then every such admissible whole list with nonnegative prefix slack and zero total slack admits the desired grouped pairing. Namely reserve floor((n minus one minus i)/3) at row i and choose two more ranks at least floor(n/3), for row sum n minus one plus the score and multiplicity three of every rank.
-/

namespace UnitScoreInduction
open Finset

lemma join {n l k u : ℕ} {d : ℕ → ℕ} (lk : l ≤ k) (ku : k ≤ u)
    (a : unit_score_pair_section n l k d) (b : unit_score_pair_section n k u d) :
    unit_score_pair_section n l u d := by
  obtain ⟨p,q,r,s⟩ := a
  obtain ⟨v,w,x,y⟩ := b
  refine ⟨fun i => if i < k then p i else v i, fun i => if i < k then q i else w i,?_,?_⟩
  · intro i li iu
    dsimp only
    split
    · exact r i li (by assumption)
    · exact x i (by omega) iu
  intro j
  rw [← sum_Ico_consecutive _ lk ku, ← sum_Ico_consecutive
    (fun i => (if (n+2*i)/3 = j then (1:ℕ) else 0) + (if (n+2*i+1)/3 = j then 1 else 0)) lk ku]
  rw [← s,← y]
  congr 1
  · apply sum_congr rfl
    intro i hi
    simp only [if_pos (mem_Ico.mp hi).2]
  · apply sum_congr rfl
    intro i hi
    simp only [if_neg (not_lt_of_ge (mem_Ico.mp hi).1)]

set_option maxHeartbeats 900000 in
lemma endpoints {n l u : ℕ} {d : ℕ → ℕ} (hu : u ≤ n) (len : l+3 ≤ u) (pos : l < d l)
    (hs : ∀ i, l ≤ i → i+1 < u → d i ≤ d (i+1) ∧ ((n-(i+1))%3 = 0 → d (i+1) ≠ d i + 2)) :
    ∃ x y, l ≤ x ∧ x < y ∧ y < u ∧ x ≤ l + 1 ∧ u ≤ y + 2 ∧
      ∃ f : ℕ → ℕ, (∀ i, f i + (if i = x then 1 else 0) = d i + (if i = y then 1 else 0)) ∧
        (∀ i, l ≤ i → i+1 < u → f i ≤ f (i+1) ∧ ((n-(i+1))%3 = 0 → f (i+1) ≠ f i + 2)) := by
  let x := if (n-(l+1))%3 = 0 ∧ d (l+1) = d l + 1 then l+1 else l
  let y := if (n-(u-1))%3 = 0 ∧ d (u-1) = d (u-2) + 1 then u-2 else u-1
  have X : (x = l+1 ∧ (n-x)%3 = 0 ∧ d x = d l + 1) ∨
      (x = l ∧ ((n-(l+1))%3 = 0 → d (l+1) ≠ d l + 1)) := by
    unfold x
    split <;> simp_all only [and_self,true_and,not_and] <;> tauto
  have Y : (y = u-2 ∧ (n-(u-1))%3 = 0 ∧ d (u-1) = d y + 1) ∨
      (y = u-1 ∧ ((n-(u-1))%3 = 0 → d (u-1) ≠ d (u-2) + 1)) := by
    unfold y
    split <;> simp_all only [and_self,true_and,not_and] <;> tauto
  have xy : x < y := by omega
  have xp : 0 < d x := by
    rcases X with a|a
    · omega
    · rw [a.1]; omega
  let f (i : ℕ) := d i - (if i=x then 1 else 0) + (if i=y then 1 else 0)
  have hf (i) : f i + (if i=x then 1 else 0) = d i + (if i=y then 1 else 0) := by
    unfold f
    split
    · subst i; omega
    · omega
  refine ⟨x,y,by omega,xy,by omega,by omega,by omega,f,hf,?_⟩
  intro i li iu
  have h := hs i li iu
  have left : i+1=x → (n-(i+1))%3=0 ∧ d (i+1)=d i+1 := by
    intro eq
    have e : i = l := by omega
    rw [e] at eq ⊢
    rcases X with a|a
    · rw [eq]
      exact a.2
    · omega
  have right : i=y → (n-(i+1))%3=0 ∧ d (i+1)=d i+1 := by
    intro eq
    have e : i+1=u-1 := by omega
    rcases Y with a|a
    · rw [e,eq]
      exact a.2
    · omega
  have h1 : i=x → (n-(i+1))%3=0 → d (i+1) ≠ d i+1 := by
    intro eq r
    have e : i = l := by omega
    rw [e] at r ⊢
    rcases X with a|a
    · omega
    · exact a.2 r
  have h2 : i+1=y → (n-(i+1))%3=0 → d (i+1) ≠ d i+1 := by
    intro eq r
    have e : i+1=u-1 := by omega
    have e' : i=u-2 := by omega
    rw [e] at r ⊢
    rw [e']
    rcases Y with a|a
    · omega
    · exact a.2 r
  have h3 : i=x → i+1=y → (n-(i+1))%3≠0 := by omega
  have p := hf i
  have q := hf (i+1)
  clear X Y
  split_ifs at p q <;> omega

def cost (n l u : ℕ) (d : ℕ → ℕ) := u-l + ∑ i ∈ Ico l u, (n-i)*d i

set_option maxHeartbeats 900000 in
lemma build (n : ℕ) (lift : ∀ (l u x y : ℕ) (d f : ℕ → ℕ), u ≤ n → l ≤ x → x < y → y < u →
      x ≤ l + 1 → u ≤ y + 2 →
      (∀ i, l ≤ i → i+1 < u → d i ≤ d (i+1) ∧ ((n-(i+1))%3 = 0 → d (i+1) ≠ d i + 2)) →
      (∀ k, l < k → k < u → 0 < ∑ i ∈ Finset.Ico l k, ((d i : ℤ) - i)) →
      (∑ i ∈ Finset.Ico l u, ((d i : ℤ) - i)) = 0 →
      (∀ i, l ≤ i → i+1 < u → f i ≤ f (i+1) ∧ ((n-(i+1))%3 = 0 → f (i+1) ≠ f i + 2)) →
      (∀ i, f i + (if i = x then 1 else 0) = d i + (if i = y then 1 else 0)) →
      unit_score_pair_section n l u f → unit_score_pair_section n l u d)
    (m : ℕ) : ∀ (l u : ℕ) (d : ℕ → ℕ), cost n l u d = m → l ≤ u → u ≤ n →
      (∀ i, l ≤ i → i+1 < u → d i ≤ d (i+1) ∧ ((n-(i+1))%3 = 0 → d (i+1) ≠ d i + 2)) →
      (∀ k, l ≤ k → k ≤ u → 0 ≤ ∑ i ∈ Ico l k, ((d i : ℤ) - i)) →
      (∑ i ∈ Ico l u, ((d i : ℤ) - i)) = 0 → unit_score_pair_section n l u d := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro l u d eq lu hu hs hp hz
    by_cases short : u ≤ l+1
    · apply unit_score_pair_section_base _ _ _ _ hu
      intro i li iu
      have il : i = l := by omega
      have e : u = l+1 := by omega
      rw [e,sum_Ico_succ_top le_rfl] at hz
      simp at hz
      rw [il]
      omega
    by_cases cut : ∃ k, l < k ∧ k < u ∧ (∑ i ∈ Ico l k, ((d i : ℤ) - i)) = 0
    · obtain ⟨k,lk,ku,zero⟩ := cut
      unfold cost at eq
      rw [← sum_Ico_consecutive _ lk.le ku.le] at eq hz
      apply join lk.le ku.le
      · apply ih (cost n l k d) (by unfold cost; omega) _ _ _ rfl lk.le (by omega)
        · exact fun i h1 h2 => hs i h1 (by omega)
        · exact fun j lj jk => hp j lj (by omega)
        · exact zero
      · apply ih (cost n k u d) (by unfold cost; omega) _ _ _ rfl ku.le hu
        · exact fun i h1 h2 => hs i (by omega) h2
        · intro j kj ju
          have := hp j (by omega) ju
          rw [← sum_Ico_consecutive _ lk.le kj] at this
          omega
        · omega
    have strict (k) (lk : l < k) (ku : k < u) :
        0 < ∑ i ∈ Ico l k, ((d i : ℤ) - i) :=
      lt_of_le_of_ne (hp k lk.le ku.le) (fun e => cut ⟨k,lk,ku,e.symm⟩)
    have pos : l < d l := by
      have h := strict (l+1) (by omega) (by omega)
      rw [sum_Ico_succ_top le_rfl] at h
      simp at h
      omega
    have len : l+3 ≤ u := by
      by_contra! z
      have e : u = l+1+1 := by omega
      have := (hs l le_rfl (by omega)).1
      rw [e,sum_Ico_succ_top (Nat.le_succ _),sum_Ico_succ_top le_rfl] at hz
      simp at hz
      omega
    obtain ⟨x,y,lx,xy,yu,x1,y1,f,hf,fs⟩ := endpoints hu len pos hs
    apply lift l u x y d f hu lx xy yu x1 y1 hs strict hz fs hf
    have lighter : cost n l u f < m := by
      have w (i : ℕ) : (n-i)*f i + (if i=x then n-i else 0) =
          (n-i)*d i + (if i=y then n-i else 0) := by
        have h := congrArg (fun a => (n-i)*a) (hf i)
        simpa only [mul_add,mul_ite,mul_one,mul_zero] using h
      have W := sum_congr (s₁:=Ico l u) rfl (fun i _ => w i)
      simp only [sum_add_distrib,sum_ite_eq',mem_Ico,if_pos (show l ≤ x ∧ x < u by omega),
        if_pos (show l ≤ y ∧ y < u by omega)] at W
      unfold cost at eq ⊢
      omega
    have shift (k : ℕ) :
        (∑ i ∈ Ico l k, ((f i : ℤ) - i)) + (if x ∈ Ico l k then 1 else 0) =
        (∑ i ∈ Ico l k, ((d i : ℤ) - i)) + (if y ∈ Ico l k then 1 else 0) := by
      have w (i : ℕ) : ((f i : ℤ) - i) + (if i=x then 1 else 0) =
          ((d i : ℤ) - i) + (if i=y then 1 else 0) := by
        have h := hf i
        split_ifs at h ⊢ <;> omega
      simpa only [sum_add_distrib,sum_ite_eq'] using
        sum_congr (s₁:=Ico l k) rfl (fun i _ => w i)
    have zf : (∑ i ∈ Ico l u, ((f i : ℤ) - i)) = 0 := by
      have w := shift u
      simp only [mem_Ico,if_pos (show l ≤ x ∧ x < u by omega),
        if_pos (show l ≤ y ∧ y < u by omega)] at w
      omega
    apply ih _ lighter _ _ _ rfl lu hu fs _ zf
    intro k lk ku
    rcases lk.eq_or_lt with rfl|a
    · simp
    rcases ku.eq_or_lt with rfl|b
    · exact le_of_eq zf.symm
    have w := shift k
    have := strict k a b
    split_ifs at w <;> omega

lemma canonical (n j : ℕ) (hj : j < n) :
    (∑ i ∈ range n, ((if (n-1-i)/3 = j then 1 else 0) +
      (if (n+2*i)/3 = j then 1 else 0) + (if (n+2*i+1)/3 = j then 1 else 0))) = 3 := by
  let F (i : ℕ) := if i/3 = j then (1:ℕ) else 0
  have low : (∑ i ∈ range n, F (n-1-i)) = ∑ i ∈ range n, F i := by
    exact sum_range_reflect F n
  have twice (k : ℕ) : (∑ i ∈ range k, (F (n+2*i) + F (n+2*i+1))) =
      ∑ i ∈ range (2*k), F (n+i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ,ih]
      simp only [add_assoc]
  have three (k : ℕ) : (∑ i ∈ range (3*k), F i) =
      (∑ i ∈ range k, if i=j then (3:ℕ) else 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,ih]
      unfold F
      split_ifs <;> omega
  change (∑ i ∈ range n, (F (n-1-i) + F (n+2*i) + F (n+2*i+1))) = 3
  simp_rw [add_assoc (F _) (F _) (F _)]
  rw [sum_add_distrib,low,twice,← sum_range_add (fun x => F x)]
  rw [show n+2*n = 3*n by omega,three]
  simp [hj]

end UnitScoreInduction

open Finset in
theorem unit_score_grouped_pairing_of_lift (n : ℕ)
    (lift : ∀ (l u x y : ℕ) (d f : ℕ → ℕ), u ≤ n → l ≤ x → x < y → y < u →
      x ≤ l + 1 → u ≤ y + 2 →
      (∀ i, l ≤ i → i+1 < u → d i ≤ d (i+1) ∧ ((n-(i+1))%3 = 0 → d (i+1) ≠ d i + 2)) →
      (∀ k, l < k → k < u → 0 < ∑ i ∈ Finset.Ico l k, ((d i : ℤ) - i)) →
      (∑ i ∈ Finset.Ico l u, ((d i : ℤ) - i)) = 0 →
      (∀ i, l ≤ i → i+1 < u → f i ≤ f (i+1) ∧ ((n-(i+1))%3 = 0 → f (i+1) ≠ f i + 2)) →
      (∀ i, f i + (if i = x then 1 else 0) = d i + (if i = y then 1 else 0)) →
      unit_score_pair_section n l u f → unit_score_pair_section n l u d) :
    (∀ e : Fin n → ℕ, Monotone e →
      (∀ k : ℕ, 0 ≤ ∑ i : Fin n, if i.val < k then (e i : ℤ) - i.val else 0) →
      (∑ i : Fin n, ((e i : ℤ) - i.val)) = 0 →
      (∀ i j : Fin n, i.val + 1 = j.val → (n - j.val) % 3 = 0 → e j ≠ e i + 2) →
      ∃ a b : Fin n → Fin n,
        (∀ i, n/3 ≤ (a i).val ∧ n/3 ≤ (b i).val) ∧
        (∀ i, (n-1-i.val)/3 + (a i).val + (b i).val = n-1+e i) ∧
        ∀ j : Fin n, (∑ i : Fin n, ((if (n-1-i.val)/3 = j.val then 1 else 0) +
          (if a i = j then 1 else 0) + (if b i = j then 1 else 0))) = 3) := by
  intro e hs hp hz hg
  let d (i : ℕ) := if h : i < n then e ⟨i,h⟩ else 0
  have hd (i : Fin n) : d i = e i := by simp [d]
  have ord (i : ℕ) (_ : 0 ≤ i) (hi : i+1 < n) :
      d i ≤ d (i+1) ∧ ((n-(i+1))%3 = 0 → d (i+1) ≠ d i + 2) := by
    let x : Fin n := ⟨i,by omega⟩
    let y : Fin n := ⟨i+1,hi⟩
    change d x ≤ d y ∧ ((n-y.val)%3 = 0 → d y ≠ d x + 2)
    rw [hd,hd]
    exact ⟨hs (by simp [x,y]),hg x y rfl⟩
  have pre (k : ℕ) (_ : 0 ≤ k) (kn : k ≤ n) : 0 ≤ ∑ i ∈ Ico 0 k, ((d i : ℤ) - i) := by
    have fil : ((range n).filter fun i => i < k) = range k := by
      ext i
      simp only [mem_filter,mem_range]
      omega
    rw [Nat.Ico_zero_eq_range,← fil,sum_filter,← Fin.sum_univ_eq_sum_range]
    simpa only [hd] using (show 0 ≤ ∑ i : Fin n, if i.val < k then (d i : ℤ) - i.val else 0 by
      simpa only [hd] using hp k)
  have zero : (∑ i ∈ Ico 0 n, ((d i : ℤ) - i)) = 0 := by
    rw [Nat.Ico_zero_eq_range,← Fin.sum_univ_eq_sum_range]
    simpa only [hd] using hz
  obtain ⟨a,b,bd,all⟩ :=
    UnitScoreInduction.build n lift _ 0 n d rfl (Nat.zero_le n) le_rfl ord pre zero
  have ok (i : Fin n) := bd i.val (Nat.zero_le _) i.isLt
  refine ⟨fun i => ⟨a i.val,(ok i).2.1⟩,fun i => ⟨b i.val,(ok i).2.2.2.1⟩,
    fun i => ⟨(ok i).1,(ok i).2.2.1⟩,?_,?_⟩
  · intro i
    simpa only [hd] using (ok i).2.2.2.2
  intro j
  have w := all j.val
  rw [Nat.Ico_zero_eq_range,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range] at w
  have c := UnitScoreInduction.canonical n j.val j.isLt
  rw [← Fin.sum_univ_eq_sum_range] at c
  simp only [add_assoc,sum_add_distrib,Fin.ext_iff] at w c ⊢
  omega
