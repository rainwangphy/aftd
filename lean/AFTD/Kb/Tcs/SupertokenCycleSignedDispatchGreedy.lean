import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenCycleSignedDispatch

/-!
# supertoken_cycle_signed_dispatch_greedy

Topic: graphs   Node: 58a668e1682f

Provenance: original. Related work: OP-1169. Independent routing argument for arXiv:2611.06275, Conjecture 4.5. Related to experiments 73644, 73646 and 73647. Uses the path exchange idea from supertoken_walk_exchange_after_meeting on integer lifts.

For any nonempty cycle, any number of labels, arbitrary site capacities, initial and terminal sites, fixed initial remaining signed displacements and a fixed list of source sites and integer steps, signed dispatch succeeds if and only if it succeeds under the greedy rule that maximizes the product of step direction and remaining signed displacement at each source.
-/

namespace LiftDispatch
open Finset Fin.CommRing Function
set_option maxHeartbeats 1900000
variable {n k : ℕ} [NeZero n] {c : Fin n → ℕ} {y x : Fin k → Fin n}
  {d : Fin k → ℤ} {w : List (Fin n × ℤ)}

def shift (d : Fin k → ℤ) (i j : Fin k) (g : ℤ) : Fin k → ℤ :=
  fun l => if l = i then d l + g else if l = j then d l - g else d l

lemma swap_count (x : Fin k → Fin n) (π : Equiv.Perm (Fin k)) (u : Fin n) :
    (univ.filter fun l => (x ∘ π) l = u).card = (univ.filter fun l => x l = u).card := by
  refine card_bij (fun l _ => π l) (fun l h => by simpa using h)
    (fun _ _ _ _ h => π.injective h) ?_
  exact fun l hl => ⟨π.symm l,by simpa using hl,by simp⟩

lemma step_shift (d : Fin k → ℤ) (i j l : Fin k) (hij : i ≠ j) (s g : ℤ) :
    update (shift d i j g) (Equiv.swap i j l) (shift d i j g (Equiv.swap i j l) - s) =
      shift (update d l (d l - s)) i j (g + (if l=i then s else 0) - (if l=j then s else 0)) := by
  funext r
  by_cases h : l = i
  · subst l
    by_cases hr : r = i
    · subst r; simp [shift,hij,hij.symm]
    by_cases hr' : r = j
    · subst r; simp [shift,hij,hij.symm]; ring
    simp [shift,hr,hr']
  by_cases h' : l = j
  · subst l
    by_cases hr : r = i
    · subst r; simp [shift,hij,hij.symm]; ring
    by_cases hr' : r = j
    · subst r; simp [shift,hij,hij.symm]
    simp [shift,hr,hr']
  simp only [Equiv.swap_apply_of_ne_of_ne h h',if_neg h,if_neg h',add_zero,sub_zero]
  by_cases he : r = l
  · subst r; simp [shift,h,h']
  simp [shift,he,update_of_ne]

lemma step_swap (x : Fin k → Fin n) (i j l : Fin k) (u : Fin n) :
    update (x ∘ Equiv.swap i j) (Equiv.swap i j l) u = update x l u ∘ Equiv.swap i j := by
  funext r
  by_cases h : r = Equiv.swap i j l
  · subst r; simp
  have h' : Equiv.swap i j r ≠ l := fun he =>
    h (by rw [← he]; simp)
  simp [h,h']

lemma slide (i j : Fin k) (hij : i ≠ j)
    (run : supertoken_cycle_signed_dispatch c y false w x d)
    (g : ℤ) (hg : 0 ≤ g) (hpos : x i = x j + (g : Fin n)) (hd : d i + g ≤ d j) :
    supertoken_cycle_signed_dispatch c y false w (x ∘ Equiv.swap i j) (shift d i j g) := by
  induction w generalizing x d g with
  | nil =>
    rw [supertoken_cycle_signed_dispatch] at run
    have gz : g = 0 := by rw [run.2.1] at hd; simp at hd; omega
    subst g
    simp at hpos
    have he : x ∘ Equiv.swap i j = x := by
      funext l
      by_cases hl : l = i
      · subst l; simp [hpos]
      by_cases h : l = j
      · subst l; simp [hpos]
      simp [Equiv.swap_apply_of_ne_of_ne hl h]
    rw [he,show shift d i j 0 = d by funext l; simp [shift],supertoken_cycle_signed_dispatch]
    exact run
  | cons a w ih =>
    obtain ⟨v,s⟩ := a
    rcases hg.eq_or_lt with hz|hg
    · subst g
      simp at hpos
      have he : x ∘ Equiv.swap i j = x := by
        funext l
        by_cases hl : l = i
        · subst l; simp [hpos]
        by_cases h : l = j
        · subst l; simp [hpos]
        simp [Equiv.swap_apply_of_ne_of_ne hl h]
      rw [he,show shift d i j 0 = d by funext l; simp [shift]]
      exact run
    rw [supertoken_cycle_signed_dispatch] at run ⊢
    obtain ⟨hc,hs,l,hl,_,rest⟩ := run
    refine ⟨fun u => by rw [swap_count]; exact hc u,hs,Equiv.swap i j l,
      by simpa using hl,by simp,?_⟩
    rw [step_swap,step_shift d i j l hij]
    apply ih rest
    · split_ifs <;> omega
    · by_cases h : l = i
      · subst l
        simp [hij,hij.symm,← hl,hpos,add_assoc]
      by_cases h' : l = j
      · subst l
        simp [hij,hij.symm,← hl,hpos]
      simp [h,h',Ne.symm h,Ne.symm h',hpos]
    · by_cases h : l = i
      · subst l; simp [hij,hij.symm]; omega
      by_cases h' : l = j
      · subst l; simp [hij,hij.symm]; omega
      simp [h,h',Ne.symm h,Ne.symm h',hd]
end LiftDispatch

namespace LiftDispatch
open Finset Fin.CommRing Function
set_option maxHeartbeats 1700000
variable {n k : ℕ} [NeZero n] {c : Fin n → ℕ} {y x : Fin k → Fin n}
  {d : Fin k → ℤ} {w : List (Fin n × ℤ)}

lemma change_source {v : Fin n} {s : ℤ} {i j : Fin k} (hi : x i = v) (hj : x j = v)
    (hs : s = 1 ∨ s = -1) (h : s*d i ≤ s*d j)
    (rest : supertoken_cycle_signed_dispatch c y false w
      (update x i (v + (s : Fin n))) (update d i (d i - s))) :
    supertoken_cycle_signed_dispatch c y false w
      (update x j (v + (s : Fin n))) (update d j (d j - s)) := by
  by_cases hij : i = j
  · subst j; exact rest
  have hij : i ≠ j := hij
  have hswap (u : Fin n) : update x i u ∘ Equiv.swap i j = update x j u := by
    funext l
    by_cases h : l = i
    · subst l; simp [hij,hij.symm,hi,hj]
    by_cases h' : l = j
    · subst l; simp
    simp [h,h',Equiv.swap_apply_of_ne_of_ne h h']
  rcases hs with rfl|rfl
  · simp only [one_mul] at h
    have he := slide i j hij rest 1 (by decide) (by simp [hij.symm,hj])
      (by simp [hij.symm,h])
    rw [hswap,show shift (update d i (d i - 1)) i j 1 = update d j (d j - 1) by
      funext l
      by_cases h' : l=i
      · subst l; simp [shift,hij]
      by_cases h'' : l=j
      · subst l; simp [shift,hij.symm]
      simp [shift,h',h'']] at he
    exact he
  have he := slide j i hij.symm rest 1 (by decide)
    (by simp [hij.symm,hj]) (by simp [hij.symm] at h ⊢; omega)
  rw [Equiv.swap_comm j i,hswap,
    show shift (update d i (d i - -1)) j i 1 = update d j (d j - -1) by
      funext l
      by_cases h' : l=i
      · subst l; simp [shift,hij]
      by_cases h'' : l=j
      · subst l; simp [shift,hij.symm]
      simp [shift,h',h'']] at he
  exact he
end LiftDispatch
open Finset Fin.CommRing

theorem supertoken_cycle_signed_dispatch_greedy {n k : ℕ} [NeZero n] (c : Fin n → ℕ)
    (y : Fin k → Fin n) (w : List (Fin n × ℤ)) (x : Fin k → Fin n) (d : Fin k → ℤ) :
    supertoken_cycle_signed_dispatch c y false w x d ↔
      supertoken_cycle_signed_dispatch c y true w x d := by
  induction w generalizing x d with
  | nil => simp [supertoken_cycle_signed_dispatch]
  | cons a w ih =>
    obtain ⟨v,s⟩ := a
    rw [supertoken_cycle_signed_dispatch,supertoken_cycle_signed_dispatch]
    constructor
    · rintro ⟨hc,hs,i,hi,_,rest⟩
      let R := univ.filter fun j => x j = v
      obtain ⟨j,hj,hmax⟩ := exists_max_image R (fun j => s*d j)
        (show R.Nonempty from ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
      have he := (mem_filter.mp hj).2
      refine ⟨hc,hs,j,he,fun _ l hl => hmax l (mem_filter.mpr ⟨mem_univ _,hl⟩),
        (ih _ _).mp ?_⟩
      exact LiftDispatch.change_source hi he hs (hmax i (mem_filter.mpr ⟨mem_univ _,hi⟩)) rest
    rintro ⟨hc,hs,i,hi,_,rest⟩
    exact ⟨hc,hs,i,hi,by simp,(ih _ _).mpr rest⟩
