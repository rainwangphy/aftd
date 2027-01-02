import AFTD.Prelude
import AFTD.Kb.Tcs.NotUlamAdaptiveFixedGap

/-!
# not_ulam_adaptive_amplification

Topic: combinatorics   Node: c22dfb816969

Provenance: original. Related work: OP-4544, IN-4064. Conjecture 1 of arXiv:2403.02276 for common length three and Section 6 of arXiv:2612.40620. Auxiliary step toward ulam_three_anticode. See state/campaigns/ulam_three_anticode/adaptive-choices.md. The auxiliary statement is not asserted by those papers.

It is false that for every positive natural k and every list F of UAdaptiveTest.Order with UPivotTickets.good k F true, there is a list s which is a permutation of UPivotTickets.voters k for which (2k+2) times the length of F times (k!) squared is at most twice UAdaptiveTest.play F (s.drop 2) (s.take 2). The voters are k zeros, k ones and a single 2. The test good requires distinct permutations of these voters with a strict majority of the zeros before 2 and a strict majority of the ones after 2.
-/

open UAdaptiveTest

namespace UPivotTickets

def voters (k : ℕ) : Order :=
  List.replicate k 0 ++ List.replicate k 1 ++ [2]

def major (k : ℕ) (w : Order) : Bool :=
  decide (k < 2 * (w.take (w.idxOf 2)).count 0) &&
    decide (k < 2 * (w.drop (w.idxOf 2 + 1)).count 1)

def good (k : ℕ) (F : List Order) : Bool :=
  decide F.Nodup && F.all fun w => decide (w.Perm (voters k)) && major k w

def test : List Order :=
  [[0,0,2,0,1,1,1],[0,0,2,1,0,1,1],[0,0,2,1,1,0,1],[0,0,2,1,1,1,0],
   [0,0,0,2,1,1,1],
   [0,0,1,2,0,1,1],[0,0,1,2,1,0,1],[0,0,1,2,1,1,0],
   [0,1,0,2,0,1,1],[0,1,0,2,1,0,1],[0,1,0,2,1,1,0],
   [1,0,0,2,0,1,1],[1,0,0,2,1,0,1],[1,0,0,2,1,1,0],
   [0,0,0,1,2,1,1],[0,0,1,0,2,1,1],[0,1,0,0,2,1,1],[1,0,0,0,2,1,1]]

set_option maxRecDepth 4500
set_option maxHeartbeats 1800000

def tab : Order → ℕ
  | [2,0] => 1008
  | [2,1] => 2496
  | [0,2] => 2496
  | [0,0] => 1866
  | [0,1] => 2496
  | [1,2] => 1008
  | [1,0] => 1092
  | [1,1] => 1866
  | [2,0,1] => 264
  | [2,1,0] => 264
  | [2,1,1] => 624
  | [0,2,0] => 504
  | [0,2,1] => 984
  | [0,0,2] => 624
  | [0,0,0] => 432
  | [0,0,1] => 660
  | [0,1,2] => 264
  | [0,1,0] => 378
  | [0,1,1] => 660
  | [1,2,0] => 144
  | [1,2,1] => 504
  | [1,0,2] => 264
  | [1,0,0] => 168
  | [1,0,1] => 378
  | [1,1,0] => 168
  | [1,1,1] => 432
  | [2,0,1,1] => 48
  | [2,1,0,1] => 48
  | [2,1,1,0] => 48
  | [2,1,1,1] => 96
  | [0,2,0,1] => 132
  | [0,2,1,0] => 132
  | [0,2,1,1] => 240
  | [0,0,2,0] => 168
  | [0,0,2,1] => 240
  | [0,0,0,2] => 96
  | [0,0,0,1] => 130
  | [0,0,1,2] => 48
  | [0,0,1,0] => 106
  | [0,0,1,1] => 160
  | [0,1,2,0] => 48
  | [0,1,2,1] => 132
  | [0,1,0,2] => 48
  | [0,1,0,0] => 30
  | [0,1,0,1] => 99
  | [0,1,1,0] => 68
  | [0,1,1,1] => 130
  | [1,2,0,1] => 48
  | [1,2,1,0] => 48
  | [1,2,1,1] => 168
  | [1,0,2,0] => 48
  | [1,0,2,1] => 132
  | [1,0,0,2] => 48
  | [1,0,0,0] => 30
  | [1,0,0,1] => 68
  | [1,0,1,0] => 32
  | [1,0,1,1] => 106
  | [1,1,0,1] => 30
  | [1,1,1,0] => 30
  | [2,0,1,1,1] => 6
  | [2,1,0,1,1] => 6
  | [2,1,1,0,1] => 6
  | [2,1,1,1,0] => 6
  | [0,2,0,1,1] => 24
  | [0,2,1,0,1] => 24
  | [0,2,1,1,0] => 24
  | [0,2,1,1,1] => 36
  | [0,0,2,0,1] => 44
  | [0,0,2,1,0] => 44
  | [0,0,2,1,1] => 56
  | [0,0,0,2,1] => 36
  | [0,0,0,1,2] => 6
  | [0,0,0,1,1] => 27
  | [0,0,1,2,0] => 12
  | [0,0,1,2,1] => 24
  | [0,0,1,0,2] => 6
  | [0,0,1,0,1] => 23
  | [0,0,1,1,0] => 20
  | [0,0,1,1,1] => 27
  | [0,1,2,0,1] => 16
  | [0,1,2,1,0] => 16
  | [0,1,2,1,1] => 44
  | [0,1,0,2,0] => 12
  | [0,1,0,2,1] => 24
  | [0,1,0,0,2] => 6
  | [0,1,0,0,1] => 11
  | [0,1,0,1,0] => 8
  | [0,1,0,1,1] => 23
  | [0,1,1,0,1] => 11
  | [0,1,1,1,0] => 11
  | [1,2,0,1,1] => 12
  | [1,2,1,0,1] => 12
  | [1,2,1,1,0] => 12
  | [1,0,2,0,1] => 16
  | [1,0,2,1,0] => 16
  | [1,0,2,1,1] => 44
  | [1,0,0,2,0] => 12
  | [1,0,0,2,1] => 24
  | [1,0,0,0,2] => 6
  | [1,0,0,0,1] => 11
  | [1,0,0,1,0] => 8
  | [1,0,0,1,1] => 20
  | [1,0,1,0,1] => 8
  | [1,0,1,1,0] => 8
  | [0,2,0,1,1,1] => 3
  | [0,2,1,0,1,1] => 3
  | [0,2,1,1,0,1] => 3
  | [0,2,1,1,1,0] => 3
  | [0,0,2,0,1,1] => 8
  | [0,0,2,1,0,1] => 8
  | [0,0,2,1,1,0] => 8
  | [0,0,2,1,1,1] => 8
  | [0,0,0,2,1,1] => 8
  | [0,0,0,1,2,1] => 3
  | [0,0,0,1,1,1] => 4
  | [0,0,1,2,0,1] => 4
  | [0,0,1,2,1,0] => 4
  | [0,0,1,2,1,1] => 8
  | [0,0,1,0,2,1] => 3
  | [0,0,1,0,1,1] => 4
  | [0,0,1,1,0,1] => 3
  | [0,0,1,1,1,0] => 3
  | [0,1,2,0,1,1] => 4
  | [0,1,2,1,0,1] => 4
  | [0,1,2,1,1,0] => 4
  | [0,1,0,2,0,1] => 4
  | [0,1,0,2,1,0] => 4
  | [0,1,0,2,1,1] => 8
  | [0,1,0,0,2,1] => 3
  | [0,1,0,0,1,1] => 3
  | [0,1,0,1,0,1] => 2
  | [0,1,0,1,1,0] => 2
  | [1,0,2,0,1,1] => 4
  | [1,0,2,1,0,1] => 4
  | [1,0,2,1,1,0] => 4
  | [1,0,0,2,0,1] => 4
  | [1,0,0,2,1,0] => 4
  | [1,0,0,2,1,1] => 8
  | [1,0,0,0,2,1] => 3
  | [1,0,0,0,1,1] => 3
  | [1,0,0,1,0,1] => 2
  | [1,0,0,1,1,0] => 2
  | w => if test.contains w then 1 else 0

def localOK (w r : Order) : Bool :=
  if w.length < 2 then true else
    decide ((if test.contains w then 1 else 0) ≤ tab w) &&
    decide (w.length ≠ 2 ∨ tab w ≤ 2496) &&
    r.all fun a =>
      let values := (List.range (w.length+1)).map fun i => tab (w.insertIdx i a)
      decide (values.sum + values.foldl max 0 ≤ tab w)

def check : ℕ → Order → Order → Bool
  | 0, w, r => localOK w r
  | i+1, w, r => localOK w r && r.eraseDups.all (fun a => check i (w ++ [a]) (r.erase a))

lemma checked : check 7 [] (voters 3) = true := by decide +kernel

lemma legal {a r w s : Order} {i : ℕ} (le : w.length ≤ i)
    (pe : (w ++ s).Perm r) (ck : check i a r = true) :
    localOK (a ++ w) s = true := by
  induction w generalizing a r i with
  | nil =>
    rw [List.append_nil]
    simp only [List.nil_append] at pe
    have h : localOK a r = true := by
      cases i with
      | zero => exact ck
      | succ i => exact (Bool.and_eq_true _ _ |>.mp ck).1
    by_cases sm : a.length < 2
    · simp [localOK,sm]
    simp only [localOK,if_neg sm,List.all_eq_true,Bool.and_eq_true] at h ⊢
    exact ⟨h.1,fun x hx => h.2 x (pe.subset hx)⟩
  | cons x w ih =>
    cases i with
    | zero => simp at le
    | succ i =>
      have hx : x ∈ r := pe.subset (by simp)
      have hp : (w ++ s).Perm (r.erase x) := by simpa using pe.erase x
      rw [check,Bool.and_eq_true,List.all_eq_true] at ck
      have g := ih (a:=a ++ [x]) (i:=i) (by simpa using le) hp
        (ck.2 x (List.mem_eraseDups.mpr hx))
      simpa only [List.append_assoc,List.singleton_append] using g

lemma agg (l : List ℕ) (f g : ℕ → ℕ) (le : ∀ i ∈ l, f i ≤ g i) :
    (l.map f).sum ≤ (l.map g).sum ∧
      ∀ a b : ℕ, a ≤ b → (l.map f).foldl max a ≤ (l.map g).foldl max b := by
  induction l with
  | nil => exact ⟨le_rfl,fun _ _ h => h⟩
  | cons x l ih =>
    obtain ⟨u,v⟩ := ih fun i hi => le i (List.mem_cons_of_mem _ hi)
    have w := le x (by simp)
    simp only [List.map_cons,List.sum_cons,List.foldl_cons]
    exact ⟨Nat.add_le_add w u,fun a b h => v _ _ (max_le_max h w)⟩

lemma local_bound (w s : Order) (pe : (w ++ s).Perm (voters 3)) (len : 2 ≤ w.length) :
    (if test.contains w then 1 else 0) ≤ tab w ∧ (w.length ≠ 2 ∨ tab w ≤ 2496) ∧
    ∀ a ∈ s, let values := (List.range (w.length+1)).map fun i => tab (w.insertIdx i a)
             values.sum + values.foldl max 0 ≤ tab w := by
  have h := pe.length_eq
  rw [List.length_append,show (voters 3).length = 7 by decide] at h
  have q := legal (by omega : w.length ≤ 7) pe checked
  simpa only [List.nil_append,localOK,if_neg (not_lt.mpr len),Bool.and_eq_true,
    decide_eq_true_eq,List.all_eq_true,and_assoc] using q

lemma score_le (s w : Order) (pe : (w ++ s).Perm (voters 3)) (len : 2 ≤ w.length) :
    play test s w ≤ tab w := by
  induction s generalizing w with
  | nil => exact (local_bound w [] pe len).1
  | cons a s ih =>
    have bound := (local_bound w (a::s) pe len).2.2 a (by simp)
    have sub (i) (hi : i ∈ List.range (w.length+1)) :
        play test s (w.insertIdx i a) ≤ tab (w.insertIdx i a) := by
      have ok := Nat.le_of_lt_succ (List.mem_range.mp hi)
      have p : (w.insertIdx i a ++ s).Perm (w ++ a :: s) :=
        ((List.perm_insertIdx a w ok).append_right s).trans List.perm_middle.symm
      apply ih _ (p.trans pe)
      rw [List.length_insertIdx_of_le_length ok]
      omega
    have h := agg _ _ _ sub
    rw [play]
    exact (Nat.add_le_add h.1 (h.2 0 0 le_rfl)).trans bound

end UPivotTickets

open UPivotTickets

theorem not_ulam_adaptive_amplification :
    ¬ (∀ (k : ℕ) (F : List UAdaptiveTest.Order), 0 < k →
        UPivotTickets.good k F = true →
        ∃ s : UAdaptiveTest.Order, s.Perm (UPivotTickets.voters k) ∧
          (2*k+2) * F.length * k.factorial^2 ≤
            2 * UAdaptiveTest.play F (s.drop 2) (s.take 2)) := by
  intro h
  obtain ⟨s,hs,hd⟩ := h 3 test (by decide) (by decide +kernel)
  have hp : (s.take 2 ++ s.drop 2).Perm (voters 3) := by simpa using hs
  have hh : (s.take 2).length = 2 := by rw [List.length_take,hs.length_eq]; decide
  have ge := score_le _ _ hp hh.ge
  have up := ((local_bound _ _ hp hh.ge).2.1).resolve_left (not_not.mpr hh)
  have low : 5184 ≤ 2 * play test (s.drop 2) (s.take 2) := hd
  omega
