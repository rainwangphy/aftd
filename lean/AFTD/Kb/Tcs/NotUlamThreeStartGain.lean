import AFTD.Prelude

/-!
# not_ulam_three_start_gain

Topic: combinatorics   Node: 4361054b4bd3

Provenance: original. Related work: OP-4544, IN-4064. Conjecture 1 of arXiv:2403.02276 for common length three and Section 6 of arXiv:2612.40620. Auxiliary step toward ulam_three_anticode. See state/campaigns/ulam_three_anticode/adaptive-choices.md. The auxiliary statement is not asserted by those papers.

It is false that for every natural H with UMedian.legal H true one can permute the six labels UMedian.bits as w++r with either w of length two and (slots H w).foldl max 0 at least 360, or w of length three and pre H 3 w r at least 360. Legal requires that among the subsets of these powers of two those whose sum indexes a set bit of H are ten triples with no complementary pair. The seventh label is a pivot. The first test starts with the pivot in any slot among two labels, the second with three labels without the pivot. At each insertion choose the best remaining letter and add the sum of slot scores to their maximum. The final payoff tests the sum of the labels before the pivot.
-/

namespace UMedian
abbrev L := List ℕ

def bits : L := [1,2,4,8,16,32]
def legal (H : ℕ) : Bool :=
  let winners := bits.sublists.filter fun s => H.testBit s.sum
  winners.length == 10 && winners.all fun s =>
    s.length == 3 && !H.testBit (63 - s.sum)

def bonus (scores : L) : ℕ := scores.sum + scores.foldl max 0

def post (H : ℕ) : ℕ → L → ℕ → ℕ → ℕ
  | 0, _, a, _ => if H.testBit a then 1 else 0
  | k+1, r, a, i =>
    if i > 3 ∨ i + k + 1 < 3 then 0 else
    (r.map fun x =>
      let l := post H k (r.erase x) (a+x) (i+1)
      let h := post H k (r.erase x) a i
      (i+1)*l + (6-k-i)*h + max l h).foldl max 0

def rest (w : L) := bits.filter fun x => !w.contains x

def slots (H : ℕ) (w : L) : L :=
  let r := rest w
  (List.range (w.length+1)).map fun i => post H r.length r (w.take i).sum i

def pre (H : ℕ) : ℕ → L → L → ℕ
  | 0, w, _ => bonus (slots H w)
  | k+1, w, r =>
    max (bonus (slots H w))
      ((r.map fun x =>
        bonus ((List.range (w.length+1)).map fun i =>
          pre H k (w.insertIdx i x) (r.erase x))).foldl max 0)

def design := 5073421864542336

def tab (w : L) : ℕ :=
  match w with
  | [_,_,_] => 264
  | [a,b,c,d] =>
    let f := design.testBit (a+b+c)
    let g := design.testBit (a+b+d)
    let h := design.testBit (a+c+d)
    if f then (if g then 40 else if h then 66 else 50)
    else (if g then (if h then 50 else 32) else 60)
  | [a,b,c,_,_] =>
    let f := design.testBit (a+b+c)
    let g := design.testBit (a+b+(rest w).sum)
    if f && g then 14 else if f || g then 8 else 0
  | [a,b,c,_,_,_] => if design.testBit (a+b+c) then 2 else 0
  | _ => 0

def localOK (w r : L) : Bool :=
  decide (w.length ≠ 2 ∨ (slots design w).foldl max 0 ≤ 348) &&
    (if w.length < 3 then true else
      decide (bonus (slots design w) ≤ tab w) &&
      r.all fun a =>
        decide (bonus ((List.range (w.length+1)).map fun i => tab (w.insertIdx i a)) ≤ tab w))

def check : ℕ → L → L → Bool
  | 0, w, r => localOK w r
  | i+1, w, r => localOK w r && r.all (fun a => check i (w ++ [a]) (r.erase a))

set_option maxRecDepth 4000
set_option maxHeartbeats 180000
private lemma ok_1 : check 5 [1] (bits.erase 1) = true := by decide +kernel
private lemma ok_2 : check 5 [2] (bits.erase 2) = true := by decide +kernel
private lemma ok_4 : check 5 [4] (bits.erase 4) = true := by decide +kernel
private lemma ok_8 : check 5 [8] (bits.erase 8) = true := by decide +kernel
private lemma ok_16 : check 5 [16] (bits.erase 16) = true := by decide +kernel
private lemma ok_32 : check 5 [32] (bits.erase 32) = true := by decide +kernel

lemma checked : check 6 [] bits = true := by
  rw [check,Bool.and_eq_true,List.all_eq_true]
  refine ⟨by decide,?_⟩
  intro x hx
  simp [bits] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok_1
  · exact ok_2
  · exact ok_4
  · exact ok_8
  · exact ok_16
  · exact ok_32

lemma avail {a r w s : L} {i : ℕ} (le : w.length ≤ i)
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
    by_cases sm : a.length < 3
    · simpa [localOK,sm] using h
    simp only [localOK,if_neg sm,List.all_eq_true,Bool.and_eq_true] at h ⊢
    exact ⟨h.1,h.2.1,fun x hx => h.2.2 x (pe.subset hx)⟩
  | cons x w ih =>
    cases i with
    | zero => simp at le
    | succ i =>
      have hx : x ∈ r := pe.subset (by simp)
      have hp : (w ++ s).Perm (r.erase x) := by simpa using pe.erase x
      rw [check,Bool.and_eq_true,List.all_eq_true] at ck
      simpa only [List.append_assoc,List.singleton_append] using
        ih (a:=a ++ [x]) (i:=i) (by simpa using le) hp (ck.2 x hx)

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

lemma tested (w r : L) (pe : (w ++ r).Perm bits) : localOK w r = true := by
  have h := pe.length_eq
  rw [List.length_append,show bits.length = 6 by decide] at h
  simpa only [List.nil_append] using avail (by omega : w.length ≤ 6) pe checked

lemma fold_bound (r : L) (f : ℕ → ℕ) (m b : ℕ) (h : m ≤ b) (ok : ∀ x ∈ r, f x ≤ b) :
    (r.map f).foldl max m ≤ b := by
  induction r generalizing m with
  | nil => exact h
  | cons x r ih =>
    exact ih _ (max_le h (ok x (by simp))) (fun y hy => ok y (by simp [hy]))

lemma score_le (k : ℕ) (w r : L) (pe : (w ++ r).Perm bits) (len : 3 ≤ w.length) :
    pre design k w r ≤ tab w := by
  have h := tested w r pe
  simp only [localOK,if_neg (not_lt.mpr len),Bool.and_eq_true,
    decide_eq_true_eq,List.all_eq_true] at h
  induction k generalizing w r with
  | zero => exact h.2.1
  | succ k ih =>
    rw [pre]
    refine max_le h.2.1 (fold_bound _ _ _ _ (Nat.zero_le _) ?_)
    intro a ha
    have sub (i) (hi : i ∈ List.range (w.length+1)) :
        pre design k (w.insertIdx i a) (r.erase a) ≤ tab (w.insertIdx i a) := by
      have ok := Nat.le_of_lt_succ (List.mem_range.mp hi)
      have p : (w.insertIdx i a ++ r.erase a).Perm (w ++ r) :=
        ((List.perm_insertIdx a w ok).append_right _).trans
          (List.perm_middle.symm.trans ((List.perm_cons_erase ha).symm.append_left w))
      have ge : 3 ≤ (w.insertIdx i a).length := by
        rw [List.length_insertIdx_of_le_length ok]
        omega
      apply ih _ _ (p.trans pe) ge
      have hh := tested _ _ (p.trans pe)
      simpa only [localOK,if_neg (not_lt.mpr ge),Bool.and_eq_true,
        decide_eq_true_eq,List.all_eq_true] using hh
    have g := agg _ _ _ sub
    exact (Nat.add_le_add g.1 (g.2 0 0 le_rfl)).trans (h.2.2 a ha)

lemma tab_three (w : L) (e : w.length = 3) : tab w = 264 := by
  match w with
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at e
  | [_,_,_] => rfl

end UMedian

open UMedian

theorem not_ulam_three_start_gain :
    ¬ (∀ H : ℕ, UMedian.legal H = true →
        ∃ w r : L, (w ++ r).Perm bits ∧
          ((w.length = 2 ∧ 360 ≤ (slots H w).foldl max 0) ∨
            (w.length = 3 ∧ 360 ≤ pre H 3 w r))) := by
  intro claim
  obtain ⟨w,r,pe,h⟩ := claim design (by decide +kernel)
  rcases h with ⟨e,v⟩|⟨e,v⟩
  · have q := (Bool.and_eq_true _ _ |>.mp (tested w r pe)).1
    simp [e] at q
    omega
  · have t := score_le 3 w r pe e.ge
    have bad : 360 ≤ 264 := (v.trans t).trans (tab_three w e).le
    exact (by decide : ¬360 ≤ 264) bad
