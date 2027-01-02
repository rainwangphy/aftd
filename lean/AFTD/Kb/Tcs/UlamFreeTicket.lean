import AFTD.Prelude

/-!
# ulam_free_ticket

Topic: combinatorics   Node: 6ba3b6c888a1

Provenance: original. Related work: OP-4544, IN-4064. Conjecture 1 of arXiv:2403.02276 for common length three and Section 6 of arXiv:2612.40620. Auxiliary step toward ulam_three_anticode. See state/campaigns/ulam_three_anticode/free-tickets.md. The auxiliary statement is not asserted by those papers.

Fix natural numbers p, d and a natural-valued payoff f on words of natural numbers. Fix two lists of natural numbers s and w. Assume explicitly that s has no repetitions (s.Nodup), that d ∉ s and that d ∉ w. A schedule is a permutation of s. Starting at w, insert each scheduled label into every possible slot, taking the sum of the resulting scores plus p times the largest at every step and using f at the end. Write UFreeTicket.best for the maximum score over schedules. Under these hypotheses UFreeTicket.best p (UFreeTicket.free d f) (d::s) w equals (w.length+s.length+1+p) times UFreeTicket.best p f s w, where free d f erases d before applying f.
-/

open Finset
namespace UFreeTicket
set_option maxHeartbeats 500000
abbrev W := List ℕ

def linear (p m i : ℕ) (g : ℕ → ℕ) : ℕ :=
  (∑ j ∈ range (m+1), g j)
  + p*g i

def pay (p m : ℕ) (g : ℕ → ℕ) : ℕ :=
  (range (m+1)).sup (fun i => linear p m i g)

def value (p : ℕ) (f : W → ℕ) : W → W → ℕ
  | [], w => f w
  | a::s, w => pay p w.length (fun i => value p f s (w.insertIdx i a))

def free (d : ℕ) (f : W → ℕ) (w : W) := f (w.erase d)

variable {p m j i c d x : ℕ} {s w l : W} {f : W → ℕ}

lemma pay_le {g : ℕ → ℕ} {b : ℕ} (h : ∀ i, i ≤ m → linear p m i g ≤ b) :
    pay p m g ≤ b :=
  Finset.sup_le fun i hi => h i (Nat.le_of_lt_succ (mem_range.mp hi))

lemma get (g : ℕ → ℕ) (hi : i ≤ m) : linear p m i g ≤ pay p m g :=
  le_sup (f:=fun j => linear p m j g) (mem_range.mpr (Nat.lt_succ_of_le hi))

lemma lin_bound {g h : ℕ → ℕ} (hi : i ≤ m) (le : ∀ a, a ≤ m → g a ≤ h a) :
    linear p m i g ≤ linear p m i h :=
  Nat.add_le_add (sum_le_sum fun a ha => le a (Nat.le_of_lt_succ (mem_range.mp ha)))
    (Nat.mul_le_mul_left _ (le _ hi))

lemma combine {q : Finset ℕ} {g h : ℕ → ℕ} {k : ℕ → ℕ → ℕ}
    (le : ∀ a, a ≤ m → g a ≤ c*h a + ∑ y ∈ q, k y a) :
    pay p m g ≤ c * pay p m h + ∑ y ∈ q, pay p m (k y) := by
  apply pay_le
  intro i hi
  refine (lin_bound hi le).trans ?_
  have e : linear p m i (fun a => c*h a + ∑ y ∈ q, k y a) =
      c * linear p m i h + ∑ y ∈ q, linear p m i (k y) := by
    simp only [linear,mul_add,sum_add_distrib,Finset.mul_sum]
    rw [sum_comm (s:=range (m+1)) (t:=q)]
    ring
  rw [e]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (get h hi))
    (sum_le_sum fun y _ => get (k y) hi)

def shrink (j i : ℕ) := if i ≤ j then i else i-1
def pushed (j i : ℕ) := if i ≤ j then j+1 else j

lemma shortened (hj : j ≤ m) (hi : i ≤ m+1) : shrink j i ≤ m := by
  unfold shrink
  split <;> omega

lemma pass (w : W) (x d : ℕ) (hj : j ≤ w.length) (hi : i ≤ w.length+1) :
    (w.insertIdx j d).insertIdx i x =
      (w.insertIdx (shrink j i) x).insertIdx (pushed j i) d := by
  unfold shrink pushed
  by_cases e : i ≤ j
  · rw [if_pos e,if_pos e,List.insertIdx_comm x d e hj]
  rw [if_neg e,if_neg e]
  simpa only [show i-1+1=i by omega] using List.insertIdx_comm d x
      (by omega : j ≤ i-1) (by omega : i-1 ≤ w.length)

lemma repeat_slot (g : ℕ → ℕ) (hj : j ≤ m) :
    (∑ i ∈ range (m+2), g (shrink j i)) = (∑ i ∈ range (m+1), g i) + g j := by
  induction m with
  | zero =>
    have : j = 0 := by omega
    subst j
    simp [sum_range_succ,shrink]
  | succ m ih =>
    rw [sum_range_succ, show shrink j (m+1+1)=m+1 by simp [shrink, show ¬ m+1+1≤j by omega]]
    by_cases e : j ≤ m
    · rw [ih e,sum_range_succ g (m+1)]
      omega
    have eq : j = m+1 := by omega
    subst j
    congr 1
    exact sum_congr rfl fun i hi => by
      rw [shrink,if_pos (Nat.le_of_lt_succ (mem_range.mp hi))]

lemma split_pay (g : ℕ → ℕ) (hj : j ≤ m) :
    pay p (m+1) (fun i => g (shrink j i)) ≤ pay p m g + g j := by
  apply pay_le
  intro i hi
  have h := get (p:=p) g (shortened hj hi)
  unfold linear at *
  rw [repeat_slot g hj]
  dsimp only
  omega

lemma fresh (hw : d ∉ w) (e : d ≠ x) (i : ℕ) : d ∉ w.insertIdx i x := by
  intro h
  exact (List.eq_or_mem_of_mem_insertIdx h).elim e hw

lemma erase_free (hw : d ∉ w) (hj : j ≤ w.length) :
    (w.insertIdx j d).erase d = w := by
  induction w generalizing j with
  | nil =>
    have : j = 0 := by simpa using hj
    simp [this]
  | cons a w ih =>
    simp only [List.mem_cons,not_or] at hw
    cases j with
    | zero => simp
    | succ j =>
      rw [List.insertIdx_succ_cons, List.erase_cons_tail, ih hw.2 (by simpa using hj)]
      simp [Ne.symm hw.1]

lemma preplaced (p d : ℕ) (f : W → ℕ) (nd : s.Nodup) (hs : d ∉ s) (hw : d ∉ w)
    (hj : j ≤ w.length) :
    value p (free d f) s (w.insertIdx j d) ≤ value p f s w +
    ∑ y ∈ s.toFinset, value p f (s.erase y) (w.insertIdx j y) := by
  induction s generalizing w j with
  | nil => simp [value,free,erase_free hw hj]
  | cons a s ih =>
    obtain ⟨na,nd⟩ := List.nodup_cons.mp nd
    simp only [List.mem_cons,not_or] at hs
    let h := fun i => value p f s (w.insertIdx i a)
    let k := fun y i => value p f (s.erase y) ((w.insertIdx j y).insertIdx i a)
    have pt (i) (hi : i ≤ w.length+1) :
        value p (free d f) s ((w.insertIdx j d).insertIdx i a) ≤
        1*h (shrink j i) + ∑ y ∈ s.toFinset, k y i := by
      have hj' : pushed j i ≤ (w.insertIdx (shrink j i) a).length := by
        rw [List.length_insertIdx_of_le_length (shortened hj hi)]
        unfold pushed
        split <;> omega
      rw [pass w a d hj hi,one_mul]
      refine (ih nd hs.2 (fresh hw hs.1 _) hj').trans ?_
      refine le_of_eq (congrArg (h (shrink j i) + ·) (sum_congr rfl ?_))
      intro y _
      dsimp [k]
      rw [pass w a y hj hi]
    rw [value, List.length_insertIdx_of_le_length hj]
    refine (combine (p:=p) (h:=fun i => h (shrink j i)) (k:=k) pt).trans ?_
    rw [one_mul,List.toFinset_cons,sum_insert (by simpa using na),List.erase_cons_head,value]
    have eq : (∑ y ∈ s.toFinset, pay p (w.length+1) (k y)) =
        ∑ y ∈ s.toFinset, value p f ((a::s).erase y) (w.insertIdx j y) := by
      apply sum_congr rfl
      intro y hy
      have ne : y ≠ a := by
        intro e
        exact na (e ▸ List.mem_toFinset.mp hy)
      rw [List.erase_cons_tail (by simp [Ne.symm ne]),value,List.length_insertIdx_of_le_length hj]
    rw [eq, ← add_assoc]
    exact Nat.add_le_add_right (split_pay h hj) _


lemma cancel (p d : ℕ) (f : W → ℕ) (nd : (l++s).Nodup)
    (hs : d ∉ l++s) (hw : d ∉ w) :
    value p (free d f) (l ++ d::s) w ≤
      (w.length+l.length+1+p)*value p f (l++s) w +
      ∑ y ∈ s.toFinset, value p f (l++y::s.erase y) w := by
  induction l generalizing w with
  | nil =>
    simp only [List.nil_append,List.length_nil,Nat.add_zero] at *
    let g := fun i => value p (free d f) s (w.insertIdx i d)
    let k := fun y i => value p f (s.erase y) (w.insertIdx i y)
    have h : pay p w.length g ≤ 1 * pay p w.length (fun _ => value p f s w) +
          ∑ y ∈ s.toFinset, pay p w.length (k y) :=
      combine fun i hi => by rw [one_mul]; exact preplaced p d f nd hs hw hi
    have unif : pay p w.length (fun _ => value p f s w) ≤
        (w.length+1+p)*value p f s w := by
      apply pay_le
      intro i _
      simp only [linear,sum_const,card_range,smul_eq_mul,add_mul]
      exact le_rfl
    rw [one_mul] at h
    exact h.trans (Nat.add_le_add_right unif _)
  | cons x l ih =>
    rw [List.cons_append] at nd hs
    replace nd := (List.nodup_cons.mp nd).2
    simp only [List.mem_cons,not_or] at hs
    simp only [List.cons_append,List.length_cons,value]
    refine combine (k:=fun y i => value p f (l++y::s.erase y) (w.insertIdx i x)) ?_
    intro i hi
    have h := ih nd hs.2 (fresh hw hs.1 i)
    rw [List.length_insertIdx_of_le_length hi,show w.length+1+l.length=w.length+(l.length+1) by omega] at h
    exact h

lemma last (p d : ℕ) (f : W → ℕ) (hs : d ∉ s) (hw : d ∉ w) :
    value p (free d f) (s++[d]) w =
      (w.length+s.length+1+p)*value p f s w := by
  induction s generalizing w with
  | nil =>
    have e (i) (hi : i ≤ w.length) :
        linear p w.length i (fun j => free d f (w.insertIdx j d)) =
          (w.length+1+p)*f w := by
      have h : (∑ i ∈ range (w.length+1), free d f (w.insertIdx i d)) =
          (w.length+1)*f w := by
        calc
          _ = ∑ _ ∈ range (w.length+1), f w := sum_congr rfl fun j hj =>
            congrArg f (erase_free hw (Nat.le_of_lt_succ (mem_range.mp hj)))
          _ = _ := by simp
      change (∑ i ∈ range (w.length+1), free d f (w.insertIdx i d)) +
        p * free d f (w.insertIdx i d) = _
      rw [h, free, erase_free hw hi,add_mul (w.length+1)]
    simp only [List.nil_append,List.length_nil,Nat.add_zero,value]
    apply le_antisymm
    · exact pay_le fun i hi => (e i hi).le
    rw [← e 0 (Nat.zero_le _)]
    exact get _ (Nat.zero_le _)
  | cons x s ih =>
    simp only [List.mem_cons,not_or] at hs
    simp only [List.cons_append,List.length_cons,value]
    let c := w.length+(s.length+1)+1+p
    let a := fun i => value p (free d f) (s++[d]) (w.insertIdx i x)
    let b := fun i => value p f s (w.insertIdx i x)
    have e (i) (hi : i ≤ w.length) : linear p w.length i a = c * linear p w.length i b := by
      have u (j) (hj : j ≤ w.length) : a j = c * b j := by
        dsimp [a,b,c]
        rw [ih hs.2 (fresh hw hs.1 _),List.length_insertIdx_of_le_length hj,
          show w.length+1+s.length=w.length+(s.length+1) by omega]
      unfold linear
      rw [u i hi, sum_congr rfl (fun j hj => u j (Nat.le_of_lt_succ (mem_range.mp hj))),
        ← mul_sum]
      ring
    change pay p w.length a = c * pay p w.length b
    apply le_antisymm
    · exact pay_le fun i hi => (e i hi).le.trans (Nat.mul_le_mul_left _ (get b hi))
    obtain ⟨i,hi,eq⟩ := exists_mem_eq_sup (s:=range (w.length+1))
      (by simp) (fun i => linear p w.length i b)
    have ht := Nat.le_of_lt_succ (mem_range.mp hi)
    unfold pay
    rw [eq,← e _ ht]
    exact get _ ht


def best (p : ℕ) (f : W → ℕ) (s w : W) : ℕ :=
  s.permutations.toFinset.sup fun t => value p f t w

lemma best_ge (p : ℕ) (f : W → ℕ) (w : W) {t s : W} (e : t.Perm s) :
    value p f t w ≤ best p f s w :=
  le_sup (f:=fun t => value p f t w) (List.mem_toFinset.mpr (List.mem_permutations.mpr e))

lemma attain (p : ℕ) (f : W → ℕ) (s w : W) :
    ∃ t : W, t.Perm s ∧ best p f s w = value p f t w := by
  have ne : s.permutations.toFinset.Nonempty :=
    ⟨s,List.mem_toFinset.mpr (List.mem_permutations.mpr (.refl _))⟩
  obtain ⟨t,mem,e⟩ := exists_mem_eq_sup _ ne (fun t => value p f t w)
  exact ⟨t,List.mem_permutations.mp (List.mem_toFinset.mp mem),e⟩

lemma split_schedule {t : W} (h : t.Perm (d::s)) :
    ∃ l r : W, t = l ++ d::r ∧ (l++r).Perm s := by
  have m : d ∈ t := h.symm.subset (by simp)
  obtain ⟨l,r,rfl⟩ := List.append_of_mem m
  have e : (d::(l++r)).Perm (d::s) := List.perm_middle.symm.trans h
  exact ⟨l,r,rfl,(List.perm_cons _).mp e⟩

lemma upper (p : ℕ) (f : W → ℕ) (nd : s.Nodup) (hs : d ∉ s) (hw : d ∉ w)
    {t : W} (ht : t.Perm (d::s)) :
    value p (free d f) t w ≤ (w.length+s.length+1+p) * best p f s w := by
  obtain ⟨l,r,rfl,e⟩ := split_schedule ht
  have nr := e.symm.nodup nd
  have a := cancel p d f nr (fun h => hs (e.subset h)) hw
  have b : (∑ y ∈ r.toFinset, value p f (l++y::r.erase y) w) ≤ r.length * best p f s w := by
    have u : r.Nodup := nr.of_append_right
    calc
      _ ≤ ∑ _ ∈ r.toFinset, best p f s w := by
        apply sum_le_sum
        intro y hy
        exact best_ge p f w (((List.perm_cons_erase (List.mem_toFinset.mp hy)).symm.append_left l).trans e)
      _ = _ := by simp [List.toFinset_card_of_nodup u]
  refine a.trans ((Nat.add_le_add (Nat.mul_le_mul_left _ (best_ge p f w e)) b).trans ?_)
  rw [← add_mul]
  have len := e.length_eq
  rw [List.length_append] at len
  exact le_of_eq (congrArg (· * best p f s w) (by omega))

end UFreeTicket
open UFreeTicket

theorem ulam_free_ticket (p d : ℕ) (f : W → ℕ) (s w : W) (nd : s.Nodup)
    (hs : d ∉ s) (hw : d ∉ w) :
    best p (free d f) (d::s) w = (w.length+s.length+1+p) * best p f s w := by
  apply le_antisymm
  · obtain ⟨t,mt,e⟩ := attain p (free d f) (d::s) w
    rw [e]
    exact upper p f nd hs hw mt
  obtain ⟨t,mt,e⟩ := attain p f s w
  have eq : (t++[d]).Perm (d::s) :=
    (show (t++[d]).Perm (d::t) from by simpa using
      (List.perm_middle (a:=d) (l₁:=t) (l₂:=[]))).trans (mt.cons d)
  have b := best_ge p (free d f) w eq
  rw [last p d f (fun h => hs (mt.subset h)) hw,mt.length_eq] at b
  rw [e]
  exact b
