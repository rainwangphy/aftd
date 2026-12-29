import AFTD.Prelude
import AFTD.Kb.Tcs.WengerTwoTerminalTranslates

/-!
# wenger_single_strip

Topic: graphs   Node: 728f7f40684a

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1. Refinement of the two-terminal construction with a single strip.

For odd p at least three the strip of p−1 fresh cyclic rows admits paths from position two back to position two with every length 2((p−1)p−D) for 0≤D≤(p−1)².
-/

namespace WGStrip

def startPos (p : ℕ) (u : Bool) : ℕ := if u then 2*p-2 else 2

def loss (u v : Bool) : ℕ := if u then (if v then 2 else 1) else 0

lemma options {p : ℕ} (hp : 3 ≤ p) (u v : Bool) :
    Run p 1 (startPos p u) (startPos p v) (2*(p-loss u v)) ∧
    Run p 1 (startPos p u) (startPos p v) (2*(1+loss u v)) := by
  cases u
  · constructor
    · simpa [startPos, loss] using first hp false v
    · simpa [startPos, loss] using first hp true v
  · constructor
    · cases v <;> simp only [startPos, loss, if_true, Bool.false_eq_true, if_false]
      all_goals
        apply single (by omega) (fun i => 2*p-2-i)
        all_goals (try simp [Step]) <;> intros <;> omega
    · cases v <;> simp only [startPos, loss, if_true, Bool.false_eq_true, if_false]
      all_goals
        apply single (by omega) (fun i => if i < 2 then 2*p-2+i else i-2)
        all_goals (try simp [Step]) <;> intros <;> (try split_ifs at *) <;> omega

end WGStrip

namespace WGStrip

def Dual (p n : ℕ) (u v : Bool) (d : ℕ) :=
  ∃ l, Run p n (startPos p u) (startPos p v) l ∧ l+2*d=2*(n*p) ∧
    Run p n (startPos p u) (startPos p v) (2*(n+d))

variable {p n m a b : ℕ} {u v w : Bool}

lemma Dual.join (e : Dual p n u v a) (f : Dual p m v w b) : Dual p (n+m) u w (a+b) := by
  obtain ⟨i,hi,ei,gi⟩ := e
  obtain ⟨j,hj,ej,gj⟩ := f
  exact ⟨_,WGStrip.join hi hj,by rw [Nat.add_mul]; omega,
    by rw [show 2*(n+m+(a+b))=2*(n+a)+2*(m+b) by omega]; exact WGStrip.join gi gj⟩

lemma base (p : ℕ) (u : Bool) : Dual p 0 u u 0 := by
  exact ⟨0,empty _ _,by simp,by simpa using empty p (startPos p u)⟩

lemma opt (hp : 3 ≤ p) (u v : Bool) : Dual p 1 u v (loss u v) := by
  have le : loss u v ≤ p := by cases u <;> cases v <;> simp [loss] <;> omega
  exact ⟨_,(options hp u v).1,by omega,(options hp u v).2⟩

lemma choose (hp : 3 ≤ p) (v : Bool) (r : ℕ) (hr : r ≤ 1) :
    Dual p 1 false v (r*(p-1)) := by
  interval_cases r
  · simpa [loss] using opt hp false v
  · simp only [one_mul]
    obtain ⟨h,g⟩ := options hp false v
    simp only [loss,Bool.false_eq_true,if_false,Nat.sub_zero,Nat.add_zero,mul_one] at h g
    exact ⟨2,g,by omega,by rwa [show 1+(p-1)=p by omega]⟩

lemma plain_rows (hp : 3 ≤ p) (n q : ℕ) (hq : q ≤ n) :
    Dual p n false false (q*(p-1)) := by
  induction n generalizing q with
  | zero => simpa [show q=0 by omega] using base p false
  | succ n ih =>
    have e := (ih (q-1) (by omega)).join (choose hp false (min q 1) (by omega))
    rw [← Nat.add_mul,show q-1+min q 1=q by omega] at e
    exact e

lemma string (hp : 3 ≤ p) (n : ℕ) : Dual p n true true (2*n) := by
  induction n with
  | zero => simpa using base p true
  | succ n ih =>
    have h := ih.join (opt hp true true)
    rw [Nat.mul_succ]
    exact h

lemma odd_run (hp : 3 ≤ p) (s r : ℕ) (hr : r ≤ 1) :
    Dual p (s+2) false false (r*(p-1)+(2*s+1)) := by
  have h := ((choose hp true r hr).join (string hp s)).join (opt hp true false)
  rw [show 1+s+1=s+2 by omega,Nat.add_assoc (r*(p-1))] at h
  exact h

lemma rem_run (hp : 3 ≤ p) (ho : Odd p) (r : ℕ) (pos : 0 < r) (lt : r < p-1) :
    ∃ n, n ≤ p-1 ∧ 2*n ≤ p-1+4 ∧
      ∀ t ≤ 1, Dual p n false false (t*(p-1)+r) := by
  obtain ⟨a,ha⟩ := ho
  rcases Nat.even_or_odd r with ⟨j,h⟩|⟨j,h⟩
  · refine ⟨j-1+4,by omega,by omega,fun t ht => ?_⟩
    have e := (odd_run hp (j-1) t ht).join (odd_run hp 0 0 (by omega))
    rwa [zero_mul,zero_add (2*0+1),show t*(p-1)+(2*(j-1)+1)+(2*0+1)=t*(p-1)+r by omega] at e
  · refine ⟨j+2,by omega,by omega,fun t ht => ?_⟩
    rw [h]
    exact odd_run hp _ _ ht

lemma half (hp : 3 ≤ p) (ho : Odd p) (D : ℕ) (hd : 2*D ≤ (p-1)*(p-1)) :
    Dual p (p-1) false false D := by
  let q := D/(p-1)
  let r := D%(p-1)
  have e : q*(p-1)+r=D := Nat.div_add_mod' _ _
  have lt : r<p-1 := Nat.mod_lt _ (by omega)
  have prod : (2*q)*(p-1)+2*r=2*D := by rw [Nat.mul_assoc,← Nat.mul_add,e]
  have le : 2*q ≤ p-1 := le_of_mul_le_mul_right (by omega : (2*q)*(p-1) ≤ (p-1)*(p-1)) (by omega)
  rw [← e]
  by_cases z : r=0
  · rw [z,add_zero]
    exact plain_rows hp _ _ (by omega)
  have qlt : 2*q < p-1 := lt_of_mul_lt_mul_right (by omega : (2*q)*(p-1) < (p-1)*(p-1)) (by omega)
  obtain ⟨n,le',le'',run⟩ := rem_run hp ho r (by omega) lt
  obtain ⟨m,hm⟩ := ho
  have h := (plain_rows hp (p-1-n) (q-1) (by omega)).join (run (min q 1) (by omega))
  rwa [Nat.sub_add_cancel le',← Nat.add_assoc,← Nat.add_mul,show q-1+min q 1=q by omega] at h

end WGStrip

theorem wenger_single_strip {p : ℕ} (hp : 3 ≤ p) (ho : Odd p) (D : ℕ)
    (hd : D ≤ (p-1)*(p-1)) :
    ∃ l, WGStrip.Run p (p-1) 2 2 l ∧ l+2*D=2*((p-1)*p) := by
  by_cases h : 2*D ≤ (p-1)*(p-1)
  · obtain ⟨l,hl,e,_⟩ := WGStrip.half hp ho D h
    exact ⟨l,hl,e⟩
  obtain ⟨_,_,_,e⟩ := WGStrip.half hp ho ((p-1)*(p-1)-D) (by omega)
  have mul : (p-1)*p=(p-1)*(p-1)+(p-1) := by
    rw [← Nat.mul_succ,show (p-1).succ=p by omega]
  exact ⟨_,e,by omega⟩
