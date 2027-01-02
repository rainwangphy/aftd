import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFreeTicket

/-!
# ulam_free_start

Topic: combinatorics   Node: c6743fd1ebe8

Provenance: helper lemma. OP-4544, IN-4064. Conjecture 1 of arXiv:2403.02276 for common length three and Section 6 of arXiv:2612.40620. Auxiliary step toward ulam_three_anticode. See state/campaigns/ulam_three_anticode/free-tickets.md. The auxiliary statement is not asserted by those papers.

Fix natural numbers p,d,b and a payoff f on words of naturals. Suppose s is a list of naturals with no repetitions (s.Nodup), 2 ≤ s.length and d ∉ s. The assertion UFreeTicket.cap p f s b that every permutation of s, used as two ordered starting labels followed by an insertion schedule, has score at most b is equivalent to the analogous UFreeTicket.cap assertion for d::s with d erased before evaluating f and bound (s.length+1+p)b. Scores sum over the slots and give the best slot p additional copies at each step.
-/

namespace UFreeTicket
open Finset
variable {p d x y b : ℕ} {s w : W} {f : W → ℕ}

def cap (p : ℕ) (f : W → ℕ) (s : W) (b : ℕ) : Prop :=
  ∀ x y (t : W), (x::y::t).Perm s → value p f t [x,y] ≤ b

lemma one (h : cap p f s b) (sz : 2 ≤ s.length) (e : (x::w).Perm s) : value p f w [x] ≤ (2+p)*b := by
  cases w with
  | nil =>
    have g := e.length_eq
    simp at g
    omega
  | cons a w =>
    have hx := h x a w e
    have ha := h a x w ((List.Perm.swap _ _ _).trans e)
    change pay p 1 (fun i => value p f w ([x].insertIdx i a)) ≤ _
    apply pay_le
    intro i hi
    have h' (j : ℕ) (hj : j ≤ 1) :
        value p f w ([x].insertIdx j a) ≤ b := by
      interval_cases j
      · exact ha
      exact hx
    refine (lin_bound (h:=fun _ => b) hi h').trans ?_
    simp [linear,add_mul,two_mul]

lemma pair_free (h : cap p f s b) (nd : s.Nodup) (freshD : d ∉ s)
    (sz : 2 ≤ s.length) (e : (x::w).Perm s) (j : ℕ) (hj : j ≤ 1) :
    value p (free d f) w ([x].insertIdx j d) ≤ (s.length+1+p)*b := by
  have nx := e.symm.nodup nd
  have nw := (List.nodup_cons.mp nx).2
  have fx : d ∉ x::w := fun h => freshD (e.subset h)
  simp only [List.mem_cons,not_or] at fx
  have first := preplaced p d f nw fx.2 (w:=[x]) (by simp [fx.1]) hj
  have rest : (∑ y ∈ w.toFinset, value p f (w.erase y) ([x].insertIdx j y)) ≤
      w.length*b := by
    calc
      _ ≤ ∑ _ ∈ w.toFinset, b := by
        apply sum_le_sum
        intro y hy
        have r := ((List.perm_cons_erase (List.mem_toFinset.mp hy)).symm.cons x).trans e
        interval_cases j
        · exact h y x _ ((List.Perm.swap _ _ _).trans r)
        exact h x y _ r
      _ = _ := by simp [List.toFinset_card_of_nodup nw]
  refine first.trans ((Nat.add_le_add (one h sz e) rest).trans ?_)
  rw [← add_mul]
  have len := e.length_eq
  simp only [List.length_cons] at len
  exact le_of_eq (congrArg (· * b) (by omega))

end UFreeTicket

open UFreeTicket

theorem ulam_free_start (p d : ℕ) (f : W → ℕ) (s : W) (b : ℕ)
    (nd : s.Nodup) (hs : d ∉ s) (sz : 2 ≤ s.length) :
    cap p (free d f) (d::s) ((s.length+1+p)*b) ↔ cap p f s b := by
  constructor
  · intro boosted x y w e
    have h : (x::y::w++[d]).Perm (d::s) := by
      have g : ((x::y::w)++[d]).Perm (d::x::y::w) := by
        simpa using (List.perm_middle (a:=d) (l₁:=x::y::w) (l₂:=[]))
      exact g.trans (e.cons d)
    have r := boosted x y (w++[d]) h
    have fs : d ∉ x::y::w := fun g => hs (e.subset g)
    simp only [List.mem_cons,not_or] at fs
    have l := e.length_eq
    simp only [List.length_cons] at l
    rw [UFreeTicket.last p d f fs.2.2 (by simp [fs.1,fs.2.1]),
      show [x,y].length+w.length+1+p=s.length+1+p by simp only [List.length_cons,List.length_nil]; omega] at r
    exact Nat.le_of_mul_le_mul_left r (by omega)
  intro orig x y w e
  by_cases dx : d = x
  · subst x
    exact pair_free orig nd hs sz ((List.perm_cons _).mp e) 0 (by decide)
  by_cases dy : d = y
  · subst y
    exact pair_free orig nd hs sz ((List.perm_cons _).mp ((List.Perm.swap _ _ _).trans e)) 1 (by decide)
  have mem : d ∈ x::y::w := e.symm.subset (by simp)
  have dw : d ∈ w := by simpa [dx,dy] using mem
  obtain ⟨l,t,rfl⟩ := List.append_of_mem dw
  have oo : (x::y::(l++t)).Perm s := by
    have mv := List.perm_middle (a:=d) (l₁:=x::y::l) (l₂:=t)
    exact (List.perm_cons _).mp (mv.symm.trans e)
  have ft : d ∉ x::y::(l++t) := fun g => hs (oo.subset g)
  have nx := oo.symm.nodup nd
  simp only [List.nodup_cons] at nx
  have uu := upper p f nx.2.2 (d:=d) (by simpa [dx,dy] using ft)
    (w:=[x,y]) (by simp [dx,dy]) (List.perm_middle (a:=d) (l₁:=l) (l₂:=t))
  have bb : best p f (l++t) [x,y] ≤ b := by
    obtain ⟨r,pr,k⟩ := attain p f (l++t) [x,y]
    rw [k]
    exact orig x y r (((pr.cons y).cons x).trans oo)
  have ll := oo.length_eq
  simp only [List.length_cons] at ll
  rw [show [x,y].length+(l++t).length+1+p=s.length+1+p by
      simp only [List.length_cons,List.length_nil]; omega] at uu
  exact uu.trans (Nat.mul_le_mul_left _ bb)
