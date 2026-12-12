import AFTD.Prelude
import AFTD.Kb.Tcs.LuCycleLengthBound
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraphAdjInlInr

/-!
# lu_transfer_cycle_bound

Topic: graphs   Node: 2ec26d564c0e

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

Let F be a field and k,n natural numbers with 2 ≤ k and k+4 ≤ 2n. Any nonempty word of nonzero elements of F whose transfer agrees with the identity modulo X^n entrywise gives an upper bound of its length for the extended girth of Λ over F in dimension k.
-/

namespace LUWalk
open Polynomial
variable {F : Type} [Field F] {k : ℕ}

def fill (s : Bool) (v : V F k) (x : F) : ℕ → F
  | 0 => x
  | 1 => if s then x * get v 0 - get v 2 else 0
  | i+2 => (if ((i+2)%4 ≥ 2 ↔ s = true)
      then get v 0 * fill s v x i else x * get v i) - get v (i+2)

theorem neighbor (hk : 2 ≤ k) (v : V F k) (x : F) :
    ∃ w : V F k, (lazebnik_ustimenko_lambda_graph F k).Adj w v ∧ get w 0 = x := by
  have h1 : (1 : Fin (k+1)).val = 1 := by simp; omega
  have h2 : (2 : Fin (k+1)).val = 2 := by simp [Nat.mod_eq_of_lt (show 2 < k+1 by omega)]
  cases v with
  | inr r =>
    let l : {l : Fin (k+1) → F // l 1 = l 2} :=
      ⟨fun i => fill true (Sum.inr r : V F k) x i.val, by
        dsimp only
        rw [h1,h2,fill,fill,fill,if_pos (by decide),if_pos (by decide),mul_comm]⟩
    refine ⟨Sum.inl l, ?_, by simp [l,get,raw,fill]⟩
    apply (lazebnik_ustimenko_lambda_graph_adj_inl_inr F k l r).mpr
    rintro ⟨_|_|i,hi⟩ hj
    · contradiction
    · contradiction
    · simp only [l,fill,Fin.val_zero,get,dif_pos (by omega : i ≤ k),
        dif_pos (by omega : i+2 ≤ k), dif_pos (by omega : 0 ≤ k),raw,Sum.elim_inr,
        sub_add_cancel,iff_true]
      split <;> split <;> first | rfl | omega
  | inl l =>
    let r : {r : Fin (k+1) → F // r 1 = 0} :=
      ⟨fun i => fill false (Sum.inl l : V F k) x i.val, by dsimp only; rw [h1]; rfl⟩
    refine ⟨Sum.inr r, SimpleGraph.Adj.symm ?_, by simp [r,get,raw,fill]⟩
    apply (lazebnik_ustimenko_lambda_graph_adj_inl_inr F k l r).mpr
    rintro ⟨_|_|i,hi⟩ hj
    · contradiction
    · contradiction
    · rw [add_comm]
      simp only [r,fill,Fin.val_zero,get,dif_pos (by omega : i ≤ k),
        dif_pos (by omega : i+2 ≤ k), dif_pos (by omega : 0 ≤ k),raw,Sum.elim_inl,
        sub_add_cancel,Bool.false_eq_true,iff_false]
      split <;> split <;> first | rfl | omega

theorem realize (hk : 2 ≤ k) (l : List F) (hz : ∀ a ∈ l, a ≠ 0)
    {u v : V F k} (h : (lazebnik_ustimenko_lambda_graph F k).Adj u v)
    (M : Matrix (Fin 2) (Fin 2) F[X]) (h0 : Fits v (M 0)) (h1 : Fits u (M 1)) :
    ∃ p : ℕ → V F k, p 0 = u ∧ p 1 = v ∧
      (∀ i ≤ l.length, (lazebnik_ustimenko_lambda_graph F k).Adj (p i) (p (i+1))) ∧
      (∀ i < l.length, p i ≠ p (i+2)) ∧
      Fits (p (l.length+1)) ((lu_transfer l * M) 0) ∧
      Fits (p l.length) ((lu_transfer l * M) 1) := by
  induction l generalizing u v M with
  | nil =>
    refine ⟨fun i => if i = 0 then u else v, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro i hi; have : i = 0 := by simpa using hi
      subst i; exact h
    · simp
    · simpa [lu_transfer] using h0
    · simpa [lu_transfer] using h1
  | cons a l ih =>
    obtain ⟨w,hw,he⟩ := neighbor hk v (a + get u 0)
    have he' : a = get w 0 - get u 0 := by rw [he,add_sub_cancel_right]
    have hh := fits_step hk h hw h0 h1 he'
    obtain ⟨q,hq0,hq1,ha,hn,hv,hu⟩ := ih (fun b hb => hz b (by simp [hb])) hw.symm _ hh.1 hh.2
    let p : ℕ → V F k := fun i => Nat.casesOn i u q
    refine ⟨p,rfl,hq0,?_,?_,?_,?_⟩
    · rintro (_|i) hi
      · change (lazebnik_ustimenko_lambda_graph F k).Adj u (q 0)
        rwa [hq0]
      · exact ha i (by simpa using hi)
    · rintro (_|i) hi
      · change u ≠ q 1
        rw [hq1]
        intro e
        apply hz a (by simp)
        rw [he',e,sub_self]
      · exact hn i (by simpa using hi)
    · rw [lu_transfer,Matrix.mul_assoc]; exact hv
    · rw [lu_transfer,Matrix.mul_assoc]; exact hu

end LUWalk

namespace LUWalk
open Polynomial
variable {F : Type} [Field F] {k : ℕ}

def L (F : Type) [Field F] (k : ℕ) : V F k := .inl ⟨fun _ => 0, rfl⟩
def R (F : Type) [Field F] (k : ℕ) : V F k := .inr ⟨fun _ => 0, rfl⟩

theorem zeroadj (F : Type) [Field F] (k : ℕ) :
    (lazebnik_ustimenko_lambda_graph F k).Adj (L F k) (R F k) := by
  apply (lazebnik_ustimenko_lambda_graph_adj_inl_inr F k _ _).mpr
  simp

theorem fitL : Fits (L F k) ((1 : Matrix (Fin 2) (Fin 2) F[X]) 1) := by
  intro b j hj
  cases j <;> fin_cases b <;> simp [slot,val,get,raw,L,low,Matrix.one_apply,coeff_one,apply_ite] <;> simp_all [L]

theorem fitR : Fits (R F k) ((1 : Matrix (Fin 2) (Fin 2) F[X]) 0) := by
  intro b j hj
  cases j <;> fin_cases b <;> simp [slot,val,get,raw,R,low,Matrix.one_apply,coeff_one,apply_ite] <;> simp_all [R]

theorem zero_row {v : V F k} {i : Fin 2}
    (h : Fits v ((1 : Matrix (Fin 2) (Fin 2) F[X]) i)) (j : ℕ)
    (hj : idx v.isLeft (j+1) ≤ k) : get v (idx v.isLeft (j+1)) = 0 := by
  let b : Fin 2 := if low v.isLeft (j+1) then 1 else 0
  have he := h b (j+1) hj
  simp only [slot, show b = (if low v.isLeft (j+1) then (1 : Fin 2) else 0) from rfl,
    if_true,val,Nat.succ_ne_zero,if_false] at he
  rw [← he, Matrix.one_apply]
  split <;> simp [coeff_one]

theorem zero_end (hk : 2 ≤ k) {u v : V F k}
    (h : (lazebnik_ustimenko_lambda_graph F k).Adj u v)
    (h0 : Fits v ((1 : Matrix (Fin 2) (Fin 2) F[X]) 0))
    (h1 : Fits u ((1 : Matrix (Fin 2) (Fin 2) F[X]) 1)) : u = L F k := by
  have hu : u.isLeft = true := by
    have hh := h1 1 0 (by unfold idx; split <;> simp)
    cases he : u.isLeft
    · simp [slot,low,he] at hh
    · rfl
  have hv : v.isLeft = false := by
    rw [flip h.symm, hu]; rfl
  have he : ∀ s, idx s 1 = 0 := by intro s; unfold idx; split <;> rfl
  have a : get u 0 = 0 := by simpa [he] using zero_row h1 0 (by simp [he])
  have b : get v 0 = 0 := by simpa [he] using zero_row h0 0 (by simp [he])
  have hi (i : ℕ) (hi : 2 ≤ i) (hh : i ≤ k) : get u i = 0 := by
    have ha := get_adj h hi hh
    simp only [a,b,zero_mul,ite_self] at ha
    let j := (i+1)/2
    have hidx : idx u.isLeft (j+1) = i ∨ idx v.isLeft (j+1) = i := by
      rw [hu,hv]
      simp [idx,low,j]
      split_ifs <;> omega
    rcases hidx with e|e
    · exact e ▸ zero_row h1 j (e.symm ▸ hh)
    · have hz : get v i = 0 := by rw [← e]; exact zero_row h0 j (by omega)
      rwa [hz,add_zero] at ha
  refine get_ext hu ?_
  intro i hh
  have hz : get (L F k) i = 0 := by simp [L,get,raw]
  rw [hz]
  by_cases e : i = 0
  · exact e ▸ a
  by_cases f : i = 1
  · rw [f,get_one hk,hu,if_pos rfl]; exact hi 2 le_rfl hk
  exact hi i (by omega) hh

theorem fits_mod {v : V F k} {M : Matrix (Fin 2) (Fin 2) F[X]} {i : Fin 2} (h : Fits v (M i))
    {n : ℕ} (hk : k+4 ≤ 2*n) (hm : ∀ i j, X ^ n ∣ (M - 1) i j) :
    Fits v ((1 : Matrix (Fin 2) (Fin 2) F[X]) i) := by
  intro b j hj
  have hj' : j < n := by unfold idx at hj; split at hj <;> omega
  have e := X_pow_dvd_iff.mp (hm i b) j hj'
  rw [Matrix.sub_apply,coeff_sub,sub_eq_zero] at e
  rw [← e]
  exact h _ _ hj
end LUWalk

namespace LUWalk
open SimpleGraph SimpleGraph.Walk

theorem mk_walk {V : Type} (G : SimpleGraph V) (f : ℕ → V) (n : ℕ)
    (ha : ∀ i < n, G.Adj (f i) (f (i+1))) :
    ∃ p : G.Walk (f 0) (f n), p.length = n ∧ ∀ i ≤ n, p.getVert i = f i := by
  induction n generalizing f with
  | zero => exact ⟨.nil,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨p,hp,he⟩ := ih (fun i => f (i+1)) (fun i hi => ha (i+1) (by omega))
    refine ⟨.cons (ha 0 (by omega)) p, by simp [hp], ?_⟩
    rintro (_|i) hi
    · rfl
    · simpa using he i (by omega)

theorem loop_bound {V : Type} (G : SimpleGraph V) (f : ℕ → V) (n : ℕ) (hn : 0 < n)
    (ha : ∀ i < n, G.Adj (f i) (f (i+1)))
    (hb : ∀ i, i+2 ≤ n → f i ≠ f (i+2)) (h : f n = f 0) :
    G.egirth ≤ (n : ℕ∞) := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    have h3 : 3 ≤ n := by
      have h1 := (ha 0 hn).ne
      by_contra! hl
      have e : n = 1 ∨ n = 2 := by omega
      rcases e with rfl|rfl
      · exact h1 h.symm
      · exact hb 0 (by decide) h.symm
    by_cases he : ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ n ∧ f i = f j
    · obtain ⟨i,j,hi,hij,hj,he⟩ := he
      refine le_trans (ih (j-i) (by omega) (fun a => f (i+a)) (by omega) ?_ ?_ ?_) ?_
      · intro a h'; simpa [Nat.add_assoc] using ha (i+a) (by omega)
      · intro a h'; simpa [Nat.add_assoc] using hb (i+a) (by omega)
      · simpa [Nat.add_sub_of_le hij.le] using he.symm
      · exact_mod_cast (show j-i ≤ n by omega)
    obtain ⟨p,hp,heq⟩ := mk_walk G f n ha
    have hex : ∃ q : G.Walk (f 0) (f 0), q.length = n ∧ ∀ i ≤ n, q.getVert i = f i := by
      exact ⟨p.copy rfl h, by simpa using hp, by simpa using heq⟩
    obtain ⟨q,hq,hf⟩ := hex
    have hcyc : q.IsCycle := by
      apply isCycle_iff_isPath_tail_and_le_length.mpr
      refine ⟨(IsPath.getVert_injOn_iff _).mp ?_, by omega⟩
      intro i hi j hj hij
      change i ≤ q.tail.length at hi
      change j ≤ q.tail.length at hj
      rw [length_tail,hq] at hi hj
      rw [getVert_tail,getVert_tail,hf _ (by omega),hf _ (by omega)] at hij
      rcases lt_trichotomy i j with hh|hh|hh
      · exact (he ⟨i+1,j+1,by omega,by omega,by omega,hij⟩).elim
      · exact hh
      · exact (he ⟨j+1,i+1,by omega,by omega,by omega,hij.symm⟩).elim
    simpa only [hq] using egirth_le_length hcyc
end LUWalk

open Polynomial in
theorem lu_transfer_cycle_bound (F : Type) [Field F] (k n : ℕ) (hk : 2 ≤ k) (hkn : k+4 ≤ 2*n)
    (l : List F) (hl : l ≠ []) (hz : ∀ a ∈ l, a ≠ 0)
    (hm : ∀ i j, X ^ n ∣ (lu_transfer l - 1) i j) :
    (lazebnik_ustimenko_lambda_graph F k).egirth ≤ (l.length : ℕ∞) := by
  obtain ⟨p,hp,_,ha,hn,hv,hu⟩ := LUWalk.realize hk l hz (LUWalk.zeroadj F k) 1 LUWalk.fitR LUWalk.fitL
  rw [mul_one] at hu hv
  apply LUWalk.loop_bound _ p _ (List.length_pos_iff.mpr hl) (fun i hi => ha i hi.le)
    (fun i hi => hn i (by omega))
  rw [hp]
  exact LUWalk.zero_end hk (ha _ le_rfl) (LUWalk.fits_mod hv hkn hm) (LUWalk.fits_mod hu hkn hm)
