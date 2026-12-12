import AFTD.Prelude
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.LuTransferFixedBound
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraphAdjInlInr
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraphNotAdjSameSide
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.Monomial

/-!
# lu_cycle_length_bound

Topic: graphs   Node: 8b58e3e2f811

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

In the graph Λ over a field F with k at least two, every simple cycle has length at least k+4.
-/

namespace LUWalk
open Polynomial
variable {F : Type} [Field F] {k : ℕ}

abbrev V (F : Type) [Field F] (k : ℕ) :=
  {l : Fin (k+1) → F // l 1 = l 2} ⊕ {r : Fin (k+1) → F // r 1 = 0}

def raw (v : V F k) : Fin (k+1) → F :=
  Sum.elim Subtype.val Subtype.val v

def get (v : V F k) (i : ℕ) : F :=
  if hi : i ≤ k then raw v ⟨i, by omega⟩ else 0

def low (s : Bool) (j : ℕ) : Prop := (j % 2 = 0 ↔ s = true)
instance (s : Bool) (j : ℕ) : Decidable (low s j) := by unfold low; infer_instance

def idx (s : Bool) (j : ℕ) : ℕ :=
  if low s j then 2 * (j-1) - 1 else 2 * (j-1)

def val (v : V F k) (j : ℕ) : F :=
  if j = 0 then 1 else get v (idx v.isLeft j)

def slot (v : V F k) (b : Fin 2) (j : ℕ) : F :=
  if b = (if low v.isLeft j then 1 else 0) then val v j else 0

theorem flip {v w : V F k} (h : (lazebnik_ustimenko_lambda_graph F k).Adj v w) :
    v.isLeft = !w.isLeft := by
  have hn := lazebnik_ustimenko_lambda_graph_not_adj_same_side F k
  cases v <;> cases w
  · exact (hn.1 _ _ h).elim
  · rfl
  · rfl
  · exact (hn.2 _ _ h).elim

theorem get_adj {v w : V F k} (h : (lazebnik_ustimenko_lambda_graph F k).Adj v w)
    {i : ℕ} (hi : 2 ≤ i) (hik : i ≤ k) :
    get v i + get w i = if (i % 4 ≥ 2 ↔ v.isLeft = true)
      then get w 0 * get v (i-2) else get v 0 * get w (i-2) := by
  have hn := lazebnik_ustimenko_lambda_graph_not_adj_same_side F k
  cases v with
  | inl l =>
    cases w with
    | inl l' => exact (hn.1 _ _ h).elim
    | inr r =>
      have e := (lazebnik_ustimenko_lambda_graph_adj_inl_inr F k l r).mp h ⟨i, by omega⟩ hi
      simp only [get, dif_pos hik, dif_pos (by omega : 0 ≤ k), dif_pos (by omega : i-2 ≤ k)]
      change l.val ⟨i,_⟩ + r.val ⟨i,_⟩ = if (i % 4 ≥ 2 ↔ true = true) then
        r.val 0 * l.val ⟨i-2,_⟩ else l.val 0 * r.val ⟨i-2,_⟩
      simp only at e
      simp only [iff_true]
      split <;> split at e <;> first | exact e | omega
  | inr r =>
    cases w with
    | inr r' => exact (hn.2 _ _ h).elim
    | inl l =>
      have e := (lazebnik_ustimenko_lambda_graph_adj_inl_inr F k l r).mp h.symm ⟨i, by omega⟩ hi
      rw [add_comm]
      simp only [get, dif_pos hik, dif_pos (by omega : 0 ≤ k), dif_pos (by omega : i-2 ≤ k)]
      change l.val ⟨i,_⟩ + r.val ⟨i,_⟩ = if (i % 4 ≥ 2 ↔ false = true) then
        l.val 0 * r.val ⟨i-2,_⟩ else r.val 0 * l.val ⟨i-2,_⟩
      simp only at e
      simp only [Bool.false_eq_true, iff_false]
      split <;> split at e <;> first | exact e | omega

theorem get_one (hk : 2 ≤ k) (v : V F k) :
    get v 1 = if v.isLeft then get v 2 else 0 := by
  simp only [get, dif_pos hk, dif_pos (by omega : 1 ≤ k)]
  have h1 : (1 : Fin (k+1)) = ⟨1,by omega⟩ := by ext; simp; omega
  have h2 : (2 : Fin (k+1)) = ⟨2,by omega⟩ := by ext; simp [Nat.mod_eq_of_lt (show 2 < k+1 by omega)]
  rcases v with l|r
  · exact (congrArg l.val h1.symm).trans (l.property.trans (congrArg l.val h2))
  · exact (congrArg r.val h1.symm).trans r.property

theorem get_ext {v w : V F k} (hs : v.isLeft = w.isLeft)
    (h : ∀ i ≤ k, get v i = get w i) : v = w := by
  have he : raw v = raw w := by
    funext i
    simpa only [get, dif_pos (Nat.le_of_lt_succ i.isLt)] using h i.val (Nat.le_of_lt_succ i.isLt)
  rcases v with l|r <;> rcases w with l'|r'
  · exact congrArg Sum.inl (Subtype.ext he)
  · contradiction
  · contradiction
  · exact congrArg Sum.inr (Subtype.ext he)

theorem uniq (hk : 2 ≤ k) {u v w : V F k}
    (h : (lazebnik_ustimenko_lambda_graph F k).Adj u v)
    (g : (lazebnik_ustimenko_lambda_graph F k).Adj w v) (e : get u 0 = get w 0) : u = w := by
  have hs := (flip h).trans (flip g).symm
  have hh : ∀ i ≤ k, i ≠ 1 → get u i = get w i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi h1
      by_cases hi0 : i = 0
      · exact hi0 ▸ e
      have h2 : 2 ≤ i := by omega
      have a := get_adj h h2 hi
      have b := get_adj g h2 hi
      rw [hs,e] at a
      split at a
      · rename_i ht
        rw [if_pos ht] at b
        have hh : get u (i-2) = get w (i-2) := by
          by_cases he : i-2 = 1
          · rw [he,get_one hk u,get_one hk w,hs,ih 2 (by omega) hk (by decide)]
          · exact ih _ (by omega) (by omega) he
        rw [hh] at a
        exact add_right_cancel (a.trans b.symm)
      · rename_i ht
        rw [if_neg ht] at b
        exact add_right_cancel (a.trans b.symm)
  apply get_ext hs
  intro i hi
  by_cases he : i = 1
  · rw [he,get_one hk u,get_one hk w,hs,hh 2 hk (by decide)]
  exact hh i hi he
end LUWalk

namespace LUWalk
open Polynomial
variable {F : Type} [Field F] {k : ℕ}

theorem idx_prev {s t : Bool} (hs : s = !t) (j : ℕ) :
    low s (j+1) ↔ low t j := by
  subst s
  cases t <;> simp [low] <;> omega

theorem idx_sub {s t : Bool} (hs : s = !t) (j : ℕ) :
    idx s (j+1) - 2 = idx t j := by
  unfold idx
  simp only [idx_prev hs]
  split <;> omega

theorem val_step (hk : 2 ≤ k) {u v w : V F k}
    (h : (lazebnik_ustimenko_lambda_graph F k).Adj u v)
    (g : (lazebnik_ustimenko_lambda_graph F k).Adj w v) (j : ℕ)
    (hi : idx w.isLeft (j+1) ≤ k) :
    val w (j+1) = (get w 0 - get u 0) * val v j + val u (j+1) := by
  have hs := (flip h).trans (flip g).symm
  cases j with
  | zero =>
    have hx : ∀ s, idx s 1 = 0 := by intro s; unfold idx; split <;> rfl
    simp [val,hx]
  | succ j =>
    simp only [val, Nat.succ_ne_zero, if_false, hs]
    by_cases he : idx w.isLeft (j+1+1) < 2
    · have hj : j = 0 := by unfold idx at he; split at he <;> omega
      subst j
      have hw : w.isLeft = true := by
        cases hw : w.isLeft
        · rw [hw] at he; exact (by decide : ¬idx false 2 < 2) he |>.elim
        · rfl
      rw [hw]
      have a := get_adj h (show 2 ≤ 2 by omega) hk
      have b := get_adj g (show 2 ≤ 2 by omega) hk
      rw [hs,hw,if_pos (by decide)] at a
      rw [hw,if_pos (by decide)] at b
      have h1 : ∀ s, idx s 1 = 0 := by intro s; unfold idx; split <;> rfl
      rw [show idx true (0+1+1) = 1 by decide,get_one hk w,get_one hk u,hs,hw, if_pos rfl, if_pos rfl,h1]
      linear_combination b-a
    · have ht : ¬ (idx w.isLeft (j+1+1) % 4 ≥ 2 ↔ w.isLeft = true) := by
        cases he' : w.isLeft <;> simp [idx,low] <;> split <;> omega
      have a := get_adj h (le_of_not_gt he) hi
      have b := get_adj g (le_of_not_gt he) hi
      rw [hs,if_neg ht,idx_sub (flip g)] at a
      rw [if_neg ht,idx_sub (flip g)] at b
      linear_combination b-a

def Fits (v : V F k) (f : Fin 2 → F[X]) : Prop :=
  ∀ b j, idx v.isLeft j ≤ k → (f b).coeff j = slot v b j

theorem fits_step (hk : 2 ≤ k) {u v w : V F k}
    (h : (lazebnik_ustimenko_lambda_graph F k).Adj u v)
    (g : (lazebnik_ustimenko_lambda_graph F k).Adj w v)
    {M : Matrix (Fin 2) (Fin 2) F[X]} (ha : Fits v (M 0)) (hb : Fits u (M 1))
    {a : F} (he : a = get w 0 - get u 0) :
    let N := !![C a * X, 1; 1, 0] * M
    Fits w (N 0) ∧ Fits v (N 1) := by
  have hs := (flip h).trans (flip g).symm
  dsimp only
  constructor
  · intro b j hj
    have h1 := hb b j (by rw [hs]; exact hj)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, coeff_add, mul_assoc, coeff_C_mul, h1]
    cases j with
    | zero => simp [slot,val,hs]
    | succ j =>
      rw [coeff_X_mul, ha b j (by rw [← idx_sub (flip g)]; omega)]
      unfold slot
      simp only [hs,idx_prev (flip g),he,val_step hk h g j hj]
      split_ifs <;> simp
  · intro b j hj
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using ha b j hj

def width (s : Bool) (k : ℕ) :=
  k/2 + 2 + if k % 2 = 1 ∧ low s (k/2+2) then 1 else 0

theorem width_iff (s : Bool) (k j : ℕ) : j < width s k ↔ idx s j ≤ k := by
  unfold width idx
  by_cases he : j = k/2+2
  · subst j
    by_cases hx : low s (k/2+2) <;> simp only [hx,and_true,and_false,if_true,if_false] <;> (try split_ifs) <;> omega
  · split_ifs <;> omega

theorem width_sum {s t : Bool} (hs : s = !t) (k : ℕ) :
    width s k + width t k = k+4 := by
  subst s
  cases t <;> simp [width,low] <;> split_ifs <;> omega

noncomputable def row (v : V F k) (b : Fin 2) : F[X] :=
  ∑ j ∈ Finset.range (width v.isLeft k), monomial j (slot v b j)

theorem fits_row (v : V F k) : Fits v (row v) := by
  intro b j hj
  have h : j < width v.isLeft k := (width_iff ..).mpr hj
  simp [row, coeff_monomial,h]

noncomputable def base (u v : V F k) : Matrix (Fin 2) (Fin 2) F[X] :=
  Matrix.of ![row v, row u]

theorem base_unit {u v : V F k} (h : (lazebnik_ustimenko_lambda_graph F k).Adj u v) :
    (base u v).det.coeff 0 ≠ 0 := by
  have hu (b) := fits_row u b 0 (by unfold idx; split <;> simp)
  have hv (b) := fits_row v b 0 (by unfold idx; split <;> simp)
  have hs := flip h
  rw [Matrix.det_fin_two]
  cases e : v.isLeft <;> simp [base,coeff_sub,hu,hv,slot,val,hs,e,low]
end LUWalk

namespace LUWalk
open Polynomial
variable {F : Type} [Field F] {k : ℕ}

theorem path_matrix (hk : 2 ≤ k) (n : ℕ) (p : ℕ → V F k)
    (ha : ∀ i ≤ n, (lazebnik_ustimenko_lambda_graph F k).Adj (p i) (p (i+1)))
    (hn : ∀ i < n, p i ≠ p (i+2)) (M : Matrix (Fin 2) (Fin 2) F[X])
    (h0 : Fits (p 1) (M 0)) (h1 : Fits (p 0) (M 1)) :
    ∃ l : List F, l.length = n ∧ (∀ a ∈ l, a ≠ 0) ∧
      Fits (p (n+1)) ((lu_transfer l * M) 0) ∧ Fits (p n) ((lu_transfer l * M) 1) := by
  induction n generalizing p M with
  | zero => exact ⟨[], rfl, by simp, by simpa [lu_transfer] using h0, by simpa [lu_transfer] using h1⟩
  | succ n ih =>
    let a := get (p 2) 0 - get (p 0) 0
    have e0 := ha 0 (by omega)
    have e1 := (ha 1 (by omega)).symm
    have hne : a ≠ 0 := sub_ne_zero.mpr fun e => hn 0 (by omega) (uniq hk e0 e1 e.symm)
    have he := fits_step hk e0 e1 h0 h1 (show a = _ from rfl)
    obtain ⟨l,hl,hz,hv,hu⟩ := ih (fun i => p (i+1)) (fun i hi => ha (i+1) (by omega))
      (fun i hi => hn (i+1) (by omega)) _ he.1 he.2
    refine ⟨a :: l, by simp [hl], ?_, ?_, ?_⟩
    · simpa using And.intro hne hz
    · rw [lu_transfer, Matrix.mul_assoc]; exact hv
    · rw [lu_transfer, Matrix.mul_assoc]; exact hu

theorem fits_dvd {v : V F k} {f g : Fin 2 → F[X]} (hf : Fits v f) (hg : Fits v g)
    (b : Fin 2) : X ^ width v.isLeft k ∣ f b - g b := by
  rw [X_pow_dvd_iff]
  intro j hj
  have h := (width_iff ..).mp hj
  rw [coeff_sub,hf b j h,hg b j h,sub_self]

theorem closed_bound (hk : 2 ≤ k) (n : ℕ) (hp : 0 < n) (p : ℕ → V F k)
    (ha : ∀ i ≤ n, (lazebnik_ustimenko_lambda_graph F k).Adj (p i) (p (i+1)))
    (hn : ∀ i < n, p i ≠ p (i+2)) (he : p n = p 0) (he' : p (n+1) = p 1) :
    k+4 ≤ n := by
  let M := base (p 0) (p 1)
  have h0 : Fits (p 1) (M 0) := fits_row _
  have h1 : Fits (p 0) (M 1) := fits_row _
  obtain ⟨l,hl,hz,hv,hu⟩ := path_matrix hk n p ha hn M h0 h1
  rw [he'] at hv
  rw [he] at hu
  let d : Fin 2 → ℕ := ![width (p 1).isLeft k, width (p 0).isLeft k]
  have e0 := ha 0 (by omega)
  have hh := lu_transfer_fixed_bound l (by intro e; simp [e] at hl; omega) hz M (base_unit e0) d
    (by
      intro i j
      fin_cases i
      · exact fits_dvd hv h0 j
      · exact fits_dvd hu h1 j)
  have hd : d 0 + d 1 = k+4 := width_sum (flip e0.symm) k
  rwa [hd,hl] at hh

end LUWalk

theorem lu_cycle_length_bound {F : Type} [Field F] {k : ℕ} (hk : 2 ≤ k) {v : {l : Fin (k+1) → F // l 1 = l 2} ⊕ {r : Fin (k+1) → F // r 1 = 0}}
    (p : (lazebnik_ustimenko_lambda_graph F k).Walk v v) (hp : p.IsCycle) :
    k+4 ≤ p.length := by
  have ht := hp.three_le_length
  let f := fun i => if i ≤ p.length then p.getVert i else p.snd
  have fe : f p.length = f 0 := by simp [f]
  have fe' : f (p.length+1) = f 1 := by
    simp [f,SimpleGraph.Walk.snd]
  apply LUWalk.closed_bound hk p.length (by omega) f _ _ fe fe'
  · intro i hi
    by_cases he : i = p.length
    · subst i
      rw [fe',fe]
      simpa [f,show 1 ≤ p.length by omega] using p.adj_getVert_succ (show 0 < p.length by omega)
    · simpa only [f,if_pos hi, if_pos (show i+1 ≤ p.length by omega)] using
        p.adj_getVert_succ (show i < p.length by omega)
  · intro i hi
    by_cases he : i+2 ≤ p.length
    · simp only [f,if_pos he,if_pos (show i ≤ p.length by omega)]
      simpa using hp.getVert_sub_one_ne_getVert_add_one (show i+1 ≤ p.length by omega)
    · have e : i = p.length-1 := by omega
      simp only [f,if_neg he,if_pos (show i ≤ p.length by omega)]
      rw [e]
      exact hp.snd_ne_penultimate.symm
