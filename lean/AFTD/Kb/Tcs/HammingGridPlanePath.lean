import AFTD.Prelude

/-!
# hamming_grid_plane_path

Topic: graphs   Node: cbdee9d3261d

Provenance: helper lemma. OP-4398, IN-3367. arXiv:2612.38329, §3, Lemma 3.1 and Proposition 3.5. Auxiliary version allowing the endpoints to differ in both coordinates.

Over a finite alphabet F of size q ≥ 3, every two distinct words of length two admit a simple path with any number m of steps from 3 through 2q, each changing one coordinate, and no two steps on the same coordinate line.
-/

open Finset
set_option maxHeartbeats 2200000
namespace WGS
variable {F : Type*} {d : ℕ}
abbrev Word (d : ℕ) (F : Type*) := Fin d → F
def same (a b : Word d F) (j : Fin d) := ∀ l, l ≠ j → a l = b l
structure Route (x : ℕ → Word d F) (t : ℕ → Fin d) (m : ℕ) : Prop where
  step : ∀ i < m, same (x i) (x (i+1)) (t i)
  lines : ∀ i < m, ∀ j < m, t i = t j → same (x i) (x j) (t i) → i = j
def Path (a b : Word d F) (m : ℕ) :=
  ∃ (x : ℕ → Word d F) (t : ℕ → Fin d), x 0 = a ∧ x m = b ∧
    Set.InjOn x (Set.Iic m) ∧ Route x t m
def Loop (F : Type*) (d k : ℕ) :=
  ∃ (x : ℕ → Word d F) (t : ℕ → Fin d), x k = x 0 ∧
    Set.InjOn x (Set.Iio k) ∧ Route x t k
def Allowed (M m : ℕ) := m = 1 ∨ 3 ≤ m ∧ m ≤ M
end WGS

open Finset

namespace WGS

variable {F : Type*} [Fintype F]

lemma planeEnum (u v : F) (huv : u ≠ v) (p : ℕ)
    (hp : 0 < p) (hpq : p < Fintype.card F) :
    ∃ S : ℕ → F, S 0 = u ∧ S p = v ∧
      ∀ i < Fintype.card F, ∀ j < Fintype.card F, S i = S j → i = j := by
  classical
  have hq : 0 < Fintype.card F := hp.trans hpq
  let z : Fin (Fintype.card F) := ⟨0, hq⟩
  let k : Fin (Fintype.card F) := ⟨p, hpq⟩
  let e := (Fintype.equivFin F).symm
  let f := e.trans (Equiv.swap (e z) u)
  have fz : f z = u := Equiv.swap_apply_left (e z) u
  have uf : u ≠ f k := by
    intro h
    have eq := congrArg Fin.val (f.injective (fz.trans h))
    exact hp.ne (show 0 = p from eq)
  let g := f.trans (Equiv.swap (f k) v)
  have gz : g z = u := by
    change Equiv.swap (f k) v (f z) = u
    rw [fz, Equiv.swap_apply_of_ne_of_ne uf huv]
  have gk : g k = v := Equiv.swap_apply_left (f k) v
  let S : ℕ → F := fun i => if h : i < Fintype.card F then g ⟨i, h⟩ else u
  have val : ∀ i (hi : i < Fintype.card F), S i = g ⟨i, hi⟩ := by
    intro i hi
    dsimp only [S]
    rw [dif_pos hi]
  refine ⟨S, (val 0 hq).trans gz, (val p hpq).trans gk, ?_⟩
  intro i hi j hj hij
  rw [val i hi, val j hj] at hij
  exact congrArg Fin.val (g.injective hij)

lemma planeInterleave (a b : Word 2 F) (c r : Fin 2) (cr : c ≠ r)
    (cover : ∀ l : Fin 2, l = c ∨ l = r) (diff : a c ≠ b c)
    (m : ℕ) (lo : 3 ≤ m) (hi : m ≤ 2 * Fintype.card F)
    (C R : ℕ → F)
    (ci : ∀ i < Fintype.card F, ∀ j < Fintype.card F, C i = C j → i = j)
    (ri : ∀ i < Fintype.card F, ∀ j < Fintype.card F, R i = R j → i = j)
    (c0 : C 0 = a c) (r0 : R 0 ≠ a r) (rend : R ((m-1)/2) = b r)
    (oddEnd : m % 2 = 1 → C ((m-1)/2) = b c)
    (evenEnd : m % 2 = 0 → C ((m-1)/2) ≠ b c) :
    Path a b m := by
  let x : ℕ → Word 2 F := fun i l =>
    if l = c then (if i = m then b c else C (i/2))
    else (if i = 0 then a r else R ((i-1)/2))
  let t : ℕ → Fin 2 := fun i => if i % 2 = 0 then r else c
  have col : ∀ i < m, x i c = C (i/2) := by
    intro i h
    simp [x, h.ne]
  have row : ∀ i : ℕ, 0 < i → x i r = R ((i-1)/2) := by
    intro i h
    simp [x, cr.symm, h.ne']
  have startEq : x 0 = a := by
    funext l
    rcases cover l with hl | hl <;> subst l
    · exact (col 0 (by omega)).trans c0
    · simp [x, cr.symm]
  have endEq : x m = b := by
    funext l
    rcases cover l with hl | hl <;> subst l
    · simp [x]
    · exact (row m (by omega)).trans rend
  have distinct : ∀ i j : ℕ, i < j → j ≤ m → x i ≠ x j := by
    intro i j hij hj eq
    have hc := congrFun eq c
    have hr := congrFun eq r
    rw [col i (by omega)] at hc
    rw [row j (by omega)] at hr
    by_cases iz : i = 0
    · subst i
      rw [startEq] at hr
      by_cases jm : j = m
      · subst j
        rw [endEq] at hc
        exact diff (c0.symm.trans hc)
      · rw [col j (by omega)] at hc
        have eqc := ci (0/2) (by omega) (j/2) (by omega) hc
        have d : (j-1)/2 = 0 := by omega
        rw [d] at hr
        exact r0 hr.symm
    · rw [row i (by omega)] at hr
      have eqr := ri ((i-1)/2) (by omega) ((j-1)/2) (by omega) hr
      by_cases jm : j = m
      · subst j
        rw [endEq] at hc
        have d : i/2 = (m-1)/2 := by omega
        rw [d] at hc
        exact evenEnd (by omega) hc
      · rw [col j (by omega)] at hc
        have eqc := ci (i/2) (by omega) (j/2) (by omega) hc
        omega
  refine ⟨x, t, startEq, endEq, ?_, ?_⟩
  · intro i hi' j hj' eq
    have hi₀ : i ≤ m := hi'
    have hj₀ : j ≤ m := hj'
    rcases lt_trichotomy i j with h | h | h
    · exact (distinct i j h hj₀ eq).elim
    · exact h
    · exact (distinct j i h hi₀ eq.symm).elim
  constructor
  · intro i hi₀ l hl
    by_cases hp : i % 2 = 0
    · have ti : t i = r := if_pos hp
      rw [ti] at hl
      have lc := (cover l).resolve_right hl
      subst l
      rw [col i hi₀]
      by_cases hm : i+1 = m
      · rw [hm, endEq]
        have d : i/2 = (m-1)/2 := by omega
        rw [d]
        exact oddEnd (by omega)
      · rw [col (i+1) (by omega)]
        exact congrArg C (by omega)
    · have ti : t i = c := if_neg hp
      rw [ti] at hl
      have lr := (cover l).resolve_left hl
      subst l
      rw [row i (by omega), row (i+1) (by omega)]
      exact congrArg R (by omega)
  · intro i hi₀ j hj₀ dir hs
    by_cases hp : i % 2 = 0
    · have ti : t i = r := if_pos hp
      have jp : j % 2 = 0 := by
        by_contra hn
        have tj : t j = c := if_neg hn
        exact cr (tj.symm.trans (dir.symm.trans ti))
      have hc := hs c (by rw [ti]; exact cr)
      rw [col i hi₀, col j hj₀] at hc
      have eqc := ci (i/2) (by omega) (j/2) (by omega) hc
      omega
    · have ti : t i = c := if_neg hp
      have jp : j % 2 ≠ 0 := by
        intro jp
        have tj : t j = r := if_pos jp
        exact cr (ti.symm.trans (dir.trans tj))
      have hr := hs r (by rw [ti]; exact cr.symm)
      rw [row i (by omega), row j (by omega)] at hr
      have eqr := ri ((i-1)/2) (by omega) ((j-1)/2) (by omega) hr
      omega
end WGS
open WGS

theorem hamming_grid_plane_path {F : Type*} [Fintype F] (hq : 3 ≤ Fintype.card F) (a b : Word 2 F) (ne : a ≠ b)
    (m : ℕ) (lo : 3 ≤ m) (hi : m ≤ 2*Fintype.card F) : Path a b m := by
  classical
  obtain ⟨c, diff⟩ : ∃ c : Fin 2, a c ≠ b c := by
    by_contra! eq
    exact ne (funext eq)
  obtain ⟨r, cr, cover⟩ := (show ∀ c : Fin 2, ∃ r : Fin 2,
      c ≠ r ∧ ∀ l : Fin 2, l = c ∨ l = r by decide) c
  have short : ({a r,b r} : Finset F).card < (univ : Finset F).card := by
    have h := card_insert_le (a r) ({b r} : Finset F)
    rw [card_singleton] at h
    rw [card_univ]
    omega
  obtain ⟨u, _, miss⟩ := exists_mem_notMem_of_card_lt_card short
  have ua : u ≠ a r := fun h => miss (mem_insert.mpr (Or.inl h))
  have ub : u ≠ b r := fun h => miss (mem_insert_of_mem (mem_singleton.mpr h))
  obtain ⟨R, r0, rend, ri⟩ := planeEnum u (b r) ub ((m-1)/2) (by omega) (by omega)
  let p := if m % 2 = 1 then (m-1)/2 else if (m-1)/2 = 1 then 2 else 1
  have hp : 0 < p ∧ p < Fintype.card F := by
    unfold p
    split_ifs <;> omega
  obtain ⟨C, c0, cp, ci⟩ := planeEnum (a c) (b c) diff p hp.1 hp.2
  refine planeInterleave a b c r cr cover diff m lo hi C R ci ri c0 ?_ rend ?_ ?_
  · rw [r0]
    exact ua
  · intro odd
    simpa only [p, if_pos odd] using cp
  · intro even eq
    have sameIndex := ci ((m-1)/2) (by omega) p hp.2 (eq.trans cp.symm)
    unfold p at sameIndex
    split_ifs at sameIndex <;> omega
