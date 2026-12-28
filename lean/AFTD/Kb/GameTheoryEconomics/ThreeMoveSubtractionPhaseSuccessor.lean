import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubtractionGrundy
import AFTD.Kb.GameTheoryEconomics.NatMexSet
import AFTD.Kb.GameTheoryEconomics.NatMexSetNeOfMem

/-!
# three_move_subtraction_phase_successor

Topic: combinatorial_games   Node: 053d3079e8e2

Provenance: helper lemma. arXiv:2612.36820, Sections 2, 4 and Theorem 5.1, used for OP-4360

For three positive moves x < y < z, extend the Grundy sequence by 4 at negative indices. If the label at n is 2 and the y predecessor is nonzero, n+z has label 1. If the label at n is 3 and the y predecessor is zero, n+z has label zero and n-x has label 2.
-/

namespace TriGame

structure Rules (x y z : ℕ) (f : ℤ → ℕ) : Prop where
  hx : 1 ≤ x
  hxy : x < y
  hyz : y < z
  neg : ∀ n, n < 0 → f n = 4
  bound : ∀ n, 0 ≤ n → f n ≤ 3
  avoid : ∀ n, 0 ≤ n → f n ≠ f (n-x) ∧ f n ≠ f (n-y) ∧ f n ≠ f (n-z)
  cover : ∀ n, 0 ≤ n → ∀ k, k < f n → f (n-x) = k ∨ f (n-y) = k ∨ f (n-z) = k

noncomputable def seq (x y z : ℕ) (n : ℤ) : ℕ :=
  if n < 0 then 4 else subtraction_grundy {x,y,z} n.toNat

theorem valid {x y z : ℕ} (hx : 1 ≤ x) (hxy : x < y) (hyz : y < z) :
    Rules x y z (seq x y z) := by
  let S : Set ℕ := {x,y,z}
  let O (n : ℕ) := {k | ∃ s ∈ S, ∃ (_ : 0 < s) (_ : s ≤ n), k = subtraction_grundy S (n-s)}
  have fin (n : ℕ) : (O n).Finite := by
    have hs : S.Finite := by simp [S]
    apply (hs.image (fun s => subtraction_grundy S (n-s))).subset
    rintro k ⟨s,h,_,_,rfl⟩
    exact Set.mem_image_of_mem _ h
  have mex (n : ℤ) (hn : 0 ≤ n) : seq x y z n = nat_mex_set (O n.toNat) := by
    rw [seq, if_neg (by omega)]
    change subtraction_grundy S _ = _
    rw [subtraction_grundy, WellFounded.fix_eq]
    rfl
  have at_move (n : ℤ) (s : ℕ) (h : s ≤ n) :
      seq x y z (n-s) = subtraction_grundy S (n.toNat-s) := by
    rw [seq, if_neg (by omega), show (n-(s : ℤ)).toNat = n.toNat-s by omega]
  have cov (n : ℤ) (hn : 0 ≤ n) (k : ℕ) (hk : k < seq x y z n) :
      seq x y z (n-x) = k ∨ seq x y z (n-y) = k ∨ seq x y z (n-z) = k := by
    have mem : k ∈ O n.toNat := by
      by_contra h
      rw [mex _ hn] at hk
      exact hk.not_ge (Nat.sInf_le (s := {i | i ∉ O n.toNat}) h)
    obtain ⟨s,hs,_,hle,rfl⟩ := mem
    rw [← at_move n s (by omega)]
    simp only [S,Set.mem_insert_iff,Set.mem_singleton_iff] at hs
    rcases hs with rfl|rfl|rfl <;> simp
  have b (n : ℤ) (hn : 0 ≤ n) : seq x y z n ≤ 3 := by
    by_contra! h
    have a0 := cov n hn 0 (by omega)
    have a1 := cov n hn 1 (by omega)
    have a2 := cov n hn 2 (by omega)
    have a3 := cov n hn 3 h
    omega
  have av (n : ℤ) (hn : 0 ≤ n) (s : ℕ) (hs : s ∈ S) (h : 0 < s) :
      seq x y z n ≠ seq x y z (n-s) := by
    by_cases le : (s : ℤ) ≤ n
    · rw [mex _ hn, at_move _ _ le]
      exact nat_mex_set_ne_of_mem (fin _) ⟨s,hs,h,by omega,rfl⟩
    · have := b n hn
      have e : seq x y z (n-s) = 4 := if_pos (by omega)
      omega
  exact ⟨hx,hxy,hyz,fun n h => if_pos h,b,fun n h =>
    ⟨av n h x (by simp [S]) hx,av n h y (by simp [S]) (by omega),
      av n h z (by simp [S]) (by omega)⟩,cov⟩

end TriGame

namespace TriGame.Rules
variable {x y z : ℕ} {f : ℤ → ℕ} (R : Rules x y z f)
include R

lemma nn {n : ℤ} (h : f n ≠ 4) : 0 ≤ n := by
  by_contra! hn
  exact h (R.neg n hn)

lemma zero (n : ℤ) (hn : 0 ≤ n) :
    f n = 0 ↔ f (n-x) ≠ 0 ∧ f (n-y) ≠ 0 ∧ f (n-z) ≠ 0 := by
  have a := R.avoid n hn
  constructor
  · omega
  · intro h
    by_contra ne
    have := R.cover n hn 0 (by omega)
    omega

lemma small (n : ℤ) (hn : 0 ≤ n) (h : n < x) : f n = 0 := by
  have := R.hxy
  have := R.hyz
  apply (R.zero n hn).mpr
  rw [R.neg _ (show n-(x:ℤ) < 0 by omega), R.neg _ (show n-(y:ℤ) < 0 by omega),
    R.neg _ (show n-(z:ℤ) < 0 by omega)]
  omega

lemma pair (n : ℤ) : f n = 1 ↔ f (n-x) = 0 := by
  have hx := R.hx
  have hxy := R.hxy
  have hyz := R.hyz
  suffices ∀ k : ℕ, ∀ m : ℤ, m < k → (f m = 1 ↔ f (m-x) = 0) from
    this (n.toNat+1) n (by omega)
  intro k
  induction k with
  | zero =>
    intro m hm
    rw [R.neg m (by omega), R.neg (m-x) (by omega)]
    omega
  | succ k ih =>
    intro m hm
    by_cases h : m < x
    · rw [R.neg (m-x) (by omega)]
      by_cases hm0 : 0 ≤ m
      · rw [R.small m hm0 h]
        omega
      · rw [R.neg m (by omega)]
        omega
    have h1 := R.avoid m (by omega)
    have h2 := R.avoid (m-x) (by omega)
    have ix := ih (m-x) (by omega)
    have iy := ih (m-y) (by omega)
    have iz := ih (m-z) (by omega)
    rw [show m-(y:ℤ)-x = m-x-y by omega] at iy
    rw [show m-(z:ℤ)-x = m-x-z by omega] at iz
    constructor
    · intro e
      by_contra hn
      have := R.cover (m-x) (by omega) 0 (by omega)
      omega
    · intro e
      by_contra hn
      have := R.cover m (by omega) 1 (by omega)
      omega

lemma high (n : ℤ) (h : f n = 2 ∨ f n = 3) :
    (f (n-x) = 1 ∨ f (n-x) = 5 - f n) ∧
    (f (n-y) = 0 ∨ f (n-z) = 0) ∧
    (f (n-x) = 1 ∨ (f (n-y) = 1 ∨ f (n-z) = 1)) ∧
    (f n = 3 → (f (n-x) = 2 ∨ f (n-y) = 2 ∨ f (n-z) = 2)) := by
  have hn : 0 ≤ n := R.nn (by omega)
  have hl : x ≤ n := by
    by_contra! l
    have := R.small _ hn l
    omega
  have := R.bound (n-x) (by omega)
  have p := R.pair n
  have a := R.avoid n hn
  have b := R.cover n hn 0 (by omega)
  have c := R.cover n hn 1 (by omega)
  refine ⟨by omega,by omega,by omega,fun e => R.cover n hn _ (by omega)⟩

end TriGame.Rules

namespace TriGame.Rules
variable {x y z : ℕ} {f : ℤ → ℕ} (R : Rules x y z f)
include R

lemma longY (n : ℤ) (h : f n = 2 ∨ f n = 3) (e : f (n-y) = 2 ∨ f (n-y) = 3) :
    f (n-x) = 1 ∧ f (n-z) = 0 ∧ f (n-y-x) = f n ∧ f (n-y-y) = 0 ∧ f (n-y-z) = 1 := by
  have a := R.high n h
  have b := R.high (n-y) e
  have c := R.avoid n (R.nn (by omega))
  have u : f (n-x) = 1 := by omega
  have v : f (n-z) = 0 := by omega
  have d := (R.avoid (n-x) (R.nn (by omega))).2.1
  have l := (R.avoid (n-z) (R.nn (by omega))).2.1
  rw [show n-(x:ℤ)-y = n-y-x by omega] at d
  rw [show n-(z:ℤ)-y = n-y-z by omega] at l
  omega

lemma longZ (n : ℤ) (h : f n = 2 ∨ f n = 3) (e : f (n-z) = 2 ∨ f (n-z) = 3) :
    f (n-x) = 1 ∧ f (n-y) = 0 ∧ f (n-z-x) = f n ∧ f (n-z-z) = 0 ∧ f (n-z-y) = 1 := by
  have a := R.high n h
  have b := R.high (n-z) e
  have c := R.avoid n (R.nn (by omega))
  have u : f (n-x) = 1 := by omega
  have v : f (n-y) = 0 := by omega
  have d := (R.avoid (n-x) (R.nn (by omega))).2.2
  have l := (R.avoid (n-y) (R.nn (by omega))).2.2
  rw [show n-(x:ℤ)-z = n-z-x by omega] at d
  rw [show n-(y:ℤ)-z = n-z-y by omega] at l
  omega

lemma nextZ (n : ℤ) (e : f n = 0) : f (n+z) ≠ 0 := by
  have hn : 0 ≤ n := R.nn (by omega)
  simpa [e] using (R.avoid (n+z) (by omega)).2.2

end TriGame.Rules

open TriGame TriGame.Rules in
theorem three_move_subtraction_phase_successor {x y z : ℕ} {f : ℤ → ℕ} (R : Rules x y z f)
    (n : ℤ) :
    (f n = 2 → f (n-y) ≠ 0 → f (n+z) = 1) ∧
    (f n = 3 → f (n-y) = 0 → f (n+z) = 0 ∧ f (n-x) = 2) := by
  have hx := R.hx
  have hxy := R.hxy
  have hyz := R.hyz
  suffices ∀ k : ℕ, ∀ m : ℤ, m < k →
    (f m = 2 → f (m-y) ≠ 0 → f (m+z) = 1) ∧
    (f m = 3 → f (m-y) = 0 → f (m+z) = 0 ∧ f (m-x) = 2) from
    this (n.toNat+1) n (by omega)
  intro k
  induction k with
  | zero =>
    intro m hm
    rw [R.neg m (by omega)]
    omega
  | succ k ih =>
    intro m hm
    constructor
    · intro h l
      have a := R.high m (.inl h)
      have hz : f (m-z) = 0 := by omega
      have hz' : 0 ≤ m-z := R.nn (by omega)
      have ay := (R.avoid m (by omega)).2.1
      have by' := R.bound (m-y) (by omega)
      rw [R.pair, show m+(z:ℤ)-x = m-x+z by omega]
      by_cases c : f (m-x) = 1
      · have t := R.nextZ _ ((R.pair _).mp c)
        have u : f (m-y-x+z) ≠ 0 := by
          by_cases d : f (m-y) = 1
          · exact R.nextZ _ ((R.pair _).mp d)
          have d3 : f (m-y) = 3 := by omega
          have g := R.longY m (.inl h) (.inr d3)
          have w := (R.avoid (m-y) (by omega)).1
          have q := R.pair (m-y-y)
          rw [show m-(y:ℤ)-y-x = m-y-x-y by omega] at q
          have i := (ih (m-y-x) (by omega)).1 (by omega) (by omega)
          omega
        apply (R.zero _ (by omega)).mpr
        rw [show m-(x:ℤ)+z-x = m-x-x+z by omega,
          show m-(x:ℤ)+z-y = m-y-x+z by omega, add_sub_cancel_right]
        exact ⟨t,u,by omega⟩
      · have q := R.pair (m-y)
        rw [show m-(y:ℤ)-x = m-x-y by omega] at q
        exact ((ih (m-x) (by omega)).2 (by omega) (by omega)).1
    · intro h l
      have a := R.high m (.inr h)
      have ax := a.2.2.2 h
      have hn : 0 ≤ m := R.nn (by omega)
      have ne : f (m-z) ≠ 2 := by
        intro d
        have g := R.longZ m (.inr h) (.inl d)
        have h' := (ih (m-z) (by omega)).1 d (by omega)
        rw [sub_add_cancel] at h'
        omega
      have b : f (m-x) = 2 := by omega
      have q := R.pair (m-y)
      rw [show m-(y:ℤ)-x = m-x-y by omega] at q
      have i := (ih (m-x) (by omega)).1 b (by omega)
      refine ⟨(R.zero _ (by omega)).mpr ?_,b⟩
      rw [show m+(z:ℤ)-x = m-x+z by omega, show m+(z:ℤ)-y = m-y+z by omega,
        add_sub_cancel_right]
      exact ⟨by omega,R.nextZ _ l,by omega⟩
