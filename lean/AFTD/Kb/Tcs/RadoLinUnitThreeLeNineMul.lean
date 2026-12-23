import AFTD.Prelude
import AFTD.Kb.Tcs.RadoLinUnit
import AFTD.Kb.Tcs.LinearEquation
import AFTD.Kb.Tcs.HasOffDiagonalRado
import AFTD.Kb.Tcs.UnitFractionEquation

/-!
# rado_lin_unit_three_le_nine_mul

Topic: combinatorics   Node: 31f08e53db54

Provenance: formalization of a published result. Source: arXiv:2612.02949, Corollary 4.3

There exists a natural number L such that for all natural numbers l with L ≤ l, rado_lin_unit 3 l ≤ 9 * l.
-/

set_option maxHeartbeats 2000000

namespace UnitNineBound

variable {n : ℕ}
private def blue (χ : Finset.Icc 1 n → Bool) (d : ℕ) : Prop :=
  ∃ a : Finset.Icc 1 n, a.val = d ∧ χ a = true

private lemma red {χ : Finset.Icc 1 n → Bool} {d : ℕ} (h : ¬blue χ d)
    (hd : d ∈ Finset.Icc 1 n) : χ ⟨d,hd⟩ = false := by
  cases he : χ ⟨d,hd⟩ with
  | false => rfl
  | true => exact (h ⟨⟨d,hd⟩,rfl,he⟩).elim

private lemma triple {χ : Finset.Icc 1 n → Bool}
    (free : ¬∃ x : Fin 4 → Finset.Icc 1 n, linear_equation 3 (fun i => x i) ∧ ∀ i, χ (x i) = false)
    (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : c ≤ n) (he : a+a+b=c)
    (ra : ¬blue χ a) (rb : ¬blue χ b) : blue χ c := by
  by_contra rc
  have ma : a ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨ha,by omega⟩
  have mb : b ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hb,by omega⟩
  have mc : c ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega,hc⟩
  let x : Fin 4 → Finset.Icc 1 n := ![⟨a,ma⟩,⟨a,ma⟩,⟨b,mb⟩,⟨c,mc⟩]
  refine free ⟨x,?_,?_⟩
  · unfold linear_equation
    rw [Fin.sum_univ_three]
    exact he
  · intro i
    fin_cases i
    · exact red ra ma
    · exact red ra ma
    · exact red rb mb
    · exact red rc mc

private def terms (χ : Finset.Icc 1 n → Bool) (k : ℕ) (q : ℚ) : Prop :=
  ∃ f : Fin k → Finset.Icc 1 n, (∀ i, χ (f i) = true) ∧
    (∑ i : Fin k, (1:ℚ) / ((f i).val:ℚ)) = q

private lemma copies {χ : Finset.Icc 1 n → Bool} {d : ℕ} (k : ℕ) (hd : blue χ d) :
    terms χ k ((k:ℚ)/d) := by
  obtain ⟨a,rfl,h⟩ := hd
  refine ⟨fun _ => a,fun _ => h,?_⟩
  simp [div_eq_mul_inv]

private lemma join {χ : Finset.Icc 1 n → Bool} {i j : ℕ} {p q : ℚ}
    (u : terms χ i p) (v : terms χ j q) : terms χ (i+j) (p+q) := by
  obtain ⟨a,ha,ea⟩ := u
  obtain ⟨b,hb,eb⟩ := v
  refine ⟨Fin.append a b,?_,?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_)
    · rw [Fin.append_left]; exact ha _
    · rw [Fin.append_right]; exact hb _
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,ea,eb]

private lemma finish {χ : Finset.Icc 1 n → Bool} {l : ℕ}
    (free : ¬∃ y : Fin (l+1) → Finset.Icc 1 n,
      unit_fraction_equation l (fun i => y i) ∧ ∀ i, χ (y i) = true)
    {d k : ℕ} {q : ℚ} (hd : blue χ d) (h : terms χ k q) (len : k=l)
    (eq : q=(1:ℚ)/d) : False := by
  subst k
  obtain ⟨a,rfl,ha⟩ := hd
  obtain ⟨f,hf,es⟩ := h
  let y : Fin (l+1) → Finset.Icc 1 n := Fin.snoc (α := fun _ => Finset.Icc 1 n) f a
  refine free ⟨y,?_,?_⟩
  · simpa only [unit_fraction_equation,y,Fin.snoc_castSucc,Fin.snoc_last] using
      (show (∑ i : Fin l, (1:ℚ) / ((f i).val:ℚ)) = (1:ℚ) / a.val from es.trans eq)
  · refine Fin.lastCases ?_ (fun i => ?_)
    · simp only [y,Fin.snoc_last,ha]
    · simp only [y,Fin.snoc_castSucc,hf]

end UnitNineBound
open UnitNineBound

/-- Upper bound rado_lin_unit 3 l <= 9 * l for all sufficiently large l (arXiv:2612.02949 Corollary 4.3). -/
theorem rado_lin_unit_three_le_nine_mul :
    ∃ L : ℕ, ∀ l : ℕ, L ≤ l → rado_lin_unit 3 l ≤ 9 * l := by
  refine ⟨27,?_⟩
  intro l hl
  unfold rado_lin_unit
  apply Nat.sInf_le
  refine ⟨by omega,?_⟩
  intro χ
  by_contra h
  obtain ⟨hr,hu⟩ := not_or.mp h
  have pos : (0:ℚ) < l := by exact_mod_cast (show 0 < l by omega)
  have p (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : c ≤ 9*l) (he : a+a+b=c) :=
    UnitNineBound.triple hr a b c ha hb hc he
  have u (a b : ℕ) (ha : blue χ a) (hb : blue χ b) (he : b=a*l) : False := by
    refine UnitNineBound.finish hu ha (copies l hb) rfl ?_
    subst b
    obtain ⟨v,rfl,_⟩ := ha
    have hv : (0:ℚ) < v.val := by
      exact_mod_cast (Finset.mem_Icc.mp v.property).1
    push_cast
    field_simp
  by_cases one : blue χ 1
  · have rl : ¬blue χ l := fun h => u 1 l one h (by omega)
    have tri := p l l (3*l) (by omega) (by omega) (by omega) (by omega) rl rl
    have r3 : ¬blue χ 3 := fun h => u 3 (3*l) h tri rfl
    have nine := p 3 3 9 (by omega) (by omega) (by omega) rfl r3 r3
    -- The three identities below have a common tail of length l-8.
    let d := l-8
    have dp : 1 ≤ d := by dsimp [d]; omega
    have dq : (0:ℚ) < d := by exact_mod_cast dp
    have len : 8+d=l := by dsimp [d]; omega
    have r9d : ¬blue χ (9*d) := by
      intro h
      refine UnitNineBound.finish hu one (UnitNineBound.join (copies 8 nine) (copies d h)) len ?_
      push_cast
      field_simp
      ring
    have threeD : blue χ (3*d) := by
      by_contra h
      exact r9d (p (3*d) (3*d) (9*d) (by omega) (by omega) (by omega) (by omega) h h)
    have r12 : ¬blue χ 12 := by
      intro h
      refine UnitNineBound.finish hu one (UnitNineBound.join (copies 8 h) (copies d threeD)) len ?_
      push_cast
      field_simp
      ring
    have b27 := p 12 3 27 (by omega) (by omega) (by omega) rfl r12 r3
    refine UnitNineBound.finish hu one (UnitNineBound.join
      (UnitNineBound.join (copies 5 nine) (copies 3 b27)) (copies d threeD)) len ?_
    push_cast
    field_simp
    ring
  · have three := p 1 1 3 (by omega) (by omega) (by omega) rfl one one
    have r3l : ¬blue χ (3*l) := fun h => u 3 (3*l) three h rfl
    have base : blue χ l := by
      by_contra h
      exact r3l (p l l (3*l) (by omega) (by omega) (by omega) (by omega) h h)
    have top := p (3*l) (3*l) (9*l) (by omega) (by omega) (by omega) (by omega) r3l r3l
    -- The two expansions of 1/3 use 36 or its triple 108.
    have r36 : ¬blue χ 36 := by
      intro h
      refine UnitNineBound.finish hu three (UnitNineBound.join
        (UnitNineBound.join (copies 8 h) (copies 1 base)) (copies (l-9) top)) (by omega) ?_
      rw [Nat.cast_sub (by omega : 9 ≤ l)]
      push_cast
      field_simp
      ring
    have b108 := p 36 36 108 (by omega) (by omega) (by omega) rfl r36 r36
    refine UnitNineBound.finish hu three (UnitNineBound.join
      (UnitNineBound.join (copies 24 b108) (copies 3 base)) (copies (l-27) top)) (by omega) ?_
    rw [Nat.cast_sub hl]
    push_cast
    field_simp
    ring
