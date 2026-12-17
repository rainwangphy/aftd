import AFTD.Prelude
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuExactSplitWindows
import AFTD.Kb.Tcs.LuShiftFromCoefficientWindow

/-!
# lu_bridge_head_transport

Topic: graphs   Node: b2bc39b8d6ab

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Simultaneously imposing local data on both fractions of lu_bridge_completion_test.

Suppose d>0, d+e=m, b≤e and W,g,Q,f have degrees d,d−1,m,e. With A below d and V below b, an approximation as in lu_bridge_head_target, Q−M below m−b, f−N below e−b and the two bridge equations WU−f=QA and f(X^m−U)−K g=QB imply that X^b(B−f)−Vf is below e. Multiply H=X^b(X^m−U−Q)−VQ by W and substitute the first equation. Use aim, close, front, LUHeads.sub_low and LUCover.mul_low to bound WH below d+m. Cancel W via natDegree_mul. Multiply the target by Q to get fH−X^b(C K)g and cancel Q similarly.
-/

open Polynomial LUCurve in
theorem lu_bridge_head_transport {F : Type} [Field F] {K : F}
    {W g A N V Q M U f B : F[X]} {m d e b : ℕ}
    (hd : 0 < d) (sum : d+e=m) (hb : b ≤ e)
    (dw : W.natDegree=d) (dg : g.natDegree+1=d) (ha : Low A d) (hv : Low V b)
    (dq : Q.natDegree=m) (df : f.natDegree=e)
    (aim : Low (X^b*(X^m*W-N)-(W*(X^b+V)+X^b*A)*M) (d+m))
    (close : Low (Q-M) (m-b)) (front : Low (f-N) (e-b))
    (eq : W*U-f=Q*A) (other : f*(X^m-U)-C K*g=Q*B) :
    Low (X^b*(B-f)-V*f) e := by
  have low_cancel_left : ∀ {p q : F[X]} {a : ℕ},
      p ≠ 0 → Low (p*q) (p.natDegree+a) → Low q a := by
    intro p q a hp hpq
    by_cases hq : q = 0
    · subst q
      intro i hi
      simp
    · have hpq_ne : p * q ≠ 0 := mul_ne_zero hp hq
      have hdeg : (p*q).natDegree < p.natDegree + a := Low.deg hpq hpq_ne
      have hdeg_eq : (p*q).natDegree = p.natDegree + q.natDegree :=
        natDegree_mul hp hq
      have hqdeg : q.natDegree < a := by omega
      exact low_of_deg hqdeg
  have hW_ne : W ≠ 0 := by
    intro hW0
    rw [hW0] at dw
    simp at dw
    omega
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    rw [hQ0] at dq
    simp at dq
    omega
  have hAdeg : A.natDegree < d := by
    by_cases hA0 : A = 0
    · subst A
      simpa using hd
    · exact Low.deg ha hA0
  have hVdeg : V.natDegree ≤ b := by
    by_cases hV0 : V = 0
    · subst V
      simp
    · exact Nat.le_of_lt (Low.deg hv hV0)
  have hXVdeg : (X^b + V).natDegree ≤ b := by
    refine (natDegree_add_le (X^b) V).trans ?_
    rw [natDegree_X_pow]
    exact max_le le_rfl hVdeg
  have hpart1 : (W * (X^b + V)).natDegree ≤ d + b := by
    refine natDegree_mul_le.trans ?_
    rw [dw]
    omega
  have hpart2 : (X^b * A).natDegree ≤ d + b := by
    have hle := natDegree_mul_le (p := X^b) (q := A)
    rw [natDegree_X_pow] at hle
    omega
  let H : F[X] := X^b*(X^m-U-Q)-V*Q
  let D : F[X] := W*(X^b+V)+X^b*A
  let T : F[X] := X^b*(B-f)-V*f
  have hDdeg : D.natDegree ≤ d + b := by
    dsimp [D]
    refine (natDegree_add_le _ _).trans ?_
    exact max_le hpart1 hpart2
  have hWU : W * U = f + Q * A := by
    calc
      W * U = (W * U - f) + f := by ring
      _ = Q * A + f := by rw [eq]
      _ = f + Q * A := by ring
  have hWH_eq : W * H =
      (X^b*(X^m*W - N) - D*M) - X^b*(f-N) - D*(Q-M) := by
    dsimp [H, D]
    calc
      W * (X^b * (X^m - U - Q) - V * Q)
          = X^b*(X^m*W) - X^b*(W*U) - X^b*(W*Q) - W*(V*Q) := by ring
      _ = X^b*(X^m*W - N) - (W*(X^b+V)+X^b*A)*M
            - X^b*(f-N) - (W*(X^b+V)+X^b*A)*(Q-M) := by
        rw [hWU]; ring
  have haimD : Low (X^b*(X^m*W - N) - D*M) (d + m) := by
    simpa [D] using aim
  have hterm2_raw : Low (X^b * (f - N)) (b + (e - b)) :=
    LUCover.mul_low (X := X^b) (Y := f - N) (a := e - b) (c := b)
      (by simp) front
  have hterm2_e : Low (X^b * (f - N)) e := by
    simpa [Nat.add_sub_of_le hb] using hterm2_raw
  have hterm2 : Low (X^b * (f - N)) (d + m) :=
    hterm2_e.mono (by omega)
  have hterm3_raw : Low (D * (Q - M)) ((d + b) + (m - b)) :=
    LUCover.mul_low (X := D) (Y := Q - M) (a := m - b) (c := d + b)
      hDdeg close
  have hterm3 : Low (D * (Q - M)) (d + m) := by
    have heq : (d + b) + (m - b) = d + m := by omega
    simpa [heq] using hterm3_raw
  have hWH_low : Low (W * H) (d + m) := by
    rw [hWH_eq]
    exact LUHeads.sub_low (LUHeads.sub_low haimD hterm2) hterm3
  have hH_low : Low H m := by
    refine low_cancel_left (p := W) (q := H) (a := m) hW_ne ?_
    simpa [dw] using hWH_low
  have hQB : Q * B = f * (X^m - U) - C K * g := other.symm
  have hQT_eq : Q * T = f * H - X^b * (C K * g) := by
    dsimp [T, H]
    calc
      Q * (X^b * (B - f) - V * f)
          = X^b * (Q * B) - Q * (X^b * f) - Q * (V * f) := by ring
      _ = X^b * (f * (X^m - U) - C K * g)
            - Q * (X^b * f) - Q * (V * f) := by rw [hQB]
      _ = f * (X^b * (X^m - U - Q) - V * Q)
            - X^b * (C K * g) := by ring
  have hfH_low_em : Low (f * H) (e + m) :=
    LUCover.mul_low (X := f) (Y := H) (a := m) (c := e)
      (le_of_eq df) hH_low
  have hfH_low : Low (f * H) (m + e) := by
    simpa [Nat.add_comm] using hfH_low_em
  have hCKg_low : Low (C K * g) d := by
    apply low_of_deg
    have hg_lt_d : g.natDegree < d := by omega
    exact lt_of_le_of_lt (natDegree_C_mul_le K g) hg_lt_d
  have hCKterm_bd : Low (X^b * (C K * g)) (b + d) :=
    LUCover.mul_low (X := X^b) (Y := C K * g) (a := d) (c := b)
      (by simp) hCKg_low
  have hCKterm_low : Low (X^b * (C K * g)) (m + e) :=
    hCKterm_bd.mono (by omega)
  have hQT_low : Low (Q * T) (m + e) := by
    rw [hQT_eq]
    exact LUHeads.sub_low hfH_low hCKterm_low
  have hT_low : Low T e := by
    refine low_cancel_left (p := Q) (q := T) (a := e) hQ_ne ?_
    simpa [dq] using hQT_low
  simpa [T] using hT_low
