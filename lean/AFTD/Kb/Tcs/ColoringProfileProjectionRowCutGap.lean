import AFTD.Prelude

/-!
# coloring_profile_projection_row_cut_gap

Topic: information   Node: bf966f3e6c45

Provenance: helper lemma. OP-4256, IN-3473, toward coloring_profile_nested_shared_optimum and the ordered block test. The growth formula in arXiv:2612.27023 and the bounded-size regime of arXiv:2612.29650, Theorem 11. Extends the earlier three-row projection by squarefree subset convolution. See state/campaigns/color3473/Projection.md. Exact scalar witnesses in experiments 93120 and 93122 with the missing cut verified in 93134.

Take z=1/12, s=2z, j=z, L=397/3972, E=49625/857952, x=E/3 and g=(1−z)^2(2E/3). The three equal rows satisfy 0<z, 0<L, s+L≤1, 0<E, z²/(1−z)≤x, 0<g, the ordered budget inequalities at a z, b z, c z for all natural a≤b≤c≤2, and equality at j,j,j. The corrected row costs have 3x=E and x+g/(1−z)^2=E. Yet (1−z)^3(L+3z)−3(z+x)(1−z)^2−g(L+3z)<0 and 3x+g/(1−z)^2>E. Thus the four individual row bounds and the total singleton boost constraint allow a negative projected value for three ordinary private letters, each paired in its row with a different query, with boost x on each query and joint weight g on the three ordinary letters. The cut with all queries and one ordinary letter detects this.
-/

open Finset in
theorem coloring_profile_projection_row_cut_gap :
    let z : ℝ := 1/12
    let s := 2*z
    let j := z
    let L : ℝ := 397/3972
    let E : ℝ := 49625/857952
    let x := E/3
    let g := (1-z)^2*(2*E/3)
    0 < z ∧ 0 < L ∧ s+L ≤ 1 ∧ 0 < E ∧ z^2/(1-z) ≤ x ∧ 0 < g ∧
    (∀ a b c : ℕ, a ≤ b → b ≤ c → c ≤ 2 →
      E + a*z ≤ (1-s+a*z)*((1-s+b*z)*((1-s+c*z)*(L+c*z)-c*z+b*z)-b*z+a*z)) ∧
    E+j = (1-s+j)^3*(L+j) ∧
    3*x = E ∧ x + g/(1-z)^2 = E ∧
    (1-z)^3*(L+3*z) - 3*(z+x)*(1-z)^2 - g*(L+3*z) < 0 ∧
    E < 3*x + g/(1-z)^2 := by
  dsimp only
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
    ?_,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  intro a b c ab bc hc
  interval_cases c <;> interval_cases b <;> interval_cases a <;> norm_num
