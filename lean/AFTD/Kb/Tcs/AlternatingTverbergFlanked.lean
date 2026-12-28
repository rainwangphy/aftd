import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergHalfspaceWitness
import AFTD.Kb.Tcs.AlternatingTverbergDirectionalTests
import AFTD.Kb.Tcs.OrderTypeHomogeneousSmoothing
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# alternating_tverberg_flanked

Topic: combinatorics   Node: 9f21715aaaee

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

Any failure of the tolerance guarantee on n ≥ d+1 points in positive dimension can be realized in the middle of a homogeneous sequence with two extra endpoints. A specified separating test takes distinct values at those endpoints.
-/

set_option maxHeartbeats 2800000

/-- Any failure of the tolerance guarantee on n ≥ d+1 points in positive dimension can be realized in the middle of a homogeneous sequence with two extra endpoints. A specified separating test takes distinct values at those endpoints. -/
theorem alternating_tverberg_flanked {d n r t : ℕ} (hd : 1 ≤ d) (hn : d+1 ≤ n)
    (hr : 2 ≤ r) (c : Fin r) (h : ¬ alternating_tverberg_tolerant d r t n) :
    ∃ (q : Fin (n+2) → Fin d → ℝ) (Y : Finset (Fin n))
      (L : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (b : Fin r → ℝ),
      is_order_type_homogeneous d (n+2) q ∧ Y.card ≤ t ∧
      (∀ x, ∃ i, L i x ≤ b i) ∧
      (∀ k : Fin n, ∀ i : Fin r, k.val%r=i.val → k ∉ Y → b i < L i (q k.succ.castSucc)) ∧
      L c (q 0) ≠ L c (q (Fin.last (n+1))) := by
  classical
  obtain ⟨p,Y,D,a,hp,hY,he,hg⟩ := alternating_tverberg_halfspace_witness hr h
  let π (l : Fin (n+2)) : Fin n := ⟨min (l.val-1) (n-1),by omega⟩
  have mono : Monotone π := by intro i j hij; simp only [π,Fin.le_def]; omega
  have mid (k : Fin n) : π k.succ.castSucc = k := Fin.ext (by simp [π]; omega)
  let U (l : Fin (n+2)) := ⋂ i : Fin r,
    if a i < D i (p (π l)) then {x | a i < D i x} else Set.univ
  have ho (l) : IsOpen (U l) := by
    apply isOpen_iInter_of_finite
    intro i
    split
    · exact isOpen_lt continuous_const (D i).continuous
    · exact isOpen_univ
  have hu (l) : p (π l) ∈ U l := by
    apply Set.mem_iInter.mpr
    intro i
    split
    · exact ‹a i < D i (p (π l))›
    · trivial
  obtain ⟨q,hq,hU⟩ := order_type_homogeneous_smoothing hn p hp π mono
    (fun k => ⟨_,mid k⟩) U ho hu
  have hne : q 0 ≠ q (Fin.last (n+1)) := by
    intro eq
    let u : Fin (d+1) → Fin (n+2) := fun i => ⟨if i.val = d then n+1 else i.val, by split <;> omega⟩
    have hm : StrictMono u := by
      intro i j hij
      change (if i.val = d then n+1 else i.val) < (if j.val = d then n+1 else j.val)
      split_ifs <;> omega
    let f := OrderEmbedding.ofStrictMono u hm
    have hu0 : f 0 = 0 := Fin.ext (by change (u 0).val = 0; simp [u,show 0 ≠ d by omega])
    have hu1 : f (Fin.last d) = Fin.last (n+1) := Fin.ext (by change (u (Fin.last d)).val = n+1; simp [u])
    have hzero : Matrix.det (fun i j => Matrix.vecCons (1 : ℝ) (q (f j)) i) = 0 :=
      Matrix.det_zero_of_column_eq (show (0 : Fin (d+1)) ≠ Fin.last d by intro h; have hh := congrArg Fin.val h; simp at hh; omega)
        (fun j => by rw [hu0,hu1,eq])
    rcases hq with hq|hq
    · exact (hq f).ne' hzero
    · exact (hq f).ne hzero
  let P (j : Fin (n+2)) (i : Fin r) := a i < D i (p (π j))
  obtain ⟨L,b,hL,hb,hdir⟩ := alternating_tverberg_directional_tests hr q P D a he
    (fun j i hij => by
      have := Set.mem_iInter.mp (hU j) i
      rwa [if_pos (show a i < D i (p (π j)) from hij)] at this) c _ _ hne
  refine ⟨q,Y,L,b,hq,hY,hL,?_,hdir⟩
  intro k i hki hky
  apply hb
  unfold P
  rw [mid]
  exact hg k i hki hky
