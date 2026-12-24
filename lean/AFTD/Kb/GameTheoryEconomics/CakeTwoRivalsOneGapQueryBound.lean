import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsInteriorQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsFavoriteGapQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsInitialGapQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeTwoStockMarginQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsQueryBound
import AFTD.Kb.GameTheoryEconomics.BoundedEnvyFreeTwoIntervalsThree
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.RwCakeEnvyFreeIntervals
import AFTD.Kb.GameTheoryEconomics.CakePieceValue

/-!
# cake_two_rivals_one_gap_query_bound

Topic: fair_division   Node: 322290084d01

Provenance: original. Related work: OP-4191, session 8, IN-2708. The public goal is at https://www.cs.toronto.edu/~nisarg/publication.html. The trimming protocol in https://arxiv.org/abs/2611.30002 allows repeated division of the residue. Uses cake_two_rivals_query_bound and cake_two_stock_margin_query_bound for bounded queries, partitions and interval counts. See experiment 77144 and cake_interior_rivals. Combines cake_two_rivals_favorite_gap_query_bound with cake_two_rivals_interior_query_bound.

For positive natural numbers n,m (implicit with hypotheses 0<n and 0<m) and every such index a, set r=6((n+2)m). There exists a deterministic protocol whose query count on every path is at most max(0+(n+2)+(n+2)+(n+1)+2m, n+10+4(4r+1)+6((4r)(2n)))+(n+2)+(n+2)+(n+2). It gives a complete envy-free allocation with at most two intervals per recipient on every legal run for every profile satisfying the following assumptions.
On n+2 agents take a fixed reference index a. A cake profile μ consists of atomless probability measures on the unit interval. For every such profile assume that for every j in Fin n the measure of j.succ.succ equals that of a, and impose the following additional hypothesis. Consider every sequence t of real marks indexed by the natural numbers with t(0)=0, t(n+2)=1 and t(l) ≤ t(l+1) for l<n+2. For i,j in Fin (n+2) put V(i,j) equal to the real measure under μ i of the closed interval from t(j.val) to t(j.val+1), with natural-number addition at the upper endpoint. If V(a,j) is constant over j, then for every H in Fin (n+2) such that V(i,j) < V(i,H) for both i=0,1 and every j different from H, require the following.
Either for every j different from H, V(0,j)+2/m ≤ V(0,H), or for every j different from H, V(1,j)+2/m ≤ V(1,H). The row may depend on t and H. The other row only needs the stated strict inequalities.
-/

namespace CakeHole
open TwoIntervals CakeRivals CakeOrbit CakeInitial Finset
noncomputable section
set_option maxHeartbeats 1500000
open scoped Classical
variable {n m : ℕ} {a : A n} {p : Row (n+2)}

lemma total {N : ℕ} {l r : ℝ} {t : ℕ → ℝ} (e : Line (l,r) N t)
    {μ : M n} (h : is_cake_profile μ) (b : A n) :
    ∑ i : Fin N, TwoIntervals.val μ b (cell t i) = TwoIntervals.val μ b (l,r) := by
  induction N generalizing l t with
  | zero =>
    have eq : l = r := e.1.symm.trans e.2.1
    subst r
    rw [Finset.sum_of_isEmpty]
    exact (CakeOrbit.zero h b (l,l)).symm
  | succ N ih =>
    have g : Line (t 1,r) N (fun i => t (i+1)) :=
      ⟨rfl,e.2.1,fun _ z => e.2.2 _ (by omega)⟩
    rw [Fin.sum_univ_succ]
    change TwoIntervals.val μ b (t 0,t 1) + (∑ i : Fin N, TwoIntervals.val μ b (cell (fun j => t (j+1)) i)) = _
    have eq : t 0=l := e.1
    rw [ih g,eq]
    exact splitval h b (eq.symm.trans_le (e.2.2 _ (by omega)))
      ((e.bounds (show 1 ≤ N+1 by omega) le_rfl).trans_eq e.2.1)

def parameter (n m : ℕ) := 6*((n+2)*m)

def One (B C : A n → ℝ) (m : ℕ) :=
  ∀ H, Common B C H →
    (∀ j, j≠H → B j + 2*(1/(m:ℝ)) ≤ B H) ∨
    (∀ j, j≠H → C j + 2*(1/(m:ℝ)) ≤ C H)

lemma small (hm : 0 < m) (B C : A n → ℝ) (H : A n)
    (top : ∀ j, j≠H → B j < B H)
    (mass : ∑ i, B i = 1) (cb : C H ≤ 1)
    (gt : ∀ j, j≠H → C j + 2*(1/(m:ℝ)) ≤ C H)
    (S : A n) (sh : S≠H) (sm : B H < B S + 6*(1/(parameter n m:ℝ))) :
    gapTest B C H m := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have np : (0:ℝ) < (n:ℝ)+2 := by positivity
  have ub : 1 ≤ ((n:ℝ)+2)*B H := by
    have e : ∑ i, B i ≤ ∑ _i : A n, B H := by
      apply Finset.sum_le_sum
      intro j _
      by_cases q : j=H
      · rw [q]
      exact (top j q).le
    simpa [mass,A] using e
  have dk : m ≤ 2^m := (Nat.lt_two_pow_self).le
  refine ⟨m,hm,dk,⟨S,sh,?_⟩,?_⟩
  · have eq : 6*(1/(parameter n m:ℝ)) = 1/(((n:ℝ)+2)*m) := by
      unfold parameter
      push_cast
      field_simp
    rw [eq] at sm
    have f : B H-B S ≤ 1/(((n:ℝ)+2)*m) := by linarith
    have g := (le_div_iff₀ (by positivity : (0:ℝ)<((n:ℝ)+2)*m)).mp f
    apply le_of_mul_le_mul_left _ np
    linarith only [g,ub]
  intro j ne
  have f : 2/(m:ℝ) ≤ C H - C j := by
    have E := gt j ne
    rw [←mul_div_assoc,mul_one] at E
    linarith only [E]
  linarith only [cb,(div_le_iff₀ mp).mp f]

lemma splitGap (hm : 0 < m) (B C : A n → ℝ) (ok : One B C m)
    (b : ∑ i, B i = 1) (c : ∑ i, C i = 1) (b1 : ∀ j, B j ≤ 1) (c1 : ∀ j, C j ≤ 1) :
    CakeSwitch.Gap (parameter n m) B C ∨ Either B C m := by
  by_cases g : CakeSwitch.Gap (parameter n m) B C
  · exact Or.inl g
  right
  unfold CakeSwitch.Gap at g
  push Not at g
  obtain ⟨H,t,S,sh,f⟩ := g
  intro J h
  have eq : J=H := by
    by_contra ne
    exact (t J ne).1.asymm (h H (Ne.symm ne)).1
  subst J
  rcases ok H t with L|R
  · right
    apply small hm C B H (fun j hj => (t j hj).2) c (b1 H) L S sh
    apply f
    have e : 6*(1/(parameter n m:ℝ)) ≤ 2*(1/(m:ℝ)) := by
      unfold parameter
      push_cast
      have mp : (0:ℝ) < m := by exact_mod_cast hm
      field_simp
      nlinarith
    linarith only [L S sh,e]
  left
  apply small hm B C H (fun j hj => (t j hj).1) b (c1 H) R S sh
  by_contra! bad
  have e : 6*(1/(parameter n m:ℝ)) ≤ 2*(1/(m:ℝ)) := by
    unfold parameter
    push_cast
    have mp : (0:ℝ) < m := by exact_mod_cast hm
    field_simp
    nlinarith
  linarith only [f bad,R S sh,e]

def cap (n m : ℕ) := max (charge n m) (limit n (parameter n m))

lemma full (hn : 0 < n) (hm : 0 < m) (a : A n) :
    Win (CakeHole.Promise a (fun B C => One B C m)) (cap n m+(n+2)+(n+2)+(n+2)) := by
  apply CakeHole.start
  intro t e B C ok
  by_cases possible : ∃ μ, is_cake_profile μ ∧ Table μ a (cell t) B C
  · obtain ⟨μ,h,_,V,W⟩ := possible
    have whole (i : A n) : TwoIntervals.val μ i (0,1)=1 := by
      simp only [TwoIntervals.val,MeasureTheory.Measure.real,(h i).2.2,ENNReal.toReal_one]
    have mass (i : A n) : ∑ j : A n, TwoIntervals.val μ i (cell t j) = 1 := (total e h i).trans (whole _)
    have ub (i j : A n) : TwoIntervals.val μ i (cell t j) ≤ 1 :=
      (e.legal.le h i j).trans_eq (whole i)
    rcases splitGap hm B C ok (by rw [←funext V]; exact mass 0)
        (by rw [←funext W]; exact mass 1) (by intro j; rw [←V]; exact ub _ _)
        (by intro j; rw [←W]; exact ub _ _) with sep|ratio
    · apply longer (le_max_right _ _)
      exact CakeSwitch.matrix (A₀:=a) hn (by unfold parameter; positivity) e.legal B C sep
        (fun _ _ g => g)
    apply longer (le_max_left _ _)
    exact dispatch a e.legal B C ratio (fun _ _ g => g)
  exact empty (fun μ h g => possible ⟨μ,h,g⟩) a
end
end CakeHole

theorem cake_two_rivals_one_gap_query_bound {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (a : Fin (n+2)) :
    let r := 6*((n+2)*m)
    ∃ p : RwCakeProtocol (n+2),
      rw_cake_queries_le (max (0+(n+2)+(n+2)+(n+1)+2*m)
        (n+10 + 4*(4*r+1) + 6*((4*r)*(2*n))) + (n+2) + (n+2) + (n+2)) p ∧
      ∀ μ : Fin (n+2) → MeasureTheory.Measure ℝ, is_cake_profile μ →
        ((∀ j : Fin n, μ j.succ.succ = μ a) ∧
          ∀ t : ℕ → ℝ, t 0=0 ∧ t (n+2)=1 ∧ (∀ l<n+2, t l ≤ t (l+1)) →
            let V (i j : Fin (n+2)) := (μ i).real (Set.Icc (t j.val) (t (j.val+1)))
            (∀ i j, V a i = V a j) →
              ∀ H, (∀ j, j≠H → V 0 j < V 0 H ∧ V 1 j < V 1 H) →
                (∀ j, j≠H → V 0 j + 2*(1/(m:ℝ)) ≤ V 0 H) ∨
                (∀ j, j≠H → V 1 j + 2*(1/(m:ℝ)) ≤ V 1 H)) →
        rw_cake_envy_free_intervals 2 μ p := by
  exact CakeHole.full hn hm a
