import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# symmetric_integer_slab_parity_selection

Topic: elementary_number_theory   Node: 45e67324fc22

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1. Symmetric lattice-strip selection uses the classical integer Helly parity argument.

For finitely many strict integer strips symmetric about a common center, suppose reflection negates all strip coordinates and any two points of one color have a midpoint in those coordinates. If the strips have empty intersection, a subfamily with at most half the number of colors already has empty intersection.
-/

set_option maxHeartbeats 1200000

theorem symmetric_integer_slab_parity_selection
    {I V K : Type*} [Fintype I] [Fintype K] [Nonempty V]
    (F : I → V → ℤ) (color : V → K)
    (reflect : V → V) (opposite : ∀ v i, F i (reflect v) = -F i v)
    (mid : ∀ u v, color u = color v → ∃ w,∀ i, 2*F i w = F i u + F i v)
    (t : I → ℤ) (tp : ∀ i, 0 < t i)
    (empty : ∀ v,∃ i,t i ≤ |F i v|) :
    ∃ S : Finset I, 2*S.card ≤ Fintype.card K ∧ ∀ v,∃ i ∈ S,t i ≤ |F i v| := by
  classical
  by_contra! none
  have tests (S : Finset I) : ∃ v : V, 2*S.card ≤ Fintype.card K → ∀ i ∈ S, |F i v| < t i := by
    by_cases small : 2*S.card ≤ Fintype.card K
    · obtain ⟨v,h⟩ := none S small
      exact ⟨v,fun _ => h⟩
    · exact ⟨Classical.ofNonempty,fun h => False.elim (small h)⟩
  choose test fits using tests
  let M : ℤ := 1 + (∑ i,t i) + ∑ S : Finset I,∑ i,|F i (test S)|
  have ttot : 0 ≤ ∑ i,t i := Finset.sum_nonneg (fun i _ => (tp i).le)
  have inn (S : Finset I) : 0 ≤ ∑ i,|F i (test S)| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have ftot : 0 ≤ ∑ S : Finset I,∑ i,|F i (test S)| := Finset.sum_nonneg (fun S _ => inn S)
  have tM (i) : t i < M := by
    have le := Finset.single_le_sum (s:=Finset.univ) (f:=t) (fun j _ => (tp j).le) (Finset.mem_univ i)
    dsimp [M];omega
  have fM (S : Finset I) (i) : |F i (test S)| < M := by
    have le := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => |F j (test S)|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have le' := Finset.single_le_sum (s:=Finset.univ) (f:=fun S : Finset I => ∑ j,|F j (test S)|)
      (fun S _ => inn S) (Finset.mem_univ S)
    dsimp [M];omega
  let P := (Finset.Icc t (fun _ : I => M)).filter (fun u : I → ℤ => ∀ v,∃ i,u i ≤ |F i v|)
  have mem (u : I → ℤ) : u ∈ P ↔ (t ≤ u ∧ u ≤ fun _ => M) ∧ ∀ v,∃ i,u i ≤ |F i v| := by
    simp only [P,Finset.mem_filter,Finset.mem_Icc]
  have mt : t ∈ P := (mem t).mpr ⟨⟨le_rfl,fun i => (tM i).le⟩,empty⟩
  obtain ⟨u,hu,maximal⟩ := P.exists_max_image (fun w => ∑ i,w i) ⟨_,mt⟩
  obtain ⟨⟨ut,um⟩,avoid⟩ := (mem u).mp hu
  let A := Finset.univ.filter (fun i => u i < M)
  have active (i : A) : u i < M := (Finset.mem_filter.mp i.property).2
  have witness (i : A) : ∃ v, |F i v| = u i ∧ ∀ j, j ≠ (i:I) → |F j v| < u j := by
    let w := Function.update u (i:I) (u i+1)
    have wi : w i = u i+1 := Function.update_self ..
    have wj (j : I) (ne : j ≠ i) : w j = u j := Function.update_of_ne ne ..
    have uw : u ≤ w := by
      intro j;by_cases eq : j=i
      · subst j;change u i ≤ w i;rw [wi];omega
      · exact (wj j eq).ge
    have upper : w ≤ fun _ => M := by
      intro j;by_cases eq : j=i
      · subst j;have := active i;change w i ≤ M;omega
      · exact (wj j eq).le.trans (um j)
    have ex : ∃ v,∀ j,|F j v| < w j := by
      by_contra! bad
      have m := maximal w ((mem w).mpr ⟨⟨ut.trans uw,upper⟩,bad⟩)
      have g := Finset.sum_lt_sum (s:=Finset.univ) (fun j _ => uw j)
        ⟨(i:I),Finset.mem_univ _,(show u i < w i by omega)⟩
      exact g.not_ge m
    obtain ⟨v,e⟩ := ex
    obtain ⟨k,hk⟩ := avoid v
    have ke : k=i := by by_contra n;have := e k;rw [wj k n] at this;omega
    subst k
    refine ⟨v,by have := e i;omega,?_⟩
    intro j h
    exact (e j).trans_le (wj j h).le
  choose x tight loose using witness
  let pt (i : A × Bool) := if i.2 then reflect (x i.1) else x i.1
  have vals (i : A × Bool) (k : I) : |F k (pt i)| = |F k (x i.1)| := by
    rcases i with ⟨i,b⟩
    cases b <;> simp [pt,opposite]
  have allLe (i : A × Bool) (k : I) : |F k (pt i)| ≤ u k := by
    rw [vals]
    by_cases e : k=i.1
    · exact e ▸ (tight i.1).le
    · exact (loose i.1 k e).le
  have allLt (i : A × Bool) (k : I) (ne : k ≠ i.1) : |F k (pt i)| < u k :=
    (vals i k).trans_lt (loose i.1 k ne)
  have inj : Function.Injective (fun i : A × Bool => color (pt i)) := by
    intro a b e
    by_contra ab
    obtain ⟨v,vf⟩ := mid (pt a) (pt b) e
    obtain ⟨i,hi⟩ := avoid v
    have pos : 0 < u i := (tp i).trans_le (ut i)
    by_cases same : a.1 = b.1
    · obtain ⟨j,sa⟩ := a
      obtain ⟨k,sb⟩ := b
      change j=k at same
      subst k
      have h := vf i
      cases sa <;> cases sb <;> simp_all [pt,opposite] <;> omega
    · have part : i ≠ (a.1:I) ∨ i ≠ (b.1:I) := by
        by_contra! both
        exact same (Subtype.ext (both.1.symm.trans both.2))
      have h := vf i
      have g := abs_add_le (F i (pt a)) (F i (pt b))
      have eq : |2*F i v| = 2*|F i v| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℤ)<2)]
      rw [← h,eq] at g
      rcases part with ha|hb
      · have := allLt a i ha;have := allLe b i;omega
      · have := allLt b i hb;have := allLe a i;omega
  have count := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] at count
  have small : 2*A.card ≤ Fintype.card K := by omega
  obtain ⟨i,hi⟩ := avoid (test A)
  by_cases inside : i ∈ A
  · have := fits A small i inside
    exact (this.trans_le (ut i)).not_ge hi
  · have ui : u i = M := le_antisymm (um i) (by
      by_contra! lt
      exact inside (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩))
    rw [ui] at hi
    exact (fM A i).not_ge hi
