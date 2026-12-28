import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaBudgetSharpSix

/-!
# mixed_manna_budget_crossing

Topic: fair_division   Node: 1d1b4ca792ac

Provenance: helper lemma. OP-13, arXiv:1807.10684 (two-agent EF1 and integral efficiency). IN-3215, testing joint utility thresholds with a floor on the center of the price square. Shared knapsack MMS, DOI 10.1007/s10878-025-01331-1 (two-agent lower bound 2/3 and impossibility above 93/95). For two leaves the bids of the outside agent serve as costs, and total cost minus its floor is the budget. Signed extension of the nonnegative crossing step, serving the threshold test in mixed_manna_budget_sharp_six. Experiments 86668 and 86671.

Consider any natural m and any signed real additive rows u,v,p on Fin m and any real K,a,b,s,t. On every subset the u-value is at least s and the v-value is at least t. MannaBudget.joint u v p K a b means there are disjoint subsets of combined p-cost at most K giving the first bundle value at least a to u and the second at least b to v. Assume MannaBudget.joint u u p K a a and MannaBudget.joint v v p K b b. Then MannaBudget.joint u v p K (2*(a+s)/3) b or MannaBudget.joint u v p K a (2*(b+t)/3).
-/

set_option maxHeartbeats 1500000
namespace MannaBudget
open Finset
variable {m : ℕ}
variable {u v p : Row m} {K a b : ℝ} {A B C D : Bag m}

theorem slice (X Y : Bag m) (w : Row m) :
    val w (X \ Y) + val w (X ∩ Y) = val w X := by
  rw [← plus (disjoint_sdiff_inter X Y)]
  have e : (X \ Y) ∪ (X ∩ Y) = X := by
    ext t
    simp only [mem_sdiff,mem_union,mem_inter]
    tauto
  rw [e]

theorem half_tool {T : ℝ} (no : ¬ joint u v p K T b) (Y Z P U : Bag m)
    (yz : Disjoint Y Z) (hz : b ≤ val v Z) (pr : val p Y + val p Z ≤ K)
    (cheap : val p P ≤ val p (Y \ U)) (avoid : Disjoint P (Y ∪ Z)) :
    val u P + val u (Y ∩ U) < T := by
  have d : Disjoint P (Y ∩ U) :=
    Disjoint.mono_right (fun _ ht => mem_union_left _ (mem_inter.mp ht).1) avoid
  have e : Disjoint (P ∪ (Y ∩ U)) Z := by
    refine disjoint_left.mpr ?_
    intro x hx hz'
    rcases mem_union.mp hx with h|h
    · exact disjoint_left.mp avoid h (mem_union_right _ hz')
    exact disjoint_left.mp yz (mem_inter.mp h).1 hz'
  by_contra! h
  exact no ⟨_,_,e,by rw [plus d]; linarith only [cheap,pr,slice Y U p],
    by rw [plus d]; exact h,hz⟩

theorem lower {s : ℝ} (hs : ∀ S : Bag m, s ≤ val u S)
    (ab : Disjoint A B) (cd : Disjoint C D)
    (ka : val p A + val p B ≤ K) (kb : val p C + val p D ≤ K)
    (a0 : a ≤ val u A) (a1 : a ≤ val u B) (b0 : b ≤ val v C) (b1 : b ≤ val v D)
    (cheap0 : val p (A \ (C ∪ D)) ≤ val p (C \ (A ∪ B)))
    (cheap1 : val p (A \ (C ∪ D)) ≤ val p (D \ (A ∪ B))) :
    joint u v p K (2*(a+s)/3) b := by
  let U := A ∪ B
  let V := C ∪ D
  let P := A \ V
  let R := V ∩ U
  by_contra no
  have dis : Disjoint P (C ∪ D) := disjoint_sdiff.symm
  have h := half_tool no C D P U cd b1 kb cheap0 dis
  have g := half_tool no D C P U cd.symm b0 (by linarith) cheap1
    (by rw [union_comm]; exact dis)
  have d : Disjoint (C ∩ U) (D ∩ U) := by
    exact disjoint_left.mpr fun _ hx hy =>
      disjoint_left.mp cd (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have rc : R = (C ∩ U) ∪ (D ∩ U) := by
    ext t
    simp only [R,V,mem_inter,mem_union]
    tauto
  have lim : val u R + 2*val u P < 4*(a+s)/3 := by
    rw [rc,plus d]
    linarith only [h,g]
  have l : a+s ≤ val u P + val u R := by
    have sub : A ∩ V ⊆ R := by
      intro t ht
      exact mem_inter.mpr ⟨(mem_inter.mp ht).2, mem_union_left _ (mem_inter.mp ht).1⟩
    unfold P
    linarith only [remove sub u,slice A V u,hs (R \ (A ∩ V)),a0]
  have kU : val p U ≤ K := (plus ab p).trans_le ka
  have kV : val p V ≤ K := (plus cd p).trans_le kb
  have rU : R ⊆ U := inter_subset_right
  have rV : R ⊆ V := inter_subset_left
  by_cases e : b ≤ val v R
  · have low : 2*a ≤ val u U := by
      unfold U
      rw [plus ab]
      linarith
    exact no ⟨U \ R,R,disjoint_sdiff.symm,(remove rU p).trans_le kU,
      by linarith only [low,lim,hs P,remove rU u],e⟩
  have low : 2*b ≤ val v V := by
    unfold V
    rw [plus cd]
    linarith
  exact no ⟨R,V \ R,disjoint_sdiff,by linarith only [remove rV p,kV],
    by linarith only [lim,l],by linarith only [low,e,remove rV v]⟩

end MannaBudget
open MannaBudget

theorem mixed_manna_budget_crossing (m : ℕ) (u v p : Fin m → ℝ) (K a b s t : ℝ)
    (hu : ∀ S, s ≤ MannaBudget.val u S) (hv : ∀ S, t ≤ MannaBudget.val v S)
    (ha : MannaBudget.joint u u p K a a) (hb : MannaBudget.joint v v p K b b) :
    MannaBudget.joint u v p K (2*(a+s)/3) b ∨
    MannaBudget.joint u v p K a (2*(b+t)/3) := by
  obtain ⟨A,B,ab,ka,a0,a1⟩ := ha
  obtain ⟨C,D,cd,kb,b0,b1⟩ := hb
  let f := fun (X Y Z : Bag m) => MannaBudget.val p (X \ (Y ∪ Z))
  rcases le_total (min (f A C D) (f B C D)) (min (f C A B) (f D A B)) with e|e
  · left
    rcases le_total (f A C D) (f B C D) with h|h
    · rw [min_eq_left h,le_min_iff] at e
      exact lower hu ab cd ka kb a0 a1 b0 b1 e.1 e.2
    rw [min_eq_right h,le_min_iff] at e
    exact lower hu ab.symm cd (by linarith) kb a1 a0 b0 b1
      (by rw [Finset.union_comm B A]; exact e.1) (by rw [Finset.union_comm B A]; exact e.2)
  right
  apply MannaBudget.reverse
  rcases le_total (f C A B) (f D A B) with h|h
  · rw [min_eq_left h,le_min_iff] at e
    exact lower hv cd ab kb ka b0 b1 a0 a1 e.1 e.2
  rw [min_eq_right h,le_min_iff] at e
  exact lower hv cd.symm ab (by linarith) ka b1 b0 a0 a1
    (by rw [Finset.union_comm D C]; exact e.1) (by rw [Finset.union_comm D C]; exact e.2)
