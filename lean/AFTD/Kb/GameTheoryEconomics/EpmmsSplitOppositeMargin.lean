import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsTakesOfSubset
import AFTD.Kb.GameTheoryEconomics.EpmmsNoReverseHard
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitMixedPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitUnanimousPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeTwoTraps
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.V

/-!
# epmms_split_opposite_margin

Topic: fair_division   Node: 06a34ca76a2a

Provenance: helper lemma. Helper for OP-3130. Compare arXiv:2612.06515 Section 6 and arXiv:2612.28336 Section 3. Insertion by two alternative deletions.

Suppose two of three voters accept the two retained bundles A,B, and a prefers X weakly to Y while c prefers Y weakly to X. Suppose that, for a, the excess of total value over four copies of X covers both the difference between X and Y and the value of each individual good of Y. Then at least one of X,Y can be held out entirely while serving the three voters in a four-agent instance.
-/

set_option maxHeartbeats 3200000
open E3130 E3130.Spare E3130.Obstacle E3130.Turn Finset
namespace E3130.Border
variable {m : ℕ} {v : Fin m → ℝ} {A B D E X Y Z P Q R : Goods m}
  {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4} {t : ℝ}

lemma extreme (hv : ∀ j, 0 ≤ v j) (h : four A B X Y)
    (high : 2*t ≤ worth v A + worth v B) (xa : worth v X ≤ worth v A)
    (xb : worth v X ≤ worth v B) :
    ∃ D E, four D E X Y ∧ t ≤ worth v D ∧ worth v X ≤ worth v E ∧ ok v E D ∧
      ∀ P, ¬Disjoint D P → worth v (D \ P) < t := by
  classical
  let F := (A ∪ B).powerset.filter fun W => t ≤ worth v W
  have mem {W} : W ∈ F ↔ W ⊆ A ∪ B ∧ t ≤ worth v W := by simp only [F,mem_filter,mem_powerset]
  have n : ∃ W ∈ F, worth v W + worth v X ≤ worth v A + worth v B := by
    rcases le_total (worth v A) (worth v B) with r|r
    · exact ⟨B,mem.mpr ⟨subset_union_right,by linarith⟩,by linarith⟩
    exact ⟨A,mem.mpr ⟨subset_union_left,by linarith⟩,by linarith⟩
  obtain ⟨W,w,wx⟩ := n
  obtain ⟨L,l,lo⟩ := exists_min_image F (worth v) ⟨W,w⟩
  let G := F.filter fun U => worth v U = worth v L
  obtain ⟨D,d,least⟩ := exists_min_image G card ⟨L,mem_filter.mpr ⟨l,rfl⟩⟩
  obtain ⟨df,dl⟩ := mem_filter.mp d
  obtain ⟨sub,td⟩ := mem.mp df
  let E := (A ∪ B) \ D
  have eq : D ∪ E = A ∪ B := union_sdiff_of_subset sub
  have dj : Disjoint D E := disjoint_sdiff
  have z := congrArg (worth v) eq
  rw [worth_add v dj,worth_add v h.dj] at z
  refine ⟨D,E,h.replace dj eq,td,by linarith [lo W w],?_,?_⟩
  · by_contra bad
    obtain ⟨U,us,eu,er⟩ := break_ok bad
    rw [union_comm E D,eq] at us er
    have r := worth_diff v us
    rw [worth_add _ h.dj] at r
    rcases le_or_gt t (worth v U) with m|m
    · linarith [lo U (mem.mpr ⟨us,m⟩)]
    linarith [lo ((A ∪ B) \ U) (mem.mpr ⟨sdiff_subset,by linarith⟩)]
  intro P hit
  by_contra! big
  have f := mem.mpr (show D \ P ⊆ A ∪ B ∧ t ≤ worth v (D \ P) from
    ⟨sdiff_subset.trans sub,big⟩)
  have le := worth_mon v hv (show D \ P ⊆ D from sdiff_subset)
  have lc := least (D \ P) (mem_filter.mpr ⟨f,by linarith [lo _ f]⟩)
  apply (card_lt_card (show D \ P ⊂ D from ⟨sdiff_subset,?_⟩)).not_ge lc
  obtain ⟨g,gd,gp⟩ := not_disjoint_iff.mp hit
  exact fun s => (mem_sdiff.mp (s gd)).2 gp

lemma avoid (hu : ∀ k g, 0 ≤ u k g) (e : indexed b a c i) (h : four D E X Y)
    (yx : worth (u a) Y ≤ worth (u a) X)
    (room : 4 * worth (u a) X ≤ worth (u a) D + worth (u a) E + 2 * worth (u a) Y)
    (small : ∀ j ∈ Y, u a j ≤ worth (u a) D + worth (u a) E + worth (u a) Y - 3 * worth (u a) X)
    (td : 2 * worth (u a) X - worth (u a) Y ≤ worth (u a) D)
    (tight : ∀ W, ¬Disjoint D W → worth (u a) (D \ W) < 2 * worth (u a) X - worth (u a) Y)
    (bad : hardAt u a P Q R X) : Disjoint D P := by
  by_contra hp
  have d := tight P hp
  have low := bad.low hu e
  have de : Disjoint (D \ P) (E \ P) := h.dj.mono sdiff_subset sdiff_subset
  have dw : Disjoint (D \ P) (Y \ P) := h.cd.bc.dj.mono sdiff_subset sdiff_subset
  have ew : Disjoint (E \ P) (Y \ P) := h.cd.ab.bc.dj.mono sdiff_subset sdiff_subset
  have s := congrArg (worth (u a)) (eqRest h.cd bad.1)
  rw [sum3 h.cd,sum3 bad.1] at s
  have eq := E3130.Turn.residual h bad.1
  have z := congrArg (worth (u a)) eq
  rw [worth_add _ (disjoint_union_left.mpr ⟨dw,ew⟩),worth_add _ de,worth_add _ bad.1.ab.bc.dj] at z
  have ee := worth_mon _ (hu a) (show E \ P ⊆ E from sdiff_subset)
  obtain ⟨L,M,dj,w,xl,xm⟩ := Turn.refill (x:=worth (u a) X) (hu a) de dw ew
    (by linarith) (by linarith) (by linarith)
    (fun j hy => by linarith [small j (mem_sdiff.mp hy).1])
  rw [eq,union_comm Q R] at w
  apply bad.2.2.2.2.2
  rw [← w]
  exact upperPair hu e a (bad.1.ab.bc.ab.replace dj w) (low.le.trans xl) (low.le.trans xm) xl xm

lemma exclude (hu : ∀ k g, 0 ≤ u k g) (f : blocked u a b c i A B X Y)
    (yx : worth (u a) Y ≤ worth (u a) X)
    (xy : worth (u c) X ≤ worth (u c) Y)
    (room : 4 * worth (u a) X ≤ worth (u a) A + worth (u a) B + 2 * worth (u a) Y)
    (small : ∀ j ∈ Y, u a j ≤ worth (u a) A + worth (u a) B + worth (u a) Y - 3 * worth (u a) X) :
    False := by
  obtain ⟨D,E,h,td,xe,okE,tight⟩ := extreme (t:=2 * worth (u a) X - worth (u a) Y)
    (hu a) f.part (by linarith) (f.aboveX hu yx).le (f.exchange.aboveX hu yx).le
  have s := congrArg (worth (u a)) (eqRest f.part h)
  rw [sum3 f.part,sum3 h] at s
  have ce : ∀ P Q R, hardAt u a P Q R X → Disjoint D P :=
    fun _ _ _ t => avoid hu f.swap.idx h yx (by linarith)
      (fun j hj => by linarith [small j hj]) td tight t
  have e := f.last.swap.turn
  obtain ⟨P,Q,R,k,cp,cq,cr⟩ := upperThree hu e.idx c e.part
    (xy.trans (e.aboveX hu xy).le) (xy.trans (e.exchange.aboveX hu xy).le) xy
  have good : takes u a E := by
    have idx : indexed (0 : Fin 4) 1 2 3 := by unfold indexed; decide
    refine ⟨_,idx.tabPart h.ab,0,by simp [tab],?_⟩
    intro j
    fin_cases j
    · simpa [tab] using own _ (hu a) E
    · simpa [tab] using okE
    · simpa [tab] using epmms_ok_of_value _ _ _ xe h.ab.bc.dj
    simpa [tab] using epmms_ok_of_value _ _ _ (yx.trans xe) h.cd.ab.bc.dj
  have blockC {U V W} (z : hardAt u a U V W X) (cu : takes u c U) (cv : takes u c V) :
      False := by
    have ed : worth (u a) E ≤ worth (u a) D := by
      by_contra! ne
      exact epmms_no_reverse_hard u hu b a c i f.swap.idx D E X Y h yx
        ⟨by linarith,by linarith,fun j hj => by linarith [small j hj]⟩ U V W z
    have ad := fourTop hu f.idx a h ed (by linarith) (by linarith)
    have reject := ((f.redraw (P:=D) (Q:=E) ⟨h,ad,good⟩).last.swap.allCuts hu).2
    have du := ce _ _ _ z
    have dv := ce _ _ _ z.flip
    have sub : U ∪ V ⊆ E ∪ Y := by
      intro g hg
      have md := h g
      have mt := z.1 g
      have dn := disjoint_left.mp (disjoint_union_right.mpr ⟨du,dv⟩).symm hg
      simp only [mem_union] at hg ⊢
      grind
    have ss := union_subset_iff.mp sub
    have ext : V ⊆ (E ∪ Y) \ U := by
      intro g hg
      exact mem_sdiff.mpr ⟨ss.2 hg,disjoint_left.mp z.1.dj.symm hg⟩
    exact reject ⟨U,_,disjoint_sdiff,union_sdiff_of_subset ss.1,cu,
      epmms_takes_of_subset u hu c _ _ ext cv⟩
  rcases force hu e.idx e.ny k cp cq cr e.byy e.cy with z|z|z
  · exact blockC z cp cq
  · exact blockC z cr cq
  exact blockC z cp cr

end E3130.Border
open E3130.Border

theorem epmms_split_opposite_margin {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k g, 0 ≤ u k g) (a b c i : Fin 4) (e : indexed a b c i)
    (A B X Y : Goods m) (h : four A B X Y) (aa : takes u a A) (bb : takes u b B)
    (yx : worth (u a) Y ≤ worth (u a) X) (xy : worth (u c) X ≤ worth (u c) Y)
    (room : 4 * worth (u a) X ≤ worth (u a) A + worth (u a) B + 2 * worth (u a) Y)
    (small : ∀ j ∈ Y, u a j ≤ worth (u a) A + worth (u a) B + worth (u a) Y - 3 * worth (u a) X) :
    win u a b c X ∨ win u a b c Y := by
  by_contra! z
  obtain ⟨nx,ny⟩ := z
  have f : blocked u a b c i A B X Y :=
    ⟨e,h,.inl aa,.inr (.inl bb),nx,ny,firstOnly hu e nx ny h aa bb,
      firstOnly hu e ny nx h.cd aa bb,
      firstOnly hu (swapIndex e) (Spare.flip nx) (Spare.flip ny) h.ab bb aa,
      firstOnly hu (swapIndex e) (Spare.flip ny) (Spare.flip nx) h.cd.ab bb aa,
      fun cx => ny ⟨A,B,X,h,aa,bb,cx⟩,fun cy => nx ⟨A,B,Y,h.cd,aa,bb,cy⟩⟩
  exact E3130.Border.exclude hu f yx xy room small
