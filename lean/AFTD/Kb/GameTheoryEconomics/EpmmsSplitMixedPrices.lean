import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsFailureIffDoubleSplit
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G

/-!
# epmms_split_mixed_prices

Topic: fair_division   Node: e4d101e837c8

Provenance: helper lemma. Helper for OP-3130. Compare arXiv:2612.06515 Section 6 and arXiv:2612.28336 Section 3. Insertion by two alternative deletions.

Consider one voter in a four-voter instance and disjoint D,E,Y. Bound the value of each good of Y by a positive δ. For D let l be a nonnegative amount of Y and partition the goods outside D,Y into three companions. Each may be frozen if the voter is pairwise satisfied with D toward it. For each other companion reserve nonnegative room up to the value of D plus l minus its value. Require total room plus l at least the value of Y plus 2δ. Suppose r satisfies the same conditions independently for E. If D,E,Y together cannot be divided into two accepted bundles, their two quoted amounts plus δ strictly exceed the value of Y.
-/

set_option maxHeartbeats 4000000
open E3130 E3130.Spare Finset
namespace E3130.Fill
variable {m : ℕ} {v : Fin m → ℝ} {A B C D E G H K R S Y : Goods m}
  {δ l a b c : ℝ}

lemma smallCut (hv : ∀ j, 0 ≤ v j) (d : 0 < δ)
    (small : ∀ j ∈ R, v j ≤ δ) (nn : 0 ≤ a) (nb : 0 ≤ b)
    (room : R = ∅ ∨ worth v R + δ ≤ a + b) :
    ∃ P ⊆ R, worth v P ≤ a ∧ (a = 0 → P = ∅) ∧
      worth v (R \ P) ≤ b ∧ (b = 0 → R \ P = ∅) := by
  classical
  rcases room with rfl|room
  · exact ⟨∅,Subset.rfl,by simpa [worth,additive_valuation] using nn,fun _ => rfl,
      by simpa [worth,additive_valuation] using nb,fun _ => by simp⟩
  by_cases z : a = 0
  · exact ⟨∅,empty_subset _,by simp [worth,additive_valuation,z],fun _ => rfl,
      by rw [sdiff_empty]; linarith,by
        intro bz
        have lo : 0 ≤ worth v R := sum_nonneg (fun _ _ => hv _)
        linarith⟩
  by_cases t : worth v R ≤ a
  · exact ⟨R,Subset.rfl,t,fun e => (z e).elim,by simpa [worth,additive_valuation] using nb,
      fun _ => sdiff_self⟩
  let F := R.powerset.filter (fun P => worth v P ≤ a)
  have n : ∅ ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simpa [worth,additive_valuation] using nn⟩
  obtain ⟨P,p,maxp⟩ := exists_max_image F card ⟨∅,n⟩
  obtain ⟨pr,pa⟩ := mem_filter.mp p
  have sub := mem_powerset.mp pr
  obtain ⟨j,jr,jp⟩ := not_subset.mp (show ¬R ⊆ P from fun s => t ((worth_mon _ hv s).trans pa))
  have lt : a < worth v (insert j P) := by
    by_contra! h
    have p' := maxp (insert j P) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨jr,sub⟩),h⟩)
    rw [card_insert_of_notMem jp] at p'
    omega
  have w : worth v (insert j P) = v j + worth v P := sum_insert jp
  have lo := small j jr
  have eq := worth_diff v sub
  exact ⟨P,sub,pa,fun e => (z e).elim,by linarith,fun e => by exfalso; linarith⟩

lemma expand (hv : ∀ j, 0 ≤ v j) (sat : ok v D G) (le : D ⊆ E) (dj : Disjoint E G) :
    ok v E G := by
  by_contra no
  obtain ⟨P,p,Q,q,l,h⟩ := (epmms_failure_iff_double_split _ _ _ dj).mp no
  apply (epmms_failure_iff_double_split _ _ _ (dj.mono_left le)).mpr _ sat
  refine ⟨D ∩ P,inter_subset_left,Q,q,
    lt_of_le_of_lt (worth_mon v hv inter_subset_right) l,?_⟩
  apply lt_of_le_of_lt _ h
  apply worth_mon _ hv
  intro j hj
  obtain ⟨jd,jp⟩ := mem_sdiff.mp hj
  exact mem_sdiff.mpr ⟨le jd,fun t => jp (mem_inter.mpr ⟨jd,t⟩)⟩

def roomFor (v : Fin m → ℝ) (D G : Goods m) (l a : ℝ) :=
  0 ≤ a ∧ (worth v G + a ≤ worth v D + l ∨ (a = 0 ∧ ok v D G))

def quote (v : Fin m → ℝ) (D Y : Goods m) (δ l : ℝ) :=
  0 ≤ l ∧ Disjoint D Y ∧ ∃ G H K a b c, four (D ∪ Y) G H K ∧
    roomFor v D G l a ∧ roomFor v D H l b ∧ roomFor v D K l c ∧
    worth v Y + 2*δ ≤ l + a + b + c

lemma useRoom (hv : ∀ j, 0 ≤ v j) (room : roomFor v D G l a)
    (dg : D ⊆ E) (p : worth v D + l ≤ worth v E)
    (dj : Disjoint E (G ∪ R)) (gr : Disjoint G R)
    (cost : worth v R ≤ a) (none : a = 0 → R = ∅) : ok v E (G ∪ R) := by
  rcases room.2 with h|⟨e,h⟩
  · apply epmms_ok_of_value _ _ _ _ dj
    rw [worth_add _ gr]
    linarith
  rw [none e,union_empty] at dj ⊢
  exact expand hv h dg dj

lemma useQuote {u : Fin 4 → Fin m → ℝ} {k : Fin 4} (hu : ∀ j, 0 ≤ u k j)
    (q : quote (u k) D Y δ l) (d : 0 < δ) (small : ∀ j ∈ Y, u k j ≤ δ)
    (sy : S ⊆ Y) (pay : l ≤ worth (u k) S) : takes u k (D ∪ S) := by
  obtain ⟨_,dy,G,H,K,a,b,c,p,ag,bh,ck,w⟩ := q
  have res := worth_diff (u k) sy
  have sub : Y \ S ⊆ Y := sdiff_subset
  obtain ⟨P,pr,pa,p0,pb,empty⟩ := smallCut hu d (R:=Y \ S) (fun j hj => small j (sub hj))
    ag.1 (le_max_left 0 (b+c-δ)) (Or.inr (by linarith [le_max_right 0 (b+c-δ)]))
  obtain ⟨Q,qr,qb,q0,rc,r0⟩ := smallCut hu d (R:=(Y \ S) \ P)
    (fun j hj => small j (sub (sdiff_subset hj))) bh.1 ck.1 (by
      rcases le_total (b+c-δ) 0 with t|t
      · exact .inl (empty (max_eq_left t))
      rw [max_eq_right t] at pb
      exact .inr (by linarith))
  let W := ((Y \ S) \ P) \ Q
  have dis : Disjoint D S := dy.mono_right sy
  have eq : worth (u k) D + l ≤ worth (u k) (D ∪ S) := by
    rw [worth_add _ dis]
    linarith
  have part' : four (D ∪ S) (G ∪ P) (H ∪ Q) (K ∪ W) := by
    intro j
    have hp := p j
    have f : j ∈ D → j ∉ Y := fun t => disjoint_left.mp dy t
    have sy' : j ∈ S → j ∈ Y := fun t => sy t
    have pr' : j ∈ P → j ∈ Y \ S := fun t => pr t
    have qr' : j ∈ Q → j ∈ (Y \ S) \ P := fun t => qr t
    simp only [W,mem_union,mem_sdiff] at *
    grind
  have e : indexed (0 : Fin 4) 1 2 3 := by unfold indexed; decide
  have g := disjoint_union_left.mp p.dj
  have h := disjoint_union_left.mp p.bc.dj
  have i := disjoint_union_left.mp p.cd.bc.dj
  have gp : Disjoint G P := g.2.symm.mono_right (pr.trans sub)
  have hq : Disjoint H Q := h.2.symm.mono_right ((qr.trans sdiff_subset).trans sub)
  have kw : Disjoint K W := i.2.symm.mono_right
    ((sdiff_subset.trans sdiff_subset).trans sub)
  refine ⟨_,e.tabPart part',0,by simp [tab],?_⟩
  intro j
  fin_cases j
  · simpa [tab] using own _ hu (D ∪ S)
  · simpa [tab] using useRoom hu ag subset_union_left eq part'.dj gp pa p0
  · simpa [tab] using useRoom hu bh subset_union_left eq part'.bc.dj hq qb q0
  simpa [tab,W] using useRoom hu ck subset_union_left eq part'.cd.bc.dj kw rc r0
end E3130.Fill

open E3130.Fill

theorem epmms_split_mixed_prices {m : ℕ} (u : Fin 4 → Fin m → ℝ) (k : Fin 4)
    (hu : ∀ j, 0 ≤ u k j) (D E Y : Goods m) (dj : Disjoint D E)
    (δ l r : ℝ) (d : 0 < δ) (small : ∀ j ∈ Y, u k j ≤ δ)
    (p : quote (u k) D Y δ l) (q : quote (u k) E Y δ r)
    (no : ¬double u k (D ∪ E ∪ Y)) :
    worth (u k) Y < l + r + δ := by
  by_contra! cost
  have lp := p.1
  have rq := q.1
  obtain ⟨S,s,h,_,h',_⟩ := smallCut hu d small
    (show 0 ≤ worth (u k) Y - r by linarith)
    (show 0 ≤ worth (u k) Y - l by linarith) (.inr (by linarith))
  have eq := worth_diff (u k) s
  apply no
  refine ⟨D ∪ S,E ∪ (Y \ S),?_,?_,useQuote hu p d small s (by linarith),
    useQuote hu q d small sdiff_subset (by linarith)⟩
  · exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr
      ⟨dj,p.2.1.mono_right sdiff_subset⟩,disjoint_union_right.mpr
      ⟨q.2.1.symm.mono_left s,disjoint_sdiff⟩⟩
  rw [union_union_union_comm,union_sdiff_of_subset s]
