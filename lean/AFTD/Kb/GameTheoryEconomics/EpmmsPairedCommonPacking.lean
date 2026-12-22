import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsPairedStrictPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsNoReverseHard
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitMixedPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsMixedFavorite
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Wt

/-!
# epmms_paired_common_packing

Topic: fair_division   Node: bcba17a1595a

Provenance: helper lemma. Helper for OP-3130. Compare arXiv:2612.06515 Section 6 and arXiv:2612.28336 Section 3. Insertion by two alternative deletions.

Under the paired demand condition with X held out and rejected by the chooser, let G for each voter be total price minus four copies of X. Assume G for the divider covers fourteen times a positive bound δ on individual prices in Y and G for the chooser covers her individual prices in Y. The remaining goods outside X and Y cannot have a common division into three cores worth at most one quarter of total plus δ/2 each to the divider and at most X plus G each to the chooser.
-/

set_option maxHeartbeats 2500000
open E3130 E3130.Obstacle E3130.Ordering E3130.Spare Finset
namespace E3130.Sieve
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4} {v : Fin m → ℝ}
    {A B D E F P Q R X Y W U V : Goods m} {l h δ : ℝ}
open E3130.Fill
lemma distribute (hv : ∀ j, 0 ≤ v j) (d : 0 < δ) (small : ∀ j ∈ Y, v j ≤ δ)
    {r s t : ℝ} (nr : 0 ≤ r) (ns : 0 ≤ s) (nt : 0 ≤ t)
    (room : r+s+t + 2*δ ≤ worth v Y) :
    ∃ U V W, U ∪ V ∪ W = Y ∧ Disjoint U V ∧ Disjoint U W ∧ Disjoint V W ∧
      r ≤ worth v U ∧ s ≤ worth v V ∧ t ≤ worth v W := by
  obtain ⟨U,uy,up,_,res,_⟩ := smallCut hv d small
    (show 0 ≤ worth v Y - s - t - δ by linarith)
    (show 0 ≤ worth v Y - r by linarith) (.inr (by linarith))
  have u := worth_diff v uy
  have ey : ∀ j ∈ Y \ U, v j ≤ δ := fun j h => small j (mem_sdiff.mp h).1
  obtain ⟨V,vy,vp,_,wp,_⟩ := smallCut hv d ey
    (show 0 ≤ worth v (Y \ U) - t by linarith)
    (show 0 ≤ worth v (Y \ U) - s by linarith) (.inr (by linarith))
  have z := worth_diff v vy
  exact ⟨U,V,_,by rw [union_assoc,union_sdiff_of_subset vy,union_sdiff_of_subset uy],
    disjoint_sdiff.mono_right vy,disjoint_sdiff.mono_right sdiff_subset,disjoint_sdiff,
    by linarith,by linarith,by linarith⟩

lemma budget (hv : ∀ j, 0 ≤ v j) (p : four D E F (X ∪ Y)) (dxy : Disjoint X Y)
    (dx : worth v D ≤ l) (ex : worth v E ≤ l) (fx : worth v F ≤ l) (xx : worth v X ≤ l)
    (enough : worth v univ + 2*δ ≤ 4*l) :
    E3130.Fill.quote v D Y δ (l - worth v D) := by
  have j := fourSum p v
  rw [worth_add v dxy] at j
  have z : four (D ∪ Y) E F X := by
    intro g
    have s := p g
    have xy : g ∈ X → g ∉ Y := fun t => disjoint_left.mp dxy t
    simp only [mem_union] at *
    grind
  refine ⟨sub_nonneg.mpr dx,(disjoint_union_right.mp p.cd.bc.dj).2,
    E,F,X,l-worth v E,l-worth v F,l-worth v X,z,
    ⟨sub_nonneg.mpr ex,.inl (by linarith)⟩,⟨sub_nonneg.mpr fx,.inl (by linarith)⟩,
    ⟨sub_nonneg.mpr xx,.inl (by linarith)⟩,by linarith⟩

def fits (v : Fin m → ℝ) (D E F : Goods m) (r : ℝ) :=
  worth v D ≤ r ∧ worth v E ≤ r ∧ worth v F ≤ r

lemma collective (hu : ∀ k g, 0 ≤ u k g) (p : four D E F (X ∪ Y)) (dxy : Disjoint X Y)
    (d : 0 < δ) (small : ∀ j ∈ Y, u a j ≤ δ)
    (core : fits (u a) D E F l) (xx : worth (u a) X ≤ l)
    (enough : worth (u a) univ + 2*δ ≤ 4*l)
    (rest : worth (u a) X + 3*l + 2*δ ≤ worth (u a) univ) :
    ∃ P Q R, four P Q R X ∧ takes u a P ∧ takes u a Q ∧ takes u a R ∧
      P \ Y ⊆ D ∧ Q \ Y ⊆ E ∧ R \ Y ⊆ F := by
  obtain ⟨dx,ex,fx⟩ := core
  have j := fourSum p (u a)
  rw [worth_add _ dxy] at j
  obtain ⟨U,V,W,v,d1,d2,d3,ur,vs,wt⟩ := distribute (hu a) d small
    (sub_nonneg.mpr dx) (sub_nonneg.mpr ex) (sub_nonneg.mpr fx) (by linarith)
  subst Y
  have su : U ⊆ U ∪ V ∪ W := subset_union_left.trans subset_union_left
  have sv : V ⊆ U ∪ V ∪ W := subset_union_right.trans subset_union_left
  have sw : W ⊆ U ∪ V ∪ W := subset_union_right
  have ap := useQuote (u:=u) (k:=a) (hu a) (budget (hu a) p dxy dx ex fx xx enough) d small su ur
  have aq := useQuote (u:=u) (k:=a) (hu a) (budget (hu a) p.ab dxy ex dx fx xx enough) d small sv vs
  have ar := useQuote (u:=u) (k:=a) (hu a) (budget (hu a) p.bc.ab dxy fx dx ex xx enough) d small sw wt
  have piece {L M N : Goods m} (h : M ⊆ N) : (L ∪ M) \ N ⊆ L := by
    intro g hg
    obtain ⟨dis,n⟩ := mem_sdiff.mp hg
    exact (mem_union.mp dis).resolve_right (fun t => n (h t))
  refine ⟨_,_,_,?_,ap,aq,ar,piece su,piece sv,piece sw⟩
  intro g
  have s := p g
  have xy : g ∈ X → g ∉ U ∪ V ∪ W := fun t => disjoint_left.mp dxy t
  have uv : g ∈ U → g ∉ V := fun t => disjoint_left.mp d1 t
  have uw : g ∈ U → g ∉ W := fun t => disjoint_left.mp d2 t
  have vw : g ∈ V → g ∉ W := fun t => disjoint_left.mp d3 t
  simp only [mem_union] at *
  grind
end E3130.Sieve
open E3130.Sieve

theorem epmms_paired_common_packing {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k g, 0 ≤ u k g) (a b c i : Fin 4) (e : indexed a b c i)
    (D E F X Y : Goods m) (p : four D E F (X ∪ Y)) (dxy : Disjoint X Y)
    (bx : ¬takes u b X) (ins : insists u a b X)
    (δ : ℝ) (d : 0 < δ) (small : ∀ j ∈ Y, u a j ≤ δ)
    (room : 14*δ ≤ E3130.Sieve.excess (u a) X)
    (fine : ∀ j ∈ Y, u b j ≤ E3130.Sieve.excess (u b) X)
    (fa : E3130.Sieve.fits (u a) D E F ((worth (u a) univ + 2*δ)/4))
    (fb : E3130.Sieve.fits (u b) D E F (worth (u b) X + E3130.Sieve.excess (u b) X)) :
    False := by
  unfold E3130.Sieve.excess at room
  obtain ⟨P,Q,R,f,ap,aq,ar,dp,eq,fr⟩ := collective hu p dxy d small fa
    (by linarith) (by linarith) (by linarith)
  rcases epmms_mixed_favorite u hu a b c i e P Q R X Y f ins bx ap aq ar fine with h|h|h
  · exact h.not_ge ((worth_mon _ (hu b) dp).trans fb.1)
  · exact h.not_ge ((worth_mon _ (hu b) eq).trans fb.2.1)
  exact h.not_ge ((worth_mon _ (hu b) fr).trans fb.2.2)
