import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxSharedSeatReturn
import AFTD.Kb.GameTheoryEconomics.EfxOneActiveMinimalPair
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinExclusiveReserves
import AFTD.Kb.GameTheoryEconomics.EfxTwinVotesOfCompletion
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists

/-!
# efx_twin_shared_deletions

Topic: fair_division   Node: fadad55d2914

Provenance: helper lemma. OP-7, IN-3967. Helper toward efx_twin_critical_coverage with all three returns available. Uses efx_shared_seat_return and efx_one_active_minimal_pair, adapting arXiv:2612.45371 Lemmas C.5 and C.16 to different reserve returns.

There are three positive additive rows on a finite ground set, an exterior R and a disjoint reserve T. For each row i, the floor F_i is at least her value of T and no subset of R has value F_i. The higher threshold M_i is at least F_i. Every mutual EFX division of R by two helpers strictly above F has a deletion of an occupied seat worth more than M to the missing helper. For every mutual EFX allocation to two helpers on disjoint parts of R at F, each spare good g of R makes one holder fail a deletion test against T+g. At the floors F on R with T returned, assume there is neither a complete EFX allocation nor a partial EFX witness. A witness requires a holder to weakly prefer her seat to another seat at which she would still meet her floor and cover deletions of the third. Each helper has a reserve disjoint from R, worth at least M to her and at most F to the others in their respective rows, whose return to R also allows neither a complete EFX allocation nor a witness at F. Suppose i and j can both take X beside k on Y in mutual EFX at F, where X and Y are disjoint subsets of R with at least one good of R left over. Then each can still do so with k taking all of R outside X and both strictly above F. Moreover each of i and j values some deletion of X above her own M.
-/

set_option maxHeartbeats 1100000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree EfxTwoSpare
variable {m : ℕ} {u : Rows m} {F M : I → ℝ} {R T X Y Z P Q H : Bag m} {i j k : I} {g : Fin m}

/-- The exterior of the three free sets. The test at T gives omission.
Each helper has her own reserve, which can be returned to the market
without raising any floor. -/
structure Returns (u : Rows m) (F M : I → ℝ) (R T : Bag m) : Prop where
  pos : ∀ i, Pos (u i)
  dt : Disjoint R T
  below : ∀ i, EfxTwin.V (u i) T ≤ F i
  miss : ∀ i X, X ⊆ R → EfxTwin.V (u i) X ≠ F i
  cap : ∀ i, F i ≤ M i
  block : ∀ i j k P Q, Apart i j k → Support u R F i j P Q → M k < score (u k) P Q
  omission : Omit u F R T
  nw : ¬ Witness u F (R ∪ T)
  nc : ¬ Complete u F (R ∪ T)
  own : ∀ k, ∃ S, Disjoint R S ∧ M k ≤ EfxTwin.V (u k) S ∧
    (∀ i, i ≠ k → EfxTwin.V (u i) S ≤ F i) ∧
    ¬ Witness u F (R ∪ S) ∧ ¬ Complete u F (R ∪ S)

structure Shared (u : Rows m) (F : I → ℝ) (R X Y : Bag m) (i j k : I) : Prop where
  apart : Apart i j k
  xy : Disjoint X Y
  sub : X ∪ Y ⊆ R
  spare : (R \ (X ∪ Y)).Nonempty
  left : Take u F i X Y
  right : Take u F j X Y
  lone : Take u F k Y X

lemma Shared.flip (s : Shared u F R X Y i j k) : Shared u F R X Y j i k :=
  ⟨⟨s.apart.1.symm,s.apart.2.2,s.apart.2.1⟩,s.xy,s.sub,s.spare,s.right,s.left,s.lone⟩

/-- If the missing helper cannot object to either seat, return her own
reserve. A holder cannot witness toward the other seat. -/
lemma Returns.noTarget (h : Returns u F M R T) (d : Apart i j k)
    (xy : Disjoint X Y) (sub : X ∪ Y ⊆ R)
    (ix : Take u F i X Y) (_jy : F j ≤ EfxTwin.V (u j) Y)
    (jx : EfxTwin.V (u j) X ≤ EfxTwin.V (u j) Y)
    (kx : price (u k) ∅ X ≤ M k) (ky : price (u k) ∅ Y ≤ M k) :
    EfxTwin.V (u j) X < F j := by
  by_contra! win
  obtain ⟨S,rs,ks,lo,nw,-⟩ := h.own k
  have ds := rs.mono_left sub
  have all : Y ∪ X ∪ S ⊆ R ∪ S := by rw [union_comm Y]; exact union_subset_union sub Subset.rfl
  exact nw ⟨j,i,k,Y,X,S,⟨d.1.symm,d.2.2,d.2.1⟩,xy.symm,
    (disjoint_union_left.mp ds).2,(disjoint_union_left.mp ds).1,all,jx,
    ⟨win,pass_le (h.pos j) ((lo j d.2.2).trans win)⟩,
    ⟨ix.1,pass_le (h.pos i) ((lo i d.2.1).trans ix.1)⟩,ix.2,
    ⟨(h.cap k).trans ks,fun _ hx => (erasePrice hx).trans (kx.trans ks)⟩,
    fun _ hy => (erasePrice hy).trans (ky.trans ks)⟩

lemma Returns.priceBound (h : Returns u F M R T) (k : I) (X : Bag m) :
    price (u k) ∅ X ≤ EfxTwin.V (u k) X :=
  priceLe ((sm (h.pos k)).monotone (empty_subset X)) (pass_le (h.pos k) le_rfl)

/-- Whenever another good is still unused, no rival beats a shared
seat for either endpoint, even if the lone holder changes. -/
lemma Returns.protect (h : Returns u F M R T) (s : Shared u F R X Y i j k) :
    Pass (u i) X (R \ X) := by
  intro p hp
  by_contra! win
  obtain ⟨H,hs,hits,light,-⟩ := firstChoice h.pos
    (show EfxTwin.V (u i) X ≤ EfxTwin.V (u i) ((R \ X).erase p) ∨
      EfxTwin.V (u j) X ≤ EfxTwin.V (u j) ((R \ X).erase p) from .inl win.le)
  have hh := subset_sdiff.mp (hs.trans (erase_subset p _))
  have xh := hh.2.symm
  have sub := union_subset (show X ⊆ R from subset_union_left.trans s.sub) hh.1
  have spare : p ∈ R \ (X ∪ H) := by
    obtain ⟨pr,nx⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨pr,fun e => (mem_union.mp e).elim nx (fun r => (mem_erase.mp (hs r)).1 rfl)⟩
  have ix : Take u F i X H := ⟨s.left.1,light.1⟩
  have jx : Take u F j X H := ⟨s.right.1,light.2⟩
  have take : Take u F i H X ∨ Take u F j H X :=
    hits.imp (fun w => ⟨ix.1.trans w,pass_le (h.pos i) w⟩)
      (fun w => ⟨jx.1.trans w,pass_le (h.pos j) w⟩)
  have d := s.apart
  have poor : EfxTwin.V (u k) H < rate u F k X := by
    by_contra! hH
    exact EfxOneSpare.oneSpare h.pos h.dt h.nw h.omission
      (show Apart i k j from ⟨d.2.1,d.1,d.2.2.symm⟩) xh sub spare ix
      ((canPay h.pos).mpr hH) (.inl jx) (.inr jx) take
  have kx : EfxTwin.V (u k) X < F k := by
    by_contra! pay
    have seat : Take u F k X H := ⟨pay,pass_le (h.pos k)
      (poor.le.trans (max_le pay (h.priceBound k X)))⟩
    obtain ⟨g,gg⟩ := s.spare
    have old := (sharedBound h.pos h.dt h.nw h.nc h.omission d s.xy s.sub gg s.left s.right s.lone).2
    rcases take with ih|jh
    · exact old.not_ge (sharedBound h.pos h.dt h.nw h.nc h.omission
        (show Apart k j i from ⟨d.2.2.symm,d.2.1.symm,d.1.symm⟩) xh sub spare seat jx ih).1.le
    exact old.not_ge (sharedBound h.pos h.dt h.nw h.nc h.omission
      (show Apart k i j from ⟨d.2.1.symm,d.2.2.symm,d.1⟩) xh sub spare seat ix jh).1.le
  have cheap := (h.priceBound k X).trans kx.le
  have small := (h.priceBound k H).trans (poor.le.trans (max_le le_rfl cheap))
  rcases hits with up|up
  · exact (h.noTarget s.flip.apart xh sub jx (ix.1.trans up) up
      (cheap.trans (h.cap k)) (small.trans (h.cap k))).not_ge ix.1
  exact (h.noTarget d xh sub ix (jx.1.trans up) up
    (cheap.trans (h.cap k)) (small.trans (h.cap k))).not_ge jx.1

lemma Returns.support (h : Returns u F M R T) (s : Shared u F R X Y i j k) :
    Support u R F i k X (R \ X) := by
  have xr : X ⊆ R := subset_union_left.trans s.sub
  have yr : Y ⊆ R := subset_union_right.trans s.sub
  have yq : Y ⊆ R \ X := subset_sdiff.mpr ⟨yr,s.xy.symm⟩
  exact ⟨⟨disjoint_sdiff_self_right,union_sdiff_of_subset xr⟩,
    s.left.1.lt_of_ne (h.miss i X xr).symm,
    (s.lone.1.lt_of_ne (h.miss k Y yr).symm).trans_le ((sm (h.pos k)).monotone yq),
    h.protect s,pass_shrink (h.pos k) s.lone.2 yq Subset.rfl⟩

lemma Returns.above (h : Returns u F M R T) (s : Shared u F R X Y i j k) :
    M i < price (u i) ∅ X := by
  obtain ⟨g,gg⟩ := s.spare
  have d := s.apart
  have low : EfxTwin.V (u i) Y < rate u F i X := by
    by_contra! afford
    exact EfxOneSpare.oneSpare h.pos h.dt h.nw h.omission
      (show Apart i k j from ⟨d.2.1,d.1,d.2.2.symm⟩) s.xy s.sub gg s.left s.lone
      (.inl s.right) (.inr s.right) (.inl ((canPay h.pos).mpr afford))
  obtain ⟨S,rs,high,-,nw,nc⟩ := h.own i
  by_contra! bad
  have rateLow : rate u F i X ≤ M i := max_le (h.cap i) bad
  have out := outsideAtReserve h.pos rs nw nc d s.xy s.sub s.left s.right s.lone
    (rateLow.trans high) (low.le.trans (rateLow.trans high))
  have big := h.block j k i _ _ ⟨d.2.2,d.1.symm,d.2.1.symm⟩ (h.support s.flip)
  exact big.not_ge (max_le bad ((h.priceBound _ _).trans (out.le.trans rateLow)))

end EfxSpare
open EfxTwin EfxThreeFree EfxSpare Finset

theorem efx_twin_shared_deletions {m : ℕ} {u : Rows m} {F M : I → ℝ}
    {R T X Y : Bag m} {i j k : I} (h : Returns u F M R T) (s : Shared u F R X Y i j k) :
    Support u R F i k X (R \ X) ∧ Support u R F j k X (R \ X) ∧
      M i < price (u i) ∅ X ∧ M j < price (u j) ∅ X :=
  ⟨h.support s,h.support s.flip,h.above s,h.above s.flip⟩
