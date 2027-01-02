import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinForeignExchange
import AFTD.Kb.GameTheoryEconomics.EfxTwinUniversalAttachment
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivatePairs
import AFTD.Kb.GameTheoryEconomics.EfxTwinSharedDeletions
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivateMarkets
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxTwinExclusiveReserves
import AFTD.Kb.GameTheoryEconomics.EfxTwinCoverageOfOneActive
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxTwinVotesOfCompletion
import AFTD.Kb.GameTheoryEconomics.EfxTwinExteriorSize

/-!
# efx_twin_double_reserves

Topic: fair_division   Node: 1ab4e18227e9

Provenance: helper lemma. OP-7, IN-3999. One-spare branch for two doubletons in efx_twin_minimum_return, using efx_twin_foreign_exchange and efx_twin_private_markets.

Let the three positive additive helpers satisfy Returns at the highest return prices and the peak prices for R,A,B,T, with the four sets partitioning the ground set and the three reserves having their exclusive supporters. Suppose A and B both have size two. For distinct helpers i,j choose mutual EFX seats X,Y on R strictly above the peak prices minimizing total size, then maximizing the sum of payments. If just g remains unused in R, at least one of the three original return markets admits full EFX or a partial EFX witness at its own return prices.
-/

set_option maxHeartbeats 1500000
namespace EfxSpare
open EfxTwin EfxThreeFree Finset EfxTwoSpare
variable {m : ℕ} {u : Rows m} {F M : I → ℝ} {i j k : I}
  {R T X Y A B U : Bag m} {a g : Fin m}

lemma BestShort.spareValue (h : Returns u F M R T) (d : Apart i j k)
    (s : BestShort u M R X Y i j) (gg : g ∈ R \ (X ∪ Y)) :
    u i g ≤ EfxTwin.V (u i) X := by
  by_contra! high
  have p := s.1.1
  have xy := s.1.flip.cross h (show Apart j i k from ⟨d.1.symm,d.2.2,d.2.1⟩)
  have win : EfxTwin.V (u i) X < EfxTwin.V (u i) {g} := by rwa [vOne]
  have full : EfxTwin.V (u i) ∅ < EfxTwin.V (u i) X :=
    ((sm (h.pos i)).monotone (empty_subset Y)).trans_lt (xy.trans_le (p.first h).1)
  have xne : X.Nonempty := nonempty_iff_ne_empty.mpr (fun e => full.ne (congrArg (EfxTwin.V (u i)) e.symm))
  obtain ⟨gr,go⟩ := mem_sdiff.mp gg
  have alt : Duo u M R {g} Y i j := by
    refine ⟨disjoint_singleton_left.mpr (fun t => go (mem_union_right _ t)),
      union_subset (singleton_subset_iff.mpr gr) (subset_union_right.trans p.sub),
      p.ix.trans win,p.jy,pass_le (h.pos i) (xy.le.trans ((p.first h).1.trans win.le)),?_⟩
    intro y hy
    rw [mem_singleton.mp hy,erase_singleton]
    exact (sm (h.pos j)).monotone (empty_subset _)
  have size : ({g} : Bag m).card + Y.card ≤ X.card + Y.card := by
    rw [card_singleton]
    exact Nat.add_le_add_right (card_pos.mpr xne) _
  exact (add_lt_add_of_lt_of_le win (le_refl _)).not_ge (s.2 _ _ (s.1.substitute alt size))

lemma BestShort.sparePeak (h : Returns u F M R T) (d : Apart i j k)
    (s : BestShort u M R X Y i j) (gg : g ∈ R \ (X ∪ Y))
    (tot : insert g (X ∪ Y) = R) (ok : Pass (u j) Y (insert g X)) :
    M k < u k g + EfxTwin.V (u k) X := by
  have p := s.1.1
  have gx : g ∉ X := fun t => (mem_sdiff.mp gg).2 (mem_union_left _ t)
  have gy : g ∉ Y := fun t => (mem_sdiff.mp gg).2 (mem_union_right _ t)
  have xy : Split R (insert g X) Y :=
    ⟨disjoint_insert_left.mpr ⟨gy,p.xy⟩,by rw [insert_union,tot]⟩
  have big := h.block i j k _ _ d
    ⟨xy,(h.cap i).trans_lt (p.ix.trans_le ((sm (h.pos i)).monotone (subset_insert _ _))),
      (h.cap j).trans_lt p.jy,pass_shrink (h.pos i) p.ip (subset_insert _ _) Subset.rfl,ok⟩
  rw [← foreignIns _ gx]
  apply lt_of_not_ge
  intro no
  exact big.not_ge (max_le ((h.priceBound k _).trans no)
    ((h.priceBound k Y).trans ((s.1.missing h d).2.le.trans (h.cap k))))

lemma BestShort.takeDouble (h : Returns u F M R T) (d : Apart i j k)
    (s : BestShort u M R X Y i j) (gg : g ∈ R \ (X ∪ Y))
    (tot : insert g (X ∪ Y) = R) (ra : Disjoint R A) (size : A.card = 2)
    (cap : ∀ l, EfxTwin.V (u l) A ≤ M l)
    (win : max (EfxTwin.V (u k) X) (EfxTwin.V (u k) Y) < price (u k) ∅ A) :
    OpenMarket u F (R ∪ A) := by
  obtain ⟨a,ha,hi⟩ := lt_price (((sm (h.pos k)).monotone (empty_subset X)).trans
    (le_max_left _ _)) win
  have lone : (A.erase a).card = 1 := by rw [card_erase_of_mem ha,size]
  obtain ⟨b,hb⟩ := card_eq_one.mp lone
  rw [hb] at hi
  have eq : A = insert a {b} := by rw [← hb,insert_erase ha]
  have ab : a ∉ ({b} : Bag m) := by rw [← hb]; exact notMem_erase _ _
  have rb : Disjoint R ({b} : Bag m) := by rw [← hb]; exact ra.mono_right (erase_subset _ _)
  have ar : a ∉ R := fun t => disjoint_left.mp ra t ha
  have gb := disjoint_left.mp rb (mem_sdiff.mp gg).1
  have gs : g ∈ R \ (Y ∪ X) := by rwa [union_comm]
  have e : Apart j i k := ⟨d.1.symm,d.2.2,d.2.1⟩
  have up : M k < u k g + EfxTwin.V (u k) {b} := by
    rcases s.accept h d with l|r
    · exact (s.sparePeak h d gg tot (l g gg)).trans (by linarith only [(max_lt_iff.mp hi).1])
    exact (s.flip.sparePeak h e gs (by rw [union_comm];exact tot) (r g gg)).trans
      (by linarith only [(max_lt_iff.mp hi).2])
  have ca := cap k
  rw [eq,foreignIns _ ab] at ca
  have test (l : I) (Z : Bag m) (one : u l g ≤ EfxTwin.V (u l) Z)
      (two : M l < EfxTwin.V (u l) Z) : Pass (u l) Z (insert g {b}) := by
    intro x hx
    rcases mem_insert.mp hx with eq'|m
    · rw [eq',erase_insert gb]
      exact ((sm (h.pos l)).monotone (show ({b} : Bag _) ⊆ A by rw [eq];exact subset_insert _ _)).trans
        ((cap l).trans two.le)
    rw [mem_singleton.mp m,erase_insert_of_ne (show g ≠ b by simpa using gb),erase_singleton]
    simpa [EfxTwin.V,additive_valuation] using one
  rw [eq]
  refine efx_twin_foreign_exchange h d s gg tot ar rb ab (by rw [←eq]; exact cap _)
    (by rw [←eq]; exact cap _) (by linarith only [up,ca]) ?_ (max_lt_iff.mp hi).1.le
    (max_lt_iff.mp hi).2.le (test i X (s.spareValue h d gg) s.1.1.ix)
    (test j Y (s.flip.spareValue h e gs) s.1.1.jy)
  rw [foreignIns _ gb]
  exact (h.cap k).trans up.le

end EfxSpare
open EfxSpare EfxTwin EfxThreeFree Finset

theorem efx_twin_double_reserves {m : ℕ} {u : Rows m} {R T X Y A B : Bag m}
    {i j k : I} {g : Fin m}
    (h : Returns u (highest u A B T) (peaks u A B T) R T)
    (reg : Region R A B T) (priv : Private u A B T) (d : Apart i j k)
    (s : BestShort u (peaks u A B T) R X Y i j)
    (gg : g ∈ R \ (X ∪ Y)) (tot : insert g (X ∪ Y) = R)
    (sa : A.card = 2) (sb : B.card = 2) : Opening u R A B T := by
  by_contra cl
  obtain ⟨lx,ly⟩ := s.1.missing h d
  obtain ⟨kx,ky⟩ := offerLow h.pos (offers h.pos reg priv cl k) d s.1.1
    (lx.le.trans (h.cap k)) (ly.le.trans (h.cap k))
  have win := (max_lt kx ky).trans_le (show lowerFee u A B T k ≤ costs u A B k from min_le_left _ _)
  apply cl
  rcases lt_max_iff.mp win with l|r
  · have op := s.takeDouble h d gg tot reg.rot.last sa (fun _ => le_max_left _ _) l
    exact .inr (.inl (op.lower fun v => priceLe (highPay v) fun _ z =>
      ((erasePrice z).trans (le_max_right _ _)).trans (costPay v)))
  have op := s.takeDouble h d gg tot reg.rot.rot.last sb
    (fun _ => (le_max_left _ _).trans (le_max_right _ _)) r
  exact .inr (.inr (op.lower fun v => priceLe (highPay v) fun _ z =>
    ((erasePrice z).trans (le_max_left _ _)).trans (costPay v)))
