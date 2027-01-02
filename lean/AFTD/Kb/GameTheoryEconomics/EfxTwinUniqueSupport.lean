import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinFreePairClassification
import AFTD.Kb.GameTheoryEconomics.EfxTwinCoverageOfMinimumReturn
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivateMarkets
import AFTD.Kb.GameTheoryEconomics.EfxTwinExclusiveReserves
import AFTD.Kb.GameTheoryEconomics.EfxTwinVotesOfCompletion
import AFTD.Kb.GameTheoryEconomics.EfxTwinSplitReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.EfxThreeHalfFloorReduction

/-!
# efx_twin_unique_support

Topic: fair_division   Node: 276be1a80531

Provenance: helper lemma. OP-7, IN-3967. The covering row at a fixed T, simultaneously for every high pair, via efx_twin_free_pair_classification. Assume the completion implication of arXiv:2612.45371 Theorem 9(i) explicitly.

Consider three positive additive helper rows and two copies of a positive additive row w. Call three disjoint sets free if two helpers can divide their complement in mutual EFX, each covering all deletions of the three sets. No free triple is entirely above w(T) for w. A high set is worth more than T to w, and is clean if every deletion falls to at most w(T). There is no complete five-agent EFX allocation. Assume also that no clean high set can be set aside with T while the three helpers are seated in EFX and cover the full value of T. Assume that three positive rows with nonnegative floors admit a complete EFX assignment at floors whenever there is an EFX witness at those floors on part of the goods. Here some helper weakly prefers her own seat to a second seat which would pay her floor and cover deletions of the third. Then for every high A,B free with T, at most one helper covers all deletions of both from T. If the two high sets are clean exactly one does.
-/

set_option maxHeartbeats 1000000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {w f : Row m} {T A B J H : Bag m} {a b c : I}

lemma Sole.fails (s : Sole f A B T) : ¬ Pass f T A := by
  obtain ⟨g,hg,k⟩ := s
  exact fun p => (max_lt_iff.mp k).2.not_ge (p g hg)

lemma uniqueT (hu : ∀ i, Pos (u i)) (hw : Pos w) (cap : Cap u w (EfxTwin.V w T))
    (ca : Clean w T A) (cb : Clean w T B) (free : Free u A B T)
    (no : ¬ ∃ σ, is_efx_goods ![u 0,u 1,u 2,w,w] σ)
    (nc : ¬ Covered u w T) (comp : Completion m) :
    ∃! c, Seat (u c) T A B := by
  obtain ⟨i,j,P,Q,t⟩ := free
  have reg := region t.2.1
  have shut : ¬Opening u (P ∪ Q) A B T := fun e =>
    nc (e.covered comp hu hw reg no cap ca cb)
  have single {a b c : I} (d : Apart a b c) (badA : ¬Seat (u a) T A B)
      (badB : ¬Seat (u b) T A B) (ok : Seat (u c) T A B) : ∃! c, Seat (u c) T A B := by
    refine ⟨c,ok,?_⟩
    intro r h
    rcases EfxThird.all3 d.1 d.2.1 d.2.2 r with rfl|rfl|rfl
    · exact (badA h).elim
    · exact (badB h).elim
    exact rfl
  rcases efx_twin_free_pair_classification hu hw cap ca cb reg ⟨i,j,P,Q,t⟩ no shut with
    ⟨-,a,b,c,d,x,y,z⟩|⟨-,⟨a,b,c,d,x,y,z,-⟩|⟨a,b,c,d,x,y,z,-⟩⟩
  · exact single d (fun e => x.fails e.1) (fun e => y.fails e.2)
      ⟨pass_le (hu c) (max_lt_iff.mp z).1.le,pass_le (hu c) (max_lt_iff.mp z).2.le⟩
  · exact single ⟨d.2.1,d.1,d.2.2.symm⟩ (fun e => x.fails e.1) (fun e => y.fails e.1) z
  exact single ⟨d.2.1,d.1,d.2.2.symm⟩ (fun e => x.fails e.2) (fun e => y.fails e.2) ⟨z.2,z.1⟩

lemma trimPair (hu : ∀ i, Pos (u i)) (free : Free u A B T) (s : J ⊆ A) (r : H ⊆ B) :
    Free u J H T := by
  obtain ⟨i,j,P,Q,h⟩ := free
  obtain ⟨X,Y,t,-⟩ := shrink hu h s
  obtain ⟨U,V,z,-⟩ := shrink hu t.sw r
  exact ⟨i,j,U,V,z.sw⟩
end EfxSpare
open Finset EfxTwin EfxThreeFree EfxSpare

theorem efx_twin_unique_support {m : ℕ} {u : Rows m} {w : Row m} {T : Bag m}
    (hu : ∀ i, Pos (u i)) (hw : Pos w) (cap : Cap u w (EfxTwin.V w T))
    (no : ¬ ∃ σ, is_efx_goods ![u 0,u 1,u 2,w,w] σ)
    (nc : ¬ Covered u w T) (comp : Completion m) :
    ∀ A B, Free u A B T → EfxTwin.V w T < EfxTwin.V w A → EfxTwin.V w T < EfxTwin.V w B →
      (¬ Both (fun i => Seat (u i) T A B)) ∧
      (Pass w T A → Pass w T B → ∃! c, Seat (u c) T A B) := by
  intro A B free ha hb
  refine ⟨?_,fun x y => uniqueT hu hw cap ⟨ha,x⟩ ⟨hb,y⟩ free no nc comp⟩
  obtain ⟨J,s,cj⟩ := selectClean ha
  obtain ⟨H,r,ch⟩ := selectClean hb
  have ex := uniqueT hu hw cap cj ch (trimPair hu free s r) no nc comp
  have part {i : I} (ok : Seat (u i) T A B) : Seat (u i) T J H :=
    ⟨pass_shrink (hu i) ok.1 Subset.rfl s,pass_shrink (hu i) ok.2 Subset.rfl r⟩
  rintro ⟨a,b,ne,x,y⟩
  exact ne (ex.unique (part x) (part y))
