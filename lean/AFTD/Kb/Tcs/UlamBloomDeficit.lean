import AFTD.Prelude
import AFTD.Kb.Tcs.UlamBloomTargets
import AFTD.Kb.Tcs.UlamBloomCount
import AFTD.Kb.Tcs.UlamBloomTwo
import AFTD.Kb.Tcs.UlamProjectedExpansion
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamRelabelingAnticode
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_bloom_deficit

Topic: combinatorics   Node: e4810ad81529

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/choices-4048.md

Let S and X be disjoint sets of labels with t=|S|≥5 and |X|≥8·2^(t²+2t). Suppose all x of X occupy the same gap of S in a word w. In a family F of permutations with pairwise common subsequences of length at least t, assume that every member is at distance at most one from w on S plus x for each x in X. Then twice the number of members outside the cylinder of w on S is at most the number of words in that cylinder missing from F.
-/

set_option maxHeartbeats 1300000
open UBound Finset UPoint UBloom
namespace UBloom

def cost (t : ℕ) := 2^(t*t) * 2^t * 2^t

end UBloom

theorem ulam_bloom_deficit {n : ℕ} (w : Word n) (S X : Pool n)
    (ht : 5 ≤ S.card) (dis : Disjoint S X) (many : 8 * cost S.card ≤ X.card)
    (gap : ∀ x ∈ X, ∀ y ∈ X, profile w S x = profile w S y)
    (F : Fam n) (ha : Anti F (n-S.card))
    (close : ∀ a ∈ F, ∀ x ∈ X, UBound.dist w a (insert x S) ≤ 1) :
    2 * (F \ cylinder w (univ \ S)).card ≤ (cylinder w (univ \ S) \ F).card := by
  classical
  let m := 4 * cost S.card
  obtain ⟨T,tx,tc⟩ := exists_subset_card_eq (show 2*m ≤ X.card by unfold m; omega)
  let Q := S ∪ T
  let P := cylinder w (univ \ S)
  have pure (a) : a ∈ P ↔ Same a w S := by
    rw [show P = cylinder w (univ \ S) from rfl,mem_cylinder,
      Finset.sdiff_sdiff_eq_self (subset_univ _)]
  have sq : S ⊆ Q := subset_union_left
  have tq : T ⊆ Q := subset_union_right
  have st : Disjoint S T := dis.mono_right tx
  have sameGap := fun x (hx : x ∈ T) y (hy : y ∈ T) => gap x (tx hx) y (tx hy)
  rw [← one_mul (P \ F).card]
  apply ulam_projected_expansion (by omega) Q (card_le_card sq) F P ha
  · exact fun b hb c h => (pure _).mpr ((h.mono sq).trans ((pure _).mp hb))
  intro G gs
  let Y := P.filter fun b => ∃ a ∈ G, Q.card < UBound.dist a b Q + S.card
  refine ⟨Y,filter_subset _ _,fun b hb => (mem_filter.mp hb).2,?_⟩
  have bad (a) (ag : a ∈ G) : ¬ Same a w S := mt (pure _).mpr (mem_sdiff.mp (gs ag)).2
  have hit (a) (ag : a ∈ G) (x) (xt : x ∈ T) := close a (mem_sdiff.mp (gs ag)).1 x (tx xt)
  have upper := ulam_bloom_count S T G (by
    intro a ag
    obtain ⟨u,us,v,vs,rev,flip⟩ := disagree (bad a ag)
    exact (ulam_bloom_two w a S T st sameGap (hit a ag) us vs rev flip).1)
  let L := G.image fun a => UPoint.read a T
  have pick (z : ↥L) : ∃ a ∈ G, UPoint.read a T = z.val := mem_image.mp z.property
  choose a ag az using pick
  choose b hb inj using fun z : ↥L =>
    ulam_bloom_targets w (a z) S T ht st tc.ge sameGap (hit _ (ag z)) (bad _ (ag z))
  let J := Fin (m+1) × Fin (m+1)
  let key (p : ↥L × J) := UPoint.read (b p.1 p.2) Q
  have lower : (univ : Finset (↥L × J)).card ≤ (Y.image (fun c => UPoint.read c Q)).card := by
    refine card_le_card_of_injOn key ?_ ?_
    · rintro ⟨z,i⟩ _
      exact mem_image.mpr ⟨b z i,mem_filter.mpr ⟨(pure _).mpr (hb z i).1,
        a z,ag z,(hb z i).2.2⟩,rfl⟩
    rintro ⟨z,i⟩ _ ⟨p,j⟩ _ eq
    have co : Same (b z i) (b p j) Q := same_read eq
    have same : Same (a z) (a p) T := by
      intro x hx y hy
      rw [← (hb z i).2.1 y hy x hx,← (hb p j).2.1 y hy x hx]
      exact co _ (tq hy) _ (tq hx)
    have e : z = p := Subtype.ext (by rw [← az z,← az p,read_same same])
    subst p
    exact Prod.ext rfl (inj z i j co)
  simp only [J,card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at lower
  rw [one_mul]
  apply (Nat.mul_le_mul_left 2 upper).trans
  apply le_trans _ lower
  change 2 * (L.card * (cost S.card * (T.card+1))) ≤ _
  rw [tc]
  have h : 2 * (cost S.card * (2*m+1)) ≤ (m+1)*(m+1) := by
    unfold m
    nlinarith
  exact (show 2 * (L.card * (cost S.card * (2*m+1))) = L.card *
    (2 * (cost S.card * (2*m+1))) by ring).le.trans (Nat.mul_le_mul_left _ h)
