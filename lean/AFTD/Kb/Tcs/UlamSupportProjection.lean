import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTwoExtraReduction
import AFTD.Kb.Tcs.UlamSharedSupports
import AFTD.Kb.Tcs.UlamCompleteOrderMeet
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamFoldPair
import AFTD.Kb.Tcs.UlamRobustPopular
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_support_projection

Topic: combinatorics   Node: 571d44cf110c

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276, Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/folding-4048.md

Suppose 2 ≤ t ≤ n and F is an anticode at required length t with at least n.descFactorial (n−t) rows and different from every cylinder prescribing t labels. If F is covered by its full cylinders prescribing at most s labels of W, then W has at least t labels. On an alphabet of size |W| there is an anticode at common length t of at least |W|!/t! rows, with a cover by its full cylinders prescribing at most s labels and different from every cylinder prescribing t labels.
-/

set_option maxHeartbeats 1150000
open UBound Finset UFold
namespace UFold

lemma factor {n k : ℕ} (kn : k ≤ n) :
    k.factorial * n.descFactorial (n-k) = n.factorial := by
  have h := Nat.factorial_mul_descFactorial (Nat.sub_le n k)
  rwa [show n-(n-k) = k by omega] at h

end UFold

theorem ulam_support_projection {n t s : ℕ} (ht : 2 ≤ t) (tn : t ≤ n)
    (W : Pool n) (F : Fam n) (ha : Anti F (n-t)) (big : n.descFactorial (n-t) ≤ F.card)
    (gen : ∀ a ∈ F, ∃ S ⊆ W, S.card ≤ s ∧ cylinder a (univ \ S) ⊆ F)
    (bad : ¬ ∃ T : Pool n, T.card = t ∧ ∃ p : Word n, F = cylinder p (univ \ T)) :
    t ≤ W.card ∧ ∃ G : Fam W.card, Anti G (W.card-t) ∧
      W.card.descFactorial (W.card-t) ≤ G.card ∧
      (∀ a ∈ G, ∃ S : Pool W.card, S.card ≤ s ∧ cylinder a (univ \ S) ⊆ G) ∧
      (¬ ∃ T : Pool W.card, T.card = t ∧ ∃ p : Word W.card, G = cylinder p (univ \ T)) := by
  classical
  obtain ⟨tw,test⟩ := support_bounds (W:=W) ht tn F big ha (by
    intro a af
    obtain ⟨S,sw,_,h⟩ := gen a af
    exact ⟨S,sw,h⟩)
  have wn : W.card ≤ n := by simpa using card_le_univ W
  obtain ⟨u,e,ew,rel,_,cap,onto⟩ := ULocal.project W rfl
  have inv (S : Pool n) (sw : S ⊆ W) :
      ∃ T : Pool W.card, T.image e = S ∧ T.card = S.card := by
    have full : univ.image e = W :=
      eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => ew i)
        (by rw [card_image_of_injective _ e.injective,card_univ,Fintype.card_fin])
    let T := univ.filter fun i => e i ∈ S
    have eq : T.image e = S := by
      refine Subset.antisymm (image_subset_iff.mpr fun i hi => (mem_filter.mp hi).2) ?_
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp (show i ∈ univ.image e by rw [full]; exact sw hi)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hi⟩)
    exact ⟨T,eq,by rw [← eq,card_image_of_injective _ e.injective]⟩
  refine ⟨tw,F.image u,?_,?_,?_,?_⟩
  · intro a af b bf
    obtain ⟨p,pf,rfl⟩ := mem_image.mp af
    obtain ⟨q,qf,rfl⟩ := mem_image.mp bf
    obtain ⟨S,sw,ts,pq⟩ := test _ pf _ qf
    obtain ⟨T,te,tc⟩ := inv S sw
    rw [Nat.sub_sub_self tw]
    exact (ts.trans tc.ge).trans (UFold.long ((rel p q T).mpr (by rwa [te])))
  · have mult : n.descFactorial (n-t) =
        n.descFactorial (n-W.card)*W.card.descFactorial (W.card-t) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos t)
      rw [factor tn,mul_left_comm,factor tw,mul_comm,factor wn]
    rw [mult] at big
    exact Nat.le_of_mul_le_mul_left (big.trans (cap F F (Subset.refl _)))
      (Nat.descFactorial_pos.mpr (Nat.sub_le _ _))
  · intro a af
    obtain ⟨p,pf,rfl⟩ := mem_image.mp af
    obtain ⟨S,sw,sc,h⟩ := gen p pf
    obtain ⟨T,te,tc⟩ := inv S sw
    refine ⟨T,tc.le.trans sc,?_⟩
    intro b hb
    obtain ⟨q,rfl⟩ := onto b
    have same : Same (u q) (u p) T := by simpa using mem_cylinder.mp hb
    have eq := (rel q p T).mp same
    rw [te] at eq
    exact mem_image_of_mem u (h (mem_cylinder.mpr (by simpa using eq)))
  rintro ⟨T,tc,p,eq⟩
  obtain ⟨q,rfl⟩ := onto p
  have size : (T.image e).card = t := by rw [card_image_of_injective _ e.injective,tc]
  refine bad ⟨T.image e,size,q,inside F big _ size q ?_⟩
  intro a af
  have h := mem_image_of_mem u af
  rw [eq] at h
  exact (rel a q T).mp (by simpa using mem_cylinder.mp h)
