import AFTD.Prelude
import AFTD.Kb.Tcs.UlamLayoutCutCoordinates
import AFTD.Kb.Tcs.UlamFullLayoutRigidity
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamProjectLayoutLink
import AFTD.Kb.Tcs.UlamCutAverage
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamCutPathBound
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt

/-!
# ulam_gap_grid

Topic: combinatorics   Node: 64670af19cda

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Uses the two-color variance bound ulam_trace_isoperimetry, the path lemma ulam_cut_average and colored matching from ulam_peel_matching. See state/campaigns/ulam_anticode_conjecture/swap-4048.md

There is a bijection of the permutations extending a prescribed relative order on s anchors with pairs of an ordinary order and an increasing sequence of s cuts, repetitions allowed. The ordinary subsequence is read using a fixed embedding of labels. The rank of each ordinary letter among anchors counts the cuts at most its position in the ordinary order. Changing only one cut preserves all comparisons to ordinary letters for every anchor except possibly one.
-/

set_option maxHeartbeats 1800000
set_option maxHeartbeats 1100000
open Finset UBound UGapGrid UGapSpin UGapCuts

namespace USwap
variable {n : ℕ}

-- Number all labels by their positions in p. The natural mark order
-- in these coordinates becomes the prescribed mark order after relabeling.
private lemma relabel_mem (C : Pool n) (p q : Word n) :
    q.trans p ∈ cylinder p (univ \ C) ↔ q ∈ reps (C.image p.symm) := by
  rw [mem_cylinder,show univ \ (univ \ C) = C by ext; simp,rep_iff]
  constructor
  · intro h x hx y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    exact h v hv u hu
  intro h v hv u hu
  exact h _ (mem_image_of_mem p.symm hv) _ (mem_image_of_mem p.symm hu)

private noncomputable def relabel (C : Pool n) (p : Word n) :
    ↥(reps (C.image p.symm)) ≃ ↥(cylinder p (univ \ C)) := by
  let f : ↥(reps (C.image p.symm)) → ↥(cylinder p (univ \ C)) :=
    fun q => ⟨q.val.trans p,(relabel_mem C p q.val).mpr q.property⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro q r h
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact p.injective (congrArg (fun z : ↥(cylinder p (univ \ C)) => z.val i) h)
  intro q
  have e : (q.val.trans p.symm).trans p = q.val := by
    apply Equiv.ext
    intro i
    exact p.apply_symm_apply (q.val i)
  have h : q.val.trans p.symm ∈ reps (C.image p.symm) :=
    (relabel_mem C p _).mp (by rw [e]; exact q.property)
  exact ⟨⟨q.val.trans p.symm,h⟩,Subtype.ext e⟩

end USwap

theorem ulam_gap_grid {n s d : ℕ} (C : Pool n) (p : Word n)
    (sc : C.card = s) (dn : d = n-s) :
    ∃ (e : Fin d ↪ Fin n) (g : Word d × Profile d s ≃ ↥(cylinder p (univ \ C))),
      univ.image e = univ \ C ∧ (∀ a x, UGapRestrict.proj e (g (a,x)).val = a) ∧
      (∀ a x (i : Fin d), rk (g (a,x)).val C (e i) =
        ((univ : Finset (Fin s)).filter fun j => (x.val j).val ≤ pos a i).card) ∧
      ∀ a x y, Near x y → ∃ z ∈ C, ∀ v ∈ C, v ≠ z → ∀ u ∉ C,
        (pos (g (a,x)).val v < pos (g (a,x)).val u ↔
          pos (g (a,y)).val v < pos (g (a,y)).val u) := by
  let S := C.image p.symm
  have ss : S.card = s := by
    unfold S
    rw [card_image_of_injective _ p.symm.injective,sc]
  have sd : (univ \ S : Pool n).card = d := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,ss,dn]
  let I : UGapGrid.Index S d s :=
    ⟨((univ \ S : Pool n).orderIsoOfFin sd).toEquiv,S.orderIsoOfFin ss⟩
  let e : Fin d ↪ Fin n :=
    ⟨fun j => p (ord I j),p.injective.comp (ord I).injective⟩
  let g := (word I).trans (USwap.relabel C p)
  have back (j : Fin d) : p.symm (e j) = ord I j := p.symm_apply_apply _
  have outsideC (u : Fin n) (hu : u ∉ C) : p.symm u ∉ S := by
    intro h
    obtain ⟨w,hw,eq⟩ := mem_image.mp h
    exact hu (p.symm.injective eq ▸ hw)
  have coords (a : Word d) (x : Profile d s) (u : Fin n) :
      pos (g (a,x)).val u = pos (word I (a,x)).val (p.symm u) := rfl
  refine ⟨e,g,?_,?_,?_,?_⟩
  · ext u
    simp only [mem_image,mem_univ,true_and,mem_sdiff]
    constructor
    · rintro ⟨j,rfl⟩ hu
      exact ordinary I j (mem_image.mpr ⟨e j,hu,back j⟩)
    intro hu
    obtain ⟨j,hj⟩ := all_ord I (outsideC u hu)
    exact ⟨j,p.symm.injective ((back j).trans hj)⟩
  · intro a x
    apply UBound.fill _ _ ∅ _ (by simp)
    intro j _ k _
    rw [UGapRestrict.proj_lt,coords,coords,back,back,
      ← UGapRestrict.proj_lt (ord I) (word I (a,x)).val j k,proj_word]
  · intro a x i
    let z (j : Fin s) := p (I.m j).val
    have inj : Function.Injective z := fun _ _ h => I.m.injective (Subtype.ext (p.injective h))
    have mark : univ.image z = C := by
      refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_) ?_
      · intro j _
        obtain ⟨u,hu,h⟩ := mem_image.mp (I.m j).property
        unfold z
        rwa [← h,p.apply_symm_apply]
      rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,sc]
    unfold rk
    refine (congrArg (fun Q : Pool n => (Q.filter (fun v => pos (g (a,x)).val v < pos (g (a,x)).val (e i))).card) mark.symm).trans ?_
    rw [filter_image,card_image_of_injective _ inj]
    apply congrArg card
    refine filter_congr fun j _ => ?_
    have h := crossing I (word I (a,x)) i j
    rw [read_word] at h
    rw [coords,coords,back,show p.symm (z j) = (I.m j).val from p.symm_apply_apply _]
    have ne : pos (word I (a,x)).val (ord I i) ≠ pos (word I (a,x)).val (I.m j).val :=
      fun he => ordinary I i ((pos_inj _ he).symm ▸ (I.m j).property)
    change pos (word I (a,x)).val (ord I i) < pos (word I (a,x)).val (I.m j).val ↔
      pos a i < (x.val j).val at h
    omega
  intro a x y near
  obtain ⟨i,hi⟩ := near
  have zi : p (I.m i).val ∈ C := by
    obtain ⟨z,hz,h⟩ := mem_image.mp (I.m i).property
    rwa [← h,p.apply_symm_apply]
  refine ⟨p (I.m i).val,zi,?_⟩
  intro v hv ne u hu
  obtain ⟨k,hk⟩ := all_m I (mem_image_of_mem p.symm hv)
  have ki : k ≠ i := by
    intro h
    apply ne
    rw [← h,hk,p.apply_symm_apply]
  obtain ⟨j,hj⟩ := all_ord I (outsideC u hu)
  have cut (q : Profile d s) :
      pos (g (a,q)).val u < pos (g (a,q)).val v ↔ pos a j < (q.val k).val := by
    rw [coords,coords,← hj,← hk]
    have h := crossing I (word I (a,q)) j k
    rw [read_word] at h
    exact h
  have cx := cut x
  rw [hi k ki] at cx
  have eq := cx.trans (cut y).symm
  have sep (q : Profile d s) : pos (g (a,q)).val v ≠ pos (g (a,q)).val u :=
    fun h => hu (pos_inj _ h ▸ hv)
  have nx := sep x
  have ny := sep y
  omega
