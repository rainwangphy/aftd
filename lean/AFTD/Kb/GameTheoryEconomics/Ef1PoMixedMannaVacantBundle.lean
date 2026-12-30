import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaTwoQuotaFailures
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowPayer
import AFTD.Kb.GameTheoryEconomics.MixedMannaCutPartition
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfForwardCuts
import AFTD.Kb.GameTheoryEconomics.MixedMannaIncomingSwitch
import AFTD.Kb.GameTheoryEconomics.MixedMannaProtectedPair
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfStageTriangle
import AFTD.Kb.GameTheoryEconomics.MixedMannaNoReverseStages
import AFTD.Kb.GameTheoryEconomics.MixedMannaComplaintPath
import AFTD.Kb.GameTheoryEconomics.MixedMannaQualifiedEndpoint
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfMinimax
import AFTD.Kb.GameTheoryEconomics.MixedMannaMinimaxFrontier
import AFTD.Kb.GameTheoryEconomics.MixedMannaPrescribedAgentMinimax
import AFTD.Kb.GameTheoryEconomics.MixedMannaLastPairedBarrier
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstStepTop
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceThreePairs
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# ef1_po_mixed_manna_vacant_bundle

Topic: fair_division   Node: 5c7968ace40e

Provenance: original. Related work: IN-3423. Partial case of ef1_po_mixed_manna_three_agents, OP-13, arXiv:1807.10684, where Theorem 2 treats two agents. Compare the nonnegative allocation condition of The Surprising Frontier of Fairness and Efficiency for Mixed Manna, Theorem 4. Here there need not be any assignment giving all three agents nonnegative values. See state/campaigns/ef1_po_mixed_manna_three_agents/in3423.md.

Consider any finite number of indivisible items and three agents with arbitrary real additive valuations. Fix one agent i. Suppose that whenever a bundle S is worth at least as much to i as every part of some complete three-way partition, it has nonnegative value to i either already or after deleting a single item of S. In other words every bundle reaching i’s minimax share, the minimum over partitions of the maximum value of a part, passes the EF1 comparison with the empty bundle. No conditions are imposed on the other two agents. Then a complete allocation exists which is both EF1 and Pareto efficient among integral allocations. EF1 allows deleting at most one item in total, from either of the two bundles in each comparison.
-/

namespace MannaVacant
open MannaBoundary MannaSplit MannaLink MannaTrack MannaCascade MannaRays MixedManna Finset
variable {m : ℕ} {v : Profile m} {i j k : Fin 3} {A : Assignment m} {a b c : ℝ}
set_option maxHeartbeats 1300000

def light (w : Fin m → ℝ) :=
  ∀ (D : Assignment m) (S : Finset (Fin m)), (∀ j, (∑ x ∈ allocation_bundle D j, w x) ≤ ∑ x ∈ S, w x) →
    (0 ≤ ∑ x ∈ S, w x) ∨ ∃ x ∈ S, 0 ≤ ∑ y ∈ S.erase x, w y

lemma pool (v : Profile m) (A : Assignment m) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    ∃ D, own v i D = own v i A + value v A i j ∧ own v j D = 0 ∧ own v k D = own v k A := by
  let D := fun x => if A x = j then i else A x
  refine ⟨D,?_,?_,?_⟩
  · simp only [D,own,value,allocation_bundle,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases h : A x = j <;> simp [h,ij.symm]
  · simp only [D,own,value,allocation_bundle,sum_filter]
    apply sum_eq_zero
    intro x _
    by_cases h : A x = j <;> simp [h,ij]
  · simp only [D,own,value,allocation_bundle,sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases h : A x = j <;> simp [h,jk,ki.symm]

lemma noPair (hn : ¬ ∃ W, fair v W ∧ efficient v W)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (f : fails v A i j)
    (g : 0 ≤ own v k A) : own v i A < 0 := by
  by_contra! h
  obtain ⟨D,x,y,z⟩ := pool v A ij jk ki
  have nn : ∀ l, 0 ≤ own v l D := by
    intro l
    rcases MannaGuards.cover i j k l ij jk ki with e|e|e <;> subst l
    · exact (add_nonneg h (h.trans f.1.le)).trans_eq x.symm
    · exact y.ge
    · exact g.trans_eq z.symm
  obtain ⟨B,_,r,p⟩ := ef1_po_mixed_manna_nonnegative v ⟨D,nn⟩
  apply hn
  refine ⟨B,?_,p⟩
  intro s t
  by_cases e : s = t
  · subst t; exact Or.inl le_rfl
  rcases r s t with l|⟨d,w,u⟩
  · exact Or.inl l
  have e' : d ∉ allocation_bundle B s :=
    fun b => e ((mem_filter.mp b).2.symm.trans (mem_filter.mp w).2)
  exact Or.inr ⟨d,mem_union_right _ w,by rwa [erase_eq_of_notMem e']⟩

lemma hneg (hs : MannaCycle.same v) (hn : ¬ ∃ W, fair v W ∧ efficient v W)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (tri : triangle v i j k) :
    H v i j k < 0 := by
  by_contra! h
  have r := h.trans (ht v i j k)
  have y : F v j k i (t v i j k) < 0 := by
    rcases (hf v j k i (t v i j k)).eq_or_lt with e|e
    · obtain ⟨W,f,⟨_,s⟩,_,u⟩ :=
        mixed_manna_two_quota_failures m v hs hn j k i jk ki ij (MannaRays.turn tri)
      exact e.symm.trans_lt ((Hlt s).trans (noPair hn jk ki ij f (h.trans (Hlt u).le)))
    obtain ⟨W,f,u,d⟩ := attained e
    exact d.trans_lt (noPair hn jk ki ij f (r.trans u.le))
  let b := F v j k i (t v i j k)
  let c := F v k i j b
  have lt : t v i j k < F v i j k c := MannaRays.rise hs ij jk ki hn tri
  obtain ⟨W,f,u,d⟩ := attained ((ht v i j k).trans_lt lt)
  obtain ⟨D,di,dj,dk⟩ := pool v W ij jk ki
  have p := lt.trans_eq d
  have pos : 0 < value v W i j := (r.trans_lt p).trans f.1
  exact MannaCascade.block hs ij jk ki hn tri (held ((ht v i j k).trans_lt p))
    (b:=b) (c:=c)
    (fun X E s R z l => (hbase v j k i X E s R z l).trans (hf v j k i _))
    (fun X E s R z l => (hbase v k i j X E s R z l).trans (hf v k i j _))
    (fun X g l => fc v j k i _ X g (p.trans l)) (fc v k i j b)
    (fun X g l => (fc v i j k c X g l).trans_eq d)
    (D:=D) ((lt_add_of_pos_right _ pos).trans_eq di.symm) (y.trans_eq dj.symm)
    (u.trans_eq dk.symm)

noncomputable def Z (v : Profile m) (i j k : Fin 3) :=
  MannaRays.peak v i (fun X => ¬ holds v k j i X ∨ (fails v X i j ∧ 0 ≤ own v k X))

lemma hz (v : Profile m) (i j k : Fin 3) : H v i j k ≤ Z v i j k :=
  below (spec v i _).1 (fun X h => (spec v i _).2.1 X (.inl h))

lemma zc (v : Profile m) (i j k : Fin 3) (A : Assignment m) (f : fails v A i j)
    (l : 0 ≤ own v k A) : own v i A ≤ Z v i j k :=
  (spec v i _).2.1 A (.inr ⟨f,l⟩)

lemma zneg (hs : MannaCycle.same v) (hn : ¬ ∃ W, fair v W ∧ efficient v W)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (tri : triangle v i j k) :
    Z v i j k < 0 := by
  have d := hneg hs hn ij jk ki tri
  unfold Z
  rcases (spec v i (fun X => ¬ holds v k j i X ∨ (fails v X i j ∧ 0 ≤ own v k X))).2.2
      with e|⟨X,h,e⟩
  · exact e.trans_lt (((spec v i _).1 : bot v i ≤ H v i j k).trans_lt d)
  rcases h with h|⟨f,p⟩
  · exact e.trans_lt (((spec v i _).2.1 X h : own v i X ≤ H v i j k).trans_lt d)
  exact e.trans_lt (noPair hn ij jk ki f p)

lemma zle (v : Profile m) (i j k : Fin 3) (l : c < 0) :
    Z v i j k ≤ F v i j k c := by
  refine below (spec v i _).1 ?_
  rintro X (d|⟨f,u⟩)
  · exact (spec v i _).2.1 X (.inl d)
  exact fc v i j k c X f (l.trans_le u)

noncomputable def L (v : Profile m) (i j k : Fin 3) := F v i j k (Z v k i j)

lemma vacant (hs : MannaCycle.same v) (hn : ¬ ∃ W, fair v W ∧ efficient v W)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (tri : triangle v i j k)
    (di : L v i j k < own v i A) (dj : own v j A = 0) (dk : Z v k i j < own v k A)
    (c : ∀ X, fails v X j k → own v i A ≤ own v i X → own v j X < 0) : False := by
  apply hn
  refine MannaTurn.solve hs ij jk ki tri ⟨A,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact held ((hneg hs hn jk ki ij (MannaRays.turn tri)).trans_eq dj.symm)
  · exact fun X g f => (zc v k i j X f (dj.ge.trans g)).trans_lt dk
  · exact held ((hz v k i j).trans_lt dk)
  · exact fun X g f => (fc v i j k _ X f (dk.trans_le g)).trans_lt di
  · exact held ((hf v i j k _).trans_lt di)
  · exact fun X g f => (c X f g).trans_eq dj.symm

lemma lneg (hs : MannaCycle.same v) (hn : ¬ ∃ W, fair v W ∧ efficient v W)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (tri : triangle v i j k) :
    L v i j k < 0 := by
  by_contra! h
  obtain ⟨W,f,u,d⟩ := attained ((hneg hs hn ij jk ki tri).trans_le h :
    H v i j k < F v i j k (Z v k i j))
  obtain ⟨D,di,dj,dk⟩ := pool v W ij jk ki
  have p : 0 < value v W i j := (h.trans d.le).trans_lt f.1
  have a : L v i j k < own v i D := d.trans_lt ((lt_add_of_pos_right _ p).trans_eq di.symm)
  exact vacant hs hn ij jk ki tri a dj (u.trans_eq dk.symm)
    (fun X b l => noPair hn jk ki ij b (h.trans (a.le.trans l)))

lemma ltL (hs : MannaCycle.same v) (hn : ¬ ∃ W, fair v W ∧ efficient v W)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (tri : triangle v i j k) :
    t v i j k < L v i j k := by
  by_contra! low
  have h := zle v i j k (zneg hs hn ki ij jk (MannaRays.turn (MannaRays.turn tri)))
  have q : F v j k i (t v i j k) < 0 :=
    (anti v j k i (h.trans low)).trans_lt (lneg hs hn jk ki ij (MannaRays.turn tri))
  exact (MannaRays.rise hs ij jk ki hn tri).not_ge
    ((anti v i j k (zle v k i j q)).trans low)

lemma badBundle (hs : MannaCycle.same v) (hn : ¬ ∃ W, fair v W ∧ efficient v W)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (tri : triangle v i j k) :
    ∃ W, quota v i W ∧ own v i W < 0 ∧ ∀ x, W x = i → own v i W - v i x < 0 := by
  have lt := ltL hs hn ij jk ki tri
  obtain ⟨W,f,u,d⟩ := attained ((ht v i j k).trans_lt lt :
    H v i j k < F v i j k (Z v k i j))
  have q : value v W i j ≤ 0 := by
    by_contra! high
    obtain ⟨D,di,dj,dk⟩ := pool v W ij jk ki
    have a : L v i j k < own v i D := d.trans_lt ((lt_add_of_pos_right _ high).trans_eq di.symm)
    have h := zle v i j k (zneg hs hn ki ij jk (MannaRays.turn (MannaRays.turn tri)))
    apply vacant hs hn ij jk ki tri a dj (u.trans_eq dk.symm)
    exact fun X g l => (fc v j k i _ X g ((h.trans_lt a).trans_le l)).trans_lt
      (lneg hs hn jk ki ij (MannaRays.turn tri))
  refine ⟨W,(MannaRays.pass (lt.trans_eq d)).1, f.1.trans_le q, fun x l => ?_⟩
  have b := MannaPayer.eraseFail v W i j f x
  simp only [l,if_true,ij,if_false,sub_zero] at b
  exact b.trans_le q

lemma inheritLight (v : Profile m) (i : Fin 3) (h : light (v i)) :
    light (MannaUnify.clip v i) := by
  intro D S p
  let B := S.filter (fun x => MannaUnify.clip v i x ≠ 0)
  have same (T : Finset (Fin m)) :
      (∑ x ∈ T.filter (fun y => MannaUnify.clip v i y ≠ 0), v i x) =
      ∑ x ∈ T, MannaUnify.clip v i x := by
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    unfold MannaUnify.clip
    split
    · by_cases e : v i x = 0 <;> simp [e]
    rcases le_total (v i x) 0 with e|e
    · simp [max_eq_right e]
    rw [max_eq_left e]
    by_cases l : v i x = 0 <;> simp [l]
  have eq : (∑ x ∈ B, v i x) = ∑ x ∈ S, MannaUnify.clip v i x := same S
  have r := h D B (fun j =>
    (sum_le_sum (fun x _ => MannaUnify.clip_point_le v i x)).trans ((p j).trans_eq eq.symm))
  rcases r with r|⟨x,l,q⟩
  · exact .inl (r.trans_eq eq)
  have e : B.erase x = (S.erase x).filter (fun y => MannaUnify.clip v i y ≠ 0) := by
    ext y
    simp [B,and_assoc]
  refine .inr ⟨x,(mem_filter.mp l).1,q.trans_eq ?_⟩
  rw [e]
  exact same (S.erase x)

lemma finish (hs : MannaCycle.same v) (hn : ¬ ∃ W, fair v W ∧ efficient v W)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (tri : triangle v i j k)
    (h : light (v i)) : False := by
  obtain ⟨W,⟨D,q⟩,u,r⟩ := badBundle hs hn ij jk ki tri
  rcases h D (allocation_bundle W i) q with p|⟨x,e,t⟩
  · exact u.not_ge p
  rw [sum_erase_eq_sub e] at t
  exact (r x (mem_filter.mp e).2).not_ge t

end MannaVacant

open MannaBoundary MannaSplit MannaTrack MixedManna MannaVacant

theorem ef1_po_mixed_manna_vacant_bundle (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (i : Fin 3) (h : light (v i)) : ∃ A, fair v A ∧ efficient v A := by
  obtain ⟨j,k,ij,jk,ki⟩ : ∃ j k : Fin 3, i ≠ j ∧ j ≠ k ∧ k ≠ i :=
    (show ∀ u : Fin 3, ∃ j k : Fin 3, u ≠ j ∧ j ≠ k ∧ k ≠ u by decide) i
  let u := MannaUnify.clip v
  suffices e : ∃ A, fair u A ∧ efficient u A by
    obtain ⟨A,f,p⟩ := e
    exact ⟨A,MannaUnify.lower v A f p⟩
  have hs : MannaCycle.same u := MannaUnify.clip_sign v
  obtain ⟨A,a⟩ := MannaTrack.existsMax hs ij jk ki
  by_contra hn
  rcases MannaTrack.alternatives hn ij jk ki a with f|f
  · exact MannaVacant.finish hs hn ij jk ki (MannaTrack.rotate hs hn ij jk ki a f)
      (inheritLight v i h)
  · exact MannaVacant.finish hs hn ki.symm jk.symm ij.symm
      (MannaTrack.rotate hs hn ki.symm jk.symm ij.symm a.swap f) (inheritLight v i h)
