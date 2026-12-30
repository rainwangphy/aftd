import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaVacantBundle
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
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# ef1_po_mixed_manna_five_chores

Topic: fair_division   Node: 8a1c05c2c635

Provenance: original. Related work: IN-3423. Partial case of ef1_po_mixed_manna_three_agents, OP-13, arXiv:1807.10684, where Theorem 2 treats two agents. The earlier ef1_po_mixed_manna_sparse_chores covers at most three universally negative items at this population size. Compare arXiv:2607.10232 §5 on ex-ante and ex-post fairness, and arXiv:2612.15762 §7 on two item types. See state/campaigns/ef1_po_mixed_manna_three_agents/in3423.md.

Consider any finite number of indivisible items and three agents with arbitrary real additive valuations. Assume at most five items are strictly negative for all three agents. There is no restriction on the remaining items, including goods and items with disputed signs. There exists a complete assignment A of the m items to the three agents. For every ordered pair i,j, agent i values her own bundle at least as highly as the bundle of j, either immediately or after erasing a single item chosen from the union of those bundles from whichever bundle contains it. There is no other complete assignment that weakly increases all three agents’ own values and strictly increases at least one. Bundles here are allocation_bundle A i, the set of items assigned by A to i.
-/

namespace MannaPacking
open MannaBoundary MannaSplit MannaLink MannaTrack MannaCascade MannaRays MannaVacant MixedManna Finset
variable {m : ℕ} {v : Profile m} {i j k : Fin 3} {A : Assignment m} {a b c : ℝ}
set_option maxHeartbeats 1800000

lemma bounce (f : ℝ → ℝ) (z : ℝ) (hz : z < 0) (anti : Antitone f)
    (rangeF : ∀ t, z ≤ t → t < 0 → z ≤ f t ∧ f t < 0)
    (s : Finset ℝ) (inside : ∀ t, f t ∈ s) :
    ∃ a, z ≤ a ∧ a < 0 ∧ f (f a) = a ∧ f a ≤ a := by
  classical
  let P := s.filter (fun t => z ≤ t ∧ t < 0 ∧ t ≤ f (f t))
  have mm : Monotone (fun t => f (f t)) := fun _ _ h => anti (anti h)
  have z' := rangeF z le_rfl hz
  have z'' := rangeF (f z) z'.1 z'.2
  obtain ⟨a,ha,best⟩ := exists_max_image P id
    ⟨f (f z),mem_filter.mpr ⟨inside _,z''.1,z''.2,mm z''.1⟩⟩
  obtain ⟨-,az,an,h⟩ := mem_filter.mp ha
  have fa := rangeF a az an
  have ff := rangeF (f a) fa.1 fa.2
  have e : f (f a) = a :=
    le_antisymm (best _ (mem_filter.mpr ⟨inside _,ff.1,ff.2,mm h⟩)) h
  exact ⟨a,az,an,e,best _ (mem_filter.mpr ⟨inside _,fa.1,fa.2,by rw [e]⟩)⟩

def high (v : Profile m) (i j k : Fin 3) (a b : ℝ) :=
  a < 0 ∧ F v j k i a ≤ b ∧ F v i j k (F v k i j b) = a

lemma interval (hs : MannaCycle.same v) (hn : ¬ ∃ W, fair v W ∧ efficient v W)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (tri : triangle v i j k)
    (d : Z v k i j ≤ c) (n : c < 0) : Z v i j k ≤ F v i j k c ∧ F v i j k c < 0 :=
  ⟨zle v i j k n,(anti v i j k d).trans_lt (lneg hs hn ij jk ki tri)⟩

lemma levels (hs : MannaCycle.same v) (hn : ¬ ∃ W, fair v W ∧ efficient v W)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (tri : triangle v i j k) :
    ∃ a b c, high v i j k a b ∧ high v j k i b c ∧ high v k i j c a := by
  classical
  let f := F v i j k
  let g := F v j k i
  let r := F v k i j
  let T := fun x => f (r (g x))
  have af : Antitone f := anti v i j k
  have ag : Antitone g := anti v j k i
  have ar : Antitone r := anti v k i j
  have hi : ∀ {x}, Z v k i j ≤ x → x < 0 → Z v i j k ≤ f x ∧ f x < 0 :=
    fun {_} => interval hs hn ij jk ki tri
  have hj : ∀ {x}, Z v i j k ≤ x → x < 0 → Z v j k i ≤ g x ∧ g x < 0 :=
    fun {_} => interval hs hn jk ki ij (MannaRays.turn tri)
  have hk : ∀ {x}, Z v j k i ≤ x → x < 0 → Z v k i j ≤ r x ∧ r x < 0 :=
    fun {_} => interval hs hn ki ij jk (MannaRays.turn (MannaRays.turn tri))
  have p (x : ℝ) (l : Z v i j k ≤ x) (n : x < 0) : Z v i j k ≤ T x ∧ T x < 0 := by
    have y := hj l n
    have z := hk y.1 y.2
    exact hi z.1 z.2
  let s := insert (bot v i) (univ.image (own v i))
  have ins (x : ℝ) : T x ∈ s := by
    rcases (spec v i (fun A => ¬ holds v k j i A ∨
      (fails v A i j ∧ r (g x) < own v k A))).2.2 with e|⟨A,_,e⟩
    · exact mem_insert.mpr (.inl e)
    exact mem_insert.mpr (.inr (mem_image.mpr ⟨A,mem_univ _,e.symm⟩))
  obtain ⟨a,l,n,e,d⟩ := bounce T _ (zneg hs hn ij jk ki tri)
    (fun _ _ h => af (ar (ag h))) p s ins
  have y := hj l n
  have q := p a l n
  refine ⟨a,g (T a),r (g a),⟨n,ag d,e⟩,⟨(hj q.1 q.2).2,ar (ag d),rfl⟩,
    ⟨(hk y.1 y.2).2,d,rfl⟩⟩

structure Witness (v : Profile m) (i j k : Fin 3) (a b : ℝ) (A : Assignment m) : Prop where
  failed : fails v A i j
  atHigh : own v i A = a
  above : F v k i j b < own v k A
  stop : ∀ D, a < own v i D → b < own v j D → F v k i j b < own v k D → False

lemma present (hs : MannaCycle.same v) (hn : ¬ ∃ W, fair v W ∧ efficient v W)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (tri : triangle v i j k)
    (h : high v i j k a b) : ∃ W, Witness v i j k a b W := by
  obtain ⟨_,d,e⟩ := h
  have r : t v i j k < a := by
    by_contra! no
    have p := (anti v j k i no).trans d
    exact (MannaRays.rise hs ij jk ki hn tri).not_ge
      (((anti v i j k (anti v k i j p)).trans_eq e).trans no)
  have l := (ht v i j k).trans_lt r
  obtain ⟨W,w,u,x⟩ := attained (l.trans_eq e.symm)
  have y := x.symm.trans e
  refine ⟨W,w,y,u,fun D m q g => ?_⟩
  exact MannaCascade.block hs ij jk ki hn tri (held (l.trans_eq y.symm))
    (b:=b) (c:=F v k i j b)
    (fun X E z R f p => ((hbase v j k i X E z R f p).trans (hf v j k i a)).trans d)
    (fun X E z R f p => (hbase v k i j X E z R f p).trans (hf v k i j _))
    (fun X f p => (fc v j k i a X f (y.symm.trans_lt p)).trans d) (fc v k i j b)
    (fun X f p => (fc v i j k _ X f p).trans_eq x) (D:=D)
    (y.trans_lt m) q g

variable {X Y W : Assignment m} {B C D U : Finset (Fin m)}

lemma outside (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (hi : high v i j k a b) (x : Witness v i j k a b X) (w : Witness v k i j c a W) :
    value v X j k ≤ b := by
  obtain ⟨P,f,g,h⟩ := MannaCrest.flip v X i j k ij jk ki x.failed
  by_contra! high
  obtain ⟨R,s,t,u⟩ := MannaCycle.crossing v hs i k j ki.symm jk.symm ij.symm P W f w.failed
  exact w.stop R (w.atHigh.symm.trans_lt t) ((g.trans x.atHigh).symm.trans_lt s)
    ((lt_min ((hi.2.1.trans_lt high).trans_eq h.symm) w.above).trans_le u)

lemma target (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (x : Witness v i j k a b X)
    (S : Finset (Fin m)) (d : ∀ t ∈ S, X t ≠ k)
    (l : (∑ t ∈ S, v i t) < value v X i j) : (∑ t ∈ S, v j t) ≤ b := by
  let A := fun t => if X t = k then k else if t ∈ S then j else i
  have k' : allocation_bundle A k = allocation_bundle X k := by
    ext t
    by_cases e : X t = k <;> by_cases p : t ∈ S <;> simp [A,allocation_bundle,e,p,jk,ki.symm]
  have j' : allocation_bundle A j = S := by
    ext t
    by_cases p : t ∈ S
    · simp [A,allocation_bundle,p,d t p]
    by_cases e : X t = k <;> simp [A,allocation_bundle,e,p,ij,jk.symm]
  have g : value v A i j < value v X i j := by simpa only [value,j'] using l
  have q : value v A i k = value v X i k := by rw [value,k']
  have p : a < own v i A := by
    rw [← x.atHigh]
    unfold own
    linarith only [q,g,MannaGuarantee.total v i j k ij jk ki A,
      MannaGuarantee.total v i j k ij jk ki X]
  have z : F v k i j b < own v k A := by
    simpa only [own,value,k'] using x.above
  have u : own v j A ≤ b := le_of_not_gt (fun h => x.stop A p h z)
  simpa only [own,value,j'] using u

lemma zeroTarget (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (x : Witness v i j k a b X) (bn : b < 0) : value v X i j ≤ 0 := by
  by_contra! p
  exact bn.not_ge (by simpa using target ij jk ki x ∅ (by simp) (by simpa using p))

structure Minimal (v : Profile m) (i : Fin 3) (a : ℝ) (X : Assignment m)
    (B : Finset (Fin m)) : Prop where
  here : ∀ t ∈ B, X t = i
  neg : ∀ t ∈ B, v i t < 0
  small : (∑ t ∈ B, v i t) ≤ a
  proper : ∀ S ⊂ B, a < ∑ t ∈ S, v i t

lemma selectSet (x : Witness v i j k a b X) : ∃ B, Minimal v i a X B := by
  classical
  let P := (allocation_bundle X i).filter (fun t => v i t < 0)
  have p : (∑ t ∈ P, v i t) ≤ a := by
    rw [← x.atHigh]
    simp only [P,own,value,sum_filter]
    apply sum_le_sum
    intro t _
    split
    · exact le_rfl
    next h => exact le_of_not_gt h
  let R := P.powerset.filter (fun S => (∑ t ∈ S, v i t) ≤ a)
  obtain ⟨B,l,h⟩ := exists_min_image R card
    ⟨P,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),p⟩⟩
  obtain ⟨s,u⟩ := mem_filter.mp l
  have q := mem_powerset.mp s
  refine ⟨B,fun t e => (mem_filter.mp (mem_filter.mp (q e)).1).2,
    fun t e => (mem_filter.mp (q e)).2,u,fun S r => ?_⟩
  by_contra! low
  exact (card_lt_card r).not_ge
    (h S (mem_filter.mpr ⟨mem_powerset.mpr (r.1.trans q),low⟩))

lemma dear (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (x : Witness v i j k a b X) (r : Minimal v i a X B) {t} (e : t ∈ B) :
    (∑ y ∈ B.erase t, v j y) ≤ b := by
  apply target ij jk ki x _ (fun z g => fun h => ki (h.symm.trans (r.here z (mem_of_mem_erase g))))
  rw [sum_erase_eq_sub e]
  have l := MannaPayer.eraseFail v X i j x.failed t
  simp only [r.here t e,if_true,ij,if_false,sub_zero] at l
  exact (sub_le_sub (r.small.trans_eq x.atHigh.symm) le_rfl).trans_lt l

lemma member (n : a < 0) (r : Minimal v i a X B) : B.Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  exact n.not_ge (by simpa [h] using r.small)

lemma nosub (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (n : a < 0)
    (x : Witness v i j k a b X) (r : Minimal v i a X B) (s : Minimal v j b Y C) :
    ¬ B ⊆ C := by
  intro z
  obtain ⟨t,e⟩ := member n r
  exact (s.proper _ (Finset.ssubset_of_ssubset_of_subset (erase_ssubset e) z)).not_ge
    (dear ij jk ki x r e)

lemma adjacent (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (n : a < 0)
    (x : Witness v i j k a b X) (r : Minimal v i a X B) (s : Minimal v j b Y C)
    (le : B.card ≤ C.card) : 2 ≤ (B \ C).card := by
  have h := nosub ij jk ki n x r s
  obtain ⟨t,l,p⟩ : ∃ t ∈ B, t ∉ C := by
    by_contra! hz
    exact h (fun _ => hz _)
  have z : ¬ B.erase t ⊆ C := by
    intro d
    have lt : (B.erase t).card < C.card := (card_lt_card (erase_ssubset l)).trans_le le
    exact (s.proper _ ⟨d,fun e => lt.not_ge (card_le_card e)⟩).not_ge (dear ij jk ki x r l)
  obtain ⟨u,q,g⟩ : ∃ u ∈ B.erase t, u ∉ C := by
    by_contra! hz
    exact z (fun _ => hz _)
  exact one_lt_card.mpr ⟨u,mem_sdiff.mpr ⟨mem_of_mem_erase q,g⟩,
    t,mem_sdiff.mpr ⟨l,p⟩,ne_of_mem_erase q⟩

lemma middle (jk : j ≠ k) (y : Witness v j k i b c Y) (s : Minimal v j b Y C)
    {u} (p : u ∈ C) :
    b + b < (∑ t ∈ C, v j t) + value v Y j k := by
  have d := s.proper _ (erase_ssubset p)
  rw [sum_erase_eq_sub p] at d
  have e := MannaPayer.eraseFail v Y j k y.failed u
  simp only [s.here u p,if_true,jk,if_false,sub_zero] at e
  have f : value v Y j j = b := y.atHigh
  linarith only [d,e,f]

lemma complementBound (v : Profile m) (i : Fin 3)
    (B C E : Finset (Fin m)) (bc : Disjoint B C) (ec : Disjoint E C)
    (neg : ∀ t ∈ B, v i t ≤ 0) (rest : ∀ t, v i t < 0 → t ∈ B ∨ t ∈ C ∨ t ∈ E) :
    (∑ t ∈ B, v i t) + (∑ t ∈ C, v i t) + (∑ t ∈ E, v i t) ≤ ∑ t, v i t := by
  have p (S : Finset (Fin m)) : (∑ t ∈ S, v i t) = ∑ t, if t ∈ S then v i t else 0 := by
    rw [← sum_filter]
    simp
  rw [p B,p C,p E,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro t _
  by_cases g : t ∈ C
  · have z : t ∉ B := fun h => disjoint_left.mp bc h g
    have q : t ∉ E := fun h => disjoint_left.mp ec h g
    simp [g,z,q]
  by_cases h : t ∈ B
  · by_cases l : t ∈ E <;> simp [h,g,l,neg t h]
  by_cases l : t ∈ E
  · simp [h,g,l]
  have z : 0 ≤ v i t := le_of_not_gt fun u => by simpa [g,h,l] using rest t u
  simp [h,g,l,z]

lemma pairMiss (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (hi : high v i j k a b) (hk : high v k i j c a)
    (x : Witness v i j k a b X) (y : Witness v j k i b c Y) (w : Witness v k i j c a W)
    (r : Minimal v i a X B) (s : Minimal v j b Y C) (d : Minimal v k c W D)
    (rest : ∀ t, v j t < 0 → t ∈ B ∨ t ∈ C) (cover : D ⊆ B ∪ C) : False := by
  have mv := outside hs ij jk ki hi x w
  have inside : C ⊆ allocation_bundle X k := by
    by_contra q
    let P := (allocation_bundle X k).filter (fun t => v j t < 0)
    have l : P ⊆ C := by
      intro t e
      obtain ⟨aq,z⟩ := mem_filter.mp e
      rcases rest t z with g|g
      · exact (ki ((mem_filter.mp aq).2.symm.trans (r.here t g))).elim
      exact g
    have p : (∑ t ∈ P, v j t) ≤ value v X j k := by
      simp only [P,value,sum_filter]
      apply sum_le_sum
      intro t _
      split
      · exact le_rfl
      next e => exact le_of_not_gt e
    exact (s.proper P ⟨l,fun f => q (f.trans (filter_subset _ _))⟩).not_ge (p.trans mv)
  have bc : Disjoint B C := disjoint_left.mpr fun t g l =>
    ki ((mem_filter.mp (inside l)).2.symm.trans (r.here t g))
  obtain ⟨u,ud,uc⟩ : ∃ u ∈ D, u ∈ C := by
    by_contra! no
    exact nosub ki ij jk hk.1 w d r (fun t e => (mem_union.mp (cover e)).resolve_right (no t e))
  have cu : c < v k u := by
    have l := MannaPayer.eraseFail v W k i w.failed u
    simp only [d.here u ud,if_true,ki,if_false,sub_zero] at l
    have g := zeroTarget ki ij jk w hi.1
    have f : value v W k k = c := w.atHigh
    linarith only [g,f,l]
  have pu : value v Y j k ≤ v j u := by
    by_contra! z
    have l := target jk ki ij y {u}
      (fun t ht => by
        have e := mem_singleton.mp ht
        subst t
        exact fun e => ij (e.symm.trans (s.here u uc))) (by simpa using z)
    exact cu.not_ge (by simpa using l)
  have ng := pu.trans_lt (s.neg u uc)
  obtain ⟨t,ty,tb⟩ : ∃ t ∈ allocation_bundle Y k, t ∈ B := by
    by_contra! no
    apply ng.not_ge
    apply sum_nonneg
    intro t tq
    apply le_of_not_gt
    intro l
    exact jk ((s.here t ((rest t l).resolve_left (no t tq))).symm.trans (mem_filter.mp tq).2)
  have cost (z) (e : z ∈ B.erase t) : v j z ≤ 0 := by
    obtain ⟨σ,g⟩ := hs
    have f := r.neg z (mem_of_mem_erase e)
    cases l : σ z
    · simpa [l] using g j z
    exact (f.not_ge (by simpa [l] using g i z)).elim
  have ec : Disjoint (allocation_bundle Y k) C := disjoint_left.mpr fun z ze zc =>
    jk ((s.here z zc).symm.trans (mem_filter.mp ze).2)
  have q := complementBound v j (B.erase t) C (allocation_bundle Y k)
    (Disjoint.mono_left (erase_subset _ _) bc) ec cost (by
      intro z zf
      rcases rest z zf with e|e
      · by_cases p : z = t
        · subst z; exact .inr (.inr ty)
        exact .inl (mem_erase.mpr ⟨p,e⟩)
      exact .inr (.inl e))
  let R := fun z => if X z = k then k else if z ∈ B.erase t then i else j
  have rk : allocation_bundle R k = allocation_bundle X k := by
    ext z
    by_cases e : X z = k <;> by_cases p : z ∈ B.erase t <;> simp [-Finset.mem_erase,R,allocation_bundle,e,p,jk,ki.symm]
  have ri : allocation_bundle R i = B.erase t := by
    ext z
    by_cases p : z ∈ B.erase t
    · simp [-Finset.mem_erase,R,allocation_bundle,p,r.here z (mem_of_mem_erase p),ki.symm]
    by_cases e : X z = k <;> simp [-Finset.mem_erase,R,allocation_bundle,e,p,ij.symm,ki]
  apply x.stop R
  · simpa only [own,value,ri] using r.proper _ (erase_ssubset tb)
  · have tt := MannaGuarantee.total v j k i jk ki ij R
    have e := middle jk y s uc
    simp only [own,value,rk,ri] at tt e mv ⊢
    linarith only [tt,e,mv,q]
  · simpa only [own,value,rk] using x.above

lemma four (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (hi : high v i j k a b) (hk : high v k i j c a)
    (x : Witness v i j k a b X) (y : Witness v j k i b c Y) (w : Witness v k i j c a W)
    (r : Minimal v i a X B) (s : Minimal v j b Y C) (d : Minimal v k c W D)
    (n : U.card ≤ 5) (all : ∀ i t, v i t < 0 → t ∈ U) :
    (B ∪ C).card ≤ 4 := by
  have p : B ∪ C ⊂ U := by
    refine ⟨union_subset (fun z e => all i z (r.neg z e)) (fun z e => all j z (s.neg z e)),?_⟩
    intro l
    exact pairMiss hs ij jk ki hi hk x y w r s d (fun z e => mem_union.mp (l (all j z e)))
      (fun z e => l (all k z (d.neg z e)))
  exact Nat.le_of_lt_succ ((card_lt_card p).trans_le n)

lemma count (u : B ⊆ U) (v : C ⊆ U) (w : D ⊆ U) (n : U.card ≤ 5)
    (bc : (B ∪ C).card ≤ 4) (cd : (C ∪ D).card ≤ 4) (db : (D ∪ B).card ≤ 4)
    (p : B.card ≤ C.card → 2 ≤ (B \ C).card)
    (q : C.card ≤ D.card → 2 ≤ (C \ D).card)
    (r : D.card ≤ B.card → 2 ≤ (D \ B).card) : False := by
  have f := card_sdiff_add_card B C
  have g := card_sdiff_add_card C D
  have h := card_sdiff_add_card D B
  have f' := card_sdiff_add_card_inter B C
  have g' := card_sdiff_add_card_inter C D
  have h' := card_sdiff_add_card_inter D B
  have l : B.card = 2 ∧ C.card = 2 ∧ D.card = 2 := by
    have ub : B.card ≤ 2 := by omega
    have uc : C.card ≤ 2 := by omega
    have ud : D.card ≤ 2 := by omega
    omega
  have e : Disjoint B C := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have a : Disjoint C D := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have b : Disjoint D B := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have m := card_le_card (union_subset (union_subset u v) w)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨b.symm,a⟩),card_union_of_disjoint e] at m
  omega

lemma cannot (hs : MannaCycle.same v) (hn : ¬ ∃ W, fair v W ∧ efficient v W)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (tri : triangle v i j k)
    (n : U.card ≤ 5) (all : ∀ i t, v i t < 0 → t ∈ U) : False := by
  obtain ⟨a,b,c,l,p,q⟩ := levels hs hn ij jk ki tri
  obtain ⟨X,x⟩ := present hs hn ij jk ki tri l
  obtain ⟨Y,y⟩ := present hs hn jk ki ij (MannaRays.turn tri) p
  obtain ⟨W,w⟩ := present hs hn ki ij jk (MannaRays.turn (MannaRays.turn tri)) q
  obtain ⟨B,r⟩ := selectSet x
  obtain ⟨C,s⟩ := selectSet y
  obtain ⟨D,d⟩ := selectSet w
  exact count (B:=B) (C:=C) (D:=D)
    (fun z e => all i z (r.neg z e)) (fun z e => all j z (s.neg z e))
    (fun z e => all k z (d.neg z e)) n
    (four hs ij jk ki l q x y w r s d n all)
    (four hs jk ki ij p l y w x s d r n all)
    (four hs ki ij jk q p w x y d r s n all)
    (adjacent ij jk ki l.1 x r s) (adjacent jk ki ij p.1 y s d)
    (adjacent ki ij jk q.1 w d r)

def neutral (v : Profile m) (z : Fin m) := (∀ i, v i z ≤ 0) ∧ ∃ i, v i z = 0

open Classical in
noncomputable def cleaned (v : Profile m) : Profile m :=
  fun i z => if neutral v z then 0 else v i z

lemma restore (v : Profile m) (A : Assignment m) (hf : fair (cleaned v) A)
    (hp : efficient (cleaned v) A) : ∃ R, fair v R ∧ efficient v R := by
  classical
  have choose (z : Fin m) : ∃ i, (neutral v z → v i z = 0) ∧ (¬ neutral v z → i = A z) := by
    by_cases h : neutral v z
    · obtain ⟨s,e⟩ := h.2
      exact ⟨s,fun _ => e,fun l => (l h).elim⟩
    exact ⟨A z,fun l => (h l).elim,fun _ => rfl⟩
  choose R r using choose
  have bigger (i : Fin 3) (z : Fin m) : v i z ≤ cleaned v i z := by
    unfold cleaned
    split
    next h => exact h.1 i
    exact le_rfl
  have same (i j : Fin 3) (z : Fin m) :
      (if R z = j then cleaned v i z else 0) = if A z = j then cleaned v i z else 0 := by
    by_cases e : neutral v z
    · simp [cleaned,e]
    rw [(r z).2 e]
  have here (i : Fin 3) (z : Fin m) (e : R z = i) : v i z = cleaned v i z := by
    subst i
    unfold cleaned
    split
    next h => exact (r z).1 h
    exact rfl
  have eq (i j : Fin 3) : value (cleaned v) R i j = value (cleaned v) A i j := by
    simp only [value,allocation_bundle,sum_filter,same]
  have ownEq (i : Fin 3) : value v R i i = value (cleaned v) A i i := by
    rw [← eq]
    exact sum_congr rfl (fun z h => here i z (mem_filter.mp h).2)
  have bound (i j : Fin 3) : value v R i j ≤ value (cleaned v) A i j := by
    rw [← eq]
    exact sum_le_sum fun z _ => bigger i z
  refine ⟨R,?_,?_⟩
  · intro i j
    by_contra! bad
    have f : fails v R i j := bad
    rcases hf i j with p|⟨z,_,p⟩
    · exact f.1.not_ge ((bound i j).trans (p.trans_eq (ownEq i).symm))
    have e (l : Fin 3) :
        (∑ t ∈ (allocation_bundle R l).erase z, cleaned v i t) =
          ∑ t ∈ (allocation_bundle A l).erase z, cleaned v i t := by
      rw [erase_value,erase_value,eq,same]
    have d := MannaPayer.eraseFail v R i j f z
    rw [← erase_value,← erase_value] at d
    rw [← e,← e] at p
    have a : (∑ t ∈ (allocation_bundle R i).erase z, v i t) =
        ∑ t ∈ (allocation_bundle R i).erase z, cleaned v i t :=
      sum_congr rfl (fun t g => here i t (mem_filter.mp (mem_of_mem_erase g)).2)
    exact d.not_ge (((sum_le_sum fun t _ => bigger i t).trans p).trans_eq a.symm)
  · rintro ⟨P,p,i,g⟩
    exact hp ⟨P,fun j => (ownEq j).symm.trans_le
      ((p j).trans (sum_le_sum fun t _ => bigger j t)),i,
      (ownEq i).symm.trans_lt (g.trans_le (sum_le_sum fun t _ => bigger i t))⟩

end MannaPacking

open MannaBoundary MannaSplit MannaTrack MannaPacking MixedManna Finset

theorem ef1_po_mixed_manna_five_chores (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (n : (univ.filter (fun z => ∀ i, v i z < 0)).card ≤ 5) :
    ∃ A : Fin m → Fin 3,
      (∀ i j : Fin 3, (∑ t ∈ allocation_bundle A j, v i t) ≤ (∑ t ∈ allocation_bundle A i, v i t) ∨
        ∃ x ∈ allocation_bundle A i ∪ allocation_bundle A j,
          (∑ t ∈ (allocation_bundle A j).erase x, v i t) ≤
            ∑ t ∈ (allocation_bundle A i).erase x, v i t) ∧
      ¬ ∃ B : Fin m → Fin 3, (∀ i, (∑ t ∈ allocation_bundle A i, v i t) ≤
        ∑ t ∈ allocation_bundle B i, v i t) ∧
        ∃ i, (∑ t ∈ allocation_bundle A i, v i t) < ∑ t ∈ allocation_bundle B i, v i t := by
  change ∃ A, fair v A ∧ efficient v A
  classical
  let u := MannaUnify.clip (cleaned v)
  have small : ∀ i z, u i z < 0 → z ∈ univ.filter (fun z => ∀ j, v j z < 0) := by
    intro i z h
    have e := (MannaUnify.clip_point_le (cleaned v) i z).trans_lt h
    have a : ∀ j, cleaned v j z ≤ 0 := by
      by_contra b
      simp only [u,MannaUnify.clip,if_neg b] at h
      exact h.not_ge (le_max_right _ _)
    have p : ¬ neutral v z := by
      intro q
      simp [cleaned,q] at e
    have q (j : Fin 3) : v j z ≤ 0 := by simpa [cleaned,p] using a j
    exact mem_filter.mpr ⟨mem_univ _,fun j => (q j).lt_of_ne (fun l => p ⟨q,j,l⟩)⟩
  suffices e : ∃ A, fair u A ∧ efficient u A by
    obtain ⟨A,f,p⟩ := e
    obtain ⟨g,q⟩ := MannaUnify.lower (cleaned v) A f p
    exact restore v A g q
  have hs : MannaCycle.same u := MannaUnify.clip_sign (cleaned v)
  obtain ⟨A,x⟩ := MannaTrack.existsMax (i:=0) (j:=1) (k:=2) hs (by decide) (by decide) (by decide)
  by_contra hn
  rcases MannaTrack.alternatives hn (by decide) (by decide) (by decide) x with f|f
  · exact cannot hs hn (by decide) (by decide) (by decide)
      (MannaTrack.rotate hs hn (by decide) (by decide) (by decide) x f) n small
  · exact cannot hs hn (by decide) (by decide) (by decide)
      (MannaTrack.rotate hs hn (by decide) (by decide) (by decide) x.swap f) n small
