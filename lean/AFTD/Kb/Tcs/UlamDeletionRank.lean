import AFTD.Prelude
import AFTD.Kb.Tcs.UlamEndRank
import AFTD.Kb.Tcs.UlamAnchorGapCoupling
import AFTD.Kb.Tcs.UlamCompleteOrderMeet
import AFTD.Kb.Tcs.UlamRankCriterion
import AFTD.Kb.Tcs.UlamGapCap
import AFTD.Kb.Tcs.UlamGapTotal
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLayoutRigidity
import AFTD.Kb.Tcs.UlamThreeTwoOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_deletion_rank

Topic: combinatorics   Node: d2dd5bc14594

Provenance: original. Related work: OP-4544, IN-4064. Conjecture 1 of arXiv:2403.02276 for common length three and Section 6 of arXiv:2612.40620. Auxiliary step toward ulam_three_anticode. See state/campaigns/ulam_three_anticode/directed-deletions.md. The auxiliary statement is not asserted by those papers.

Let n≥3, x and y distinct labels and F a family of permutations of the n labels with UBound.Anti F (n−3). For each of x,y, assume that deleting this label from F gives at least one orientation of every reversal pair on the remaining labels. For each i≠x, whenever two members of F induce opposite orders off x,i, require x before i in the first. Likewise for each i≠y require i before y when two members induce opposite orders off y,i. Then 3(n+1)|F| plus twice the sum of pos w x over F is at most 2(n+1) times n descending n−3 plus twice the sum of pos w y over F. Moreover if |F| is at least n descending n−3 there are Q of size n−3 and z a permutation with F exactly UBound.cylinder z Q.
-/

set_option maxHeartbeats 800000
namespace UDeletionSide
open Finset UBound
variable {n : ℕ} {p q a b c : Word n} {S T : Pool n} {F G : Fam n} {x i : Fin n} {left : Bool}

def Opp (a b : Word n) (S : Pool n) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, pos a u < pos a v ↔ pos b v < pos b u

def Leads (left : Bool) (a : Word n) (x i : Fin n) : Prop :=
  if left then pos a x < pos a i else pos a i < pos a x

def Covers (F : Fam n) (x : Fin n) : Prop :=
  ∀ p : Word n, ∃ a ∈ F, Same p a (univ.erase x) ∨ Opp p a (univ.erase x)

def Directs (F : Fam n) (x : Fin n) (left : Bool) : Prop :=
  ∀ i, i ≠ x → ∀ a ∈ F, ∀ b ∈ F, Opp a b ((univ.erase x).erase i) → Leads left a x i

private lemma Opp.flip (h : Opp a b S) : Opp b a S :=
  fun u hu v hv => (h v hv u hu).symm

private lemma opp_iff (h : ∀ u ∈ S, ∀ v ∈ S, pos a u < pos a v → pos b v < pos b u) :
    Opp a b S := by
  intro u hu v hv
  refine ⟨h u hu v hv,fun e => ?_⟩
  have ne : pos a u ≠ pos a v := fun z => e.ne (congrArg (pos b) (pos_inj a z).symm)
  exact lt_of_le_of_ne (le_of_not_gt fun z => lt_asymm e (h v hv u hu z)) ne

private lemma small (s : Same a b T) (o : Opp a b S) : (T ∩ S).card ≤ 1 := by
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨ut,us⟩ := mem_inter.mp hu
  obtain ⟨vt,vs⟩ := mem_inter.mp hv
  rcases lt_trichotomy (pos a u) (pos a v) with e|e|e
  · exact (lt_asymm ((s u ut v vt).mp e) ((o u us v vs).mp e)).elim
  · exact pos_inj a e
  exact (lt_asymm ((s v vt u ut).mp e) ((o v vs u us).mp e)).elim

private lemma short (o : Opp a b S) (r : Opp a b (univ \ S)) :
    ulam_lcs n a b ≤ 2 := by
  obtain ⟨D,_,d,e⟩ := deletion a b univ
  have u := small e o
  have v := small e r
  have sub : (univ \ D) \ S ⊆ (univ \ D) ∩ (univ \ S) := by
    intro i hi
    simp only [mem_sdiff,mem_inter,mem_univ,true_and] at *
    exact hi
  have h := card_sdiff_add_card_inter (univ \ D) S
  have z := (card_le_card sub).trans v
  have t := card_sdiff_of_subset (subset_univ D)
  rw [card_univ,Fintype.card_fin] at t
  rw [dist_univ] at d
  have top : ulam_lcs n a b ≤ n := by
    unfold ulam_lcs
    exact Finset.sup_le fun s _ => by simpa using (card_le_univ s)
  omega

-- If a witness violates the prescribed direction at i, then the entire
-- insertion line for i has the same sign in the projection off x.
private lemma move (cov : Covers F x) (dir : Directs F x left) (f : a ∈ F)
    (ix : i ≠ x) (bad : ¬ Leads left a x i)
    (s : Same c a ((univ.erase x).erase i)) :
    ∃ b ∈ F, Same c b (univ.erase x) := by
  obtain ⟨b,hb,t|t⟩ := cov c
  · exact ⟨b,hb,t⟩
  exfalso
  apply bad
  apply dir i ix a f b hb
  intro u hu v hv
  exact (s u hu v hv).symm.trans (t u (mem_of_mem_erase hu) v (mem_of_mem_erase hv))

-- A and its complement are the two reversed lists. Only x itself may
-- currently be misplaced in a. Shrink its list before testing again.
private lemma shrink {a : Word n} (cov : Covers F x) (dir : Directs F x left) (f : a ∈ F)
    (compat : ∀ b ∈ F, 3 ≤ ulam_lcs n b q)
    (A : Pool n) (xa : x ∈ A)
    (rev : Opp a q (A.erase x)) (rest : Opp a q (univ \ A))
    (last : ∀ i ∈ A, i ≠ x → Leads left q i x) : False := by
  by_cases good : ∀ i ∈ A, i ≠ x → Leads left a x i
  · have all : Opp a q A := by
      intro u hu v hv
      by_cases ux : u = x
      · subst u
        by_cases vx : v = x
        · subst v; simp
        have l := good v hv vx
        have r := last v hv vx
        cases left <;> simp [Leads] at l r <;> omega
      by_cases vx : v = x
      · subst v
        have l := good u hu ux
        have r := last u hu ux
        cases left <;> simp [Leads] at l r <;> omega
      exact rev u (mem_erase.mpr ⟨ux,hu⟩) v (mem_erase.mpr ⟨vx,hv⟩)
    exact (show ¬ 3 ≤ 2 by decide) ((compat a f).trans (short all rest))
  push Not at good
  obtain ⟨i,ia,ix,wrong⟩ := good
  let B := univ \ A.erase i
  let T := (univ.erase x).erase i
  have sub : B ∩ T ⊆ univ \ A := by
    intro j hj
    simp only [B,T,mem_inter,mem_sdiff,mem_erase,mem_univ,true_and,and_true] at hj ⊢
    exact fun ja => hj.1 ⟨hj.2.1,ja⟩
  have ok : Opp q a (B ∩ T) := fun u hu v hv => rest.flip u (sub hu) v (sub hv)
  obtain ⟨c,ca,cq⟩ := UForced.extend_reverse ok
  obtain ⟨b,hb,bc⟩ := move cov dir f ix wrong ca
  have bt : Same a b T := ca.symm.trans (bc.mono (erase_subset _ _))
  have bx : B ⊆ univ.erase x := by
    intro j hj
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    exact (mem_sdiff.mp hj).2 (mem_erase.mpr ⟨ix.symm,xa⟩)
  have lt : (A.erase i).card < A.card := card_erase_lt_of_mem ia
  refine shrink cov dir hb compat (A.erase i) (mem_erase.mpr ⟨ix.symm,xa⟩) ?_ ?_
    (fun j hj => last j (mem_of_mem_erase hj))
  · have sb : (A.erase i).erase x ⊆ T := by
      intro u hu
      simp only [T,mem_erase,mem_univ,and_true] at hu ⊢
      exact ⟨hu.2.1, hu.1⟩
    have sa : (A.erase i).erase x ⊆ A.erase x := erase_subset_erase _ (erase_subset _ _)
    exact fun u hu v hv => (bt u (sb hu) v (sb hv)).symm.trans (rev u (sa hu) v (sa hv))
  · have r : Opp q c B := opp_iff cq
    exact fun u hu v hv => (bc u (bx hu) v (bx hv)).symm.trans (r.flip u hu v hv)
termination_by A.card

lemma shift (cov : Covers F x) (dir : Directs F x left) (f : a ∈ F)
    (compat : ∀ b ∈ F, 3 ≤ ulam_lcs n b q)
    (e : Same p a (univ.erase x)) (front : ∀ i, i ≠ x → Leads left p x i) :
    3 ≤ ulam_lcs n p q := by
  by_contra! h
  obtain ⟨r,bound,op⟩ := UGap.ranks p q (show ulam_lcs n p q ≤ 2 by omega)
  let A := univ.filter fun j => r j = r x
  have inA (i) : i ∈ A ↔ r i = r x := by simp [A]
  have oo (S : Pool n) (mono : ∀ u ∈ S, ∀ v ∈ S, r u = r v) : Opp p q S :=
    opp_iff (fun u hu v hv => op u v (mono u hu v hv))
  have rev : Opp p q A := oo A (fun u hu v hv => ((inA _).mp hu).trans ((inA _).mp hv).symm)
  have rest : Opp p q (univ \ A) := by
    apply oo
    intro u hu v hv
    have pu := mt (inA u).mpr (mem_sdiff.mp hu).2
    have pv := mt (inA v).mpr (mem_sdiff.mp hv).2
    have := bound x
    have := bound u
    have := bound v
    omega
  have xa := (inA x).mpr rfl
  apply shrink cov dir f compat A xa
  · have ea := e.mono (show A.erase x ⊆ univ.erase x from erase_subset_erase _ (subset_univ _))
    exact fun u hu v hv => (ea u hu v hv).symm.trans (rev u (mem_of_mem_erase hu) v (mem_of_mem_erase hv))
  · have sub : univ \ A ⊆ univ.erase x := by
      intro i hi
      exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hi).2 (e.symm ▸ xa),mem_univ _⟩
    exact fun u hu v hv => (e u (sub hu) v (sub hv)).symm.trans (rest u hu v hv)
  · intro i hi ix
    have t := front i ix
    cases left
    · exact (rev i hi x xa).mp t
    · exact (rev x xa i hi).mp t

end UDeletionSide
namespace UDeletionSide
open Finset UBound UStar ULay URankEnds
open scoped List
variable {n : ℕ} {F G : Fam n} {x y : Fin n} {left : Bool}

def Added (F : Fam n) (x : Fin n) (left : Bool) (p : Word n) : Prop :=
  (∀ i, i ≠ x → Leads left p x i) ∧ ∃ a ∈ F, Same p a (univ.erase x)

private lemma exchange (hn : 3 ≤ n) {p q : Word n} (h : 3 ≤ ulam_lcs n p q) :
    3 ≤ ulam_lcs n q p := by
  have d := UBound.dist_symm p q univ
  rw [dist_univ,dist_univ] at d
  omega

private lemma compatible (hn : 3 ≤ n) (ha : Anti F (n-3))
    (cx : Covers F x) (dx : Directs F x true)
    (cy : Covers F y) (dy : Directs F y false) :
    ∃ G : Fam n, F ⊆ G ∧ Anti G (n-3) ∧
      (∀ p, Added F x true p → p ∈ G) ∧ (∀ p, Added F y false p → p ∈ G) := by
  classical
  let G : Fam n := univ.filter (fun p => p ∈ F ∨ Added F x true p ∨ Added F y false p)
  have inG (p : Word n) : p ∈ G ↔ p ∈ F ∨ Added F x true p ∨ Added F y false p := by simp [G]
  have extend (p : Word n) (hp : p ∈ G) (q : Word n)
      (co : ∀ a ∈ F, 3 ≤ ulam_lcs n a q) : 3 ≤ ulam_lcs n p q := by
    rcases (inG p).mp hp with h|⟨l,a,f,e⟩|⟨l,a,f,e⟩
    · exact co p h
    · exact shift cx dx f co e l
    · exact shift cy dy f co e l
  refine ⟨G,fun p hp => (inG p).mpr (.inl hp),?_,
    fun p h => (inG p).mpr (.inr (.inl h)),fun p h => (inG p).mpr (.inr (.inr h))⟩
  intro p hp q hq
  rw [Nat.sub_sub_self hn]
  refine extend _ hp q (fun a fa => exchange hn (extend _ hq a ?_))
  intro b fb
  simpa only [Nat.sub_sub_self hn] using ha b fb a fa

-- Read both signs of a deletion from the two list orders.
private lemma pairs (p : Word n) :
    (line p).Pairwise (fun i j => pos p i < pos p j) := by
  rw [line, ← List.ofFn_eq_map, List.pairwise_ofFn]
  intro i j h
  simpa only [pos, Equiv.symm_apply_apply] using (Fin.lt_def.mp h)

private lemma test (cov : Covers F x) (emb : ∀ p, Added F x left p → p ∈ G)
    (U : Row n) (p q : Word n) (s : U <+ line p) (t : U.reverse <+ line q)
    (m : ∀ i, i ≠ x → i ∈ U)
    (l : ∀ i, i ≠ x → Leads left p x i)
    (r : ∀ i, i ≠ x → Leads left q x i) : p ∈ G ∨ q ∈ G := by
  obtain ⟨a,f,h|h⟩ := cov p
  · exact .inl (emb p ⟨l,a,f,h⟩)
  apply Or.inr
  refine emb q ⟨r,a,f,?_⟩
  have ps := (pairs p).sublist s
  have qs := List.pairwise_reverse.mp ((pairs q).sublist t)
  intro i hi j hj
  rw [← h j hj i hi]
  obtain ⟨u,rfl⟩ := List.mem_iff_get.mp (m i (mem_erase.mp hi).1)
  obtain ⟨v,rfl⟩ := List.mem_iff_get.mp (m j (mem_erase.mp hj).1)
  rcases lt_trichotomy u v with e|e|e
  · exact iff_of_false (qs.rel_get_of_lt e).asymm (ps.rel_get_of_lt e).asymm
  · subst v; simp
  exact iff_of_true (qs.rel_get_of_lt e) (ps.rel_get_of_lt e)

private lemma ends (cx : Covers F x) (cy : Covers F y)
    (hx : ∀ p, Added F x true p → p ∈ G) (hy : ∀ p, Added F y false p → p ∈ G) :
    Ends G x y := by
  constructor
  · intro U nU
    have m (i) (ix : i ≠ x) : i ∈ U := by
      have e := nU.symm.subset (List.mem_finRange i)
      exact (List.mem_cons.mp e).resolve_left ix
    obtain ⟨p,hp⟩ := line_surj nU
    obtain ⟨q,hq⟩ := line_surj (((List.reverse_perm U).cons x).trans nU)
    have a := pairs p
    have b := pairs q
    rw [hp] at a
    rw [hq] at b
    rcases test cx hx U p q (by rw [hp]; exact List.sublist_cons_self _ _)
        (by rw [hq]; exact List.sublist_cons_self _ _) m
        (fun i ix => (List.pairwise_cons.mp a).1 i (m i ix))
        (fun i ix => (List.pairwise_cons.mp b).1 i (List.mem_reverse.mpr (m i ix))) with k|k
    · exact .inl ⟨_,k,hp⟩
    exact .inr ⟨_,k,hq⟩
  · intro U nU
    have m (i) (iy : i ≠ y) : i ∈ U := by
      have e := nU.symm.subset (List.mem_finRange i)
      exact (List.mem_append.mp e).resolve_right (fun h => iy (List.mem_singleton.mp h))
    obtain ⟨p,hp⟩ := line_surj nU
    obtain ⟨q,hq⟩ := line_surj (((List.reverse_perm U).append_right [y]).trans nU)
    have a := pairs p
    have b := pairs q
    rw [hp] at a
    rw [hq] at b
    rcases test cy hy U p q (by rw [hp]; exact List.sublist_append_left _ _)
        (by rw [hq]; exact List.sublist_append_left _ _) m
        (fun i iy => (List.pairwise_append.mp a).2.2 i (m i iy) y (by simp))
        (fun i iy => (List.pairwise_append.mp b).2.2 i (List.mem_reverse.mpr (m i iy)) y (by simp))
        with k|k
    · exact .inl ⟨_,k,hp⟩
    exact .inr ⟨_,k,hq⟩

lemma rank (hn : 3 ≤ n) (xy : x ≠ y) (ha : Anti F (n-3))
    (cx : Covers F x) (dx : Directs F x true)
    (cy : Covers F y) (dy : Directs F y false) :
    2*(n+1)*F.card + 2*(∑ w ∈ F, pos w x) ≤
      (n+1)*n.descFactorial (n-3) + 2*(∑ w ∈ F, pos w y) := by
  obtain ⟨G,sub,hg,front,rear⟩ := compatible hn ha cx dx cy dy
  have h := ulam_end_rank hn xy G hg (ends cx cy front rear)
  let cost (w : Word n) := n+1 + pos w x - pos w y
  have eq (H : Fam n) : (∑ w ∈ H, cost w) + ∑ w ∈ H, pos w y =
      (n+1) * H.card + ∑ w ∈ H, pos w x := by
    rw [← sum_add_distrib]
    have e (w : Word n) : cost w + pos w y = n+1 + pos w x := by
      have t : pos w y < n := (w.symm y).isLt
      unfold cost
      omega
    simp only [e, sum_add_distrib, sum_const, smul_eq_mul]
    ring
  have le : (∑ w ∈ F, cost w) ≤ ∑ w ∈ G, cost w := sum_le_sum_of_subset sub
  nlinarith only [eq F,eq G,h,le]

end UDeletionSide

open UDeletionSide Finset UBound

theorem ulam_deletion_rank {n : ℕ} (hn : 3 ≤ n) {x y : Fin n} (xy : x ≠ y)
    (F : Fam n) (ha : Anti F (n-3))
    (cx : Covers F x) (dx : Directs F x true)
    (cy : Covers F y) (dy : Directs F y false) :
    3*(n+1)*F.card + 2*(∑ w ∈ F, pos w x) ≤
      2*(n+1)*n.descFactorial (n-3) + 2*(∑ w ∈ F, pos w y) ∧
    (n.descFactorial (n-3) ≤ F.card →
      ∃ (Q : Pool n) (z : Word n), Q.card=n-3 ∧ F=cylinder z Q) := by
  have h := UDeletionSide.rank hn xy ha cx dx cy dy
  have u := (ulam_gap_cap (x:=x) (y:=y) hn F ha).1
  rw [ulam_gap_total hn xy] at u
  have cost : (∑ w ∈ F, pos w y) ≤ (∑ w ∈ F, pos w x) + ∑ w ∈ F, (pos w y - pos w x) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun w _ => by omega
  suffices r : 3*(n+1)*F.card + 2*(∑ w ∈ F, pos w x) ≤
      2*(n+1)*n.descFactorial (n-3) + 2*(∑ w ∈ F, pos w y) from
    ⟨r,fun big => ulam_rank_criterion hn F ha big ⟨x,y,xy,r⟩⟩
  nlinarith only [h,u,cost]
