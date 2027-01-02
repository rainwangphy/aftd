import AFTD.Prelude
import AFTD.Kb.Tcs.UlamLayoutRigidity
import AFTD.Kb.Tcs.UlamThreeTwoOrders
import AFTD.Kb.Tcs.UlamCrossExtensionDeficit
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_single_contraction

Topic: combinatorics   Node: 793f76d682e7

Provenance: original. Related work: IN-3974, OP-4544. Conditional form of the case of common length three in Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_three_anticode/single-trace.md. The hypothesis tests a cylinder only on the alphabet obtained by merging two other adjacent labels. Experiments 102556, 102559, 102564 and 102634 supplied the finite certificates. Uses the two-list proof of ulam_three_two_orders and the slice estimate ulam_cross_extension_deficit.

Let n be a natural number at least five, let F be a family of permutations of n labels satisfying UBound.Anti F (n-3), and let e be an embedding from Fin 5 to Fin n. Assume UOne.cover F e. This says that for every permutation with e(3), e(4) adjacent in that order and with e(0), e(1), e(2) occurring in that order, at least one of that permutation and the one exchanging the adjacent pair belongs to F. Put T equal to n.descFactorial (n-3), the number n!/6. Then eight times F.card plus the number of members w for which [e(0),e(1),e(2)] is not a List.Sublist of UStar.line w is at most eight times T. In addition, if T is at most F.card then there exists some permutation a of the n labels with F equal to UBound.cylinder a on the free set of all labels other than e(0),e(1),e(2). This second conclusion asserts the existence of a defining relative order on these three labels. The permutation a is existentially quantified with no further constraint.
-/

namespace UOne
open UBound ULay UStar Finset
open scoped List Classical
abbrev Pat := List (Fin 5)
variable {n : ℕ} {F : Fam n} {e : Fin 5 ↪ Fin n}

def ord (e : Fin 5 ↪ Fin n) (w : Word n) (s : Pat) : Prop :=
  s.map e <+ line w

def cover (F : Fam n) (e : Fin 5 ↪ Fin n) : Prop :=
  ∀ P Q : Row n, nice (P ++ e 3 :: e 4 :: Q) →
    [e 0,e 1,e 2] <+ P ++ Q →
      hit F (P ++ e 3 :: e 4 :: Q) ∨ hit F (P ++ e 4 :: e 3 :: Q)

noncomputable def wt (F : Fam n) (e : Fin 5 ↪ Fin n) (s : Pat) : ℕ :=
  (F.filter fun w => ord e w s).card

def ok (s : Pat) : Prop := s.Perm [0,1,2,3,4]

def blocks (s : Pat) : Prop :=
  ∃ p q l r : Pat, p <+ s ∧ q <+ s ∧ (p ++ q).Perm s ∧
     l ++ r = [0,1,2] ∧ p.reverse <+ l ++ 3 :: 4 :: r ∧ q.reverse <+ l ++ 3 :: 4 :: r ∧
     3 ∈ p ∧ 4 ∈ q

private lemma split_letter {L R S : Row n} {x : Fin n}
    (h : L ++ x :: R <+ S) :
    ∃ P Q : Row n, S = P ++ x :: Q ∧ L <+ P ∧ R <+ Q := by
  obtain ⟨a,b,rfl,hL,hb⟩ := List.append_sublist_iff.mp h
  obtain ⟨c,d,rfl,hx,hR⟩ := List.cons_sublist_iff.mp hb
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hx
  exact ⟨a ++ u,v ++ d,by simp [List.append_assoc],
    hL.trans (List.sublist_append_left _ _),hR.trans (List.sublist_append_right _ _)⟩

-- Merge two lists, identifying just the copies of the common sublist.
private lemma join_lists {p A B : Row n} (ha : p <+ A) (hb : p <+ B) :
    ∃ T : Row n, A <+ T ∧ B <+ T ∧
      ∀ z, T.count z + p.count z = A.count z + B.count z := by
  induction p generalizing A B with
  | nil =>
    exact ⟨A ++ B,List.sublist_append_left _ _,List.sublist_append_right _ _,by simp⟩
  | cons x p ih =>
    obtain ⟨a,A,rfl,_,ha'⟩ := split_letter (L:=[]) (x:=x) (R:=p) ha
    obtain ⟨b,B,rfl,_,hb'⟩ := split_letter (L:=[]) (x:=x) (R:=p) hb
    obtain ⟨T,hA,hB,m⟩ := ih ha' hb'
    refine ⟨(a ++ b) ++ x :: T,
      (List.sublist_append_left _ _).append (hA.cons_cons x),
      (List.sublist_append_right _ _).append (hB.cons_cons x),?_⟩
    intro z
    have := m z
    simp only [List.count_append,List.count_cons]
    omega

private lemma omit_letter {U L R : Row n} {x : Fin n}
    (h : U <+ L ++ x :: R) (hx : x ∉ U) : U <+ L ++ R := by
  obtain ⟨a,b,rfl,ha,hb⟩ := List.sublist_append_iff.mp h
  rcases List.sublist_cons_iff.mp hb with g|⟨c,rfl,_⟩
  · exact ha.append g
  exact (hx (by simp)).elim

private lemma after_letter {U L R : Row n} {x : Fin n}
    (h : U <+ L ++ x :: R) (y : Fin n) : U <+ L ++ x :: y :: R := by
  have g : U <+ (L ++ [x]) ++ R := by simpa [List.append_assoc] using h
  simpa [List.append_assoc] using g.middle y

private lemma complete_red {S p q : Row n} (nd : S.Nodup)
    (hp : p <+ S) (hq : q <+ S) (dj : List.Disjoint p q) :
    ∃ A : Row n, A <+ S ∧ p <+ A ∧ (A ++ q).Perm S := by
  let A := S.filter fun z => decide (z ∉ q)
  have hA : A <+ S := List.filter_sublist
  have m (z : Fin n) : z ∈ A ↔ z ∈ S ∧ z ∉ q := by simp [A]
  have da : List.Disjoint A q := fun {z} hz => ((m z).mp hz).2
  refine ⟨A,hA,?_,?_⟩
  · exact List.sublist_filter_iff.mpr
      ⟨p,hp,(List.filter_eq_self.mpr fun z hz => decide_eq_true (show z ∉ q from dj hz)).symm⟩
  apply (List.perm_ext_iff_of_nodup ((hA.nodup nd).append (hq.nodup nd) da) nd).mpr
  intro z
  rw [List.mem_append,m]
  by_cases hz : z ∈ q
  · simp [hz,hq.subset hz]
  · simp [hz]

-- Put all extra letters in the first list. Omit y while merging its reverse
-- into the target, then reinsert y on either side of x.
private lemma lift_flip {S p q L R : Row n} {x y : Fin n}
    (hS : nice S) (hp : p <+ S) (hq : q <+ S) (dj : List.Disjoint p q)
    (m : (p ++ q).Perm (L ++ x :: y :: R))
    (gp : p.reverse <+ L ++ x :: y :: R) (gq : q.reverse <+ L ++ x :: y :: R)
    (hx : x ∈ p) (hy : y ∈ q) :
    ∃ P Q : Row n, nice (P ++ x :: y :: Q) ∧ L ++ R <+ P ++ Q ∧
      Flip S (P ++ x :: y :: Q) ∧ Flip S (P ++ y :: x :: Q) := by
  have nd := hS.symm.nodup (List.nodup_finRange _)
  obtain ⟨A,hA,sp,pm⟩ := complete_red nd hp hq dj
  have gp' : p.reverse <+ L ++ x :: R := by
    have g : p.reverse <+ (L ++ [x]) ++ y :: R := by simpa [List.append_assoc] using gp
    have h : y ∉ p.reverse := fun z => dj (List.mem_reverse.mp z) hy
    simpa [List.append_assoc] using omit_letter g h
  have gq' := omit_letter gq (fun z => dj hx (List.mem_reverse.mp z))
  obtain ⟨T,gT,gA,c⟩ := join_lists gp' sp.reverse
  obtain ⟨P,Q,rfl,hP,hQ⟩ := split_letter gT
  have gB := gq'.trans (hP.append (hQ.cons_cons y))
  have both (i) (hi : i ∈ S) : i ∈ A ∨ i ∈ q := List.mem_append.mp (pm.symm.subset hi)
  refine ⟨P,Q,?_,hP.append hQ,
    ⟨A,q,hA,hq,after_letter gA y,gB.middle x,both⟩,
    ⟨A,q,hA,hq,gA.middle y,after_letter gB x,both⟩⟩
  refine List.Perm.trans ?_ hS
  apply List.perm_iff_count.mpr
  intro z
  have c₁ := c z
  have c₂ := pm.count_eq z
  have c₃ := m.count_eq z
  simp only [List.count_append,List.count_reverse,List.count_cons] at c₁ c₂ c₃ ⊢
  omega

lemma excluded (hn : 5 ≤ n) (ha : Anti F (n-3)) (hc : cover F e)
    {s : Pat} (hs : ok s) (hb : blocks s) : wt F e s = 0 := by
  obtain ⟨p,q,l,r,hp,hq,mp,hlr,gp,gq,hx,hy⟩ := hb
  rw [wt,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  intro w hw hw'
  have sub : s.map e <+ line w := hw'
  have nd := (line_perm w).symm.nodup (List.nodup_finRange _)
  have pq : (p.map e ++ q.map e).Perm (s.map e) := by simpa using mp.map e
  have dj := List.disjoint_of_nodup_append (pq.symm.nodup (sub.nodup nd))
  have mt : (p ++ q).Perm (l ++ 3 :: 4 :: r) := by
    refine (mp.trans hs).trans ?_
    apply List.perm_iff_count.mpr
    intro z
    have c := congrArg (List.count z) hlr
    simp only [List.count_append,List.count_cons,List.count_nil] at c ⊢
    omega
  obtain ⟨P,Q,v,g,h₁,h₂⟩ := lift_flip (x:=e 3) (y:=e 4) (L:=l.map e) (R:=r.map e)
    (line_perm w) ((hp.map e).trans sub) ((hq.map e).trans sub) dj
    (by simpa using mt.map e) (by simpa using gp.map e) (by simpa using gq.map e)
    (List.mem_map_of_mem hx) (List.mem_map_of_mem hy)
  rw [← List.map_append,hlr] at g
  have hitw : hit F (line w) := ⟨w,hw,rfl⟩
  rcases hc P Q v g with t|t
  · exact ULay.exclude (by omega) ha hitw t h₁
  · exact ULay.exclude (by omega) ha hitw t h₂

private lemma ord_all {s : Pat} (hs : ok s) (e : Fin 5 ↪ Fin n)
    {x : Fin n} (hx : x ∈ univ.map e) : x ∈ s.map e := by
  obtain ⟨i, _, rfl⟩ := mem_map.mp hx
  refine List.mem_map.mpr ⟨i, hs.symm.subset ?_, rfl⟩
  fin_cases i <;> decide

private lemma ord_line (a : Word n) :
    (line a).Pairwise (fun x y => pos a x < pos a y) := by
  rw [line, ← List.ofFn_eq_map, List.pairwise_ofFn]
  intro i j h
  simpa only [pos, Equiv.symm_apply_apply] using Fin.lt_def.mp h

private lemma ord_same {s : Pat} (hs : ok s) {a b : Word n}
    (ha : ord e a s) (hb : ord e b s) : Same a b (univ.map e) := by
  have pa := (ord_line a).sublist ha
  have pb := (ord_line b).sublist hb
  intro x hx y hy
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (ord_all hs e hx)
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (ord_all hs e hy)
  rcases lt_trichotomy i j with ij | ij | ij
  · exact iff_of_true (pa.rel_get_of_lt ij) (pb.rel_get_of_lt ij)
  · subst j
    simp
  · exact iff_of_false (not_lt_of_ge (pa.rel_get_of_lt ij).le)
      (not_lt_of_ge (pb.rel_get_of_lt ij).le)

private lemma ord_conflict {s t : Pat} (hs : ok s) {a b : Word n}
    (ha : ord e a s) (hb : ord e b t) (hf : Flip s t) :
    (univ.map e).card < UBound.dist a b (univ.map e) + 3 := by
  obtain ⟨P,Q,ps,qs,pt,qt,hc⟩ := hf
  obtain ⟨U,hu,he,hm⟩ := deletion a b (univ.map e)
  let V := univ.map e \ U
  have one (u : Pat) (us : u <+ s) (ut : u.reverse <+ t) :
      (V.filter fun j => j ∈ u.map e).card ≤ 1 := by
    have ua : u.map e <+ line a := (us.map e).trans ha
    have ub : (u.map e).reverse <+ line b := by
      rw [← List.map_reverse]
      exact (ut.map e).trans hb
    have pa := (ord_line a).sublist ua
    have pb := List.pairwise_reverse.mp ((ord_line b).sublist ub)
    refine card_le_one.mpr ?_
    intro x hx y hy
    obtain ⟨vx, ux⟩ := mem_filter.mp hx
    obtain ⟨vy, uy⟩ := mem_filter.mp hy
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ux
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp uy
    rcases lt_trichotomy i j with ij | ij | ij
    · exact (lt_asymm ((hm _ vx _ vy).mp (pa.rel_get_of_lt ij))
        (pb.rel_get_of_lt ij)).elim
    · exact congrArg (u.map e).get ij
    · exact (lt_asymm ((hm _ vy _ vx).mp (pa.rel_get_of_lt ij))
        (pb.rel_get_of_lt ij)).elim
  have sub : V ⊆ (V.filter fun j => j ∈ P.map e) ∪ (V.filter fun j => j ∈ Q.map e) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (ord_all hs e (mem_sdiff.mp hx).1)
    rcases hc i hi with hp | hq
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, List.mem_map.mpr ⟨i, hp, rfl⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, List.mem_map.mpr ⟨i, hq, rfl⟩⟩)
  have card : V.card ≤ 2 := ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add (one P ps pt) (one Q qs qt))
  dsimp only [V] at card
  rw [card_sdiff_of_subset hu, he] at card
  omega

private lemma wt_one {s : Pat} (hs : ok s) (F : Fam n) (e : Fin 5 ↪ Fin n) :
    wt F e s ≤ n.descFactorial (n-5) := by
  let X := F.filter fun w => ord e w s
  change X.card ≤ _
  rcases X.eq_empty_or_nonempty with h | ⟨a,ha⟩
  · simp [h]
  have sub : X ⊆ cylinder a (univ \ univ.map e) := by
    intro b hb
    apply mem_cylinder.mpr
    exact (ord_same hs (mem_filter.mp hb).2 (mem_filter.mp ha).2).mono (by
      intro i hi
      simp at hi
      simpa using hi)
  have h := card_le_card sub
  rw [card_cylinder, card_sdiff_of_subset (subset_univ _)] at h
  simpa using h

lemma charge (hn : 5 ≤ n) (ha : Anti F (n-3)) (e : Fin 5 ↪ Fin n) {s t : Pat}
    (hs : ok s) (ht : ok t) (hb : Flip s t) :
    wt F e s + wt F e t ≤ n.descFactorial (n-5) := by
  let X := F.filter fun w => ord e w s
  let Y := F.filter fun w => ord e w t
  change X.card + Y.card ≤ _
  rcases X.eq_empty_or_nonempty with h | hX
  · rw [h, card_empty, zero_add]
    exact wt_one ht F e
  rcases Y.eq_empty_or_nonempty with h | hY
  · rw [h, card_empty, add_zero]
    exact wt_one hs F e
  obtain ⟨a, ha'⟩ := hX
  obtain ⟨b, hb'⟩ := hY
  have ao : ord e a s := (mem_filter.mp ha').2
  have bo : ord e b t := (mem_filter.mp hb').2
  have h := ulam_cross_extension_deficit (univ.map e) (t := 3) (by decide)
    (by simp) a b (ord_conflict hs ao bo hb) X Y ⟨a, ha'⟩ ⟨b, hb'⟩
    (fun x hx => ord_same hs (mem_filter.mp hx).2 ao)
    (fun y hy => ord_same ht (mem_filter.mp hy).2 bo)
    (fun x hx y hy => by
      have := ha x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
      omega)
  have sc : (univ.map e).card = 5 := by simp
  rw [sc] at h
  have hp : 0 < (3-1 : ℕ)^(n-5) := pow_pos (by decide) _
  omega

-- Restricting the full order gives a permutation of the five marked labels.
lemma exists_trace (e : Fin 5 ↪ Fin n) (w : Word n) :
    ∃ s : Pat, ok s ∧ ord e w s := by
  let marks : Pat := [0,1,2,3,4]
  have nd : marks.Nodup := by decide
  have sub : marks.map e ⊆ line w := by
    intro x _
    exact (line_perm w).symm.subset (List.mem_finRange x)
  obtain ⟨l, perm, sl⟩ := (nd.map e.injective).subperm sub
  have mem := List.mem_permutations.mpr perm
  rw [← List.map_permutations] at mem
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp mem
  exact ⟨s, List.mem_permutations.mp hs, sl⟩

private lemma trace_sorted (w : Word n) :
    (line w).Pairwise (fun x y => pos w x < pos w y) := by
  rw [line, ← List.ofFn_eq_map, List.pairwise_ofFn]
  intro i j h
  simpa only [pos, Equiv.symm_apply_apply] using (Fin.lt_def.mp h)

lemma to_cylinder (hn : 5 ≤ n) (hk : n.descFactorial (n-3) ≤ F.card) (e : Fin 5 ↪ Fin n)
    (h : ∀ w ∈ F, [e 0,e 1,e 2] <+ line w) :
    ∃ a, F = cylinder a (univ \ {e 0,e 1,e 2}) := by
  have sorted (w) (hw : w ∈ F) :
      pos w (e 0) < pos w (e 1) ∧ pos w (e 1) < pos w (e 2) := by
    have m := (trace_sorted w).sublist (h w hw)
    have p := List.pairwise_cons.mp m
    exact ⟨p.1 _ (by simp), (List.pairwise_cons.mp p.2).1 _ (by simp)⟩
  have nd : n-3 < n := Nat.sub_lt (by omega) (by omega)
  obtain ⟨a,ha⟩ := card_pos.mp ((Nat.descFactorial_pos.mpr nd.le).trans_le hk)
  let Q := (univ : Pool n) \ {e 0,e 1,e 2}
  have core : univ \ Q = {e 0,e 1,e 2} := by ext i; simp [Q]
  have size : Q.card = n-3 := by
    have xy : e 0 ≠ e 1 := e.injective.ne (by decide)
    have xz : e 0 ≠ e 2 := e.injective.ne (by decide)
    have yz : e 1 ≠ e 2 := e.injective.ne (by decide)
    unfold Q
    rw [card_sdiff_of_subset (subset_univ _)]
    simp [xy,xz,yz]
  refine ⟨a, eq_of_subset_of_card_le ?_ (by rw [card_cylinder, size]; exact hk)⟩
  intro b hb
  obtain ⟨aa,ab⟩ := sorted a ha
  obtain ⟨ba,bb⟩ := sorted b hb
  rw [mem_cylinder, core]
  intro i hi j hj
  simp only [mem_insert, mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> omega


private abbrev Cut := Pat × Pat × Pat × Pat × Pat
private abbrev Arc := Pat × Pat × Pat × Pat × ℕ

private def cuts : List Cut := [
    ([0,2,1,3,4], [0,3], [2,1,4], [], [0,1,2]),
    ([0,2,1,4,3], [2,1,3], [0,4], [], [0,1,2]),
    ([0,2,3,1,4], [0,3], [2,1,4], [], [0,1,2]),
    ([0,2,4,1,3], [2,1,3], [0,4], [], [0,1,2]),
    ([0,3,2,1,4], [0,3], [2,1,4], [], [0,1,2]),
    ([0,4,2,1,3], [2,1,3], [0,4], [], [0,1,2]),
    ([1,0,2,3,4], [1,0,3], [2,4], [], [0,1,2]),
    ([1,0,2,4,3], [2,3], [1,0,4], [], [0,1,2]),
    ([1,0,3,2,4], [1,0,3], [2,4], [], [0,1,2]),
    ([1,0,4,2,3], [2,3], [1,0,4], [], [0,1,2]),
    ([1,2,0,3,4], [1,0,3], [2,4], [], [0,1,2]),
    ([1,2,0,4,3], [2,3], [1,0,4], [], [0,1,2]),
    ([1,2,3,0,4], [1,3], [2,0,4], [], [0,1,2]),
    ([1,2,3,4,0], [1,3,0], [2,4], [0], [1,2]),
    ([1,2,4,0,3], [2,0,3], [1,4], [], [0,1,2]),
    ([1,2,4,3,0], [2,3], [1,4,0], [0], [1,2]),
    ([1,3,0,2,4], [1,3,0], [2,4], [0], [1,2]),
    ([1,3,2,0,4], [1,3], [2,0,4], [], [0,1,2]),
    ([1,3,2,4,0], [1,3,0], [2,4], [0], [1,2]),
    ([1,4,0,2,3], [2,3], [1,4,0], [0], [1,2]),
    ([1,4,2,0,3], [2,0,3], [1,4], [], [0,1,2]),
    ([1,4,2,3,0], [2,3], [1,4,0], [0], [1,2]),
    ([2,0,1,3,4], [2,0,3], [1,4], [], [0,1,2]),
    ([2,0,1,4,3], [1,3], [2,0,4], [], [0,1,2]),
    ([2,0,3,1,4], [2,0,3], [1,4], [], [0,1,2]),
    ([2,0,4,1,3], [1,3], [2,0,4], [], [0,1,2]),
    ([2,1,0,3,4], [2,1,0,3], [4], [], [0,1,2]),
    ([2,1,0,4,3], [3], [2,1,0,4], [], [0,1,2]),
    ([2,1,3,0,4], [2,1,3], [0,4], [], [0,1,2]),
    ([2,1,3,4,0], [2,1,3,0], [4], [0], [1,2]),
    ([2,1,4,0,3], [0,3], [2,1,4], [], [0,1,2]),
    ([2,1,4,3,0], [3], [2,1,4,0], [0], [1,2]),
    ([2,3,0,1,4], [2,3,0], [1,4], [0], [1,2]),
    ([2,3,0,4,1], [2,3,0], [4,1], [0,1], [2]),
    ([2,3,1,0,4], [2,3], [1,0,4], [], [0,1,2]),
    ([2,3,1,4,0], [2,3,0], [1,4], [0], [1,2]),
    ([2,3,4,0,1], [2,3,0], [4,1], [0,1], [2]),
    ([2,3,4,1,0], [2,3,1,0], [4], [0,1], [2]),
    ([2,4,0,1,3], [1,3], [2,4,0], [0], [1,2]),
    ([2,4,0,3,1], [3,1], [2,4,0], [0,1], [2]),
    ([2,4,1,0,3], [1,0,3], [2,4], [], [0,1,2]),
    ([2,4,1,3,0], [1,3], [2,4,0], [0], [1,2]),
    ([2,4,3,0,1], [3,1], [2,4,0], [0,1], [2]),
    ([2,4,3,1,0], [3], [2,4,1,0], [0,1], [2]),
    ([3,0,2,1,4], [3,0], [2,1,4], [0], [1,2]),
    ([3,0,2,4,1], [3,0], [2,4,1], [0,1], [2]),
    ([3,0,4,2,1], [3,0], [4,2,1], [0,1,2], []),
    ([3,1,0,2,4], [3,1,0], [2,4], [0,1], [2]),
    ([3,1,0,4,2], [3,1,0], [4,2], [0,1,2], []),
    ([3,1,2,0,4], [3,1,0], [2,4], [0,1], [2]),
    ([3,1,2,4,0], [3,1,0], [2,4], [0,1], [2]),
    ([3,1,4,0,2], [3,1,0], [4,2], [0,1,2], []),
    ([3,1,4,2,0], [3,1,0], [4,2], [0,1,2], []),
    ([3,2,0,1,4], [3,0], [2,1,4], [0], [1,2]),
    ([3,2,0,4,1], [3,0], [2,4,1], [0,1], [2]),
    ([3,2,1,0,4], [3], [2,1,0,4], [], [0,1,2]),
    ([3,2,1,4,0], [3,0], [2,1,4], [0], [1,2]),
    ([3,2,4,0,1], [3,0], [2,4,1], [0,1], [2]),
    ([3,2,4,1,0], [3,1,0], [2,4], [0,1], [2]),
    ([3,4,0,2,1], [3,0], [4,2,1], [0,1,2], []),
    ([3,4,1,0,2], [3,1,0], [4,2], [0,1,2], []),
    ([3,4,1,2,0], [3,1,0], [4,2], [0,1,2], []),
    ([3,4,2,0,1], [3,2,0], [4,1], [0,1,2], []),
    ([3,4,2,1,0], [3,2,1,0], [4], [0,1,2], []),
    ([4,0,2,1,3], [2,1,3], [4,0], [0], [1,2]),
    ([4,0,2,3,1], [2,3,1], [4,0], [0,1], [2]),
    ([4,0,3,2,1], [3,2,1], [4,0], [0,1,2], []),
    ([4,1,0,2,3], [2,3], [4,1,0], [0,1], [2]),
    ([4,1,0,3,2], [3,2], [4,1,0], [0,1,2], []),
    ([4,1,2,0,3], [2,3], [4,1,0], [0,1], [2]),
    ([4,1,2,3,0], [2,3], [4,1,0], [0,1], [2]),
    ([4,1,3,0,2], [3,2], [4,1,0], [0,1,2], []),
    ([4,1,3,2,0], [3,2], [4,1,0], [0,1,2], []),
    ([4,2,0,1,3], [2,1,3], [4,0], [0], [1,2]),
    ([4,2,0,3,1], [2,3,1], [4,0], [0,1], [2]),
    ([4,2,1,0,3], [2,1,0,3], [4], [], [0,1,2]),
    ([4,2,1,3,0], [2,1,3], [4,0], [0], [1,2]),
    ([4,2,3,0,1], [2,3,1], [4,0], [0,1], [2]),
    ([4,2,3,1,0], [2,3], [4,1,0], [0,1], [2]),
    ([4,3,0,2,1], [3,2,1], [4,0], [0,1,2], []),
    ([4,3,1,0,2], [3,2], [4,1,0], [0,1,2], []),
    ([4,3,1,2,0], [3,2], [4,1,0], [0,1,2], []),
    ([4,3,2,0,1], [3,1], [4,2,0], [0,1,2], []),
    ([4,3,2,1,0], [3], [4,2,1,0], [0,1,2], [])]

private def outP : List Pat := [
    [0,2,3,4,1],
    [0,2,4,3,1],
    [0,3,2,4,1],
    [0,4,2,3,1],
    [0,3,4,2,1],
    [0,4,3,2,1],
    [1,0,3,4,2],
    [1,0,4,3,2],
    [1,3,0,4,2],
    [1,4,0,3,2],
    [1,3,4,0,2],
    [1,4,3,0,2],
    [1,3,4,2,0],
    [1,4,3,2,0],
    [2,0,3,4,1],
    [2,0,4,3,1]]

private def incP : List Pat := [
    [0,1,4,3,2],
    [3,0,1,4,2],
    [0,1,3,4,2],
    [4,0,1,3,2],
    [0,1,4,2,3],
    [0,1,3,2,4],
    [0,1,2,4,3],
    [3,0,1,2,4],
    [0,1,2,3,4],
    [4,0,1,2,3],
    [4,3,0,1,2],
    [3,4,0,1,2],
    [4,0,3,1,2],
    [0,3,1,2,4],
    [3,0,4,1,2],
    [0,4,1,2,3],
    [0,4,3,1,2],
    [0,3,4,1,2],
    [0,3,1,4,2],
    [0,4,1,3,2]]

private def arcs : List Arc := [
    ([0,2,3,4,1], [0,1,4,3,2], [2,3,4,1], [0], 8),
    ([0,2,3,4,1], [3,0,1,4,2], [0,3], [2,4,1], 1),
    ([0,2,4,3,1], [0,1,3,4,2], [2,4,3,1], [0], 8),
    ([0,2,4,3,1], [4,0,1,3,2], [2,3,1], [0,4], 1),
    ([0,3,2,4,1], [0,1,4,2,3], [3,2,4,1], [0], 8),
    ([0,3,2,4,1], [3,0,1,4,2], [0,3], [2,4,1], 1),
    ([0,4,2,3,1], [0,1,3,2,4], [4,2,3,1], [0], 8),
    ([0,4,2,3,1], [4,0,1,3,2], [2,3,1], [0,4], 1),
    ([0,3,4,2,1], [0,1,2,4,3], [3,4,2,1], [0], 8),
    ([0,3,4,2,1], [3,0,1,2,4], [0,3], [4,2,1], 1),
    ([0,4,3,2,1], [0,1,2,3,4], [4,3,2,1], [0], 8),
    ([0,4,3,2,1], [4,0,1,2,3], [3,2,1], [0,4], 1),
    ([1,0,3,4,2], [4,3,0,1,2], [1,0,3,4], [2], 8),
    ([1,0,3,4,2], [3,0,1,2,4], [1,0,3], [4,2], 1),
    ([1,0,4,3,2], [3,4,0,1,2], [1,0,4,3], [2], 8),
    ([1,0,4,3,2], [4,0,1,2,3], [3,2], [1,0,4], 1),
    ([1,3,0,4,2], [4,0,3,1,2], [1,3,0,4], [2], 8),
    ([1,3,0,4,2], [0,3,1,2,4], [1,3,0], [4,2], 1),
    ([1,4,0,3,2], [3,0,4,1,2], [1,4,0,3], [2], 8),
    ([1,4,0,3,2], [0,4,1,2,3], [3,2], [1,4,0], 1),
    ([1,3,4,0,2], [0,4,3,1,2], [1,3,4,0], [2], 8),
    ([1,3,4,0,2], [0,3,1,2,4], [1,3,0], [4,2], 1),
    ([1,4,3,0,2], [0,3,4,1,2], [1,4,3,0], [2], 8),
    ([1,4,3,0,2], [0,4,1,2,3], [3,2], [1,4,0], 1),
    ([1,3,4,2,0], [0,3,1,2,4], [1,3,0], [4,2], 6),
    ([1,3,4,2,0], [3,0,1,2,4], [1,3], [4,2,0], 3),
    ([1,4,3,2,0], [0,4,1,2,3], [3,2], [1,4,0], 6),
    ([1,4,3,2,0], [4,0,1,2,3], [3,2,0], [1,4], 3),
    ([2,0,3,4,1], [3,0,1,4,2], [2,0,3], [4,1], 6),
    ([2,0,3,4,1], [3,0,1,2,4], [2,0,3], [4,1], 3),
    ([2,0,4,3,1], [4,0,1,3,2], [3,1], [2,0,4], 6),
    ([2,0,4,3,1], [4,0,1,2,3], [3,1], [2,0,4], 3)]

private def isCut (a : Cut) : Bool :=
  let (s,p,q,l,r) := a
  decide (s.Perm [0,1,2,3,4] ∧ p <+ s ∧ q <+ s ∧ (p ++ q).Perm s ∧
      l ++ r = [0,1,2] ∧ p.reverse <+ l ++ 3 :: 4 :: r ∧
      q.reverse <+ l ++ 3 :: 4 :: r ∧ 3 ∈ p ∧ 4 ∈ q)
private def isArc (a : Arc) : Bool :=
  let (s,t,p,q,_) := a
  decide (s.Perm [0,1,2,3,4] ∧ t.Perm [0,1,2,3,4] ∧
     p <+ s ∧ q <+ s ∧ (p ++ q).Perm s ∧ p.reverse <+ t ∧ q.reverse <+ t)

set_option maxHeartbeats 3200000 in
private theorem cutSpec : cuts.all isCut = true := by decide +kernel
set_option maxHeartbeats 1600000 in
private theorem arcSpec : arcs.all isArc = true := by decide +kernel

private def pool := outP ++ incP
private theorem ndPool : pool.Nodup := by decide +kernel

set_option maxHeartbeats 3200000 in
private theorem classify : ([0,1,2,3,4] : Pat).permutations'.all
    (fun s => (cuts.map Prod.fst ++ pool).contains s) = true := by decide +kernel

private lemma partition {s : Pat} (h : ok s) : blocks s ∨ s ∈ pool := by
  have H := List.all_eq_true.mp classify s (List.mem_permutations'.mpr h)
  have hh : s ∈ cuts.map Prod.fst ++ pool := List.contains_iff_mem.mp H
  rcases List.mem_append.mp hh with hc|hp
  · obtain ⟨⟨t,p,q,l,r⟩,ht,rfl⟩ := List.mem_map.mp hc
    have K := List.all_eq_true.mp cutSpec _ ht
    simp only [isCut, decide_eq_true_eq] at K
    exact Or.inl ⟨p,q,l,r,K.2⟩
  · exact Or.inr hp

private lemma arcInfo {s t p q : Pat} {k : ℕ} (h : (s,t,p,q,k) ∈ arcs) :
    ok s ∧ ok t ∧ Flip s t := by
  have K := List.all_eq_true.mp arcSpec _ h
  simp only [isArc, decide_eq_true_eq] at K
  obtain ⟨a,b,c,d,hp,f,g⟩ := K
  exact ⟨a,b,p,q,c,d,f,g,fun _ h => List.mem_append.mp (hp.symm.subset h)⟩

private lemma onTarget {s : Pat} (h : s ∈ incP) : [0,1,2] <+ s := by
  have spec : incP.all (fun w => decide ([0,1,2] <+ w)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp spec s h)

private lemma upper (g : Pat → ℕ) (M : ℕ)
    (hc : ∀ {s t : Pat}, ok s → ok t → Flip s t → g s + g t ≤ M)
    {s : Pat} (hs : ok s) : g s ≤ M := by
  have h : Flip s s.reverse :=
    ⟨s,[],.refl _,List.nil_sublist _,.refl _,List.nil_sublist _,fun _ hi => .inl hi⟩
  exact le_trans (Nat.le_add_right _ _) (hc hs ((List.reverse_perm s).trans hs) h)

set_option maxHeartbeats 1600000 in
private lemma accounts (M u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 u35 : ℕ)
    (h : 8 * (u0 + u16) + (1 * (u0 + u17) + (8 * (u1 + u18) + (1 * (u1 + u19) + (8 * (u2 + u20) + (1 * (u2 + u17) + (8 * (u3 + u21) + (1 * (u3 + u19) + (8 * (u4 + u22) + (1 * (u4 + u23) + (8 * (u5 + u24) + (1 * (u5 + u25) + (8 * (u6 + u26) + (1 * (u6 + u23) + (8 * (u7 + u27) + (1 * (u7 + u25) + (8 * (u8 + u28) + (1 * (u8 + u29) + (8 * (u9 + u30) + (1 * (u9 + u31) + (8 * (u10 + u32) + (1 * (u10 + u29) + (8 * (u11 + u33) + (1 * (u11 + u31) + (6 * (u12 + u29) + (3 * (u12 + u23) + (6 * (u13 + u31) + (3 * (u13 + u25) + (6 * (u14 + u17) + (3 * (u14 + u23) + (6 * (u15 + u19) + (3 * (u15 + u25) + (0)))))))))))))))))))))))))))))))) ≤
      8 * M + (1 * M + (8 * M + (1 * M + (8 * M + (1 * M + (8 * M + (1 * M + (8 * M + (1 * M + (8 * M + (1 * M + (8 * M + (1 * M + (8 * M + (1 * M + (8 * M + (1 * M + (8 * M + (1 * M + (8 * M + (1 * M + (8 * M + (1 * M + (6 * M + (3 * M + (6 * M + (3 * M + (6 * M + (3 * M + (6 * M + (3 * M + (0)))))))))))))))))))))))))))))))))
    (u : u34 ≤ M) (v : u35 ≤ M) :
    8 * (u0 + (u1 + (u2 + (u3 + (u4 + (u5 + (u6 + (u7 + (u8 + (u9 + (u10 + (u11 + (u12 + (u13 + (u14 + (u15 + (u16 + (u17 + (u18 + (u19 + (u20 + (u21 + (u22 + (u23 + (u24 + (u25 + (u26 + (u27 + (u28 + (u29 + (u30 + (u31 + (u32 + (u33 + (u34 + (u35 + (0))))))))))))))))))))))))))))))))))))) + (u0 + (u1 + (u2 + (u3 + (u4 + (u5 + (u6 + (u7 + (u8 + (u9 + (u10 + (u11 + (u12 + (u13 + (u14 + (u15 + (0))))))))))))))))) ≤ 8 * (20 * M) := by
  have z := Nat.add_le_add h (Nat.mul_le_mul_left 8 (Nat.add_le_add u v))
  convert z using 1 <;> ring

set_option maxHeartbeats 3200000 in
private lemma weighted (g : Pat → ℕ) (M : ℕ)
    (hc : ∀ {s t : Pat}, ok s → ok t → Flip s t → g s + g t ≤ M) :
    8 * (pool.map g).sum + (outP.map g).sum ≤ 8 * (20 * M) := by
  have h : (arcs.map (fun a => a.2.2.2.2 * (g a.1 + g a.2.1))).sum ≤
      (arcs.map (fun a => a.2.2.2.2 * M)).sum := by
    apply List.sum_le_sum
    rintro ⟨s,t,p,q,k⟩ ha
    obtain ⟨hs,ht,hf⟩ := arcInfo ha
    exact Nat.mul_le_mul_left k (hc hs ht hf)
  have u := upper g M hc (s := [0,3,1,4,2]) (by unfold ok; decide)
  have v := upper g M hc (s := [0,4,1,3,2]) (by unfold ok; decide)
  exact accounts M
    (g [0,2,3,4,1]) (g [0,2,4,3,1]) (g [0,3,2,4,1]) (g [0,4,2,3,1])
    (g [0,3,4,2,1]) (g [0,4,3,2,1]) (g [1,0,3,4,2]) (g [1,0,4,3,2])
    (g [1,3,0,4,2]) (g [1,4,0,3,2]) (g [1,3,4,0,2]) (g [1,4,3,0,2])
    (g [1,3,4,2,0]) (g [1,4,3,2,0]) (g [2,0,3,4,1]) (g [2,0,4,3,1])
    (g [0,1,4,3,2]) (g [3,0,1,4,2]) (g [0,1,3,4,2]) (g [4,0,1,3,2])
    (g [0,1,4,2,3]) (g [0,1,3,2,4]) (g [0,1,2,4,3]) (g [3,0,1,2,4])
    (g [0,1,2,3,4]) (g [4,0,1,2,3]) (g [4,3,0,1,2]) (g [3,4,0,1,2])
    (g [4,0,3,1,2]) (g [0,3,1,2,4]) (g [3,0,4,1,2]) (g [0,4,1,2,3])
    (g [0,4,3,1,2]) (g [0,3,4,1,2]) (g [0,3,1,4,2]) (g [0,4,1,3,2]) h u v

private lemma mass_bound (F G : Fam n) (sub : G ⊆ F) (e : Fin 5 ↪ Fin n)
    (L : List Pat) (nd : L.Nodup)
    (h : ∀ w ∈ G, ∃ s ∈ L, ord e w s) :
    G.card ≤ (L.map (wt F e)).sum := by
  let f (s : Pat) := F.filter fun w => ord e w s
  have hb : G ⊆ L.toFinset.biUnion f := by
    intro w hw
    obtain ⟨s, hs, ho⟩ := h w hw
    exact mem_biUnion.mpr ⟨s,List.mem_toFinset.mpr hs,mem_filter.mpr ⟨sub hw,ho⟩⟩
  rw [← List.sum_toFinset _ nd]
  exact (card_le_card hb).trans (card_biUnion_le (s := L.toFinset) (t := f))

private lemma avail (hn : 5 ≤ n) (ha : Anti F (n-3)) (hc : cover F e) (w : Word n)
    (hw : w ∈ F) : ∃ s ∈ pool, ord e w s := by
  obtain ⟨s,hs,os⟩ := exists_trace e w
  refine ⟨s,?_,os⟩
  refine (partition hs).resolve_left fun h => ?_
  have he := excluded hn ha hc hs h
  have hp : 0 < wt F e s := card_pos.mpr ⟨w,mem_filter.mpr ⟨hw,os⟩⟩
  exact (Nat.ne_of_gt hp) he

private lemma bound (hn : 5 ≤ n) (ha : Anti F (n-3)) (hc : cover F e) :
    8 * F.card + (F.filter fun w => ¬ [e 0,e 1,e 2] <+ line w).card ≤
      8 * n.descFactorial (n-3) := by
  have hF := mass_bound F F (Subset.refl F) e pool ndPool (avail hn ha hc)
  have hG : (F.filter fun w => ¬ [e 0,e 1,e 2] <+ line w).card ≤
      (outP.map (wt F e)).sum := by
    apply mass_bound F _ (filter_subset _ _) e outP (by decide +kernel)
    intro w hw
    obtain ⟨hi,hj⟩ := mem_filter.mp hw
    obtain ⟨s,hs,ho⟩ := avail hn ha hc w hi
    refine ⟨s,(List.mem_append.mp hs).resolve_right fun h => hj ?_,ho⟩
    exact ((onTarget h).map e).trans ho
  have cost := weighted (wt F e) (n.descFactorial (n-5)) (charge hn ha e)
  have coeff : n.descFactorial (n-3) = 20 * n.descFactorial (n-5) := by
    rw [show n-3 = n-5+1+1 by omega,Nat.descFactorial_succ,Nat.descFactorial_succ,
        show n-(n-5+1) = 4 by omega, show n-(n-5) = 5 by omega, ← mul_assoc]
    rfl
  rw [coeff]
  exact le_trans (Nat.add_le_add (Nat.mul_le_mul_left 8 hF) hG) cost

end UOne

open UBound UStar UOne Finset
open scoped List Classical

theorem ulam_single_contraction {n : ℕ} (hn : 5 ≤ n) (F : Fam n)
    (ha : Anti F (n-3)) (e : Fin 5 ↪ Fin n) (hc : cover F e) :
    8 * F.card + (F.filter fun w => ¬ [e 0,e 1,e 2] <+ line w).card ≤
      8 * n.descFactorial (n-3) ∧
    (n.descFactorial (n-3) ≤ F.card →
      ∃ a, F = cylinder a (univ \ {e 0,e 1,e 2})) := by
  have h := UOne.bound hn ha hc
  refine ⟨h,fun hk => to_cylinder hn hk e ?_⟩
  intro w hw
  by_contra ho
  have hp : 0 < (F.filter fun u => ¬ [e 0,e 1,e 2] <+ line u).card :=
    card_pos.mpr ⟨w,mem_filter.mpr ⟨hw,ho⟩⟩
  omega
