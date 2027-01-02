import AFTD.Prelude
import AFTD.Kb.Tcs.UlamLayoutRigidity
import AFTD.Kb.Tcs.UlamThreeTwoOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLiftedBallStrict

/-!
# ulam_three_comparison_rigidity

Topic: combinatorics   Node: 8600ee4ffe2b

Provenance: original. Related work: IN-3974. OP-4544, the three-label case of Conjecture 1 in arXiv:2403.02276 and the question in Section 6 of arXiv:2612.40620. The latter gives a diameter-dependent size threshold. See state/campaigns/ulam_three_anticode/averaging-extension.md and comparison.md. Reuses the reversed lists and full-layout result ulam_layout_rigidity.

Fix n at least three. Let F be a nonempty family of permutations of n labels such that every two members have a common subsequence of length at least three. For each permutation word W, subtract the membership indicator of its reversal from that of W. Suppose there are real numbers c(i,j) for ordered pairs of labels such that, on every permutation W, the sum of c(i,j) over all pairs with i earlier than j in W differs from that indicator difference by strictly less than one quarter in absolute value. Then F is exactly the set of all permutations with one prescribed relative order on some three labels.
-/

namespace UOdd
open UBound ULay UStar Finset
open scoped List Classical
variable {n : ℕ} {F : Fam n} {x y z a b : Fin n} {L R : Row n}

noncomputable def signF (F : Fam n) (L : Row n) : ℝ :=
  (if hit F L then 1 else 0) - (if hit F L.reverse then 1 else 0)

def edge (F : Fam n) (x y : Fin n) : Prop :=
  ∀ P Q : Row n, nice (P ++ x :: y :: Q) →
    signF F (P ++ y :: x :: Q) + 1 ≤ signF F (P ++ x :: y :: Q)

def coherent (F : Fam n) : Prop :=
  ∀ (P Q : Row n) (x y : Fin n), hit F (P ++ x :: y :: Q) →
    ¬hit F (P ++ y :: x :: Q) → edge F x y

private lemma extend {K : Row n} (h : K.Nodup) : ∃ T, nice (K ++ T) := by
  refine ⟨(List.finRange n).diff K,List.subperm_append_diff_self_of_count_le ?_⟩
  intro i hi
  rw [List.count_eq_one_of_mem h hi,List.count_eq_one_of_mem (List.nodup_finRange n)
    (List.mem_finRange i)]

private lemma flipRev (W : Row n) : Flip W W.reverse :=
  ⟨W,[],.refl _,List.nil_sublist _,.refl _,List.nil_sublist _,fun _ h => .inl h⟩

private lemma flipPair (u v : Fin n) : Flip [u,v] [u,v] := by
  refine ⟨[u],[v],by simp,by simp,by simp,by simp,?_⟩
  intro i h
  simpa using h

private lemma force {W U V : Row n} (a₁ : signF F U + 1 ≤ signF F W)
    (a₂ : signF F V + 1 ≤ signF F U) : hit F W := by
  by_contra h
  have lo : -1 ≤ signF F V := by unfold signF; split_ifs <;> norm_num
  have hi : signF F W ≤ 0 := by unfold signF; rw [if_neg h]; split <;> norm_num
  linarith

private lemma pair (xy : edge F x y) (ab : edge F a b)
    (h : nice (L ++ x :: y :: a :: b :: R)) :
    hit F (L ++ x :: y :: a :: b :: R) := by
  have m : nice ((L ++ [y,x]) ++ a :: b :: R) := by
    simpa only [nice,List.append_assoc,List.cons_append,List.nil_append] using
      (((List.Perm.swap x y (a :: b :: R)).append_left L).trans h)
  have e := ab _ _ m
  simp only [List.append_assoc,List.cons_append,List.nil_append] at e
  exact force (xy L _ h) e

private lemma fan (xy : edge F x y) (xz : edge F x z)
    (h : nice (L ++ x :: y :: z :: R)) :
    hit F (L ++ x :: y :: z :: R) := by
  have m : nice ((L ++ [y]) ++ x :: z :: R) := by
    simpa only [nice,List.append_assoc,List.cons_append,List.nil_append] using
      (((List.Perm.swap x y (z :: R)).append_left L).trans h)
  have e := xz _ _ m
  simp only [List.append_assoc,List.cons_append,List.nil_append] at e
  exact force (xy L _ h) e

private lemma fanIn (yx : edge F y x) (zx : edge F z x)
    (h : nice (L ++ y :: z :: x :: R)) :
    hit F (L ++ y :: z :: x :: R) := by
  have m : nice ((L ++ [y]) ++ z :: x :: R) := by simpa [List.append_assoc] using h
  have g : nice (L ++ y :: x :: z :: R) :=
    (((List.Perm.swap z x R).cons y).append_left L).trans h
  have e := zx _ _ m
  simp only [List.append_assoc,List.cons_append,List.nil_append] at e
  exact force e (yx L _ g)

private lemma noFour (hn : 3 ≤ n) (ha : Anti F (n-3))
    (xy : edge F x y) (ab : edge F a b) (h : [x,y,a,b].Nodup) : False := by
  obtain ⟨R,m⟩ := extend h
  have v : nice (R.reverse ++ [a,b,x,y]) := by
    have t : [a,b,x,y].Perm [x,y,a,b] :=
      List.perm_append_comm (l₁:=[a,b]) (l₂:=[x,y])
    exact List.perm_append_comm.trans ((t.append (List.reverse_perm _)).trans m)
  exact exclude hn ha (pair (L:=[]) (R:=R) xy ab m) (pair (L:=R.reverse) (R:=[]) ab xy v)
    (flip_append (A:=[x,y,a,b]) (C:=R) (flip_append (flipPair x y) (flipPair a b)) (flipRev R))

private lemma noFan (hn : 3 ≤ n) (ha : Anti F (n-3))
    (xy : edge F x y) (xz : edge F x z) (h : [x,y,z].Nodup) : False := by
  obtain ⟨R,m⟩ := extend h
  have t : [x,z,y].Perm [x,y,z] := .cons _ (.swap _ _ _)
  have v : nice (R.reverse ++ [x,z,y]) :=
    List.perm_append_comm.trans ((t.append (List.reverse_perm _)).trans m)
  have yz : y ≠ z := by simpa using (List.nodup_cons.mp (List.nodup_cons.mp h).2).1
  exact exclude hn ha (fan (L:=[]) (R:=R) xy xz m) (fan (L:=R.reverse) (R:=[]) xz xy v)
    (flip_append (A:=[x,y,z]) (C:=R) (flip_three t (by simp [Ne.symm yz])) (flipRev R))

private lemma noFanIn (hn : 3 ≤ n) (ha : Anti F (n-3))
    (yx : edge F y x) (zx : edge F z x) (h : [y,z,x].Nodup) : False := by
  obtain ⟨R,m⟩ := extend h
  have t : [z,y,x].Perm [y,z,x] := .swap _ _ _
  have v : nice (R.reverse ++ [z,y,x]) :=
    List.perm_append_comm.trans ((t.append (List.reverse_perm _)).trans m)
  have yz : y ≠ z := fun e => (List.nodup_cons.mp h).1 (by simp [e])
  exact exclude hn ha (fanIn (L:=[]) (R:=R) yx zx m) (fanIn (L:=R.reverse) (R:=[]) zx yx v)
    (flip_append (A:=[y,z,x]) (C:=R) (flip_three t (by simp [Ne.symm yz])) (flipRev R))

private lemma triple (hn : 3 ≤ n) (ha : Anti F (n-3)) :
    ∃ S : Pool n, S.card = 3 ∧ ∀ i j, i ≠ j → edge F i j → i ∈ S ∧ j ∈ S := by
  have all (A : Pool n) (l : A.card ≤ 3) :
      ∃ S : Pool n, A ⊆ S ∧ S.card = 3 := by
    obtain ⟨S,k,_,h⟩ := exists_subsuperset_card_eq (subset_univ A) l (by simpa using hn)
    exact ⟨S,k,h⟩
  by_cases e : ∃ x y, x ≠ y ∧ edge F x y
  · obtain ⟨x,y,ne,xy⟩ := e
    have cut (i j : Fin n) (ij : i ≠ j) (a : edge F i j) :
        i = y ∨ j = x ∨ (i = x ∧ j = y) := by
      by_cases p : i = x
      · subst i
        by_cases q : j = y
        · exact .inr (.inr ⟨rfl,q⟩)
        exact (noFan hn ha xy a (by simp [ne,ij,Ne.symm q])).elim
      by_cases q : j = y
      · subst j
        exact (noFanIn hn ha xy a (by simp [ne,ij,Ne.symm p])).elim
      by_cases u : i = y
      · exact .inl u
      by_cases v : j = x
      · exact .inr (.inl v)
      exact (noFour hn ha xy a (by simp [ne,ij,Ne.symm p,Ne.symm q,Ne.symm u,Ne.symm v])).elim
    by_cases g : ∃ z, z ≠ x ∧ z ≠ y ∧ (edge F y z ∨ edge F z x)
    · obtain ⟨z,zx,zy,ez⟩ := g
      refine ⟨{x,y,z},card_eq_three.mpr ⟨x,y,z,ne,zx.symm,zy.symm,rfl⟩,?_⟩
      intro i j ij a
      simp only [mem_insert,mem_singleton]
      rcases cut i j ij a with h|h|h
      · subst i
        by_cases p : j = x ∨ j = z
        · tauto
        obtain ⟨u,v⟩ := not_or.mp p
        rcases ez with k|k
        · exact (noFan hn ha a k (by simp [ij,zy.symm,v])).elim
        · exact (noFour hn ha a k (by simp [ij,zy.symm,ne.symm,v,u,zx])).elim
      · subst j
        by_cases p : i = y ∨ i = z
        · tauto
        obtain ⟨u,v⟩ := not_or.mp p
        rcases ez with k|k
        · exact (noFour hn ha a k (by simp [ij,u,v,ne,zx.symm,zy.symm])).elim
        · exact (noFanIn hn ha a k (by simp [ij,v,zx])).elim
      · tauto
    obtain ⟨S,h,c⟩ := all {x,y} (by simp [ne])
    refine ⟨S,c,?_⟩
    intro i j ij a
    have hx : x ∈ S := h (by simp)
    have hy : y ∈ S := h (by simp)
    rcases cut i j ij a with h|h|h
    · subst i
      by_cases p : j = x
      · exact ⟨hy,p ▸ hx⟩
      exact (g ⟨j,p,ij.symm,.inl a⟩).elim
    · subst j
      by_cases p : i = y
      · exact ⟨p ▸ hy,hx⟩
      exact (g ⟨i,ij,p,.inr a⟩).elim
    · exact ⟨h.1 ▸ hx,h.2 ▸ hy⟩
  obtain ⟨S,h,c⟩ := all ∅ (by simp)
  exact ⟨S,c,fun i j ij a => (e ⟨i,j,ij,a⟩).elim⟩

private def hide (S : Pool n) (x : Fin n) : Option (Fin n) :=
  if x ∈ S then none else some x

private def covers (F : Fam n) (S : Pool n) (W : Row n) : Prop :=
  ∃ V, hit F V ∧ V.map (hide S) = W.map (hide S)

private lemma move {S : Pool n} (hc : coherent F)
    (h : ∀ i j, i ≠ j → edge F i j → i ∈ S ∧ j ∈ S)
    (e : L.Perm R) (P : Row n) (ok : covers F S (P ++ L)) : covers F S (P ++ R) := by
  induction e generalizing P with
  | nil => exact ok
  | cons x _ ih =>
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      ih (P++[x]) (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using ok)
  | trans _ _ g k => exact k P (g P ok)
  | swap u v r =>
    obtain ⟨W,hw,m⟩ := ok
    simp only [List.map_append,List.map_cons] at m
    obtain ⟨D,T,rfl,f,g⟩ := List.map_eq_append_iff.mp m
    obtain ⟨a,U,rfl,e₁,g⟩ := List.map_eq_cons_iff.mp g
    obtain ⟨b,V,rfl,e₂,g⟩ := List.map_eq_cons_iff.mp g
    by_cases hv : hit F (D ++ b :: a :: V)
    · exact ⟨_,hv,by simp only [List.map_append,List.map_cons,f,g,e₁,e₂]⟩
    have ab : a ≠ b := by rintro rfl; contradiction
    obtain ⟨sa,sb⟩ := h a b ab (hc D V a b hw hv)
    have z : hide S a = hide S b := by simp [hide,sa,sb]
    rw [e₁,e₂] at z
    exact ⟨_,hw,by simp only [List.map_append,List.map_cons,f,g,e₁,e₂,z]⟩

lemma rigidity (hn : 3 ≤ n) (ha : Anti F (n-3)) (hf : F.Nonempty) (hc : coherent F) :
    ∃ S : Pool n, S.card = 3 ∧ ∃ a, F = cylinder a (univ \ S) := by
  obtain ⟨S,c,h⟩ := triple hn ha
  refine ⟨S,c,ulam_layout_rigidity hn S c F ha ?_⟩
  intro p
  obtain ⟨b,hb⟩ := hf
  have q : covers F S ([] ++ line b) := ⟨line b,⟨b,hb,rfl⟩,rfl⟩
  obtain ⟨_,⟨a,h₁,rfl⟩,eq⟩ := move hc h ((line_perm b).trans (line_perm p).symm) [] q
  refine ⟨a,h₁,?_⟩
  simp only [List.nil_append,line,List.map_map,List.map_inj_left] at eq
  intro i hi
  have t : hide S (a (a.symm i)) = hide S (p (a.symm i)) :=
    eq _ (List.mem_finRange _)
  rw [Equiv.apply_symm_apply,hide,if_neg hi,hide] at t
  split at t
  · contradiction
  have j : i = p (a.symm i) := Option.some.inj t
  exact congrArg Fin.val (show p.symm i = a.symm i by simpa using congrArg p.symm j)


noncomputable def score (c : Fin n → Fin n → ℝ) : Row n → ℝ
  | [] => 0
  | x :: r => (r.map (c x)).sum + score c r

private lemma drift (c : Fin n → Fin n → ℝ) (L R : Row n) (x y : Fin n) :
    score c (L ++ x :: y :: R) - score c (L ++ y :: x :: R) = c x y - c y x := by
  induction L with
  | nil => simp only [List.nil_append,score,List.map_cons,List.sum_cons]; ring
  | cons i P ih =>
    have e := (((List.Perm.swap y x R).append_left P).map (c i)).sum_eq
    simp only [List.cons_append,score,e,add_sub_add_left_eq_sub,ih]

lemma linear (hn : 3 ≤ n) (ha : Anti F (n-3))
    (c : Fin n → Fin n → ℝ) (eq : ∀ W, nice W → |score c W - signF F W| < 1/4) : coherent F := by
  intro P Q i j h bad L R t
  have z := drift c P Q i j
  have l := (abs_lt.mp (eq _ h.nice)).1
  have r := (abs_lt.mp (eq _ (((List.Perm.swap i j Q).append_left P).trans h.nice))).2
  have one : signF F (P ++ i :: j :: Q) = 1 := by
    have no : ¬ hit F (P ++ i :: j :: Q).reverse := fun r => exclude hn ha h r (flipRev _)
    simp only [signF,if_pos h,if_neg no,sub_zero]
  have zero : signF F (P ++ j :: i :: Q) ≤ 0 := by
    unfold signF
    rw [if_neg bad]
    split <;> norm_num
  have q := drift c L R i j
  have s := (abs_lt.mp (eq _ t)).2
  have u := (abs_lt.mp (eq _ (((List.Perm.swap i j R).append_left L).trans t))).1
  have strict : signF F (L ++ j :: i :: R) < signF F (L ++ i :: j :: R) := by
    linarith
  unfold signF at strict ⊢
  split_ifs at * <;> norm_num at *

end UOdd

open UBound UStar ULay UOdd Finset

theorem ulam_three_comparison_rigidity {n : ℕ} (hn : 3 ≤ n) (F : Fam n)
    (ha : Anti F (n-3)) (hf : F.Nonempty)
    (lin : ∃ c : Fin n → Fin n → ℝ, ∀ W : Row n, nice W → |score c W - signF F W| < 1/4) :
    ∃ S : Pool n, S.card = 3 ∧ ∃ a, F = cylinder a (univ \ S) := by
  obtain ⟨c,hc⟩ := lin
  exact UOdd.rigidity hn ha hf (UOdd.linear hn ha c hc)
