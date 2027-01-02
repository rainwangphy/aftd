import AFTD.Prelude
import AFTD.Kb.Tcs.UlamThreeTwoOrders
import AFTD.Kb.Tcs.UlamThreeRigidityReduction
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamThreeMissingTraces

/-!
# ulam_layout_rigidity

Topic: combinatorics   Node: 585b9688480e

Provenance: original. Related work: IN-3974, OP-4544. Conjecture 1 of arXiv:2403.02276 and the second question in Section 6 of arXiv:2612.40620. New projection criterion for common subsequences of length three. See state/campaigns/ulam_three_anticode/layout.md. The reversed lists formalism and the size of an ordered triple class come from ulam_three_two_orders and ulam_three_rigidity_reduction.

Let n be an implicit natural number with 3 ≤ n, let S be a UBound.Pool n with S.card = 3, and let F be a UBound.Fam n satisfying UBound.Anti F (n-3), the requirement that any two members have a common subsequence of length at least three. Suppose for every p of type UBound.Word n there exists q in F such that for every label u outside S we have UBound.pos p u = UBound.pos q u. Then there exists a of type UBound.Word n with F = UBound.cylinder a (Finset.univ \ S). The cylinder's second argument is the set of free letters, so this equality says that F consists of exactly the permutations agreeing with a on the relative order of S.
-/

namespace ULay
open UStar UBound Finset
open scoped List

variable {n : ℕ} {F : Fam n} {x y z i j k : Fin n} {A B C D L R : Row n}

def hit (F : Fam n) (l : Row n) : Prop := ∃ p ∈ F, line p = l
def nice (L : Row n) : Prop := L.Perm (List.finRange n)
def mark (A : Row n) (x : Fin n) (B : Row n) (y : Fin n)
    (C : Row n) (z : Fin n) (D : Row n) : Row n := A ++ [x] ++ B ++ [y] ++ C ++ [z] ++ D

def Full (F : Fam n) (S : Pool n) : Prop :=
  ∀ p : Word n, ∃ q ∈ F, ∀ u ∉ S, pos p u = pos q u

lemma hit.nice (h : hit F L) : nice L := by
  obtain ⟨p,_,rfl⟩ := h
  exact line_perm p

lemma exclude (hn : 3 ≤ n) (ha : Anti F (n-3))
    (p : hit F L) (q : hit F R) (h : Flip L R) : False := by
  obtain ⟨a,aF,rfl⟩ := p
  obtain ⟨b,bF,rfl⟩ := q
  have g := flip_bad a b h
  have t := ha a aF b bF
  omega

lemma gather : (mark A x B y C z D).Perm ([x,y,z] ++ (A ++ B ++ C ++ D)) := by
  apply List.perm_iff_count.mpr
  intro t
  simp only [mark, List.count_append, List.count_cons, List.count_nil]
  omega

lemma orient {p : Word n} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ i j k, [i,j,k].Perm [x,y,z] ∧ ∃ A B C D, line p = mark A i B j C k D := by
  have neq {s t} (h : s ≠ t) : pos p s ≠ pos p t :=
    fun e => h (p.symm.injective (Fin.ext e))
  have showone (a b c : Fin n) (perm : [a,b,c].Perm [x,y,z])
      (ord : pos p a < pos p b ∧ pos p b < pos p c) :
      ∃ i j k, [i,j,k].Perm [x,y,z] ∧ ∃ A B C D, line p = mark A i B j C k D :=
    ⟨a,b,c,perm,(starts_iff _ _ _ _).mpr ord⟩
  have p1 := neq xy
  have p2 := neq xz
  have p3 := neq yz
  rcases lt_or_gt_of_ne p1 with h|h
  · rcases lt_or_gt_of_ne p3 with u|u
    · exact showone x y z (.refl _) ⟨h,u⟩
    rcases lt_or_gt_of_ne p2 with v|v
    · exact showone x z y (.cons _ (.swap _ _ _)) ⟨v,u⟩
    exact showone z x y (.trans (.swap _ _ _) (.cons _ (.swap _ _ _))) ⟨v,h⟩
  rcases lt_or_gt_of_ne p2 with u|u
  · exact showone y x z (.swap _ _ _) ⟨h,u⟩
  rcases lt_or_gt_of_ne p3 with v|v
  · exact showone y z x (.trans (.cons _ (.swap _ _ _)) (.swap _ _ _)) ⟨v,u⟩
  exact showone z y x (List.reverse_perm [x,y,z]) ⟨v,h⟩

lemma full (cov : Full F {x,y,z}) (v : nice (mark A x B y C z D)) :
    ∃ i j k, [i,j,k].Perm [x,y,z] ∧ hit F (mark A i B j C k D) := by
  obtain ⟨p,hp⟩ := line_surj v
  obtain ⟨q,hq,fix⟩ := cov p
  let f : Fin n → Fin n := fun u => q (p.symm u)
  have eq : line q = (mark A x B y C z D).map f := by
    rw [← hp,line,line,List.map_map]
    simp [f,Function.comp_def]
  have ps := (gather (x:=x) (y:=y) (z:=z) (A:=A) (B:=B) (C:=C) (D:=D)).symm.trans v
  have dis := List.disjoint_of_nodup_append (ps.symm.nodup (List.nodup_finRange _))
  have keep (E : Row n) (s : E ⊆ A ++ B ++ C ++ D) : E.map f = E := by
    conv => rhs; rw [← List.map_id E]
    apply List.map_congr_left
    intro u hu
    have t : u ∉ ({x,y,z}:Pool n) := by
      intro h
      exact dis (show u ∈ [x,y,z] by simpa using h) (s hu)
    change q (p.symm u) = u
    rw [show p.symm u = q.symm u from Fin.ext (fix u t), Equiv.apply_symm_apply]
  have ea := keep A (by intro a h; simp [h])
  have eb := keep B (by intro a h; simp [h])
  have ec := keep C (by intro a h; simp [h])
  have ed := keep D (by intro a h; simp [h])
  simp only [mark, List.map_append, List.map_cons, List.map_nil, ea, eb, ec, ed] at eq
  change line q = mark A (f x) B (f y) C (f z) D at eq
  have qq := line_perm q
  rw [eq] at qq
  refine ⟨f x,f y,f z,?_,q,hq,eq⟩
  apply List.perm_iff_count.mpr
  intro t
  have e := (gather.symm.trans (qq.trans ps.symm)).count_eq t
  simpa only [List.count_append, Nat.add_right_cancel_iff] using e

lemma perm3 (p : [i,j,k].Perm [x,y,z]) :
    (i=x ∧ j=y ∧ k=z) ∨ (i=y ∧ j=x ∧ k=z) ∨ (i=x ∧ j=z ∧ k=y) ∨
    (i=z ∧ j=x ∧ k=y) ∨ (i=y ∧ j=z ∧ k=x) ∨ (i=z ∧ j=y ∧ k=x) := by
  have m := p.subset (List.mem_cons_self)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  have two {s t u v : Fin n} (h : [s,t].Perm [u,v]) :
      (s=u ∧ t=v) ∨ (s=v ∧ t=u) := by
    have l := h.subset List.mem_cons_self
    simp only [List.mem_cons, List.not_mem_nil, or_false] at l
    rcases l with rfl | rfl
    · exact Or.inl ⟨rfl,by simpa using h.cons_inv⟩
    · exact Or.inr ⟨rfl,by simpa using (h.trans (.swap _ _ _)).cons_inv⟩
  rcases m with rfl|rfl|rfl
  · rcases two p.cons_inv with h|h
    · exact .inl ⟨rfl,h⟩
    · exact .inr (.inr (.inl ⟨rfl,h⟩))
  · rcases two (p.trans (.swap _ _ _)).cons_inv with h|h
    · exact .inr (.inl ⟨rfl,h⟩)
    · exact .inr (.inr (.inr (.inr (.inl ⟨rfl,h⟩))))
  · rcases two (p.trans (.trans (.cons _ (.swap _ _ _)) (.swap _ _ _))).cons_inv with h|h
    · exact .inr (.inr (.inr (.inl ⟨rfl,h⟩)))
    · exact .inr (.inr (.inr (.inr (.inr ⟨rfl,h⟩))))

lemma invert (p : [i,j,k].Perm [x,y,z]) (ne : [i,j,k] ≠ [x,y,z]) :
    ([y,x] <+ [i,j,k] ∧ [z] <+ [i,j,k]) ∨ ([z,y] <+ [i,j,k] ∧ [x] <+ [i,j,k]) := by
  rcases perm3 p with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact (ne rfl).elim
  · left; simp [List.sublist_cons_iff]
  · right; simp [List.sublist_cons_iff]
  · right; simp [List.sublist_cons_iff]
  · left; simp [List.sublist_cons_iff]
  · left; simp [List.sublist_cons_iff]

lemma bridge (hn : 3 ≤ n) (ha : Anti F (n-3))
    (p : hit F (mark A x B y C z D))
    (q : hit F ((C++D).reverse ++ [i,j,k] ++ (A++B).reverse))
    (e : [i,j,k].Perm [x,y,z]) : [i,j,k] = [x,y,z] := by
  by_contra ne
  apply exclude hn ha p q
  rcases invert e ne with ⟨two,one⟩|⟨two,one⟩
  · refine ⟨A ++ [x,y] ++ (C++D), B ++ [z], ?_, ?_, ?_, ?_, ?_⟩
    · have a := (((List.sublist_append_left (A ++ [x]) B).append_right [y]).append_right C)
      have b := (a.trans (List.sublist_append_left _ [z])).append_right D
      simpa only [mark,List.append_assoc,List.cons_append,List.nil_append] using b
    · have a := ((List.sublist_append_right (A ++ [x]) B).trans
        (List.sublist_append_left _ [y])).trans (List.sublist_append_left _ C)
      exact (a.append_right [z]).trans (List.sublist_append_left _ D)
    · simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.append_assoc,List.cons_append,List.nil_append] using
        ((two.append_left (C++D).reverse).append (List.sublist_append_right B.reverse A.reverse))
    · simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.append_assoc,
        List.cons_append,List.nil_append] using
        ((one.trans (List.sublist_append_right (C++D).reverse _)).append
          (List.sublist_append_left B.reverse A.reverse))
    · intro t h
      simp only [mark,List.mem_append,List.mem_cons,List.not_mem_nil] at h ⊢
      tauto
  · refine ⟨A ++ B ++ [y,z] ++ D, [x] ++ C, ?_, ?_, ?_, ?_, ?_⟩
    · have a := (((List.sublist_append_left A [x]).append_right B).append_right [y])
      have b := ((a.trans (List.sublist_append_left _ C)).append_right [z]).append_right D
      simpa only [mark,List.append_assoc,List.cons_append,List.nil_append] using b
    · have a := ((List.sublist_append_right A [x]).trans
        (List.sublist_append_left _ B)).trans (List.sublist_append_left _ [y])
      exact ((a.append_right C).trans (List.sublist_append_left _ [z])).trans
        (List.sublist_append_left _ D)
    · simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.append_assoc,
        List.cons_append,List.nil_append] using
        (((List.sublist_append_left D.reverse C.reverse).append two).append_right (A++B).reverse)
    · simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.append_assoc,
        List.cons_append,List.nil_append] using
        (((List.sublist_append_right D.reverse C.reverse).append one).trans
          (List.sublist_append_left _ (A++B).reverse))
    · intro t h
      simp only [mark,List.mem_append,List.mem_cons,List.not_mem_nil] at h ⊢
      tauto

lemma block (cov : Full F {x,y,z}) (v : nice (L ++ [x,y,z] ++ R)) :
    ∃ i j k, [i,j,k].Perm [x,y,z] ∧ hit F (L ++ [i,j,k] ++ R) := by
  have e : nice (mark L x [] y [] z R) := by
    simpa only [mark,List.append_assoc,List.cons_append,List.nil_append] using v
  simpa only [mark,List.append_assoc,List.cons_append,List.nil_append] using full cov e

lemma opposite (hn : 3 ≤ n) (ha : Anti F (n-3)) (cov : Full F {x,y,z})
    (p : hit F (mark A x B y C z D)) :
    hit F ((C++D).reverse ++ [x,y,z] ++ (A++B).reverse) := by
  have nv : nice ((C++D).reverse ++ [x,y,z] ++ (A++B).reverse) := by
    refine List.Perm.trans ?_ p.nice
    apply List.perm_iff_count.mpr
    intro t
    simp only [mark, List.count_append,List.count_reverse,List.count_cons,List.count_nil]
    omega
  obtain ⟨u,v,w,e,q⟩ := block cov nv
  rwa [bridge hn ha p q e] at q

lemma spread (hn : 3 ≤ n) (ha : Anti F (n-3)) (cov : Full F {x,y,z})
    (p : hit F ((C++D).reverse ++ [x,y,z] ++ (A++B).reverse)) :
    hit F (mark A x B y C z D) := by
  have nv : nice (mark A x B y C z D) := by
    refine List.Perm.trans ?_ p.nice
    apply List.perm_iff_count.mpr
    intro t
    simp only [mark, List.count_append,List.count_reverse,List.count_cons,List.count_nil]
    omega
  obtain ⟨u,v,w,e,q⟩ := full cov nv
  have eq := bridge hn ha q p e.symm
  simp only [List.cons.injEq, and_true] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  exact q

lemma change_mark (perm : [i,j,k].Perm [x,y,z]) :
    ({i,j,k} : Pool n) = {x,y,z} := by
  ext t
  simpa using (perm.mem_iff (a:=t))

lemma split (hn : 3 ≤ n) (ha : Anti F (n-3)) (cov : Full F {x,y,z})
    (p : hit F (L ++ [x,y,z] ++ R)) :
    hit F (L ++ [x,y] ++ R ++ [z]) := by
  have t : hit F (mark L x [] y [] z R) := by
    simpa only [mark,List.append_assoc,List.cons_append,List.nil_append] using p
  have h := opposite hn ha cov t
  have v := spread (A:=L) (B:=[]) (C:=R) (D:=[]) hn ha cov (by simpa using h)
  simpa only [mark,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using v

lemma across_aux (L R : Row n) {t : Fin n}
    (hi : [k,t].Perm [x,y]) (hj : [z,t].Perm [i,j]) :
    Flip (L ++ [x,y] ++ R ++ [z]) ([i,j] ++ R.reverse ++ [k] ++ L.reverse) := by
  have a : [k] <+ [x,y] := List.singleton_sublist.mpr (hi.subset List.mem_cons_self)
  have b : [z] <+ [i,j] := List.singleton_sublist.mpr (hj.subset List.mem_cons_self)
  have c : [t] <+ [x,y] := List.singleton_sublist.mpr (hi.subset (by simp))
  have d : [t] <+ [i,j] := List.singleton_sublist.mpr (hj.subset (by simp))
  refine ⟨L ++ [k] ++ R ++ [z],[t],((a.append_left L).append_right R).append_right [z],
    ?_,?_,?_,?_⟩
  · exact ((c.trans (List.sublist_append_right L _)).trans
      (List.sublist_append_left _ R)).trans (List.sublist_append_left _ _)
  · simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.append_assoc,
      List.cons_append,List.nil_append] using
        (((b.append_right R.reverse).append_right [k]).append_right L.reverse)
  · simpa only [List.reverse_cons,List.reverse_nil,List.nil_append] using
      (((d.trans (List.sublist_append_left _ R.reverse)).trans
        (List.sublist_append_left _ [k])).trans (List.sublist_append_left _ L.reverse))
  · intro a' h
    have m : a' ∈ [x,y] ↔ a' ∈ [k,t] := hi.symm.mem_iff
    simp only [List.mem_append] at h
    rw [m] at h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at h ⊢
    tauto

lemma across_swap (L R : Row n) :
    Flip (L ++ [x,y] ++ R ++ [z]) ([y,x,z] ++ (L++R).reverse) := by
  refine ⟨L ++ [x,y], R ++ [z], ?_, List.sublist_append_right _ R |>.append_right _,?_,?_,?_⟩
  · exact (List.sublist_append_left _ R).trans (List.sublist_append_left _ [z])
  · simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.append_assoc,
      List.cons_append,List.nil_append] using
      (List.sublist_append_right (z :: R.reverse) L.reverse).append_left [y,x]
  · simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.append_assoc,
      List.cons_append,List.nil_append] using
      (List.sublist_append_left (z :: R.reverse) L.reverse).trans
        (List.sublist_append_right [y,x] _)
  · intro t h
    simp only [List.mem_append] at h ⊢
    tauto

lemma front (hn : 3 ≤ n) (ha : Anti F (n-3)) (cov : Full F {x,y,z})
    (p : hit F (L ++ [x,y,z] ++ R)) :
    hit F ([x,y,z] ++ (L++R).reverse) := by
  have nv : nice ([] ++ [x,y,z] ++ (L++R).reverse) := by
    refine List.Perm.trans ?_ p.nice
    apply List.perm_iff_count.mpr
    intro t
    simp only [List.count_append,List.count_reverse,List.count_nil]
    omega
  obtain ⟨i,j,k,e,q⟩ := block cov nv
  rw [List.nil_append] at q
  have h := split hn ha cov p
  have cov' : Full F {i,j,k} := (change_mark e).symm ▸ cov
  have pq : hit F (mark [] i [] j [] k (L++R).reverse) := by
    simpa only [mark,List.append_assoc,List.cons_append,List.nil_append] using q
  have qq := opposite hn ha cov' pq
  have q' : hit F ([i,j] ++ R.reverse ++ [k] ++ L.reverse) := by
    have t := spread (A:=[]) (B:=[]) (C:=R.reverse) (D:=L.reverse)
      hn ha cov' (by simpa using qq)
    simpa only [mark,List.append_assoc,List.cons_append,List.nil_append] using t
  rcases perm3 e with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact q
  · exact (exclude hn ha h q (across_swap L R)).elim
  · exact (exclude hn ha h q' (across_aux L R (.swap _ _ _) (.swap _ _ _))).elim
  · exact (exclude hn ha h q' (across_aux L R (.swap _ _ _) (.refl _))).elim
  · exact (exclude hn ha h q' (across_aux L R (.refl _) (.swap _ _ _))).elim
  · exact (exclude hn ha h q' (across_aux L R (.refl _) (.refl _))).elim

lemma flip_append (h : Flip A B) (g : Flip C D) : Flip (A++C) (D++B) := by
  obtain ⟨a,b,sa,sb,ra,rb,ca⟩ := h
  obtain ⟨c,d,sc,sd,rc,rd,cc⟩ := g
  refine ⟨a++c,b++d,sa.append sc,sb.append sd,?_,?_,?_⟩
  · rw [List.reverse_append]
    exact rc.append ra
  · rw [List.reverse_append]
    exact rd.append rb
  · intro i hi
    simp only [List.mem_append] at hi ⊢
    rcases hi with h|h
    · exact (ca i h).imp Or.inl Or.inl
    · exact (cc i h).imp Or.inr Or.inr

lemma flip_three (p : [i,j,k].Perm [x,y,z]) (ne : [i,j,k] ≠ [x,y,z]) :
    Flip [x,y,z] [i,j,k] := by
  rcases invert p ne with ⟨two,one⟩|⟨two,one⟩
  · exact ⟨[x,y],[z],by simp [List.sublist_cons_iff],by simp,two,one,
      by intro t ht; simp at ht ⊢; tauto⟩
  · exact ⟨[y,z],[x],by simp,by simp,two,one,
      by intro t ht; simp at ht ⊢; tauto⟩

lemma flip_adj (L R : Row n) (u v : Fin n) :
    Flip (L ++ u :: v :: R) (L ++ v :: u :: R).reverse := by
  refine ⟨L ++ u :: R,[v],?_,?_,?_,?_,?_⟩
  · exact (List.cons_sublist_cons.mpr (List.sublist_cons_of_sublist _ (List.Sublist.refl _))).append_left _
  · simp
  · exact ((List.sublist_cons_of_sublist _ (List.Sublist.refl _)).append_left L).reverse
  · exact (show [v] <+ L ++ v :: u :: R by simp).reverse
  · intro t ht
    simp at ht ⊢
    tauto

lemma carry (hn : 3 ≤ n) (ha : Anti F (n-3)) (cov : Full F {x,y,z})
    (p : hit F ([x,y,z] ++ L)) (e : R.Perm L) (g : Flip L R.reverse) :
    hit F ([x,y,z] ++ R) := by
  have nv : nice (R.reverse ++ [x,y,z] ++ []) := by
    rw [List.append_nil]
    exact ((List.perm_append_comm.trans
      (((List.reverse_perm R).trans e).append_left [x,y,z])).trans p.nice)
  obtain ⟨i,j,k,t,q⟩ := block cov nv
  rw [List.append_nil] at q
  have eq : [i,j,k] = [x,y,z] := by
    by_contra ne
    exact exclude hn ha p q (flip_append (flip_three t ne) g)
  rw [eq] at q
  have r := spread (A:=[]) (B:=[]) (C:=[]) (D:=R) hn ha cov (by simpa using q)
  simpa [mark] using r

lemma transport (hn : 3 ≤ n) (ha : Anti F (n-3)) (cov : Full F {x,y,z})
    (e : L.Perm R) (P : Row n) (p : hit F ([x,y,z] ++ (P++L))) :
    hit F ([x,y,z] ++ (P++R)) := by
  induction e generalizing P with
  | nil => exact p
  | cons x _ ih =>
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      ih (P++[x]) (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using p)
  | swap u v r => exact carry hn ha cov p ((List.Perm.swap _ _ _).append_left _) (flip_adj _ _ _ _)
  | trans _ _ a b => exact b _ (a _ p)

lemma to_front (hn : 3 ≤ n) (ha : Anti F (n-3)) (cov : Full F {x,y,z})
    (p : hit F (mark A x B y C z D)) :
    hit F ([x,y,z] ++ (A++B++C++D)) := by
  have q := front hn ha cov (opposite hn ha cov p)
  simpa [List.append_assoc] using q

lemma constant (hn : 3 ≤ n) (ha : Anti F (n-3)) (cov : Full F {x,y,z})
    (p : hit F ([x,y,z] ++ L)) (e : [i,j,k].Perm [x,y,z])
    (q : hit F (mark A i B j C k D)) : [i,j,k] = [x,y,z] := by
  have cov' : Full F {i,j,k} := (change_mark e).symm ▸ cov
  let R := A ++ B ++ C ++ D
  have h : hit F ([i,j,k] ++ R) := to_front hn ha cov' q
  have r : L.Perm R := by
    have u := p.nice.trans h.nice.symm
    have m : ([i,j,k] ++ L).Perm ([i,j,k] ++ R) := (e.append_right _).trans u
    exact m.cons_inv.cons_inv.cons_inv
  have pp := transport hn ha cov r [] p
  have d : hit F (mark [] i [] j [] k R) := by
    simpa [mark] using h
  have t : hit F (R.reverse ++ [i,j,k]) := by simpa using opposite hn ha cov' d
  by_contra ne
  have fl : Flip R R.reverse := ⟨R,[],.refl _,List.nil_sublist _,.refl _,
    List.nil_sublist _,fun _ ht => .inl ht⟩
  exact exclude hn ha pp t (flip_append (flip_three e ne) fl)

lemma finish (hn : 3 ≤ n) (ha : Anti F (n-3)) (cov : Full F {x,y,z})
    (p : hit F ([x,y,z] ++ L)) :
    ∃ a, F = cylinder a (univ \ {x,y,z}) := by
  have ord : pos (Classical.choose p) x < pos (Classical.choose p) y ∧
      pos (Classical.choose p) y < pos (Classical.choose p) z := by
    apply (starts_iff _ _ _ _).mp
    exact ⟨[],[],[],L,(Classical.choose_spec p).2⟩
  have xy : x ≠ y := fun h => ord.1.ne (congrArg _ h)
  have xz : x ≠ z := fun h => (ord.1.trans ord.2).ne (congrArg _ h)
  have yz : y ≠ z := fun h => ord.2.ne (congrArg _ h)
  have pure (b) (hb : b ∈ F) : pos b x < pos b y ∧ pos b y < pos b z := by
    obtain ⟨i,j,k,e,A,B,C,D,h⟩ := orient (p:=b) xy xz yz
    have eq := constant hn ha cov p e (A:=A) (B:=B) (C:=C) (D:=D) ⟨b,hb,h⟩
    simp only [List.cons.injEq, and_true] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    exact (starts_iff _ _ _ _).mp ⟨A,B,C,D,h⟩
  have sub : UAlts.tri x y z ⊆ F := by
    intro b hb
    obtain ⟨A,B,C,D,h⟩ := (starts_iff x y z b).mpr (mem_filter.mp hb).2
    change line b = mark A x B y C z D at h
    obtain ⟨i,j,k,e,g⟩ := full cov (A:=A) (B:=B) (C:=C) (D:=D)
      (by rw [← h]; exact line_perm b)
    have eq := constant hn ha cov p e g
    simp only [List.cons.injEq, and_true] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    obtain ⟨a,ha,hg⟩ := g
    rwa [line_inj (h.trans hg.symm)]
  exact (ulam_three_two_orders hn x y z x y z rfl F ha
    (fun b hb => .inl (pure b hb))).2
      ((UAlts.tri_size x y z xy xz yz hn).symm.le.trans (card_le_card sub))

end ULay

theorem ulam_layout_rigidity {n : ℕ} (hn : 3 ≤ n) (S : UBound.Pool n) (hs : S.card = 3)
    (F : UBound.Fam n) (ha : UBound.Anti F (n-3))
    (full : ∀ p : UBound.Word n, ∃ q ∈ F, ∀ u ∉ S, UBound.pos p u = UBound.pos q u) :
    ∃ a : UBound.Word n, F = UBound.cylinder a (Finset.univ \ S) := by
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := Finset.card_eq_three.mp hs
  obtain ⟨b,hb,_⟩ := full (Equiv.refl _)
  obtain ⟨i,j,k,e,A,B,C,D,h⟩ := ULay.orient (p:=b) xy xz yz
  rw [← ULay.change_mark e] at full ⊢
  have v : ULay.hit F (ULay.mark A i B j C k D) := ⟨b,hb,h⟩
  exact ULay.finish hn ha full (ULay.to_front hn ha full v)
