import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.SplitSidesProjectionLossAndSquares
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTriangleStructure
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSingleExtensionTripleBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTriangleLoss

/-!
# two_weakly_compatible_five_fan_loss

Topic: combinatorics   Node: 517333bd963a

Provenance: original. Related work: OP-3554. The six-label obstruction and projection are in arXiv:2612.01710 §2 and Appendix A. Uses the one-fan argument and derivative hierarchy of AFTD 2026-12-13-op-2807-3. The angle involving the two residual labels is suggested by experiments 92553, 93032 and 93036. The singleton case uses the equality part of the triangle estimate.

For any n ≥ 8, let S be a finite family of subsets of Fin n satisfying split_sides_two_weakly_compatible. Let x,y,a,b,c,z be pairwise distinct labels. Every member of S omits z. Say that U is represented if U belongs to S OR its complement belongs to S, with either orientation allowed independently for each U. Every subset of size at most two, including the empty set, is represented. Assume there are no four distinct labels u,v,w,t with all three sets {u,v,w}, {u,v,t}, {u,w,t} represented. Suppose {x,y,a,b}, {x,y,a,c} and {x,y,b,c} are represented. Then either at most 3n−7 members B of S omit x and have the property that B with x added belongs to S, or at most 3n−7 members B of S omit y and have the property that B with y added belongs to S, or both.
-/

namespace SplitFive
open Finset SplitPuncture OP2807.Bridge

variable {m n : ℕ} {S : Finset (Finset (Fin n))} {y : Fin n}

/-- Pull the surviving labels back to the smaller ground set. -/
def shrink (g : Fin m ↪ Fin n) (U : Finset (Fin n)) :=
  univ.filter fun i : Fin m => g i ∈ U

variable (g : Fin m ↪ Fin n)

lemma mem_shrink (U : Finset (Fin n)) (i : Fin m) : i ∈ shrink g U ↔ g i ∈ U := by
  simp [shrink]

lemma shrink_compat (ok : split_sides_two_weakly_compatible S) :
    split_sides_two_weakly_compatible (S.image (shrink g)) := by
  rintro ⟨p,q,A,pq,pa,qa,sz,w⟩
  apply ok
  refine ⟨g p,g q,A.map g,g.injective.ne pq,by simpa using pa,
    by simpa using qa,by simpa using sz,?_⟩
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
  obtain ⟨D,hD,e,t⟩ := w i hi
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hD
  refine ⟨B,hB,by simpa only [mem_shrink] using e,?_⟩
  intro b hb
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
  simpa only [mem_shrink,g.injective.eq_iff] using t j hj

lemma shrink_back (out : ∀ i, g i ≠ y) (cov : ∀ j, j ≠ y → ∃ i, g i = j)
    (U : Finset (Fin n)) : (shrink g U).map g = U.erase y := by
  ext j
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_map.mp h
    exact mem_erase.mpr ⟨out i,(mem_shrink g U i).mp hi⟩
  · intro h
    obtain ⟨jy,jU⟩ := mem_erase.mp h
    obtain ⟨i,e⟩ := cov j jy
    exact mem_map.mpr ⟨i,(mem_shrink g U i).mpr (by rwa [e]),e⟩

lemma shrink_face (out : ∀ i, g i ≠ y) (cov : ∀ j, j ≠ y → ∃ i, g i = j)
    (S : Finset (Finset (Fin n))) (p : Fin m) :
    (face (del S y) (g p)).card ≤ (face (S.image (shrink g)) p).card := by
  have down (U : Finset (Fin n)) (h : U ∈ del S y) : shrink g U ∈ S.image (shrink g) := by
    obtain ⟨B,b,rfl⟩ := mem_image.mp h
    refine mem_image.mpr ⟨B,b,?_⟩
    ext i
    simp only [mem_shrink,mem_erase]
    exact ⟨fun a => ⟨out i,a⟩,fun a => a.2⟩
  have sub : face (del S y) (g p) ⊆
      (face (S.image (shrink g)) p).image (fun B => B.map g) := by
    intro U hU
    obtain ⟨a,b,c⟩ := mem_face.mp hU
    have ins : shrink g (insert (g p) U) = insert p (shrink g U) := by
      ext j
      simp only [mem_shrink,mem_insert,g.injective.eq_iff]
    refine mem_image.mpr ⟨shrink g U,mem_face.mpr ⟨down U a,
      fun e => b ((mem_shrink g U p).mp e),ins ▸ down _ c⟩,?_⟩
    exact (shrink_back g out cov U).trans (erase_eq_of_notMem (mem_del.mp a).1)
  exact (card_le_card sub).trans card_image_le

lemma shrink_quad (out : ∀ i, g i ≠ y) (p a b : Fin m)
    (h : Side S {g p,y,g a,g b}) :
    Side (S.image (shrink g)) {p,a,b} := by
  have e : shrink g {g p,y,g a,g b} = {p,a,b} := by
    ext i
    simp only [mem_shrink,mem_insert,mem_singleton,g.injective.eq_iff,out i,false_or]
  rw [← e]
  rcases h with h|h
  · exact Or.inl (mem_image_of_mem _ h)
  refine Or.inr (mem_image.mpr ⟨_,h,?_⟩)
  ext i
  simp only [mem_shrink,mem_compl]

lemma lift_side (out : ∀ i, g i ≠ y) (cov : ∀ j, j ≠ y → ∃ i, g i = j)
    (B : Finset (Fin m)) (h : Side (S.image (shrink g)) B) :
    Side S (B.map g) ∨ Side S (insert y (B.map g)) := by
  have pre : ∃ U, Side S U ∧ shrink g U = B := by
    rcases h with h|h
    · obtain ⟨U,u,e⟩ := mem_image.mp h
      exact ⟨U,Or.inl u,e⟩
    obtain ⟨U,u,e⟩ := mem_image.mp h
    refine ⟨Uᶜ,(show Side S U from Or.inl u).flip,?_⟩
    have t : shrink g Uᶜ = (shrink g U)ᶜ := by
      ext i
      simp only [mem_shrink,mem_compl]
    rw [t,e,compl_compl]
  obtain ⟨U,u,rfl⟩ := pre
  rw [shrink_back g out cov]
  by_cases hy : y ∈ U
  · exact Or.inr (by rwa [insert_erase hy])
  exact Or.inl (by rwa [erase_eq_of_notMem hy])

lemma lift_cap (out : ∀ i, g i ≠ y) (cov : ∀ j, j ≠ y → ∃ i, g i = j)
    {R : Finset (Fin m)} {p a d : Fin m}
    (h : {d} ∈ SplitTriangle.caps (S.image (shrink g)) R p a) :
    Side S {g p,g d,g a} ∨ Side S {g p,y,g d,g a} := by
  have h₁ : Side (S.image (shrink g)) {p,a,d} := (SplitTriangle.mem_caps.mp h).2.2
  have e : ({p,a,d} : Finset (Fin m)) = {p,d,a} := by ext i; simp [or_comm]
  rw [e] at h₁
  have t := lift_side g out cov _ h₁
  rw [map_insert,map_insert,map_singleton,insert_comm y (g p)] at t
  exact t

set_option maxHeartbeats 1000000 in
theorem five_lift (S : Finset (Finset (Fin n))) (x y a b c z : Fin n)
    (ok : split_sides_two_weakly_compatible S) (norm : ∀ U ∈ S, z ∉ U)
    (nd : [x,y,a,b,c,z].Nodup)
    (ab : Side S {x,y,a,b}) (ac : Side S {x,y,a,c}) (bc : Side S {x,y,b,c}) :
    (face (del S y) x).card ≤ 3*n - 9 ∧
    ((face (del S y) x).card = 3*n - 9 →
      ∃ d : Fin n, d ∉ ({x,y,a,b,c} : Finset (Fin n)) ∧
        ∀ p ∈ ({a,b,c} : Finset (Fin n)), Side S {x,d,p} ∨ Side S {x,y,d,p}) := by
  cases n with
  | zero => exact Fin.elim0 x
  | succ m =>
    let f : Fin m ↪ Fin (m+1) := ⟨y.succAbove,Fin.succAbove_right_injective⟩
    have out (i : Fin m) : f i ≠ y := Fin.succAbove_ne y i
    have cov (j : Fin (m+1)) (w : j ≠ y) : ∃ i, f i = j := Fin.exists_succAbove_eq w
    simp at nd
    obtain ⟨P,rfl⟩ := cov x (by grind)
    obtain ⟨A,rfl⟩ := cov a (by grind)
    obtain ⟨B,rfl⟩ := cov b (by grind)
    obtain ⟨C,rfl⟩ := cov c (by grind)
    obtain ⟨Z,rfl⟩ := cov z (by grind)
    have nod : [P,A,B,C].Nodup := by simp; grind
    have pz : P ≠ Z := by grind
    have root : ∀ U ∈ S.image (shrink f), Z ∉ U := by
      intro U hU
      obtain ⟨V,hV,rfl⟩ := mem_image.mp hU
      exact fun e => norm V hV ((mem_shrink f V Z).mp e)
    obtain ⟨le,eq⟩ := two_weakly_compatible_triangle_structure.1
      (S.image (shrink f)) P A B C Z (shrink_compat f ok) pz root nod
      (shrink_quad f out P A B ab) (shrink_quad f out P A C ac) (shrink_quad f out P B C bc)
    have lower := shrink_face f out cov S P
    refine ⟨by omega,?_⟩
    intro cost
    obtain ⟨⟨d,hd,da,db,dc⟩,_⟩ := eq (by omega)
    refine ⟨f d,?_,?_⟩
    · simp only [mem_compl,mem_insert,mem_singleton] at hd
      simpa only [mem_insert,mem_singleton,f.injective.eq_iff,out d,false_or] using hd
    · intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl
      · exact lift_cap f out cov da
      · exact lift_cap f out cov db
      · exact lift_cap f out cov dc

end SplitFive


namespace SplitFive
open Finset SplitPuncture OP2807.Bridge

variable {n : ℕ} {S : Finset (Finset (Fin n))} {P B : Finset (Fin n)}
  {x y a b c z : Fin n}

/-- Orient a split of the survivors so that at least two tags are absent. -/
def orient (x y : Fin n) (P B : Finset (Fin n)) : Finset (Fin n) :=
  if (B ∩ P).card ≤ 1 then B else ({x,y} : Finset (Fin n))ᶜ \ B

def Lifts (S : Finset (Finset (Fin n))) (x y : Fin n) (B : Finset (Fin n)) : Prop :=
  Side S B ∧ Side S (insert x B) ∧ Side S (insert y B) ∧ Side S (insert x (insert y B))

def Base (S : Finset (Finset (Fin n))) (x y : Fin n) (P B : Finset (Fin n)) : Prop :=
  B ⊆ ({x,y} : Finset (Fin n))ᶜ ∧ (B ∩ P).card ≤ 1 ∧ (B \ P).card ≤ 1 ∧
  Lifts S x y B

lemma square_data (h : B ∈ face (face S x) y) :
    B ∈ S ∧ B ⊆ ({x,y} : Finset (Fin n))ᶜ ∧ Lifts S x y B := by
  obtain ⟨u,ny,v⟩ := mem_face.mp h
  obtain ⟨b,nx,sx⟩ := mem_face.mp u
  obtain ⟨sy,_,sxy⟩ := mem_face.mp v
  refine ⟨b,?_,⟨Or.inl b,Or.inl sx,Or.inl sy,Or.inl sxy⟩⟩
  intro i hi
  simp [ne_of_mem_of_not_mem hi nx,ne_of_mem_of_not_mem hi ny]

lemma orient_inj (P : Finset (Fin n)) (root : ∀ A ∈ S, z ∉ A) (zx : z ≠ x) (zy : z ≠ y) :
    Set.InjOn (orient x y P) (↑(face (face S x) y)) := by
  let U := ({x,y} : Finset (Fin n))ᶜ
  let back := fun T : Finset (Fin n) => if z ∈ T then U \ T else T
  have undo (A) (h : A ∈ face (face S x) y) : back (orient x y P A) = A := by
    obtain ⟨s,sub,_⟩ := square_data h
    have za := root A s
    by_cases test : (A ∩ P).card ≤ 1
    · simp [orient,test,back,za]
    rw [orient,if_neg test]
    have hit : z ∈ U \ A := by simp [U,zx,zy,za]
    change (if z ∈ U \ A then U \ (U \ A) else U \ A) = A
    rw [if_pos hit]
    ext i
    by_cases hi : i ∈ A
    · have iu : i ∈ U := sub hi
      simp [hi,iu]
    · simp only [mem_sdiff]
      tauto
  intro A ha D hd eq
  exact (undo A ha).symm.trans ((congrArg back eq).trans (undo D hd))

lemma Lifts.reverse (h : Lifts S x y B) (xy : x ≠ y)
    (sub : B ⊆ ({x,y} : Finset (Fin n))ᶜ) :
    Lifts S x y (({x,y} : Finset (Fin n))ᶜ \ B) := by
  let D := ({x,y} : Finset (Fin n))ᶜ \ B
  have nx : x ∉ B := fun h => mem_compl.mp (sub h) (by simp)
  have ny : y ∉ B := fun h => mem_compl.mp (sub h) (by simp)
  have empty : D = (insert x (insert y B))ᶜ := by
    ext i
    simp only [D,mem_sdiff,mem_compl,mem_insert,mem_singleton]
    tauto
  have left : insert x D = (insert y B)ᶜ := by
    ext i
    by_cases t : i = x
    · subst i
      simp [xy,nx]
    simp only [D,mem_insert,mem_sdiff,mem_compl,mem_singleton]
    tauto
  have right : insert y D = (insert x B)ᶜ := by
    ext i
    by_cases t : i = y
    · subst i
      simp [xy.symm,ny]
    simp only [D,mem_insert,mem_sdiff,mem_compl,mem_singleton]
    tauto
  have full : insert x (insert y D) = Bᶜ := by
    rw [right]
    ext i
    by_cases t : i = x
    · subst i
      simp [nx]
    simp [t]
  obtain ⟨s,sx,sy,sxy⟩ := h
  change Lifts S x y D
  unfold Lifts
  exact ⟨empty.symm ▸ sxy.flip,left.symm ▸ sy.flip,right.symm ▸ sx.flip,full.symm ▸ s.flip⟩

lemma orient_spec (h : B ∈ face (face S x) y) (xy : x ≠ y)
    (sz : P.card = 3) (hp : P ⊆ ({x,y} : Finset (Fin n))ᶜ) :
    orient x y P B ⊆ ({x,y} : Finset (Fin n))ᶜ ∧
    (orient x y P B ∩ P).card ≤ 1 ∧ Lifts S x y (orient x y P B) := by
  obtain ⟨_,sub,lift⟩ := square_data h
  unfold orient
  split
  · exact ⟨sub,by assumption,lift⟩
  refine ⟨sdiff_subset,?_,lift.reverse xy sub⟩
  have eq : (({x,y} : Finset (Fin n))ᶜ \ B) ∩ P = P \ B := by
    ext i
    by_cases m : i ∈ P
    · simp only [mem_inter,mem_sdiff,m,hp m,true_and,and_true]
    · simp [m]
  rw [eq]
  have cnt := card_sdiff_add_card_inter P B
  rw [inter_comm P B] at cnt
  omega

set_option maxHeartbeats 600000 in
lemma outer_fan (hd : [x,y,a,b,c,z].Nodup)
    (hab : Side S {x,y,a,b}) (hac : Side S {x,y,a,c}) (hbc : Side S {x,y,b,c}) :
    Fan S (insert x (insert y ({a,b,c} : Finset (Fin n))))ᶜ {a,b,c} := by
  simp at hd
  refine ⟨card_eq_three.mpr ⟨a,b,c,by grind,by grind,by grind,rfl⟩,?_,?_⟩
  · refine disjoint_left.mpr ?_
    intro i hi mi
    exact mem_compl.mp hi (mem_insert_of_mem (mem_insert_of_mem mi))
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with hi|hi|hi <;> subst i
  · have e : insert a (insert x (insert y ({a,b,c} : Finset (Fin n))))ᶜ =
        ({x,y,b,c} : Finset (Fin n))ᶜ := by
      ext k
      simp only [mem_insert,mem_singleton,mem_compl]
      grind
    rw [e]
    exact hbc.flip
  · have e : insert b (insert x (insert y ({a,b,c} : Finset (Fin n))))ᶜ =
        ({x,y,a,c} : Finset (Fin n))ᶜ := by
      ext k
      simp only [mem_insert,mem_singleton,mem_compl]
      grind
    rw [e]
    exact hac.flip
  · have e : insert c (insert x (insert y ({a,b,c} : Finset (Fin n))))ᶜ =
        ({x,y,a,b} : Finset (Fin n))ᶜ := by
      ext k
      simp only [mem_insert,mem_singleton,mem_compl]
      grind
    rw [e]
    exact hab.flip

/-- Two outside labels would anchor a comparison between the two single lifts.
Their traces differ in opposite directions at the free coordinates. -/
lemma outside (f : Fan S (insert x (insert y P))ᶜ P)
    (ok : split_sides_two_weakly_compatible S) (xy : x ≠ y)
    (xp : x ∉ P) (yp : y ∉ P) (sub : B ⊆ ({x,y} : Finset (Fin n))ᶜ)
    (thin : (B ∩ P).card ≤ 1) (sx : Side S (insert x B)) (sy : Side S (insert y B)) :
    (B \ P).card ≤ 1 := by
  by_contra! big
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp big
  have nx : x ∉ B := fun h => mem_compl.mp (sub h) (by simp)
  have ny : y ∉ B := fun h => mem_compl.mp (sub h) (by simp)
  have same : insert x B ∩ P = insert y B ∩ P := by
    ext i
    by_cases m : i ∈ P
    · simp [m,ne_of_mem_of_not_mem m xp,ne_of_mem_of_not_mem m yp]
    · simp [m]
  have miss : 1 < (P \ insert x B).card := by
    have eq : P \ insert x B = P \ B := by
      ext i
      by_cases m : i ∈ P
      · simp [m,ne_of_mem_of_not_mem m xp]
      · simp [m]
    rw [eq]
    have s := card_sdiff_add_card_inter P B
    rw [inter_comm P B,f.1] at s
    omega
  have inside (i) (m : i ∈ B \ P) : i ∈ insert x B ∩ (insert x (insert y P))ᶜ := by
    obtain ⟨u,v⟩ := mem_sdiff.mp m
    have r := sub u
    simp only [mem_compl,mem_insert,mem_singleton] at r
    refine mem_inter.mpr ⟨mem_insert_of_mem u,mem_compl.mpr ?_⟩
    simp only [mem_insert]
    tauto
  have cmp := f.chain ok sx sy same miss (inside p hp) (mem_insert_of_mem (mem_sdiff.mp hp).1)
    (inside q hq) (mem_insert_of_mem (mem_sdiff.mp hq).1) pq
  rw [compl_compl] at cmp
  rcases cmp with l|r
  · exact (show x ∉ insert y B by simp [xy,nx]) (mem_inter.mp (l (by simp))).1
  · exact (show y ∉ insert x B by simp [xy.symm,ny]) (mem_inter.mp (r (by simp))).1

lemma corners (hd : [x,y,a,b,c,z].Nodup) (root : ∀ A ∈ S, z ∉ A)
    (ok : split_sides_two_weakly_compatible S)
    (hab : Side S {x,y,a,b}) (hac : Side S {x,y,a,c}) (hbc : Side S {x,y,b,c}) :
    Set.InjOn (orient x y {a,b,c}) (↑(face (face S x) y)) ∧
    ∀ B ∈ face (face S x) y, Base S x y {a,b,c} (orient x y {a,b,c} B) := by
  have f := outer_fan hd hab hac hbc
  simp at hd
  have xy : x ≠ y := by grind
  have xp : x ∉ ({a,b,c} : Finset (Fin n)) := by simp only [mem_insert,mem_singleton]; grind
  have yp : y ∉ ({a,b,c} : Finset (Fin n)) := by simp only [mem_insert,mem_singleton]; grind
  have ps : ({a,b,c} : Finset (Fin n)) ⊆ ({x,y} : Finset (Fin n))ᶜ := by
    intro i hi
    simp [ne_of_mem_of_not_mem hi xp,ne_of_mem_of_not_mem hi yp]
  refine ⟨orient_inj _ root (by grind) (by grind),?_⟩
  intro B m
  obtain ⟨s,t,u⟩ := orient_spec m xy f.1 ps
  exact ⟨s,t,outside f ok xy xp yp s t u.2.1 u.2.2.1,u⟩

lemma gap_of_pair (hd : [x,y,a,b,c,z].Nodup) (root : ∀ A ∈ S, z ∉ A)
    (pair : Side S {a,b}) (hab : Side S {x,y,a,b})
    (nx : ¬Side S {x,a,b}) (ny : ¬Side S {y,a,b}) :
    ({a,b} : Finset (Fin n)) ∈ face (del S y) x \ del (face S x) y := by
  simp at hd
  have actual (T : Finset (Fin n)) (m : Side S T) (free : z ∉ T) : T ∈ S := by
    rcases m with h|h
    · exact h
    · exact (root _ h (mem_compl.mpr free)).elim
  have p : ({a,b} : Finset (Fin n)) ∈ S :=
    actual _ pair (by simp only [mem_insert,mem_singleton]; grind)
  have q : ({x,y,a,b} : Finset (Fin n)) ∈ S :=
    actual _ hab (by simp only [mem_insert,mem_singleton]; grind)
  have d : ({a,b} : Finset (Fin n)) ∈ del S y :=
    mem_del.mpr ⟨by simp only [mem_insert,mem_singleton]; grind,Or.inl p⟩
  have e : ({x,a,b} : Finset (Fin n)) ∈ del S y := by
    apply mem_del.mpr
    refine ⟨by simp only [mem_insert,mem_singleton]; grind,Or.inr ?_⟩
    rw [insert_comm y x]
    exact q
  refine mem_sdiff.mpr ⟨mem_face.mpr ⟨d,by simp only [mem_insert,mem_singleton]; grind,e⟩,?_⟩
  intro h
  rcases (mem_del.mp h).2 with s|s
  · exact nx (Or.inl (mem_face.mp s).2.2)
  · exact ny (Or.inl (mem_face.mp s).1)

lemma gap (hd : [x,y,a,b,c,z].Nodup) (root : ∀ A ∈ S, z ∉ A)
    (small : ∀ T : Finset (Fin n), T.card ≤ 2 → Side S T) (hab : Side S {x,y,a,b})
    (nx : ¬Side S {x,a,b}) (ny : ¬Side S {y,a,b}) :
    ({a,b} : Finset (Fin n)) ∈ face (del S y) x \ del (face S x) y :=
  gap_of_pair hd root (small _ card_le_two) hab nx ny

end SplitFive

namespace SplitFive
open Finset OP2807.Bridge
variable {n : ℕ} {S : Finset (Finset (Fin n))} {P B C : Finset (Fin n)}
  {x y d e p q r z : Fin n}

def Clear (S : Finset (Finset (Fin n))) :=
  ∀ u v w t : Fin n, [u,v,w,t].Nodup → Side S {u,v,w} →
    Side S {u,v,t} → Side S {u,w,t} → False

structure Frame (S : Finset (Finset (Fin n))) (x y : Fin n) (P : Finset (Fin n)) : Prop where
  big : 8 ≤ n
  ok : split_sides_two_weakly_compatible S
  clear : Clear S
  xy : x ≠ y
  nx : x ∉ P
  ny : y ∉ P
  sz : P.card = 3
  pair : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Side S {x,y,p,q}

def Out (x y : Fin n) (P : Finset (Fin n)) (d : Fin n) :=
  d ≠ x ∧ d ≠ y ∧ d ∉ P

def Box (S : Finset (Finset (Fin n))) (x y : Fin n) (B : Finset (Fin n)) :=
  Side S B ∧ Side S (insert x B) ∧ Side S (insert y B) ∧ Side S (insert x (insert y B))

lemma Frame.swap (g : Frame S x y P) : Frame S y x P := by
  refine ⟨g.big,g.ok,g.clear,g.xy.symm,g.ny,g.nx,g.sz,?_⟩
  intro p hp q hq ne
  rw [insert_comm y x]
  exact g.pair p hp q hq ne

lemma other (eq : P.card = 3) (hp : p ∈ P) (hq : q ∈ P) (pq : p ≠ q) :
    ∃ r ∈ P, r ≠ p ∧ r ≠ q := by
  have t : ({p,q} : Finset (Fin n)) ⊂ P := by
    refine ⟨insert_subset_iff.mpr ⟨hp,singleton_subset_iff.mpr hq⟩,?_⟩
    intro h
    have le := card_le_card h
    simp [eq,pq] at le
  obtain ⟨r,hr,hr'⟩ := exists_of_ssubset t
  exact ⟨r,hr,by simpa using hr'⟩

lemma others (eq : P.card = 3) (hp : p ∈ P) :
    ∃ q ∈ P, ∃ r ∈ P, q ≠ r ∧ q ≠ p ∧ r ≠ p := by
  have t : 1 < (P.erase p).card := by rw [card_erase_of_mem hp,eq]; decide
  obtain ⟨q,hq,r,hr,qr⟩ := one_lt_card.mp t
  exact ⟨q,(mem_erase.mp hq).2,r,(mem_erase.mp hr).2,qr,
    (mem_erase.mp hq).1,(mem_erase.mp hr).1⟩

set_option maxHeartbeats 800000 in
lemma single_exclusion (g : Frame S x y P) (hd : Out x y P d) (he : Out x y P e)
    (one : Side S {x,y,d}) (two : Side S {x,y,e}) : d = e := by
  by_contra ne
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < P.card by rw [g.sz]; decide)
  obtain ⟨q,hq,r,hr,qr,qp,rp⟩ := others g.sz hp
  have t := g.pair p hp q hq qp.symm
  have u := g.pair p hp r hr rp.symm
  have nx := g.nx
  have ny := g.ny
  have xy := g.xy
  unfold Out at hd he
  apply four (a := d) (b := e) (c := q) (d := r) g.ok xy one two t u
  all_goals simp only [mem_insert,mem_singleton] <;> grind

set_option maxHeartbeats 800000 in
lemma same_tag (g : Frame S x y P) (hd : Out x y P d) (he : Out x y P e)
    (hp : p ∈ P) (one : Side S {x,y,d,p}) (two : Side S {x,y,e,p}) : d = e := by
  by_contra ne
  obtain ⟨q,hq,r,hr,qr,qp,rp⟩ := others g.sz hp
  have t := g.pair p hp q hq qp.symm
  have u := g.pair p hp r hr rp.symm
  have nx := g.nx
  have ny := g.ny
  have xy := g.xy
  unfold Out at hd he
  apply four (a := d) (b := e) (c := q) (d := r) g.ok xy one two t u
  all_goals simp only [mem_insert,mem_singleton] <;> grind

set_option maxHeartbeats 800000 in
lemma single_against_mix (g : Frame S x y P) (hd : Out x y P d) (he : Out x y P e)
    (hp : p ∈ P) (one : Side S {x,y,d}) (two : Side S {x,y,e,p}) : d = e := by
  by_contra ne
  obtain ⟨q,hq,r,hr,qr,qp,rp⟩ := others g.sz hp
  have t := g.pair p hp q hq qp.symm
  have u := g.pair p hp r hr rp.symm
  have nx := g.nx
  have ny := g.ny
  have xy := g.xy
  unfold Out at hd he
  apply four (a := d) (b := e) (c := q) (d := r) g.ok xy one two t u
  all_goals simp only [mem_insert,mem_singleton] <;> grind

set_option maxHeartbeats 1200000 in
lemma mix_exclusion (g : Frame S x y P) (hd : Out x y P d) (he : Out x y P e)
    (hp : p ∈ P) (hq : q ∈ P) (pq : p ≠ q)
    (one : Box S x y {d,p}) (two : Side S {x,y,e,q}) : False := by
  obtain ⟨q',hq',rp,rq⟩ := other g.sz hp hq pq
  have nx := g.nx
  have ny := g.ny
  have xy := g.xy
  have dp : d ≠ p := (ne_of_mem_of_not_mem hp hd.2.2).symm
  obtain ⟨_,ox,oy,_⟩ := one
  unfold Out at hd he
  by_cases de : d = e
  · subst e
    have h₀ : ({x,y,d,p,q,q'} : Finset (Fin n)) ⊂ univ := by
      refine ⟨subset_univ _,?_⟩
      intro h
      have bound := card_le_card h
      have := g.big
      rw [card_univ,Fintype.card_fin] at bound
      have h₁ := card_insert_le x ({y,d,p,q,q'} : Finset (Fin n))
      have h₂ := card_insert_le y ({d,p,q,q'} : Finset (Fin n))
      have h₃ := card_insert_le d ({p,q,q'} : Finset (Fin n))
      have h₄ := card_insert_le p ({q,q'} : Finset (Fin n))
      have h₅ := card_insert_le q ({q'} : Finset (Fin n))
      rw [card_singleton] at h₅
      omega
    obtain ⟨u,_,hu⟩ := exists_of_ssubset h₀
    simp at hu
    have t := g.pair p hp q hq pq
    apply four (a := p) (b := x) (c := y) (d := d) g.ok
      (show q' ≠ u by grind) two.flip oy.flip ox.flip t.flip
    all_goals simp only [mem_compl,mem_insert,mem_singleton] <;> grind
  · have t := g.pair q hq q' hq' rq.symm
    apply four (a := q') (b := x) (c := y) (d := e) g.ok dp two.flip ox oy t.flip
    all_goals simp only [mem_compl,mem_insert,mem_singleton] <;> grind

lemma no_three (g : Frame S x y P) (hd : Out x y P d)
    (hp : p ∈ P) (one : Side S {x,y,d}) (ox : Side S {x,d,p}) (oy : Side S {y,d,p}) :
    False := by
  have nx := g.nx
  have ny := g.ny
  have xy := g.xy
  unfold Out at hd
  apply g.clear d x y p (by simp; grind)
  · rwa [show ({d,x,y} : Finset (Fin n)) = {x,y,d} by ext; simp; tauto]
  · rw [insert_comm d x]; exact ox
  · rw [insert_comm d y]; exact oy

def Extra (x y : Fin n) (P B : Finset (Fin n)) :=
  ∃ d, Out x y P d ∧ (B = {d} ∨ ∃ p ∈ P, B = {d,p})

lemma extras_equal (g : Frame S x y P)
    (b : Extra x y P B) (c : Extra x y P C) (fb : Box S x y B) (fc : Box S x y C) :
    B = C := by
  rcases b with ⟨d,hd,rfl|⟨p,hp,rfl⟩⟩ <;>
    rcases c with ⟨e,he,rfl|⟨q,hq,rfl⟩⟩
  · rw [single_exclusion g hd he fb.2.2.2 fc.2.2.2]
  · have de := single_against_mix g hd he hq fb.2.2.2 fc.2.2.2
    subst e
    exact (no_three g hd hq fb.2.2.2 fc.2.1 fc.2.2.1).elim
  · have ed := single_against_mix g he hd hp fc.2.2.2 fb.2.2.2
    subst e
    exact (no_three g hd hp fc.2.2.2 fb.2.1 fb.2.2.1).elim
  · by_cases pq : p = q
    · subst q
      rw [same_tag g hd he hp fb.2.2.2 fc.2.2.2]
    exact (mix_exclusion g hd he hp hq pq fb fc.2.2.2).elim

end SplitFive

namespace SplitFive
open Finset OP2807.Bridge
variable {n : ℕ} {S : Finset (Finset (Fin n))} {P B C : Finset (Fin n)}
  {x y d e p q r z : Fin n}

open SplitPuncture

def Miss (S : Finset (Finset (Fin n))) (x y : Fin n) :=
  face (del S y) x \ del (face S x) y

lemma missing (nx : x ∉ B) (ny : y ∉ B) (b : B ∈ S)
    (t : insert x (insert y B) ∈ S) (ex : insert x B ∉ S) (ey : insert y B ∉ S)
    (xy : x ≠ y) : B ∈ Miss S x y := by
  refine mem_sdiff.mpr ⟨mem_face.mpr ⟨mem_del.mpr ⟨ny,.inl b⟩,nx,
    mem_del.mpr ⟨by simp [xy.symm,ny],.inr ?_⟩⟩,?_⟩
  · rwa [insert_comm y x]
  intro h
  rcases (mem_del.mp h).2 with t|t
  · exact ex (mem_face.mp t).2.2
  · exact ey (mem_face.mp t).1

structure Rooted (S : Finset (Finset (Fin n))) (x y : Fin n)
    (P : Finset (Fin n)) (z : Fin n) : Prop extends Frame S x y P where
  root : ∀ U ∈ S, z ∉ U
  out : Out x y P z
  small : ∀ U : Finset (Fin n), U.card ≤ 2 → Side S U

lemma Rooted.swap (f : Rooted S x y P z) : Rooted S y x P z :=
  ⟨f.toFrame.swap,f.root,⟨f.out.2.1,f.out.1,f.out.2.2⟩,f.small⟩

lemma Rooted.take (f : Rooted S x y P z) (h : Side S B) (no : z ∉ B) : B ∈ S := by
  rcases h with h|h
  · exact h
  exact (f.root _ h (mem_compl.mpr no)).elim

lemma Rooted.miss_tag (f : Rooted S x y P z) (hp : p ∈ P) (hq : q ∈ P) (pq : p ≠ q)
    (nx : ¬Side S {x,p,q}) (ny : ¬Side S {y,p,q}) : {p,q} ∈ Miss S x y := by
  have ax := f.nx
  have ay := f.ny
  have az := f.out
  unfold Out at az
  apply missing (S := S) (by simp; grind) (by simp; grind) _ _ _ _ f.xy
  · exact f.take (f.small _ card_le_two) (by simp; grind)
  · exact f.take (f.pair p hp q hq pq) (by simp; grind)
  · exact fun h => nx (Or.inl h)
  · exact fun h => ny (Or.inl h)

set_option maxHeartbeats 1500000 in
lemma Rooted.miss_out (f : Rooted S x y P z) (hd : Out x y P d) (hp : p ∈ P)
    (mix : Side S {x,y,d,p}) (nx : ¬Side S {x,d,p}) (ny : ¬Side S {y,d,p}) :
    ∃ U ∈ Miss S x y, ¬ U ⊆ P := by
  have ax := f.nx
  have ay := f.ny
  have az := f.out
  have xy := f.xy
  have sz := f.sz
  have big := f.big
  have pp := f.small ({d,p}) card_le_two
  unfold Out at az hd
  by_cases zd : z = d
  · subst z
    let U : Finset (Fin n) := ({x,y,d,p} : Finset (Fin n))ᶜ
    have i : insert x U = ({y,d,p} : Finset (Fin n))ᶜ := by
      ext; simp only [U,mem_compl,mem_insert,mem_singleton]; grind
    have j : insert y U = ({x,d,p} : Finset (Fin n))ᶜ := by
      ext; simp only [U,mem_compl,mem_insert,mem_singleton]; grind
    have k : insert x (insert y U) = ({d,p} : Finset (Fin n))ᶜ := by
      ext; simp only [U,mem_compl,mem_insert,mem_singleton]; grind
    refine ⟨U,missing (by simp [U]) (by simp [U]) (f.take mix.flip (by simp [U])) ?_ ?_ ?_ xy,?_⟩
    · rw [k]; exact f.take pp.flip (by simp)
    · rw [i]; exact fun h => ny (Or.inr h)
    · rw [j]; exact fun h => nx (Or.inr h)
    · intro sub
      have le := card_le_card sub
      have q := card_compl_add_card ({x,y,d,p} : Finset (Fin n))
      have e : ({x,y,d,p} : Finset (Fin n)).card = 4 := by
        simp [xy,show x ≠ d by grind,show y ≠ d by grind,show x ≠ p by grind,
          show y ≠ p by grind,show d ≠ p by grind]
      rw [e,Fintype.card_fin] at q
      unfold U at le
      omega
  refine ⟨{d,p},missing (by simp; grind) (by simp; grind)
    (f.take pp (by simp; grind)) (f.take mix (by simp; grind))
    (fun h => nx (.inl h)) (fun h => ny (.inl h)) xy,?_⟩
  exact fun sub => hd.2.2 (sub (by simp))

noncomputable def tags (S : Finset (Finset (Fin n))) (x y : Fin n) (P : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact P.filter (fun p => Side S {x,y,p})

lemma mem_tags : p ∈ tags S x y P ↔ p ∈ P ∧ Side S {x,y,p} := by
  classical
  exact mem_filter

lemma two_hits (g : Frame S x y P) (hp : p ∈ P) (hq : q ∈ P) (pq : p ≠ q)
    (tp : Side S {x,y,p}) (tq : Side S {x,y,q}) : ¬Side S {x,p,q} := by
  have nx := g.nx
  have ny := g.ny
  have xy := g.xy
  exact g.clear x y p q (by simp; grind) tp tq

lemma price (f : Rooted S x y P z) :
    powersetCard 2 (tags S x y P) ⊆ Miss S x y := by
  intro K hk
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hk
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp sz
  obtain ⟨ha,u⟩ := mem_tags.mp (sub (mem_insert_self _ _))
  obtain ⟨hb,v⟩ := mem_tags.mp (sub (mem_insert_of_mem (mem_singleton_self _)))
  apply f.miss_tag ha hb ab (two_hits f.toFrame ha hb ab u v)
  rw [insert_comm x y] at u v
  exact two_hits f.toFrame.swap ha hb ab u v


lemma low_parts {T : Finset (Fin n)} (c : T.card ≤ 1) :
    T = ∅ ∨ ∃ t, T = {t} := by
  by_cases h : T.card = 0
  · exact Or.inl (card_eq_zero.mp h)
  exact Or.inr (card_eq_one.mp (by omega))

lemma classify (h : Base S x y P B) :
    B = ∅ ∨ (∃ p ∈ tags S x y P, B = {p}) ∨ Extra x y P B := by
  obtain ⟨sub,tag,away,lifts⟩ := h
  have uni : (B \ P) ∪ (B ∩ P) = B := by ext; simp; tauto
  rcases low_parts away with no|⟨d,sd⟩
  · rw [no,empty_union] at uni
    rcases low_parts tag with nil|⟨p,sp⟩
    · exact Or.inl (uni.symm.trans nil)
    have ep := uni.symm.trans sp
    have hp : p ∈ P := (mem_inter.mp (by rw [sp]; simp : p ∈ B ∩ P)).2
    exact Or.inr (Or.inl ⟨p,mem_tags.mpr ⟨hp,by rw [ep] at lifts; exact lifts.2.2.2⟩,ep⟩)
  · obtain ⟨hd,dp⟩ := mem_sdiff.mp (show d ∈ B \ P by rw [sd]; simp)
    have t := sub hd
    simp at t
    right; right
    refine ⟨d,⟨t.1,t.2,dp⟩,?_⟩
    rw [sd] at uni
    rcases low_parts tag with nil|⟨p,sp⟩
    · exact Or.inl (by simpa [nil] using uni.symm)
    have hp : p ∈ P := (mem_inter.mp (by rw [sp]; simp : p ∈ B ∩ P)).2
    exact Or.inr ⟨p,hp,by simpa [sp] using uni.symm⟩

lemma Rooted.info (f : Rooted S x y P z) :
    (∃ W : Finset (Finset (Fin n)), W.card = (face (face S x) y).card ∧
      ∀ B ∈ W, Base S x y P B) ∧
    (face (del S y) x).card ≤ 3*n - 9 ∧
    ((face (del S y) x).card = 3*n - 9 →
      ∃ d, Out x y P d ∧ ∀ p ∈ P, Side S {x,d,p} ∨ Side S {x,y,d,p}) := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp f.sz
  have nx := f.nx
  have ny := f.ny
  have zz := f.out
  have xy := f.xy
  simp [Out] at nx ny zz
  have nd : [x,y,a,b,c,z].Nodup := by simp; grind
  have e := f.pair a (by simp) b (by simp) ab
  have u := f.pair a (by simp) c (by simp) ac
  have v := f.pair b (by simp) c (by simp) bc
  obtain ⟨inj,spec⟩ := corners nd f.root f.ok e u v
  obtain ⟨le,eq⟩ := five_lift S x y a b c z f.ok f.root nd e u v
  refine ⟨⟨_,card_image_of_injOn inj,?_⟩,le,?_⟩
  · intro B hb
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hb
    exact spec C hc
  · intro cost
    obtain ⟨d,hd,hp⟩ := eq cost
    exact ⟨d,by simpa [Out] using hd,hp⟩

lemma count_aux (v t a b l m n : ℕ)
    (big : 8 ≤ n) (ht : t ≤ 3) (hv : v ≤ 1) (ha : a ≤ t + v + 1)
    (hb : t.choose 2 ≤ b) (eq : l + b = m + a) (hl : 3*n-6 ≤ l) (hm : m ≤ 3*n-9) :
    v = 1 ∧ 0 < t ∧ b = t.choose 2 ∧ t ≤ 2 ∧ m = 3*n-9 := by
  interval_cases t <;> norm_num [Nat.choose] at * <;> omega

lemma account (f : Rooted S x y P z) (hi : 3*n-6 ≤ (face S x).card) :
    (∃ B, Extra x y P B ∧ Box S x y B) ∧
    (tags S x y P).Nonempty ∧ (tags S x y P).card ≤ 2 ∧
    Miss S x y = powersetCard 2 (tags S x y P) ∧
    (∃ d, Out x y P d ∧ ∀ p ∈ P, Side S {x,d,p} ∨ Side S {x,y,d,p}) := by
  classical
  obtain ⟨⟨W,w,s⟩,le,force⟩ := f.info
  let V := W.filter (Extra x y P)
  let T := tags S x y P
  have tv : T ⊆ P := fun _ h => (mem_tags.mp h).1
  have vv : V.card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro B C hb hc
    obtain ⟨b,eb⟩ := mem_filter.mp hb
    obtain ⟨c,ec⟩ := mem_filter.mp hc
    exact extras_equal f.toFrame eb ec (s B b).2.2.2 (s C c).2.2.2
  have sub : W ⊆ insert ∅ ((T.image fun p => ({p} : Finset (Fin n))) ∪ V) := by
    intro B hb
    rcases classify (s B hb) with h|⟨p,hp,rfl⟩|h
    · rw [h]; simp
    · exact mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hp))
    · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hb,h⟩))
  have bnd := (card_le_card sub).trans (card_insert_le _ _)
  have hW : (face (face S x) y).card ≤ T.card + V.card + 1 := by
    rw [← w]
    exact bnd.trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le (le_refl _))) (le_refl _))
  have co := card_le_card (price f)
  rw [card_powersetCard] at co
  have ht : T.card ≤ 3 := (card_le_card tv).trans f.sz.le
  obtain ⟨one,pos,eq,two,m⟩ := count_aux _ _ _ _ _ _ n f.big ht vv hW co
    (exact_loss S f.xy.symm) hi le
  obtain ⟨B,hb⟩ := card_pos.mp (show 0 < V.card by omega)
  obtain ⟨b,eb⟩ := mem_filter.mp hb
  refine ⟨⟨B,eb,(s B b).2.2.2⟩,card_pos.mp pos,two,?_,force m⟩
  symm
  apply eq_of_subset_of_card_le (price f)
  rw [card_powersetCard]
  exact eq.le

end SplitFive

namespace SplitFive
open Finset OP2807.Bridge
variable {n : ℕ} {S : Finset (Finset (Fin n))} {P B C : Finset (Fin n)}
  {x y d e p q r z : Fin n}

open SplitPuncture

lemma actual_first (f : Rooted S x y P z) (hi : 3*n-6 ≤ (face S x).card) :
    ∃ d, Out x y P d ∧ ∀ p ∈ P, Side S {x,d,p} := by
  obtain ⟨⟨B,extB,box⟩,⟨t,ht⟩,_,precise,⟨d,hd,all⟩⟩ := account f hi
  obtain ⟨w,hw,which⟩ := extB
  obtain ⟨tm,ts⟩ := mem_tags.mp ht
  refine ⟨d,hd,?_⟩
  intro p hp
  rcases all p hp with hx | hxy
  · exact hx
  rcases which with rfl|⟨q,hq,rfl⟩
  · have sing : Side S {x,y,w} := box.2.2.2
    have wd := single_against_mix f.toFrame hw hd hp sing hxy
    subst w
    have dt : d ≠ t := (ne_of_mem_of_not_mem tm hd.2.2).symm
    have tx : ¬Side S {x,d,t} := by
      have nx := f.nx
      have ny := f.ny
      have xy := f.xy
      have hd' := hd
      unfold Out at hd'
      exact f.clear x y d t (by simp; grind) sing ts
    have ty : ¬Side S {y,d,t} := by
      have nx := f.nx
      have ny := f.ny
      have xy := f.xy
      have hd' := hd
      unfold Out at hd'
      rw [insert_comm x y] at sing ts
      exact f.clear y x d t (by simp; grind) sing ts
    obtain ⟨U,hu,away⟩ := f.miss_out hd tm ((all t tm).resolve_left tx) tx ty
    rw [precise] at hu
    exact (away (fun _ h => (mem_tags.mp ((mem_powersetCard.mp hu).1 h)).1)).elim
  · by_cases eq : q = p
    · subst q
      have wd := same_tag f.toFrame hw hd hp box.2.2.2 hxy
      subst w
      exact box.2.1
    exact (mix_exclusion f.toFrame hw hd hq hp eq box hxy).elim

lemma no_endpoint (g : Frame S x y P) (hp : p ∈ P) (hq : q ∈ P) (pq : p ≠ q)
    (u : ∃ d, Out x y P d ∧ ∀ t ∈ P, Side S {x,d,t}) : ¬Side S {x,p,q} := by
  obtain ⟨d,hd,act⟩ := u
  have nx := g.nx
  unfold Out at hd
  exact g.clear x d p q (by simp; grind) (act p hp) (act q hq)

lemma inexpensive (f : Rooted S x y P z) :
    (face S x).card ≤ 3*n - 7 ∨ (face S y).card ≤ 3*n - 7 := by
  by_contra! bad
  have hn := f.big
  have hi : 3*n-6 ≤ (face S x).card := by omega
  have hj : 3*n-6 ≤ (face S y).card := by omega
  obtain ⟨_,_,two,precise,_⟩ := account f hi
  have sub : P ⊆ tags S x y P := by
    intro p hp
    obtain ⟨q,hq,_,_,_,qp,_⟩ := others f.sz hp
    have miss := f.miss_tag hp hq qp.symm
      (no_endpoint f.toFrame hp hq qp.symm (actual_first f hi))
      (no_endpoint f.toFrame.swap hp hq qp.symm (actual_first f.swap hj))
    rw [precise] at miss
    exact (mem_powersetCard.mp miss).1 (mem_insert_self _ _)
  have le := (card_le_card sub).trans two
  rw [f.sz] at le
  omega

lemma rooted_of {a b c : Fin n} (hn : 8 ≤ n) (hs : split_sides_two_weakly_compatible S)
    (hz : ∀ U ∈ S, z ∉ U) (per : ∀ U : Finset (Fin n), U.card ≤ 2 → Side S U)
    (ht : Clear S) (hd : [x,y,a,b,c,z].Nodup)
    (ab : Side S {x,y,a,b}) (ac : Side S {x,y,a,c}) (bc : Side S {x,y,b,c}) :
    Rooted S x y {a,b,c} z := by
  simp at hd
  have h1 : a ≠ b := by grind
  have h2 : a ≠ c := by grind
  have h3 : b ≠ c := by grind
  refine ⟨⟨hn,hs,ht,by grind,by simp; grind,by simp; grind,
    by simp [h1,h2,h3],?_⟩,hz,by simp [Out]; grind,per⟩
  intro p hp q hq ne
  simp only [mem_insert,mem_singleton] at hp hq
  rcases hp with hp|hp|hp <;> rcases hq with hq|hq|hq <;> subst p <;> subst q
  · contradiction
  · exact ab
  · exact ac
  · rwa [Finset.pair_comm b a]
  · contradiction
  · exact bc
  · rwa [Finset.pair_comm c a]
  · rwa [Finset.pair_comm c b]
  · contradiction

end SplitFive

theorem two_weakly_compatible_five_fan_loss {n : ℕ} (hn : 8 ≤ n)
    (S : Finset (Finset (Fin n))) (x y a b c z : Fin n)
    (hs : split_sides_two_weakly_compatible S)
    (hz : ∀ U ∈ S, z ∉ U) (per : ∀ U : Finset (Fin n), U.card ≤ 2 → OP2807.Bridge.Side S U)
    (ht : ∀ u v w t : Fin n, [u,v,w,t].Nodup → OP2807.Bridge.Side S {u,v,w} →
      OP2807.Bridge.Side S {u,v,t} → OP2807.Bridge.Side S {u,w,t} → False)
    (hd : [x,y,a,b,c,z].Nodup)
    (ab : OP2807.Bridge.Side S {x,y,a,b}) (ac : OP2807.Bridge.Side S {x,y,a,c}) (bc : OP2807.Bridge.Side S {x,y,b,c}) :
    (SplitPuncture.face S x).card ≤ 3*n - 7 ∨ (SplitPuncture.face S y).card ≤ 3*n - 7 := by
  exact SplitFive.inexpensive (SplitFive.rooted_of hn hs hz per ht hd ab ac bc)
