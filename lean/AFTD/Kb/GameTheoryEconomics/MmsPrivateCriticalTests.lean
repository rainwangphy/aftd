import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsCommonReserveMatching
import AFTD.Kb.GameTheoryEconomics.MmsPrivateClearTests
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerMatching
import AFTD.Kb.GameTheoryEconomics.MmsPrivatePairContactReserve
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerCover
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal

/-!
# mms_private_critical_tests

Topic: fair_division   Node: a22a517cf73c

Provenance: original. Related work: Private label preselection for OP-4106 IN-2732, motivated by the discrete reduction of arXiv:2612.31277 and arXiv:2502.05141. See state/campaigns/subadditive_half_mms/session9.md. This is an intermediate problem introduced here.

Fix types ι, β, α, τ with decidable equality. The types ι, β, τ are finite. Set k = card ι. Assume k+2 ≤ card τ, k ≤ card β, and 0 < card β. The fixed players x of type ι have finite sets C x and P x of goods of type α, predicates W x on finite sets, and Boolean colors c x. Each alternative e of type β has finite sets p e and Q e of goods and a predicate Z e on finite sets. For every x assume mms_self_dual (C x) (W x), P x ⊆ C x and W x (P x). For all distinct x,y assume P x disjoint from C y, and if c x = c y also assume C x disjoint from C y. The p e are pairwise disjoint for distinct e. Each p e is disjoint from all P x and from Q e. Each Q e is disjoint from all C x. For each e assume mms_self_dual (p e ∪ Q e) (Z e) and Z e (Q e). Fix E of type β → τ → Finset α. Assume for every e that the sets E e i for i in τ are pairwise disjoint at distinct indices. Thus each such family has the same fixed index type τ of cardinality at least k+2. Assume also for EVERY e that there do not exist an index j of type τ and two families S,T of finite sets indexed by Option ι such that each W x wins on both S (some x) and T (some x), Z e wins on S none and T none, within each family sets at distinct indices are disjoint, and the intersection of the union of S with E e j is disjoint from the union of T. Say active(e,x,H) holds if there exist distinct indices i,j in τ such that W x wins on both H ∪ (P x ∩ E e i) and H ∪ (P x ∩ E e j). Say fits(x,e,H,I) holds if there exist U,T inside P x such that U ∩ I is disjoint from T and W x wins on both (p e minus I) ∪ U and H ∪ T. Then there exist nonempty finite sets V of players and L of alternatives, and a family G indexed by all alternatives, such that |V| ≤ |L|, G e ⊆ p e for every e, and G e misses C x whenever e belongs to L and x is outside V. For every a in L and r in V call a function f from ι to β good if it is injective on V.erase r and, for each x in V.erase r, f x belongs to L, f x differs from a and active(f x,x,G (f x)) holds. There exists such a good f, and for every good f the cardinality of V.erase r is strictly less than the number of indices i in τ for which some x in V.erase r fails fits(x,f x,G (f x),E a i).
-/

set_option maxHeartbeats 1800000
set_option maxRecDepth 2400
namespace MmsRelay
open MmsPins Finset
open scoped Classical
noncomputable section
variable {ι β α τ : Type} [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq τ]
variable [Fintype ι] [Fintype τ] {B : Board ι β α} {a e : β} {x y r : ι}
variable {E : β → τ → Finset α} {i j : τ} {b d : Bool} {M S : Finset ι} {f : ι → β}
variable {A : Bool → Finset α} {G : β → Finset α} {H K I J : Finset α}

-- A supply can use the full region on its own side. Only the
-- opposite side must fit inside the smaller region.
def fresh (B : Board ι β α) (x : ι) (e : β) (H I : Finset α) :=
  ∃ U V, U ⊆ B.P x ∧ V ⊆ B.P x ∧ Disjoint (U ∩ I) V ∧
    B.W x ((B.p e \ I) ∪ U) ∧ B.W x (H ∪ V)

lemma viaCuts (ds : Pairwise fun i j => Disjoint (E a i) (E a j))
    (u : active B E a x (B.p e \ I)) (v : active B E a x H) : fresh B x e H I := by
  obtain ⟨s,_,_,w,_⟩ := u
  obtain ⟨t,n,q⟩ := hot.next v s
  exact ⟨_,_,inter_subset_left,inter_subset_left,
    (ds n).symm.mono (inter_subset_left.trans inter_subset_right) inter_subset_right,w,q⟩

lemma give (sub : G e ⊆ B.p e) (color : Bool) (u : fresh B x e (G e) I) :
    choices (B.W x) (pool B x e) (B.C x ∩ (G e ∪ B.P x)) I color := by
  obtain ⟨U,V,r,t,k,w,q⟩ := u
  let D := B.C x ∩ ((B.p e \ I) ∪ U)
  let L := B.C x ∩ (G e ∪ V)
  have l : B.W x D := (mms_self_dual_local (B.dual x) _).mpr w
  have m : B.W x L := (mms_self_dual_local (B.dual x) _).mpr q
  have dl : D ⊆ pool B x e :=
    inter_subset_inter Subset.rfl (union_subset_union sdiff_subset r)
  have ll : L ⊆ pool B x e :=
    inter_subset_inter Subset.rfl (union_subset_union sub t)
  have lh : L ⊆ B.C x ∩ (G e ∪ B.P x) :=
    inter_subset_inter Subset.rfl (union_subset_union Subset.rfl t)
  refine ⟨fun c => if c = color then D else L,?_,?_,?_,?_,?_⟩
  · intro c; dsimp only; split <;> assumption
  · intro c; dsimp only; split <;> assumption
  · intro c g; simp only [if_neg g]; exact lh
  · dsimp only; split
    · simp only [D,subset_iff,mem_inter,mem_sdiff,mem_union] at r ⊢; grind
    exact inter_subset_left.trans lh
  have p := B.stay e x
  cases color <;>
    simp only [D,L,disjoint_left,subset_iff,mem_inter,mem_union,mem_sdiff, Bool.false_eq_true,
      Bool.true_eq_false,↓reduceIte] at k p sub r t ⊢ <;> grind


-- These are precisely the parts of the inner classes on which one
-- may use the tested goods when an opposing supply is left unused.
def area (B : Board ι β α) (f : ι → β) (G : β → Finset α) (x : ι) :=
  B.C x ∩ G (f x)

def releaseSet (B : Board ι β α) (f : ι → β) (G : β → Finset α) (M : Finset ι) (x : ι) :=
  (M.erase x).biUnion (area B f G)

def denied (B : Board ι β α) (f : ι → β) (G : β → Finset α)
    (b : Bool) (H : Finset α) (S : Finset ι) (x : ι) :=
  (S.erase x).biUnion (area B f G) ∪ (if B.c x = b then H else ∅)

def spare (B : Board ι β α) (f : ι → β) (G : β → Finset α) (M : Finset ι)
    (b : Bool) (H I : Finset α) (S : Finset ι) (x : ι) :=
  (B.C x \ denied B f G b H S x) \ (I \ releaseSet B f G M x)

def accepts (B : Board ι β α) (r : ι) (f : ι → β) (G : β → Finset α)
    (M : Finset ι) (b : Bool) (H I : Finset α) (S : Finset ι) :=
  ∀ x ∈ insert r M, x ∉ S → B.W x (spare B f G M b H I S x)

structure Fit (B : Board ι β α) (r : ι) (M : Finset ι) (b d : Bool)
    (H K I J : Finset α) : Prop where
  cut : Disjoint I J
  diff : ∀ x ∈ insert r M, B.c x = b → B.c x = d → Disjoint (B.C x ∩ H) K
  left : ∀ x ∈ insert r M, B.c x = b → Disjoint (B.C x ∩ H) J
  right : ∀ x ∈ insert r M, B.c x = d → Disjoint (B.C x ∩ K) I

lemma apartArea (p : Plan B E a r M f G A) (u : x ∈ M) (v : y ∈ M) (n : x ≠ y) :
    Disjoint (B.p (f x)) (area B f G y) :=
  (B.sep (show f x ≠ f y from fun q => n (p.inj u v q))).mono_right
    (inter_subset_right.trans (p.sub _))

lemma outsideArea (p : Plan B E a r M f G A) (u : x ∈ M) :
    Disjoint (B.p a) (area B f G x) :=
  (B.sep (p.alt x u)).symm.mono_right (inter_subset_right.trans (p.sub _))

lemma swap (p : Plan B E a r M f G A) (hk : H ⊆ B.p a) (kk : K ⊆ B.p a)
    (fit : Fit B r M b d H K I J) :
    ∃ S ⊆ M, accepts B r f G M b H I S ∨ accepts B r f G M d K J S := by
  let U := M.powerset.filter (fun S => ∀ x ∈ M \ S, B.W x (spare B f G M b H I S x))
  have full : M ∈ U := by simp [U]; grind
  obtain ⟨S,u,m⟩ := exists_min_image U card ⟨_,full⟩
  obtain ⟨s,t⟩ := mem_filter.mp u
  have sub := mem_powerset.mp s
  by_cases h : accepts B r f G M b H I S
  · exact ⟨S,sub,Or.inl h⟩
  refine ⟨M \ S,sdiff_subset,Or.inr ?_⟩
  intro x mem n
  have lose : ¬ B.W x (spare B f G M b H I S x) := by
    intro w
    by_cases a1 : x ∈ S
    · apply (card_lt_card (erase_ssubset a1)).not_ge
      apply m
      refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),?_⟩
      intro y hy
      have win : B.W y (spare B f G M b H I S y) := by
        by_cases z : y = x
        · exact z.symm ▸ w
        exact t y (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,
          fun v => (mem_sdiff.mp hy).2 (mem_erase.mpr ⟨z,v⟩)⟩)
      apply (B.dual y).1 _ _ _ win
      exact sdiff_subset_sdiff (sdiff_subset_sdiff Subset.rfl
        (union_subset_union (biUnion_subset_biUnion_of_subset_left _
          (erase_subset_erase _ (erase_subset x S))) Subset.rfl)) Subset.rfl
    have eq : x = r := (mem_insert.mp mem).resolve_right fun g =>
      n (mem_sdiff.mpr ⟨g,a1⟩)
    apply h
    intro y hy q
    have e : y = x ∨ y ∈ M := by rw [eq]; exact mem_insert.mp hy
    exact e.elim (fun e => e.symm ▸ w) (fun k => t y (mem_sdiff.mpr ⟨k,q⟩))
  have l := fit.left x mem
  have g := fit.right x mem
  have y := fit.diff x mem
  have ij := fit.cut
  let V := (S.erase x).biUnion (area B f G)
  let W := ((M \ S).erase x).biUnion (area B f G)
  have vR : V ⊆ releaseSet B f G M x :=
    biUnion_subset_biUnion_of_subset_left _ (erase_subset_erase _ sub)
  have wR : W ⊆ releaseSet B f G M x :=
    biUnion_subset_biUnion_of_subset_left _ (erase_subset_erase _ sdiff_subset)
  have free : Disjoint (B.p a) (releaseSet B f G M x) := by
    refine disjoint_left.mpr ?_
    intro z q w
    obtain ⟨i,t0,u0⟩ := mem_biUnion.mp w
    exact disjoint_left.mp (outsideArea p (mem_erase.mp t0).2) q u0
  have sep : Disjoint V W := by
    refine disjoint_left.mpr ?_
    intro z q w
    obtain ⟨i,t0,u0⟩ := mem_biUnion.mp q
    obtain ⟨j,t1,u1⟩ := mem_biUnion.mp w
    have q0 := (mem_erase.mp t0).2
    have q1 := mem_sdiff.mp (mem_erase.mp t1).2
    exact disjoint_left.mp (apartArea p (sub q0) q1.1 (fun e => q1.2 (e ▸ q0)))
      (p.sub _ (mem_inter.mp u0).2) u1
  apply (B.dual x).1 _ _ _ (reduce (B.dual x) lose)
  unfold spare denied
  dsimp only [V,W] at vR wR sep
  simp only [disjoint_left,subset_iff,mem_inter,mem_sdiff,mem_union] at l g y ij vR wR free sep hk kk ⊢
  split_ifs <;> grind

def large (B : Board ι β α) (r : ι) (M : Finset ι) (f : ι → β)
    (G : β → Finset α) (A : Bool → Finset α) (b : Bool) (H I : Finset α) (S : Finset ι) (x : ι) :=
  if x ∈ S then pool B x (f x) else
    if x ∈ insert r M then spare B f G M b H I S x ∪ B.P x else
    if B.c x = b then B.C x \ A b else B.C x

def small (B : Board ι β α) (r : ι) (M : Finset ι) (f : ι → β)
    (G : β → Finset α) (b : Bool) (H I : Finset α) (S : Finset ι) (x : ι) :=
  if x ∈ S then B.C x ∩ (G (f x) ∪ B.P x) else
    if x ∈ insert r M then (spare B f G M b H I S x ∩ I) ∪ B.P x else B.P x

lemma largeSub (x) : large B r M f G A b H I S x ⊆ B.C x := by
  unfold large
  split
  · exact inter_subset_left
  split
  · exact union_subset (sdiff_subset.trans sdiff_subset) (B.own x).1
  split
  · exact sdiff_subset
  exact Subset.rfl

lemma released {z : α} (m : z ∈ spare B f G M b H I S x) (t : z ∈ I) :
    ∃ y ∈ M, y ≠ x ∧ y ∉ S ∧ z ∈ area B f G y := by
  obtain ⟨h,q⟩ := mem_sdiff.mp m
  have a : z ∈ releaseSet B f G M x :=
    Classical.byContradiction fun n => q (mem_sdiff.mpr ⟨t,n⟩)
  obtain ⟨y,v,w⟩ := mem_biUnion.mp a
  obtain ⟨l,k⟩ := mem_erase.mp v
  refine ⟨y,k,l,?_,w⟩
  exact fun s => (mem_sdiff.mp h).2 (mem_union_left _ (mem_biUnion.mpr ⟨y,mem_erase.mpr ⟨l,s⟩,w⟩))

lemma rtOut (p : Plan B E a r M f G A) :
    Disjoint (spare B f G M b H I S x ∩ I) (B.P x) := by
  refine disjoint_left.mpr ?_
  intro z h w
  obtain ⟨y,_,_,_,v⟩ := released (mem_inter.mp h).1 (mem_inter.mp h).2
  exact disjoint_left.mp (B.stay (f y) x) (p.sub _ (mem_inter.mp v).2) w

lemma rtAvoid (p : Plan B E a r M f G A) (n : x ≠ y) :
    Disjoint (spare B f G M b H I S x ∩ I) (large B r M f G A b H I S y) := by
  refine disjoint_left.mpr ?_
  intro z h w
  obtain ⟨k,t⟩ := mem_inter.mp h
  obtain ⟨v,q,u,ns,c⟩ := released k t
  have xc := (mem_sdiff.mp (mem_sdiff.mp k).1).1
  have yc := largeSub _ w
  have vc := (mem_inter.mp c).1
  have vy : v = y := by
    by_contra vy
    have nh : B.c v ≠ B.c x := fun l => disjoint_left.mp (B.paint _ _ u l) vc xc
    have ne : B.c x ≠ B.c y := fun l => disjoint_left.mp (B.paint _ _ n l) xc yc
    have same : B.c v = B.c y := (show ∀ a b c : Bool, a ≠ b → b ≠ c → a = c by decide) _ _ _ nh ne
    exact disjoint_left.mp (B.paint _ _ vy same) vc yc
  subst v
  rw [large,if_neg ns,if_pos (mem_insert_of_mem q)] at w
  rcases mem_union.mp w with l|l
  · obtain ⟨i,o,d,_,e⟩ := released l t
    exact disjoint_left.mp (apartArea p o q d) (p.sub _ (mem_inter.mp e).2) c
  exact disjoint_left.mp (B.stay (f y) y) (p.sub _ (mem_inter.mp c).2) l

lemma fixedSep (p : Plan B E a r M f G A) (sub : S ⊆ M) :
    Pairwise fun x y => Disjoint (small B r M f G b H I S x) (large B r M f G A b H I S y) := by
  intro x y n
  have priv := (B.apart n).mono_right (largeSub (B:=B) (r:=r) (M:=M) (f:=f)
    (G:=G) (A:=A) (b:=b) (H:=H) (I:=I) (S:=S) y)
  unfold small
  split
  · next u =>
    refine disjoint_left.mpr ?_
    intro z h w
    obtain ⟨k,v⟩ := mem_inter.mp h
    have o := (mem_union.mp v).resolve_right (fun l => disjoint_left.mp priv l w)
    have ar : z ∈ area B f G x := mem_inter.mpr ⟨k,o⟩
    have cy := largeSub _ w
    unfold large at w
    split at w
    · next t =>
      rcases mem_union.mp (mem_inter.mp w).2 with d|d
      · exact disjoint_left.mp (apartArea p (sub t) (sub u) n.symm) d ar
      exact disjoint_left.mp (B.stay (f x) y) (p.sub _ o) d
    split at w
    · rcases mem_union.mp w with d|d
      · exact (mem_sdiff.mp (mem_sdiff.mp d).1).2 (mem_union_left _
          (mem_biUnion.mpr ⟨x,mem_erase.mpr ⟨n,u⟩,ar⟩))
      exact disjoint_left.mp (B.stay (f x) y) (p.sub _ o) d
    next m => exact disjoint_left.mp (p.out y m x (sub u)) cy o
  split
  · exact disjoint_union_left.mpr ⟨rtAvoid p n,priv⟩
  exact priv

lemma smallGuest (p : Plan B E a r M f G A) (sub : S ⊆ M) (ha : H ⊆ A b) (x) :
    Disjoint (small B r M f G b H I S x) (H ∪ B.Q a) := by
  have n := ha.trans (p.arms b)
  have pr : Disjoint (B.P x) (H ∪ B.Q a) := disjoint_union_right.mpr
    ⟨(B.stay a x).symm.mono_right n,(B.free a x).symm.mono_left (B.own x).1⟩
  unfold small
  split
  · next s =>
    refine disjoint_union_right.mpr ⟨?_,(B.free a x).symm.mono_left inter_subset_left⟩
    exact (disjoint_union_left.mpr
      ⟨(B.sep (p.alt x (sub s))).mono (p.sub _) n,(B.stay a x).symm.mono_right n⟩).mono_left
        inter_subset_right
  split
  · refine disjoint_union_left.mpr ⟨?_,pr⟩
    refine disjoint_union_right.mpr ⟨?_,(B.free a x).symm.mono_left
      (inter_subset_left.trans (sdiff_subset.trans sdiff_subset))⟩
    refine disjoint_left.mpr ?_
    intro z k q
    obtain ⟨_,v,_,_,l⟩ := released (mem_inter.mp k).1 (mem_inter.mp k).2
    exact disjoint_left.mp (outsideArea p v) (n q) l
  exact pr

lemma largeGuest (p : Plan B E a r M f G A) (sub : S ⊆ M)
    (ha : H ⊆ A b) (x) (h : B.c x = b) :
    Disjoint (large B r M f G A b H I S x) (H ∪ B.Q a) := by
  refine disjoint_union_right.mpr ⟨?_,(B.free a x).symm.mono_left (largeSub x)⟩
  have n := ha.trans (p.arms b)
  have pr := (B.stay a x).symm.mono_right n
  unfold large
  split
  · next s => exact (disjoint_union_left.mpr
      ⟨(B.sep (p.alt x (sub s))).mono_right n,pr⟩).mono_left inter_subset_right
  split
  · refine disjoint_union_left.mpr ⟨?_,pr⟩
    simp only [spare,denied,h,↓reduceIte,disjoint_left,mem_sdiff,mem_union]
    grind
  exact sdiff_disjoint.mono_right ha

structure Ready (B : Board ι β α) (E : β → τ → Finset α) (a : β) (r : ι)
    (M : Finset ι) (f : ι → β) (G : β → Finset α) (A : Bool → Finset α) (b : Bool) (i : τ) : Prop where
  outside : ∀ x ∉ insert r M, ¬ refused B E a A b x i
  inside : ∀ x ∈ M, fresh B x (f x) (G (f x)) (E a i)

lemma run (p : Plan B E a r M f G A) (_ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (_base : ∀ x ∈ M, active B E (f x) x (G (f x))) (sub : S ⊆ M)
    (ui : Ready B E a r M f G A b i) (ha : H ⊆ A b) (w : B.Z a (H ∪ (B.Q a \ E a i)))
    (accept : accepts B r f G M b H (E a i) S) : works B a (E a) := by
  let c := fun x => decide (B.c x = b)
  let U := large B r M f G A b H (E a i) S
  let L := small B r M f G b H (E a i) S
  have avail (x) : choices (B.W x) (U x) (L x) (E a i) (c x) := by
    unfold U L large small
    by_cases s : x ∈ S
    · rw [if_pos s,if_pos s]
      exact give (p.sub _) _ (ui.inside x (sub s))
    rw [if_neg s,if_neg s]
    by_cases g : x ∈ insert r M
    · rw [if_pos g,if_pos g]
      let O := spare B f G M b H (E a i) S x
      have dis : Disjoint (O ∩ E a i) (B.P x) := rtOut p
      have win : B.W x O := accept x g s
      refine ⟨fun t => if t = c x then O else B.P x,?_,?_,?_,?_,?_⟩
      · intro t; dsimp only; split
        · exact win
        exact (B.own x).2
      · intro t; dsimp only; split
        · exact subset_union_left
        exact subset_union_right
      · intro t m; simp only [if_neg m]; exact subset_union_right
      · dsimp only; split
        · exact subset_union_left
        exact inter_subset_left.trans subset_union_right
      cases cc : c x <;>
        simp only [O,disjoint_left,mem_inter,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte] at dis ⊢ <;> grind
    rw [if_neg g,if_neg g]
    have v := ui.outside x g
    by_cases h : B.c x = b
    · simp only [refused,if_pos h] at v ⊢
      have l := (B.stay a x).mono_left (p.arms b)
      have k := (B.own x).1
      refine single (B.own x).2 (reduce (B.dual x) v) ?_ ?_ ?_ (by simp [c,h])
      all_goals
        simp only [disjoint_left,subset_iff,mem_inter,mem_sdiff,mem_union] at l k ⊢
        grind
    simp only [refused,if_neg h,not_not] at v ⊢
    exact plain _ (B.own x).2 (B.own x).1 v
  have ag : choices (B.Z a) (H ∪ B.Q a) (B.Q a) (E a i) true := by
    have q := (B.pq a).mono_left (ha.trans (p.arms b))
    refine single (B.ready a) w subset_union_right
      (union_subset_union Subset.rfl sdiff_subset) ?_ (by simp)
    simp only [disjoint_left,mem_sdiff,mem_inter,mem_union] at q ⊢
    grind
  refine finish B i U L c _ true avail ag (fixedSep p sub) ?_ (smallGuest p sub ha) largeSub ?_
  · intro x y n h
    have t : ∀ x y z : Bool, decide (x = z) = decide (y = z) → x = y := by decide
    exact (B.paint _ _ n (t _ _ _ h)).mono (largeSub _) (largeSub _)
  intro x m
  exact largeGuest p sub ha _ (of_decide_eq_true m)

lemma runTwo (p : Plan B E a r M f G A) (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (base : ∀ x ∈ M, active B E (f x) x (G (f x)))
    (ui : Ready B E a r M f G A b i) (uj : Ready B E a r M f G A d j)
    (ha : H ⊆ A b) (ka : K ⊆ A d)
    (w : B.Z a (H ∪ (B.Q a \ E a i))) (v : B.Z a (K ∪ (B.Q a \ E a j)))
    (fit : Fit B r M b d H K (E a i) (E a j)) : works B a (E a) := by
  obtain ⟨S,s,t⟩ := swap p (ha.trans (p.arms b)) (ka.trans (p.arms d)) fit
  exact t.elim (run p ds base s ui ha w) (run p ds base s uj ka v)

-- An outside vertex in color b gives up the b arm, which can meet
-- no inner vertex of the same color. The shared middle is tested.
structure Arms (B : Board ι β α) (a : β) (r : ι) (M : Finset ι)
    (A T : Bool → Finset α) (L : Finset α) : Prop where
  cover : ∀ b : Bool, B.p a ⊆ T b ∪ T (!b) ∪ L
  defn : ∀ b, A b = T b ∪ L
  out : ∀ x ∈ insert r M, Disjoint (B.C x) (T (B.c x))

variable {T : Bool → Finset α} {L : Finset α}

def point (B : Board ι β α) (E : β → τ → Finset α) (a : β)
    (T : Bool → Finset α) (L : Finset α) (b : Bool) (i : τ) :=
  B.Z a ((T b ∪ (L ∩ E a i)) ∪ (B.Q a \ E a i))

lemma singlePoint (p : Plan B E a r M f G A) (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (base : ∀ x ∈ M, active B E (f x) x (G (f x))) (arms : Arms B a r M A T L)
    (bad : ¬ works B a (E a))
    (ui : Ready B E a r M f G A b i) (uj : Ready B E a r M f G A b j)
    (w : point B E a T L b i) (v : point B E a T L b j) : i = j := by
  by_contra n
  have sub (k) : T b ∪ (L ∩ E a k) ⊆ A b := by
    rw [arms.defn b]; exact union_subset_union Subset.rfl inter_subset_left
  have rel (x) (m : x ∈ insert r M) (c : B.c x = b) : Disjoint (B.C x) (T b) := c ▸ arms.out x m
  have ij := ds a n
  apply bad
  apply runTwo p ds base ui uj (sub i) (sub j) w v
  refine ⟨ij,?_,?_,?_⟩
  all_goals
    intro x hx eq
    have h := rel x hx eq
    simp only [disjoint_left,mem_inter,mem_union] at h ij ⊢
    grind

lemma clipped (arms : Arms B a r M A T L) (_n : i ≠ j)
    (dis : Disjoint (E a i) (E a j))
    (no : ¬ point B E a T L (!b) j) :
    B.Z a ((T b ∪ (L \ E a j)) ∪ (B.Q a \ E a i)) := by
  apply (B.guest a).1 _ _ _ (reduce (B.guest a) no)
  have l := arms.cover b
  simp only [disjoint_left,subset_iff,mem_inter,mem_sdiff,mem_union] at l dis ⊢
  grind

lemma solve (p : Plan B E a r M f G A) (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (base : ∀ x ∈ M, active B E (f x) x (G (f x))) (arms : Arms B a r M A T L)
    (avail : ∀ b (U : Finset τ), U.card ≤ 2 → ∃ i ∉ U, Ready B E a r M f G A b i) :
    works B a (E a) := by
  by_contra bad
  have chooseTest (b) (U : Finset τ) (u : U.card ≤ 1) :
      ∃ i ∉ U, Ready B E a r M f G A b i ∧ ¬ point B E a T L b i := by
    obtain ⟨i,k,q⟩ := avail b U (by omega)
    by_cases w : point B E a T L b i
    · obtain ⟨j,z,t⟩ := avail b (insert i U) ((card_insert_le _ _).trans (by omega))
      exact ⟨j,fun l => z (mem_insert_of_mem l),t,fun v =>
        z (mem_insert.mpr (Or.inl (singlePoint p ds base arms bad t q v w)))⟩
    exact ⟨i,k,q,w⟩
  obtain ⟨i,_,u,w⟩ := chooseTest false ∅ (by simp)
  obtain ⟨j,d',v,z⟩ := chooseTest true {i} (by simp)
  have ne : i ≠ j := by simpa [ne_comm] using d'
  have ij := ds a ne
  have l := clipped (E:=E) (b:=false) arms ne ij z
  have t := clipped (E:=E) (b:=true) arms ne.symm ij.symm w
  have sub (b) (k) : T b ∪ (L \ E a k) ⊆ A b := by
    rw [arms.defn b]; exact union_subset_union Subset.rfl sdiff_subset
  apply bad
  apply runTwo p ds base u v (sub false j) (sub true i) l t
  refine ⟨ij,?_,?_,?_⟩
  · intro x _ g h; exact absurd (g.symm.trans h) (by decide)
  all_goals
    intro x hx eq
    have h := arms.out x hx
    rw [eq] at h
    simp only [disjoint_left,mem_sdiff,mem_inter,mem_union] at h ⊢
    grind

structure Strip (B : Board ι β α) (E : β → τ → Finset α) (e : β)
    (V : Finset ι) (G : Finset α) (R : ι → Finset α) : Prop where
  sub : G ⊆ B.p e
  out : ∀ x ∉ V, Disjoint (B.C x) G
  cut : ∀ x, R x ⊆ B.C x ∩ B.p e ∧ ¬ active B E e x (R x)
  rest : ∀ z ∈ B.p e, z ∉ G → ∃ x ∉ V, z ∈ R x

variable {V Lb : Finset ι} {R : ι → Finset α}

lemma stripStart (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j)) (e : β) :
    Strip B E e univ (B.p e) (fun _ => ∅) := by
  refine ⟨Subset.rfl,by simp,?_,by simp⟩
  intro x
  refine ⟨empty_subset _,?_⟩
  rintro ⟨i,j,n,p,q⟩
  have d := ds e n
  apply ((B.dual x).2 _).mp p
  apply (B.dual x).1 _ _ _ ((mms_self_dual_local (B.dual x) _).mpr q)
  simp only [empty_union,disjoint_left,subset_iff,mem_inter,mem_sdiff] at d ⊢
  grind

lemma stripStep (s : Strip B E e V H R) (sub : Lb ⊆ V)
    (off : ∀ x ∈ V, x ∉ Lb → ¬ active B E e x H) :
    ∃ K U, Strip B E e Lb K U := by
  let cut := fun x => if x ∈ V then B.C x ∩ H else R x
  let K := H \ (V \ Lb).biUnion B.C
  let U := fun x => if x ∈ Lb then R x else cut x
  refine ⟨K,U,sdiff_subset.trans s.sub,?_,?_,?_⟩
  · intro x n
    by_cases m : x ∈ V
    · refine disjoint_left.mpr ?_
      intro z w h
      exact (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨m,n⟩,w⟩)
    exact (s.out x m).mono_right sdiff_subset
  · intro x
    unfold U cut
    split
    · exact s.cut x
    next n =>
      split
      · next h =>
        refine ⟨inter_subset_inter Subset.rfl s.sub,fun q => off x h n ?_⟩
        exact project (B:=B) (E:=E) (a:=e) (x:=x) (fun _ _ t => (mem_inter.mp t).2) q
      exact s.cut x
  intro z k n
  by_cases h : z ∈ H
  · obtain ⟨x,v,t⟩ := mem_biUnion.mp (show z ∈ (V \ Lb).biUnion B.C from
      Classical.byContradiction fun q => n (mem_sdiff.mpr ⟨h,q⟩))
    obtain ⟨m,l⟩ := mem_sdiff.mp v
    exact ⟨x,l,by simp [U,cut,l,m,t,h]⟩
  obtain ⟨x,l,t⟩ := s.rest z k h
  have u : x ∉ Lb := fun v => l (sub v)
  exact ⟨x,u,by simp [U,cut,u,l,t]⟩

lemma hasPoint (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (bad : ¬ works B e (E e)) (s : Strip B E e V H R) : V.Nonempty := by
  by_contra emp
  let K := (univ.filter fun x => B.c x = true).biUnion R
  have t := share size (ds e) bad false K (by
    intro x p q
    refine (s.cut x).2 (project (B:=B) (E:=E) (a:=e) (x:=x) ?_ q)
    intro z w m
    obtain ⟨k,l⟩ := mem_sdiff.mp m
    obtain ⟨y,_,u⟩ := s.rest z k (fun h => disjoint_left.mp (s.out x (fun t => emp ⟨x,t⟩)) w h)
    have h : B.c y ≠ true := fun cy => l (mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,cy⟩,u⟩)
    have eq : y = x := Classical.byContradiction fun n =>
      disjoint_left.mp (B.paint _ _ n ((Bool.eq_false_iff.mpr h).trans p.symm))
        (mem_inter.mp ((s.cut y).1 u)).1 w
    exact eq ▸ u)
  have v := share size (ds e) bad true (B.p e \ K) (by
    intro x p q
    refine (s.cut x).2 (project (B:=B) (E:=E) (a:=e) (x:=x) ?_ q)
    intro z w m
    obtain ⟨k,l⟩ := mem_sdiff.mp m
    obtain ⟨y,v,u⟩ := mem_biUnion.mp
      (show z ∈ K from Classical.byContradiction fun n => l (mem_sdiff.mpr ⟨k,n⟩))
    have eq : y = x := Classical.byContradiction fun n =>
      disjoint_left.mp (B.paint _ _ n ((mem_filter.mp v).2.trans p.symm))
        (mem_inter.mp ((s.cut y).1 u)).1 w
    exact eq ▸ u)
  exact twoHot (B:=B) (E:=E) (e:=e) (ds e) inter_subset_left inter_subset_left t v
    (sdiff_disjoint.symm.mono inter_subset_right inter_subset_right)

lemma formArms (s : Strip B E a (insert r M) H R) :
    ∃ A T L, Arms B a r M A T L ∧ (∀ b, A b ⊆ B.p a) ∧
      ∀ x ∉ insert r M, ¬ active B E a x (A (B.c x)) := by
  let T := fun b => (univ.filter fun x => x ∉ insert r M ∧ B.c x = b).biUnion R
  let L := B.p a \ (T false ∪ T true)
  let A := fun b => T b ∪ L
  have tx (b) (z) (w : z ∈ T b) :
      ∃ y ∉ insert r M, B.c y = b ∧ z ∈ R y := by
    obtain ⟨y,v,q⟩ := mem_biUnion.mp w
    exact ⟨y,(mem_filter.mp v).2.1,(mem_filter.mp v).2.2,q⟩
  refine ⟨A,T,L,⟨?_,fun _ => rfl,?_⟩,?_,?_⟩
  · intro b
    cases b <;> simp only [L,subset_iff,mem_sdiff,mem_union,Bool.not_false,Bool.not_true] <;> grind
  · intro x m
    refine disjoint_left.mpr ?_
    intro z w h
    obtain ⟨y,n,c,q⟩ := tx _ _ h
    exact disjoint_left.mp (B.paint _ _ (show y ≠ x from fun e => n (e.symm ▸ m)) c)
      (mem_inter.mp ((s.cut y).1 q)).1 w
  · intro b
    refine union_subset ?_ sdiff_subset
    intro z w
    obtain ⟨y,_,_,q⟩ := tx _ _ w
    exact (mem_inter.mp ((s.cut y).1 q)).2
  intro x n q
  refine (s.cut x).2 (project (B:=B) (E:=E) (a:=a) (x:=x) ?_ q)
  intro z w m
  rcases mem_union.mp m with t|t
  · obtain ⟨y,_,c,v⟩ := tx _ _ t
    have eq : y = x := Classical.byContradiction fun u =>
      disjoint_left.mp (B.paint _ _ u c) (mem_inter.mp ((s.cut y).1 v)).1 w
    exact eq ▸ v
  obtain ⟨k,l⟩ := mem_sdiff.mp t
  obtain ⟨y,yn,u⟩ := s.rest z k (fun h => disjoint_left.mp (s.out x n) w h)
  have ty : z ∈ T (B.c y) := mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,yn,rfl⟩,u⟩
  cases cy : B.c y <;> rw [cy] at ty
  · exact (l (mem_union_left _ ty)).elim
  exact (l (mem_union_right _ ty)).elim

variable [Fintype β]

def cutsPossible (B : Board ι β α) (E : β → τ → Finset α) (V : Finset ι) :=
  ∃ L : Finset β, L.Nonempty ∧ V.card ≤ L.card ∧
    ∀ e ∈ L, ∃ H R, Strip B E e V H R

lemma common (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (many : Fintype.card ι ≤ Fintype.card β) (pos : 0 < Fintype.card β)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (bad : ∀ e, ¬ works B e (E e)) :
    ∃ (V : Finset ι) (L : Finset β) (G : β → Finset α),
      V.Nonempty ∧ L.Nonempty ∧ V.card ≤ L.card ∧
      (∀ e, G e ⊆ B.p e) ∧
      (∀ e ∈ L, ∃ R, Strip B E e V (G e) R) ∧
      ∀ J ⊆ L, J.Nonempty →
        let U := J.biUnion (fun e => V.filter fun x => active B E e x (G e))
        U.card ≤ J.card → V ⊆ U := by
  let O := univ.filter (cutsPossible B E)
  have hu : univ ∈ O := by
    refine mem_filter.mpr ⟨mem_univ _,univ,?_,?_,fun e _ => ⟨_,_,stripStart ds e⟩⟩
    · exact univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp pos)
    simpa only [card_univ] using many
  obtain ⟨V,h,m⟩ := exists_min_image O card ⟨_,hu⟩
  obtain ⟨L,ne,count,raw⟩ := (mem_filter.mp h).2
  have ex (e) : ∃ H R, H ⊆ B.p e ∧ (e ∈ L → Strip B E e V H R) := by
    by_cases t : e ∈ L
    · obtain ⟨H,R,u⟩ := raw e t
      exact ⟨H,R,u.sub,fun _ => u⟩
    exact ⟨∅,fun _ => ∅,empty_subset _,fun p => (t p).elim⟩
  choose G R w using ex
  obtain ⟨a,z⟩ := ne
  refine ⟨V,L,G,hasPoint size ds (bad a) ((w a).2 z),⟨_,z⟩,count,
    fun e => (w e).1, fun e t => ⟨R e,(w e).2 t⟩,?_⟩
  intro J sub non U bound
  have uv : U ⊆ V := by
    intro x k
    obtain ⟨e,_,t⟩ := mem_biUnion.mp k
    exact (mem_filter.mp t).1
  have u : U ∈ O := by
    refine mem_filter.mpr ⟨mem_univ _,J,non,bound,?_⟩
    intro e he
    apply stripStep ((w e).2 (sub he)) uv
    intro x k n q
    exact n (mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨k,q⟩⟩)
  exact (eq_of_subset_of_card_le uv (m U u)).symm.subset

lemma activeWhole {e : β} (s : H ⊆ B.p e) (v : active B E e x H) : active B E e x (B.p e) :=
  project (B:=B) (E:=E) (a:=e) (x:=x) (fun _ _ k => s k) v

def lost (B : Board ι β α) (E : β → τ → Finset α) (a : β)
    (M : Finset ι) (f : ι → β) (G : β → Finset α) :=
  univ.filter fun i => ∃ x ∈ M, ¬ fresh B x (f x) (G (f x)) (E a i)

lemma tooMany (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (bad : ¬ works B a (E a)) (n : r ∉ M)
    (inj : Set.InjOn f (↑M)) (dif : ∀ x ∈ M, f x ≠ a)
    (sa : Strip B E a (insert r M) (G a) R)
    (sub : ∀ e, G e ⊆ B.p e)
    (outside : ∀ x ∉ insert r M, ∀ y ∈ M, Disjoint (B.C x) (G (f y)))
    (base : ∀ x ∈ M, active B E (f x) x (G (f x))) :
    M.card < (lost B E a M f G).card := by
  obtain ⟨A,T,L,arms,tiny,ok⟩ := formArms sa
  have p : Plan B E a r M f G A := ⟨n,inj,dif,sub,tiny,outside⟩
  by_contra! k
  apply bad
  apply solve p ds base arms
  intro b U u
  let V := univ \ insert r M
  have once (x) (m : x ∈ V) (i j) (v : refused B E a A b x i)
      (w : refused B E a A b x j) : i = j := by
    by_cases h : B.c x = b
    · simp only [refused,if_pos h] at v w
      have t := ok x (mem_sdiff.mp m).2
      rw [h] at t
      exact Classical.byContradiction fun d => t ⟨i,j,d,v,w⟩
    simp only [refused,if_neg h] at v w
    exact uniqueLoss (B.dual x) (ds a) v w
  obtain ⟨X,cost,free⟩ := leave V (refused B E a A b) once
  have lt : (X ∪ lost B E a M f G ∪ U).card < (univ : Finset τ).card := by
    have z := card_union_le X (lost B E a M f G)
    have q := card_union_le (X ∪ lost B E a M f G) U
    have y := card_le_univ (insert r M)
    rw [card_insert_of_notMem n] at y
    rw [show V = univ \ insert r M from rfl,card_sdiff_of_subset (subset_univ _),card_univ,
      card_insert_of_notMem n] at cost
    rw [card_univ]
    omega
  obtain ⟨i,_,t⟩ := not_subset.mp (show ¬ univ ⊆ X ∪ lost B E a M f G ∪ U from
    fun h => lt.not_ge (card_le_card h))
  simp only [mem_union,not_or] at t
  refine ⟨i,t.2,fun x m => free i t.1.1 _ (mem_sdiff.mpr ⟨mem_univ _,m⟩),?_⟩
  exact fun x m => Classical.byContradiction fun v => t.1.2 (mem_filter.mpr ⟨mem_univ _,x,m,v⟩)

lemma consequences (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (many : Fintype.card ι ≤ Fintype.card β) (pos : 0 < Fintype.card β)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (bad : ∀ e, ¬ works B e (E e)) :
    ∃ (V : Finset ι) (L : Finset β) (G : β → Finset α), V.Nonempty ∧ L.Nonempty ∧
      V.card ≤ L.card ∧ (∀ e, G e ⊆ B.p e) ∧
      (∀ e ∈ L, ∀ x ∉ V, Disjoint (B.C x) (G e)) ∧
      ∀ a ∈ L, ∀ r ∈ V,
        (∃ f : ι → β, Set.InjOn f (↑(V.erase r)) ∧
          ∀ x ∈ V.erase r, f x ∈ L ∧ f x ≠ a ∧ active B E (f x) x (G (f x))) ∧
        ∀ f : ι → β, Set.InjOn f (↑(V.erase r)) →
          (∀ x ∈ V.erase r, f x ∈ L ∧ f x ≠ a ∧ active B E (f x) x (G (f x))) →
          (V.erase r).card < (lost B E a (V.erase r) f G).card := by
  obtain ⟨V,L,G,ne,nh,c,sub,reg,rich⟩ := common size many pos ds bad
  have out (e) (h : e ∈ L) := (reg e h).choose_spec.out
  refine ⟨V,L,G,ne,nh,c,sub,out,?_⟩
  intro a ha r hr
  let F := fun e => V.filter fun x => active B E e x (G e)
  constructor
  · obtain ⟨f,i,g⟩ := mms_common_reserve_matching V L F c
      (fun _ _ => filter_subset ..) rich a ha r hr
    exact ⟨f,i,fun x q => ⟨(g x q).1,(g x q).2.1,(mem_filter.mp (g x q).2.2).2⟩⟩
  intro f i g
  obtain ⟨R,strip⟩ := reg a ha
  apply tooMany (G:=G) (R:=R) size ds (bad a) (notMem_erase _ _) i
    (fun x q => (g x q).2.1) _ sub _ (fun x q => (g x q).2.2)
  · rwa [insert_erase hr]
  rw [insert_erase hr]
  exact fun x k y q => out _ (g y q).1 x k

lemma damage {M : Finset ι} (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (base : ∀ x ∈ M, active B E (f x) x (G (f x))) (excess : M.card < (lost B E a M f G).card) :
    ∃ x ∈ M, ∃ i j, i ≠ j ∧ ¬ active B E (f x) x (B.p (f x) \ E a i) ∧
      ¬ active B E (f x) x (B.p (f x) \ E a j) := by
  by_contra no
  let q (x : ι) (i : τ) := ¬ active B E (f x) x (B.p (f x) \ E a i)
  obtain ⟨U,c,w⟩ := leave M q (fun x m i j a b => Classical.byContradiction fun n =>
    no ⟨x,m,i,j,n,a,b⟩)
  apply excess.not_ge
  refine le_trans (card_le_card ?_) c
  intro i h
  obtain ⟨x,m,t⟩ := (mem_filter.mp h).2
  exact Classical.byContradiction fun n => w i n x m (fun p => t (viaCuts (ds _) p (base x m)))

end
end MmsRelay

open scoped Classical in
theorem mms_private_critical_tests {ι β α τ : Type}
    [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq τ]
    [Fintype ι] [Fintype β] [Fintype τ]
    (C P : ι → Finset α) (W : ι → Finset α → Prop) (c : ι → Bool)
    (p : β → Finset α) (Q : β → Finset α) (Z : β → Finset α → Prop)
    (E : β → τ → Finset α) :
    Fintype.card ι + 2 ≤ Fintype.card τ →
    Fintype.card ι ≤ Fintype.card β → 0 < Fintype.card β →
    (∀ x, mms_self_dual (C x) (W x)) →
    (∀ x, P x ⊆ C x ∧ W x (P x)) →
    (Pairwise fun x y => Disjoint (P x) (C y)) →
    (∀ x y, x ≠ y → c x = c y → Disjoint (C x) (C y)) →
    (Pairwise fun e f => Disjoint (p e) (p f)) →
    (∀ e x, Disjoint (p e) (P x)) → (∀ e, Disjoint (p e) (Q e)) →
    (∀ e x, Disjoint (Q e) (C x)) →
    (∀ e, mms_self_dual (p e ∪ Q e) (Z e)) → (∀ e, Z e (Q e)) →
    (∀ e, Pairwise fun i j => Disjoint (E e i) (E e j)) →
    (∀ e, ¬ ∃ (j : τ) (S T : Option ι → Finset α),
        (∀ x, W x (S (some x)) ∧ W x (T (some x))) ∧ Z e (S none) ∧ Z e (T none) ∧
        (Pairwise fun x y => Disjoint (S x) (S y)) ∧
        (Pairwise fun x y => Disjoint (T x) (T y)) ∧
        Disjoint ((Finset.univ.biUnion S) ∩ E e j) (Finset.univ.biUnion T)) →
    let active := fun (e : β) (x : ι) (H : Finset α) =>
      ∃ i j, i ≠ j ∧ W x (H ∪ (P x ∩ E e i)) ∧ W x (H ∪ (P x ∩ E e j))
    let fits := fun (x : ι) (e : β) (H I : Finset α) =>
      ∃ U V, U ⊆ P x ∧ V ⊆ P x ∧ Disjoint (U ∩ I) V ∧
        W x ((p e \ I) ∪ U) ∧ W x (H ∪ V)
    ∃ (V : Finset ι) (L : Finset β) (G : β → Finset α), V.Nonempty ∧ L.Nonempty ∧
      V.card ≤ L.card ∧ (∀ e, G e ⊆ p e) ∧ (∀ e ∈ L, ∀ x ∉ V, Disjoint (C x) (G e)) ∧
      ∀ a ∈ L, ∀ r ∈ V,
        let good := fun f : ι → β => Set.InjOn f (↑(V.erase r)) ∧
          ∀ x ∈ V.erase r, f x ∈ L ∧ f x ≠ a ∧ active (f x) x (G (f x))
        (∃ f, good f) ∧
        ∀ f, good f → (V.erase r).card <
          (Finset.univ.filter fun i => ∃ x ∈ V.erase r,
            ¬ fits x (f x) (G (f x)) (E a i)).card := by
  classical
  intro size many pos dual own apart paint sep stay pq free guest ready ds bad
  let B : MmsPins.Board ι β α :=
    ⟨C,P,W,c,p,fun _ => ∅,Q,Z,dual,own,apart,paint,sep,stay,pq,free,guest,ready⟩
  obtain ⟨V,L,G,v,l,n,s,t,h⟩ := MmsRelay.consequences (B:=B) size many pos ds bad
  refine ⟨V,L,G,v,l,n,s,t,?_⟩
  intro a u r y
  exact ⟨(h a u r y).1,fun f q => (h a u r y).2 f q.1 q.2⟩
