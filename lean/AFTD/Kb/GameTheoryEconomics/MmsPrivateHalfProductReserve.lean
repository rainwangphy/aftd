import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsPrivatePairContactReserve
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerMatching
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerCover
import AFTD.Kb.GameTheoryEconomics.MmsPrivateSaturatedStar
import AFTD.Kb.GameTheoryEconomics.MmsPrivateReserveColoring
import AFTD.Kb.GameTheoryEconomics.MmsPrivateDegreeSelection
import AFTD.Kb.GameTheoryEconomics.MmsPrivateParallelGrants
import AFTD.Kb.GameTheoryEconomics.MmsPrivateCoordinatedCuts

/-!
# mms_private_half_product_reserve

Topic: fair_division   Node: ad341131c18c

Provenance: original. Related work: OP-4106 IN-2739. Private advance choice of a label, an intermediate problem motivated by the discrete reduction of arXiv:2612.31277 and the two-allocation argument of arXiv:2502.05141. See state/campaigns/subadditive_half_mms/session10.md.

Fix types ι, β, α, τ with decidable equality. The types ι, β, τ are finite. Set k = card ι. Assume k+2 ≤ card τ. Fix natural numbers d,w and assume 2 ≤ d and k * ((d-1)^w + choose(k+w,w)) < d^w. Write u and v for the numbers of players of colors false and true respectively. Assume u*v + k*(2*w) < 2*(card β). The fixed players x of type ι have finite sets C x and P x of goods of type α, predicates W x on finite sets, and Boolean colors c x. Each alternative e of type β has finite sets p e and Q e of goods and a predicate Z e on finite sets. For every x assume mms_self_dual (C x) (W x), P x ⊆ C x and W x (P x). For all distinct x,y assume P x disjoint from C y, and if c x = c y also assume C x disjoint from C y. The p e are pairwise disjoint for distinct e. Each p e is disjoint from all P x and from Q e. Each Q e is disjoint from all C x. For each e assume mms_self_dual (p e ∪ Q e) (Z e) and Z e (Q e). Then there exists one e in β such that for every D : τ → Finset α pairwise disjoint at distinct indices there exist an index j of type τ and two families S,T of finite sets indexed by Option ι such that each W x wins on both S (some x) and T (some x), Z e wins on S none and T none, within each family sets at distinct indices are disjoint, and the intersection of the union of S with D j is disjoint from the union of T. The type τ is fixed before selecting e.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 2000
namespace MmsParallel
open MmsPins Finset
open scoped Classical
noncomputable section
variable {ι β α τ : Type} [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq τ]
variable [Fintype ι] [Fintype β] [Fintype τ]
variable {B : Board ι β α} {a : β} {x y : ι} {E : β → τ → Finset α}
variable {M : Finset ι} {d w : ℕ}

def window (M : Finset ι) (c : ι → Bool) (b : Bool) : Finset (Option ι) :=
  insert none ((rest M c b).image some)

lemma countWindow (M : Finset ι) (c : ι → Bool) (b : Bool) :
    (window M c b).card = (rest M c b).card + 1 := by
  rw [window, card_insert_of_notMem (by simp),card_image_of_injective _ (Option.some_injective _)]

def far (B : Board ι β α) (M : Finset ι) (x : ι) :=
  (M.filter fun y => B.c y ≠ B.c x).biUnion B.C

def available (B : Board ι β α) (E : β → τ → Finset α) (a : β) (x : ι) :=
  univ.filter fun h => strong B E h x ∧ h ≠ a

def repeatable (B : Board ι β α) (E : β → τ → Finset α) (M : Finset ι) (x : ι) :=
  univ.filter fun h => hot (B.W x) (B.p h ∩ far B M x) (B.P x) (E h)

structure ListOK (B : Board ι β α) (E : β → τ → Finset α) (a : β)
    (M : Finset ι) (x : ι) (tag : Bool → Fin d) (g : β → Fin d)
    (f : Option ι → β) (A : Option ι → Finset α) : Prop where
  ne : ∀ t, f t ≠ a
  sub : ∀ t, A t ⊆ B.C x ∩ B.p (f t)
  active : ∀ t, strong B E (f t) x ∧ hot (B.W x) (A t) (B.P x) (E (f t))
  allow : ∀ t, g (f t) ≠ tag (!B.c x)
  share : ∀ t, g (f t) ≠ tag (B.c x) → Disjoint (A t) (far B M x)
  diff : ∀ y ∉ M, ∀ i ∈ window M B.c (B.c x), ∀ j ∈ window M B.c (B.c x),
    i ≠ j → Disjoint (A i ∩ B.C y) (A j)

lemma buildList (mx : x ∈ M) (tag : Bool → Fin d) (two : Function.Injective tag) (g : β → Fin d)
    (good : MmsRareSlots.usable (available B E a x) (repeatable B E M x)
      (tag (B.c x)) (tag (!B.c x)) (rest M B.c (B.c x)).card g) :
    ∃ f A, ListOK B E a M x tag g f A := by
  rcases good with ⟨h,m,c⟩|z
  · obtain ⟨u,v⟩ := mem_inter.mp m
    obtain ⟨s,n⟩ := (mem_filter.mp u).2
    have hh : hot (B.W x) (B.p h ∩ far B M x) (B.P x) (E h) := (mem_filter.mp v).2
    let L := B.C x ∩ (B.p h ∩ far B M x)
    refine ⟨fun _ => h,fun _ => L,fun _ => n,fun _ =>
      inter_subset_inter Subset.rfl inter_subset_left,fun _ => ⟨s,?_⟩,?_,?_,?_⟩
    · exact project (B:=B) (E:=E) (x:=x) (a:=h) (fun _ l k => mem_inter.mpr ⟨l,k⟩) hh
    · exact fun _ p => (Bool.not_ne_self _) (two (p.symm.trans c))
    · exact fun _ p => (p c).elim
    intro y no i _ j _ _
    refine disjoint_left.mpr ?_
    intro z m _
    obtain ⟨l,k⟩ := mem_inter.mp m
    obtain ⟨r,t⟩ := mem_inter.mp l
    obtain ⟨u,m,h⟩ := mem_biUnion.mp (mem_inter.mp t).2
    obtain ⟨p,q⟩ := mem_filter.mp m
    by_cases eq : B.c y = B.c x
    · exact disjoint_left.mp (B.paint x y (fun a => no (by rw [← a]; exact mx)) eq.symm) r k
    have same := (show ∀ u v b : Bool, u ≠ b → v ≠ b → u = v by decide) _ _ _ eq q
    exact disjoint_left.mp (B.paint y u (fun a => no (a.symm ▸ p)) same) k h
  let T := window M B.c (B.c x)
  let D := (available B E a x \ repeatable B E M x).filter fun h => g h ≠ tag (!B.c x)
  have le : T.card ≤ D.card := by rw [show T = window M B.c (B.c x) from rfl, countWindow]; exact z
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=↥T) (β:=↥D)
    (by simpa only [Fintype.card_coe] using le)
  let deflt : T := ⟨none,mem_insert_self _ _⟩
  let idx (t : Option ι) : T := if m : t ∈ T then ⟨t,m⟩ else deflt
  let f (t) := (e (idx t)).val
  have take (t) : (strong B E (f t) x ∧ f t ≠ a) ∧
      ¬ hot (B.W x) (B.p (f t) ∩ far B M x) (B.P x) (E (f t)) ∧
      g (f t) ≠ tag (!B.c x) := by
    obtain ⟨m,l⟩ := mem_filter.mp (e (idx t)).property
    obtain ⟨k,u⟩ := mem_sdiff.mp m
    exact ⟨(mem_filter.mp k).2,fun h => u (mem_filter.mpr ⟨mem_univ _,h⟩),l⟩
  let A := fun t => B.C x ∩ (B.p (f t) \ far B M x)
  have small (t) : A t ⊆ B.C x ∩ B.p (f t) := inter_subset_inter Subset.rfl sdiff_subset
  refine ⟨f,A,fun t => (take t).1.2,small,fun t => ⟨(take t).1.1,?_⟩,
    fun t => (take t).2.2,fun t _ => sdiff_disjoint.mono_left inter_subset_right,?_⟩
  · exact project (B:=B) (E:=E) (x:=x) (a:=f t) (fun _ l k => mem_inter.mpr ⟨l,k⟩)
      (((take t).1.1 _).resolve_left (take t).2.1)
  intro y _ i m j n ne
  have diff : f i ≠ f j := by
    intro eq
    have k := congrArg Subtype.val (e.injective (Subtype.ext eq : e (idx i) = e (idx j)))
    apply ne
    simpa only [idx,dif_pos (show i ∈ T from m),dif_pos (show j ∈ T from n)] using k
  exact (B.sep diff).mono (inter_subset_left.trans ((small i).trans inter_subset_right))
    ((small j).trans inter_subset_right)

lemma rich (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (bad : ¬ works B a (E a)) (hd : 2 ≤ d)
    (low : Fintype.card ι * ((d-1)^w + (Fintype.card ι + w).choose w) < d^w)
    (core : ∀ x, B.c x = true → strong B E a x → x ∈ M)
    (deg : ∀ x ∈ M, (rest M B.c (B.c x)).card + 2*w ≤ (available B E a x).card + 1) :
    False := by
  let tag : Bool → Fin d := fun b => if b then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have two : Function.Injective tag := by
    rintro (_|_) (_|_) h <;> first | rfl | simp [tag,Fin.ext_iff] at h
  obtain ⟨g,ok⟩ := mms_private_reserve_coloring M B.c (available B E a)
    (repeatable B E M) (fun x => (rest M B.c (B.c x)).card) d w tag hd low
    (fun _ _ => card_le_univ _) deg
  have get (x) : ∃ f A, x ∈ M → ListOK B E a M x tag g f A := by
    by_cases m : x ∈ M
    · obtain ⟨f,A,h⟩ := buildList (B:=B) (E:=E) (a:=a) m tag two g (ok x m)
      exact ⟨f,A,fun _ => h⟩
    exact ⟨fun _ => a,fun _ => ∅,fun h => (m h).elim⟩
  choose f A h using get
  apply contradiction (M:=M) (f:=f) (A:=A) size ds bad
  refine ⟨fun b => ⟨window M B.c b,by rw [countWindow]; omega,?_⟩,core,
    fun x m => (h x m).sub,fun x m => (h x m).ne,fun x m => (h x m).active,?_⟩
  · intro x m c
    rw [← c]
    exact (h x m).diff
  intro x m y n c t u
  by_cases eq : f x t = f y u
  · have e : (!B.c x) = B.c y := (show ∀ i j : Bool, i ≠ j → (!i) = j by decide) _ _ c
    have w := (h x m).allow t
    rw [e,eq] at w
    refine ((h y n).share u w).symm.mono_left ?_
    exact fun z v => mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨m,c⟩,(mem_inter.mp v).1⟩
  exact (B.sep eq).mono inter_subset_right (((h y n).sub u).trans inter_subset_right)

lemma orientation (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (bad : ¬ works B a (E a)) (hd : 2 ≤ d)
    (low : Fintype.card ι * ((d-1)^w + (Fintype.card ι + w).choose w) < d^w)
    (b : Bool) (core : ∀ x, B.c x = b → strong B E a x → x ∈ M)
    (deg : ∀ x ∈ M, ((univ \ M).filter fun y => B.c y ≠ B.c x).card + 2*w <
      (univ.filter fun h => strong B E h x).card) : False := by
  let c := fun x => decide (B.c x = b)
  have eq (x y) : c x = c y ↔ B.c x = B.c y := by
    unfold c
    exact (show ∀ i j b : Bool, decide (i = b) = decide (j = b) ↔ i = j by decide) _ _ _
  let D : Board ι β α := { B with c := c, paint := fun x y n h => B.paint x y n ((eq x y).mp h) }
  apply rich (B:=D) (E:=E) (a:=a) (M:=M) size ds bad hd low
  · intro x k
    exact core x (of_decide_eq_true k)
  intro x m
  have p : rest M D.c (D.c x) = (univ \ M).filter fun y => B.c y ≠ B.c x := by
    apply filter_congr
    intro y _
    change (!c y) = c x ↔ _
    refine Iff.trans ?_ (not_congr (eq y x))
    exact (show ∀ i j : Bool, (!i) = j ↔ i ≠ j by decide) _ _
  rw [p]
  have s : (univ.filter fun h => strong B E h x) ⊆ insert a (available D E a x) := by
    intro h k
    by_cases l : h = a
    · exact mem_insert.mpr (.inl l)
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp k).2,l⟩)
  exact (deg x m).le.trans ((card_le_card s).trans (card_insert_le _ _))
end
end MmsParallel

theorem mms_private_half_product_reserve {ι β α τ : Type}
    [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq τ]
    [Fintype ι] [Fintype β] [Fintype τ]
    (C P : ι → Finset α) (W : ι → Finset α → Prop) (c : ι → Bool)
    (p : β → Finset α) (Q : β → Finset α) (Z : β → Finset α → Prop) (d w : ℕ) :
    Fintype.card ι + 2 ≤ Fintype.card τ →
    2 ≤ d → Fintype.card ι * ((d-1)^w + (Fintype.card ι + w).choose w) < d^w →
    (let u := (Finset.univ.filter fun x => c x = false).card
     let v := (Finset.univ.filter fun x => c x = true).card
     u * v + Fintype.card ι * (2*w) < 2 * Fintype.card β) →
    (∀ x, mms_self_dual (C x) (W x)) →
    (∀ x, P x ⊆ C x ∧ W x (P x)) →
    (Pairwise fun x y => Disjoint (P x) (C y)) →
    (∀ x y, x ≠ y → c x = c y → Disjoint (C x) (C y)) →
    (Pairwise fun e f => Disjoint (p e) (p f)) →
    (∀ e x, Disjoint (p e) (P x)) → (∀ e, Disjoint (p e) (Q e)) →
    (∀ e x, Disjoint (Q e) (C x)) →
    (∀ e, mms_self_dual (p e ∪ Q e) (Z e)) → (∀ e, Z e (Q e)) →
    ∃ e, ∀ D : τ → Finset α, (Pairwise fun i j => Disjoint (D i) (D j)) →
      ∃ (j : τ) (S T : Option ι → Finset α),
        (∀ x, W x (S (some x)) ∧ W x (T (some x))) ∧ Z e (S none) ∧ Z e (T none) ∧
        (Pairwise fun x y => Disjoint (S x) (S y)) ∧
        (Pairwise fun x y => Disjoint (T x) (T y)) ∧
        Disjoint ((Finset.univ.biUnion S) ∩ D j) (Finset.univ.biUnion T) := by
  classical
  intro size hd low threshold dual own apart paint sep stay pq free guest ready
  by_contra h
  let B : MmsPins.Board ι β α :=
    ⟨C,P,W,c,p,fun _ => ∅,Q,Z,dual,own,apart,paint,sep,stay,pq,free,guest,ready⟩
  have get (e) : ∃ D : τ → Finset α, (Pairwise fun i j => Disjoint (D i) (D j)) ∧
      ¬ MmsPins.works B e D := by
    by_contra no
    exact h ⟨e,fun D d => Classical.byContradiction fun w => no ⟨D,d,w⟩⟩
  choose E ds bad using get
  let S := fun x => Finset.univ.filter fun h => MmsPins.strong B E h x
  obtain ⟨a,b,M,core,deg⟩ := mms_private_degree_selection c S (2*w) threshold
  exact MmsParallel.orientation (B:=B) (M:=M) size ds (bad a) hd low b
    (fun x h v => core x h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v⟩)) deg
