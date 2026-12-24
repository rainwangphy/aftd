import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPrivatePairContactReserve
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerMatching
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerCover
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsPrivateSaturatedStar
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# mms_private_group_equality

Topic: fair_division   Node: 17ec2c92a358

Provenance: original. Related work: Private label preselection for OP-4106 IN-2718, motivated by arXiv:2612.31277 and arXiv:2502.05141. See state/campaigns/subadditive_half_mms/session8.md. Compare mms_private_fan_obstruction and mms_private_graph_obstruction.

Fix four types ι, β, α and τ with decidable equality. The index types ι for fixed classes, β for alternatives and τ for tests are finite. Write k for the cardinality of ι. At the outset assume that τ has at least k+2 elements and β has at least k elements and is nonempty. Each fixed index x has finite sets C x and P x of goods of type α, a predicate W x on finite sets of goods, and a Boolean color c x. Each alternative e has finite sets p e and Q e of goods and a predicate Z e on finite sets of goods. Let u count fixed indices of color false and v count those of color true. Assume that u times v is less than or equal to the cardinality of β plus min(u,v). Each W x satisfies mms_self_dual on C x. Each P x is contained in C x, wins for W x and is disjoint from every C y with y different from x. Different fixed classes of equal color are disjoint. The sets p e are pairwise disjoint for distinct e and each misses every P x and its own Q e. Each Q e is disjoint from every C x. Each Z e satisfies mms_self_dual on the union of p e and Q e, and wins on Q e. Then there exists a single e in β such that the following holds for every indexed family D from the already fixed type τ to finite sets of goods. Suppose D i and D j are disjoint for distinct indices. Then there exist an index j in τ and two families S and T of finite sets of goods indexed by Option ι. Each W x wins on both S (some x) and T (some x), and Z e wins on both S none and T none. Within each family the sets at distinct indices are disjoint. The intersection of D j with the union of all sets in S is disjoint from the union of all sets in T.
-/

set_option maxHeartbeats 2000000
namespace MmsPins
open Finset
open scoped Classical
noncomputable section
variable {ι β : Type} [DecidableEq ι] [DecidableEq β] [Fintype ι] [Fintype β]

def team (c : ι → Bool) (b : Bool) := univ.filter fun x => c x = b

def colorsOK (c : ι → Bool) (F : β → ι → Prop) :=
  ∀ (a : β) (b : Bool), ∃ g : Finset β → ι,
    ∀ L : Finset β, a ∉ L → (∀ x, c x = b → F a x → ∃ e ∈ L, F e x) →
      c (g L) ≠ b ∧ ¬ F a (g L) ∧
      ∀ K : Finset β, a ∉ K → (∀ x, c x = b → F a x → ∃ e ∈ K, F e x) →
        Disjoint L K → g L ≠ g K

lemma productBound {c : ι → Bool} {F : β → ι → Prop}
    (both : ∀ e b, ∃ x, c x = b ∧ F e x) (cover : colorsOK c F)
    (b : Bool) (V : Finset ι) (J : Finset β)
    (h : ∀ a ∈ J, ∀ x, c x = b → F a x → x ∈ V) :
    J.card ≤ V.card * (team c (!b)).card := by
  induction V using Finset.strongInductionOn generalizing J with
  | _ V ih =>
    by_contra! more
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < J.card by omega)
    obtain ⟨v,cv,wv⟩ := both a b
    obtain ⟨y,cy,wy⟩ := both a (!b)
    let Q := team c (!b)
    have yq : y ∈ Q := mem_filter.mpr ⟨mem_univ _,cy⟩
    let R (x : ι) := J.filter fun e => F e x
    let K (z : V × Q) := (R z.1.val).erase a
    have cond (L : Finset (V × Q)) : L.card ≤ (L.biUnion K).card := by
      by_cases n : L.Nonempty
      · let X := L.image fun z => z.1.val
        have sub : X ⊆ V := by
          intro x m
          obtain ⟨z,_,rfl⟩ := mem_image.mp m
          exact z.1.property
        have proper : V \ X ⊂ V := by
          obtain ⟨z,p⟩ := n
          exact (ssubset_iff_of_subset sdiff_subset).mpr
            ⟨z.1.val,z.1.property,fun q => (mem_sdiff.mp q).2 (mem_image.mpr ⟨z,p,rfl⟩)⟩
        have rem := ih (V \ X) proper (J \ X.biUnion R) (by
          intro e m x d k
          obtain ⟨l,r⟩ := mem_sdiff.mp m
          exact mem_sdiff.mpr ⟨h e l x d k,fun t =>
            r (mem_biUnion.mpr ⟨x,t,mem_filter.mpr ⟨l,k⟩⟩)⟩)
        have siz : L.card ≤ X.card * Q.card := by
          rw [← card_product]
          apply card_le_card_of_injOn (fun z : V × Q => (z.1.val,z.2.val))
          · intro z p
            exact mem_product.mpr ⟨mem_image.mpr ⟨z,p,rfl⟩,z.2.property⟩
          intro z _ t _ e
          exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
        have p : X.biUnion R ⊆ insert a (L.biUnion K) := by
          intro e m
          obtain ⟨x,t,r⟩ := mem_biUnion.mp m
          obtain ⟨z,d,rfl⟩ := mem_image.mp t
          by_cases l : e = a
          · exact mem_insert.mpr (.inl l)
          exact mem_insert_of_mem (mem_biUnion.mpr ⟨z,d,mem_erase.mpr ⟨l,r⟩⟩)
        have le := (card_le_card p).trans (card_insert_le ..)
        have parts : J.card ≤ (J \ X.biUnion R).card + (X.biUnion R).card :=
          card_le_card_sdiff_add_card
        have cnt : V.card * Q.card = (V \ X).card * Q.card + X.card * Q.card := by
          rw [← Nat.add_mul,card_sdiff_of_subset sub,Nat.sub_add_cancel (card_le_card sub)]
        change _ ≤ _ * Q.card at rem
        change V.card * Q.card < _ at more
        omega
      simp [not_nonempty_iff_eq_empty.mp n]
    obtain ⟨f,u,t⟩ := (all_card_le_biUnion_card_iff_exists_injective K).mp cond
    let A (z : Q) := univ.image fun x : V => f (x,z)
    have no (z) : a ∉ A z := by
      intro p
      obtain ⟨x,_,r⟩ := mem_image.mp p
      exact (mem_erase.mp (t (x,z))).1 r
    have hits (z) (x) (m : c x = b) (n : F a x) : ∃ e ∈ A z, F e x := by
      let r : V := ⟨x,h a ha x m n⟩
      exact ⟨f (r,z),mem_image.mpr ⟨r,mem_univ _,rfl⟩,(mem_filter.mp (mem_erase.mp (t (r,z))).2).2⟩
    obtain ⟨g,d⟩ := cover a b
    have bill (z) := d (A z) (no z) (hits z)
    have lt : (Q.erase y).card < Q.card := card_lt_card (erase_ssubset yq)
    apply lt.not_ge
    rw [← Fintype.card_coe Q,← card_univ]
    apply card_le_card_of_injOn (fun z => g (A z))
    · intro z _
      have r := bill z
      have cs := (show ∀ a b : Bool, a ≠ b → a = !b by decide) _ _ r.1
      exact mem_erase.mpr ⟨fun v => r.2.1 (by change g (A z) = y at v; rw [v]; exact wy),mem_filter.mpr ⟨mem_univ _,cs⟩⟩
    intro z _ w _ e
    by_contra dif
    refine (bill z).2.2 _ (no w) (hits w) ?_ e
    apply disjoint_left.mpr
    intro k p q
    obtain ⟨x,_,m⟩ := mem_image.mp p
    obtain ⟨v,_,n⟩ := mem_image.mp q
    exact dif (congrArg Prod.snd (u (m.trans n.symm)))

lemma deficit {F : β → ι → Prop}
    (many : Fintype.card ι ≤ Fintype.card β) (pos : 0 < Fintype.card ι)
    (short : ∀ a r (f : ι → β), Set.InjOn f {x | x ≠ r} →
      (∀ x, x ≠ r → f x ≠ a) → ¬ ∀ x, x ≠ r → F (f x) x) :
    ∃ (S : Finset ι) (J : Finset β), 2 ≤ S.card ∧
      Fintype.card β + 2 ≤ J.card + S.card ∧
      ∀ a ∈ J, ∀ x, F a x → x ∉ S := by
  let R (x : ι) := univ.filter fun a => F a x
  let K (x : ι) := insert none ((R x).image some)
  by_cases h : ∀ L : Finset ι, L.card ≤ (L.biUnion K).card
  · obtain ⟨g,inj,w⟩ := (all_card_le_biUnion_card_iff_exists_injective K).mp h
    obtain ⟨r,no⟩ : ∃ r, ∀ x, x ≠ r → g x ≠ none := by
      by_cases p : ∃ a, g a = none
      · obtain ⟨a,q⟩ := p
        exact ⟨a,fun x t n => t (inj (n.trans q.symm))⟩
      obtain ⟨a⟩ := Fintype.card_pos_iff.mp pos
      exact ⟨a,fun x _ n => p ⟨x,n⟩⟩
    letI : Nonempty β := Fintype.card_pos_iff.mp (pos.trans_le many)
    have get (x) (m : x ≠ r) : ∃ a, g x = some a ∧ F a x := by
      obtain ⟨a,y,z⟩ := mem_image.mp ((mem_insert.mp (w x)).resolve_left (no _ m))
      exact ⟨a,z.symm,(mem_filter.mp y).2⟩
    choose! f t using get
    let V := univ.erase r
    have lt : (V.image f).card < (univ : Finset β).card := by
      apply card_image_le.trans_lt
      have v := card_lt_card (erase_ssubset (mem_univ r))
      simpa only [V,card_univ] using v.trans_le ((card_univ (α:=ι)).le.trans many)
    obtain ⟨a,_,k⟩ := not_subset.mp (show ¬ univ ⊆ V.image f from fun s => lt.not_ge (card_le_card s))
    exfalso
    refine short a r f ?_ ?_ (fun x n => (t x n).2)
    · intro x m y n eq
      exact inj ((t x m).1.trans ((congrArg some eq).trans (t y n).1.symm))
    intro x p eq
    exact k (mem_image.mpr ⟨x,mem_erase.mpr ⟨p,mem_univ _⟩,eq⟩)
  push Not at h
  obtain ⟨S,m⟩ := h
  obtain ⟨x,v⟩ := card_pos.mp (show 0 < S.card by omega)
  have sub : insert none ((S.biUnion R).image some) ⊆ S.biUnion K := by
    intro z p
    rcases mem_insert.mp p with rfl|q
    · exact mem_biUnion.mpr ⟨x,v,mem_insert_self _ _⟩
    obtain ⟨a,l,rfl⟩ := mem_image.mp q
    obtain ⟨y,r,s⟩ := mem_biUnion.mp l
    exact mem_biUnion.mpr ⟨y,r,mem_insert_of_mem (mem_image.mpr ⟨a,s,rfl⟩)⟩
  have l := (card_le_card sub).trans_lt m
  rw [card_insert_of_notMem (by simp),card_image_of_injective _ (fun _ _ h => Option.some.inj h)] at l
  refine ⟨S,univ \ S.biUnion R,by omega,?_,?_⟩
  · rw [card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  intro a q y d r
  exact (mem_sdiff.mp q).2 (mem_biUnion.mpr ⟨y,r,mem_filter.mpr ⟨mem_univ _,d⟩⟩)

end
end MmsPins
set_option maxHeartbeats 2000000
namespace MmsPins
open Finset
open scoped Classical
noncomputable section
variable {ι β : Type} [DecidableEq ι] [DecidableEq β] [Fintype ι] [Fintype β]
variable {F : β → ι → Prop} {c : ι → Bool} {b : Bool} {V : Finset ι} {J : Finset β}

lemma peakMatch (both : ∀ e b, ∃ x, c x = b ∧ F e x) (cover : colorsOK c F)
    (h : ∀ a ∈ J, ∀ x, c x = b → F a x → x ∈ V)
    (full : V.card * (team c (!b)).card ≤ J.card) :
    ∃ f : V × (team c (!b)) → β, Function.Injective f ∧
      ∀ z, f z ∈ J ∧ F (f z) z.1.val := by
    let Q := team c (!b)
    let R (x : ι) := J.filter fun e => F e x
    let K (z : V × Q) := R z.1.val
    have cond (L : Finset (V × Q)) : L.card ≤ (L.biUnion K).card := by
      by_cases n : L.Nonempty
      · let X := L.image fun z => z.1.val
        have sub : X ⊆ V := by
          intro x m
          obtain ⟨z,_,rfl⟩ := mem_image.mp m
          exact z.1.property
        have rem := productBound both cover b (V \ X) (J \ X.biUnion R) (by
          intro e m x d k
          obtain ⟨l,r⟩ := mem_sdiff.mp m
          exact mem_sdiff.mpr ⟨h e l x d k,fun t =>
            r (mem_biUnion.mpr ⟨x,t,mem_filter.mpr ⟨l,k⟩⟩)⟩)
        have siz : L.card ≤ X.card * Q.card := by
          rw [← card_product]
          apply card_le_card_of_injOn (fun z : V × Q => (z.1.val,z.2.val))
          · intro z p
            exact mem_product.mpr ⟨mem_image.mpr ⟨z,p,rfl⟩,z.2.property⟩
          intro z _ t _ e
          exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
        have p : X.biUnion R ⊆ L.biUnion K := by
          intro e m
          obtain ⟨x,t,r⟩ := mem_biUnion.mp m
          obtain ⟨z,d,rfl⟩ := mem_image.mp t
          exact mem_biUnion.mpr ⟨z,d,r⟩
        have le := card_le_card p
        have parts : J.card ≤ (J \ X.biUnion R).card + (X.biUnion R).card :=
          card_le_card_sdiff_add_card
        have cnt : V.card * Q.card = (V \ X).card * Q.card + X.card * Q.card := by
          rw [← Nat.add_mul,card_sdiff_of_subset sub,Nat.sub_add_cancel (card_le_card sub)]
        change _ ≤ _ * Q.card at rem
        change V.card * Q.card ≤ _ at full
        omega
      simp [not_nonempty_iff_eq_empty.mp n]
    obtain ⟨f,u,t⟩ := (all_card_le_biUnion_card_iff_exists_injective K).mp cond
    exact ⟨f,u,fun z => mem_filter.mp (t z)⟩

lemma peakOther (both : ∀ e b, ∃ x, c x = b ∧ F e x) (cover : colorsOK c F)
    (h : ∀ a ∈ J, ∀ x, c x = b → F a x → x ∈ V)
    (full : V.card * (team c (!b)).card ≤ J.card)
    (a) (ha : a ∈ J) (y z) (cy : c y = !b) (cz : c z = !b)
    (wy : F a y) (wz : F a z) : y = z := by
  by_contra ne
  let Q := team c (!b)
  have yq : y ∈ Q := mem_filter.mpr ⟨mem_univ _,cy⟩
  have zq : z ∈ Q.erase y := mem_erase.mpr ⟨fun h => ne h.symm,mem_filter.mpr ⟨mem_univ _,cz⟩⟩
  obtain ⟨f,u,t⟩ := peakMatch both cover h full
  let A (w : Q) := univ.image fun x : V => f (x,w)
  obtain ⟨i,no⟩ : ∃ i : Q, ∀ w : Q, w ≠ i → a ∉ A w := by
    by_cases p : ∃ i, a ∈ A i
    · obtain ⟨i,m⟩ := p
      obtain ⟨s,_,d⟩ := mem_image.mp m
      refine ⟨i,?_⟩
      intro w n g
      obtain ⟨r,_,v⟩ := mem_image.mp g
      exact n (congrArg Prod.snd (u (v.trans d.symm)))
    exact ⟨⟨y,yq⟩,fun w _ g => p ⟨w,g⟩⟩
  have hits (j) (x) (m : c x = b) (n : F a x) : ∃ e ∈ A j, F e x := by
    let r : V := ⟨x,h a ha x m n⟩
    exact ⟨f (r,j),mem_image.mpr ⟨r,mem_univ _,rfl⟩,(t (r,j)).2⟩
  obtain ⟨g,d⟩ := cover a b
  have bill (j) (n : j ≠ i) := d (A j) (no j n) (hits j)
  have lt : ((Q.erase y).erase z).card < (univ.erase i).card := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_coe,
      ← card_erase_of_mem yq]
    exact card_lt_card (erase_ssubset zq)
  apply lt.not_ge
  apply card_le_card_of_injOn (fun j => g (A j))
  · intro j m
    have r := bill j (mem_erase.mp m).1
    have cs := (show ∀ a b : Bool, a ≠ b → a = !b by decide) _ _ r.1
    have k : ∀ v, F a v → g (A j) ≠ v := by
      intro v l eq
      apply r.2.1
      rw [eq]
      exact l
    exact mem_erase.mpr ⟨k z wz,mem_erase.mpr ⟨k y wy,mem_filter.mpr ⟨mem_univ _,cs⟩⟩⟩
  intro r m s n e
  by_contra dif
  refine (bill r (mem_erase.mp m).1).2.2 _ (no s (mem_erase.mp n).1) (hits s) ?_ e
  apply disjoint_left.mpr
  intro k p q
  obtain ⟨x,_,m⟩ := mem_image.mp p
  obtain ⟨v,_,n⟩ := mem_image.mp q
  exact dif (congrArg Prod.snd (u (m.trans n.symm)))

def spans (c : ι → Bool) (F : β → ι → Prop) :=
  ∀ (b : Bool) (x : ι) (J : Finset β), J.card = (univ.filter fun y => c y ≠ b).card →
    3 ≤ J.card → (∀ e ∈ J, ∀ z, c z = b → F e z → z = x) →
    ∀ y, c y ≠ b → ∃ e ∈ J, F e y

lemma noPeak (both : ∀ e b, ∃ x, c x = b ∧ F e x) (cover : colorsOK c F)
    (sat : spans c F) {V W : Finset ι}
    (red : ∀ a ∈ J, ∀ x, c x = false → F a x → x ∈ V)
    (blue : ∀ a ∈ J, ∀ x, c x = true → F a x → x ∈ W)
    (full : V.card * (team c true).card ≤ J.card)
    (other : W.card * (team c false).card ≤ J.card)
    (large : 3 ≤ (team c true).card)
    (pos : J.Nonempty) (miss : ∃ y, c y = true ∧ y ∉ W) : False := by
  obtain ⟨a,ha⟩ := pos
  obtain ⟨x,d,t⟩ := both a false
  let v : V := ⟨x,red a ha x d t⟩
  obtain ⟨f,u,k⟩ := peakMatch both cover red full
  let Q := team c true
  let L := univ.image (fun j : Q => f (v,j))
  have sub : L ⊆ J := by
    intro e m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact (k _).1
  have card : L.card = Q.card := by
    have i : Function.Injective (fun j : Q => f (v,j)) :=
      fun _ _ eq => congrArg Prod.snd (u eq)
    rw [show L = _ from rfl,card_image_of_injective _ i,card_univ,Fintype.card_coe]
  obtain ⟨y,g,w⟩ := miss
  have one (e) (m : e ∈ L) (z) (p : c z = false) (q : F e z) : z = x := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact peakOther both cover blue other _ (k (v,i)).1 z x p d q (k _).2
  have num : L.card = (univ.filter fun y => c y ≠ false).card := by
    simpa [Q,team] using card
  obtain ⟨e,r,s⟩ := sat false x L num (large.trans_eq card.symm) one y (by simp [g])
  exact w (blue e (sub r) y g s)

lemma narrow {p q a b m j : ℕ} (two : 2 ≤ a + b) (k : p + q ≤ m) (pa : a ≤ p) (qb : b ≤ q)
    (num : m + 2 ≤ j + (a + b))
    (left : j + a * q ≤ p * q) (right : j + p * b ≤ p * q)
    (limit : p * q ≤ m + min p q) (t : b ≤ a) :
    3 ≤ q ∧ a = 1 ∧ b = 1 ∧ p = q := by
  have u : 1 ≤ a := by omega
  have w : b < q := by
    by_contra! g
    have v : q = b := by omega
    rw [v] at right
    omega
  have small : 3 ≤ q := by
    by_contra! no
    have l : p * q ≤ m + q := by omega
    have z : q = 2 := by
      by_contra! g
      have v : q = 1 := by omega
      rw [v,mul_one,mul_one] at left
      omega
    rw [z] at left right l
    have v1 : b = 1 := by omega
    rw [v1,mul_one] at right
    omega
  have le : a ≤ 1 := by
    by_contra! g
    have h : 2 ≤ a := by omega
    have t1 : a * q + 2 > a + b + q := by nlinarith
    omega
  have one : a = 1 := by omega
  have sec : b = 1 := by omega
  rw [one,one_mul] at left
  rw [sec,mul_one] at right
  exact ⟨small,one,sec,by omega⟩

lemma excludePeak (both : ∀ e b, ∃ x, c x = b ∧ F e x)
    (cover : colorsOK c F) (sat : spans c F)
    (many : Fintype.card ι ≤ Fintype.card β) (pos : 0 < Fintype.card β)
    (short : ∀ a r (f : ι → β), Set.InjOn f {x | x ≠ r} →
      (∀ x, x ≠ r → f x ≠ a) → ¬ ∀ x, x ≠ r → F (f x) x)
    (lim : (team c false).card * (team c true).card ≤
      Fintype.card β + min (team c false).card (team c true).card) : False := by
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp pos
  obtain ⟨x,_,_⟩ := both e false
  have ni : 0 < Fintype.card ι := @Fintype.card_pos ι _ ⟨x⟩
  obtain ⟨S,J,t,n,h⟩ := deficit many ni short
  let part (b : Bool) := S.filter fun x => c x = b
  let rest (b : Bool) := team c b \ part b
  have splitS : (part false).card + (part true).card = S.card := by
    simpa [part] using card_filter_add_card_filter_not (s:=S) (fun x => c x = false)
  have all : (team c false).card + (team c true).card ≤ Fintype.card β := by
    have u := card_filter_add_card_filter_not (s:=univ) (fun x => c x = false)
    rw [← card_univ (α:=ι)] at many
    simpa [team] using u.le.trans many
  have sub (b) : part b ⊆ team c b := filter_subset_filter _ (subset_univ _)
  have mem (b) (a) (m : a ∈ J) (x) (p : c x = b) (q : F a x) : x ∈ rest b :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,p⟩,fun r => h a m x q (mem_filter.mp r).1⟩
  have eq (b : Bool) : (rest b).card * (team c (!b)).card +
      (part b).card * (team c (!b)).card = (team c b).card * (team c (!b)).card := by
    unfold rest
    rw [← Nat.add_mul,card_sdiff_of_subset (sub b),Nat.sub_add_cancel (card_le_card (sub b))]
  have limB (b) := (Nat.add_le_add_right (productBound both cover b (rest b) J (mem b))
    ((part b).card * (team c (!b)).card)).trans_eq (eq b)
  have left := limB false
  have right := limB true
  simp only [Bool.not_false] at left
  simp only [Bool.not_true] at right
  rw [Nat.mul_comm (part true).card,Nat.mul_comm (team c true).card] at right
  rw [← splitS] at n t
  have facts : 3 ≤ (team c true).card ∧ (part false).card = 1 ∧ (part true).card = 1 ∧
      (team c false).card = (team c true).card := by
    rcases le_total (part true).card (part false).card with v|v
    · exact narrow t all (card_le_card (sub false)) (card_le_card (sub true)) n left right lim v
    rw [add_comm (part false).card] at t n
    rw [add_comm (team c false).card] at all
    rw [Nat.mul_comm (team c false).card, min_comm] at lim
    rw [Nat.mul_comm (team c false).card,Nat.mul_comm (part false).card] at left
    rw [Nat.mul_comm (team c false).card (team c true).card,
      Nat.mul_comm (team c false).card (part true).card] at right
    obtain ⟨z,y,x,w⟩ := narrow t all (card_le_card (sub true)) (card_le_card (sub false)) n
      right left lim v
    exact ⟨by omega,x,y,w.symm⟩
  obtain ⟨z,y,d,r⟩ := facts
  have extra : Fintype.card β ≤ J.card := by omega
  have large (b) : (rest b).card * (team c (!b)).card ≤ J.card := by
    have l := eq b
    cases b
    · simp only [Bool.not_false,y,one_mul] at l ⊢
      omega
    simp only [Bool.not_true,d,one_mul] at l ⊢
    rw [Nat.mul_comm (team c true).card (team c false).card] at l
    omega
  refine noPeak both cover sat (mem false) (mem true) (large false) (large true) z
    (card_pos.mp (pos.trans_le extra)) ?_
  obtain ⟨w,m⟩ := card_pos.mp (show 0 < (part true).card by omega)
  exact ⟨w,(mem_filter.mp m).2,fun v => (mem_sdiff.mp v).2 m⟩

end
end MmsPins

theorem mms_private_group_equality {ι β α τ : Type}
    [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq τ]
    [Fintype ι] [Fintype β] [Fintype τ]
    (C P : ι → Finset α) (W : ι → Finset α → Prop) (c : ι → Bool)
    (p : β → Finset α) (Q : β → Finset α) (Z : β → Finset α → Prop) :
    Fintype.card ι + 2 ≤ Fintype.card τ →
    Fintype.card ι ≤ Fintype.card β → 0 < Fintype.card β →
    (let u := (Finset.univ.filter fun x => c x = false).card
     let v := (Finset.univ.filter fun x => c x = true).card
     u * v ≤ Fintype.card β + min u v) →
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
  intro size many pos threshold dual own apart paint sep stay pq free guest ready
  by_contra h
  let B : MmsPins.Board ι β α :=
    ⟨C,P,W,c,p,fun _ => ∅,Q,Z,dual,own,apart,paint,sep,stay,pq,free,guest,ready⟩
  have get (e) : ∃ D : τ → Finset α, (Pairwise fun i j => Disjoint (D i) (D j)) ∧
      ¬ MmsPins.works B e D := by
    by_contra no
    exact h ⟨e,fun D d => Classical.byContradiction fun w => no ⟨D,d,w⟩⟩
  choose E d bad using get
  have k := mms_private_blocker_matching C P W c p Q Z E size dual own apart paint sep stay
    pq free guest ready d bad
  have u := mms_private_blocker_cover C P W c p Q Z E size dual own apart paint sep stay
    pq free guest ready d bad
  have sat := mms_private_saturated_star C P W c p Q Z E size dual own apart paint sep stay
    pq free guest ready d bad
  exact MmsPins.excludePeak (c:=c) (F:=fun e x => MmsPins.strong B E e x)
    k.1 u sat many pos k.2 threshold
