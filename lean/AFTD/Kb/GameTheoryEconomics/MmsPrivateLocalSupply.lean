import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsPrivatePairContactReserve
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerMatching
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerCover
import AFTD.Kb.GameTheoryEconomics.MmsPrivateSaturatedStar
import AFTD.Kb.GameTheoryEconomics.MmsPrivateOptionCharge
import AFTD.Kb.GameTheoryEconomics.MmsPrivateCoordinatedCuts

/-!
# mms_private_local_supply

Topic: fair_division   Node: e3744b02ae4f

Provenance: helper lemma. Helper for the private advance choice problem mms_private_many_contact_reserve, OP-4106 IN-2739. See state/campaigns/subadditive_half_mms/session10.md.

Fix types of fixed players, labels, goods and tests, all with decidable equality. The players, labels and tests are finite and there are at least two more tests than players. Each player x has a finite class C x, a monotone self-dual rule W x on it, and a winning subset P x missing every other class. Players have Boolean colors and classes within each color are pairwise disjoint. A label e has an extra part p e and a disjoint private part Q e, both finite, and a monotone self-dual rule Z e on their union winning on Q e. Each Q e misses every fixed class. Extra parts are pairwise disjoint and avoid all P x. For each e fix a row E e of pairwise disjoint finite tests that blocks e. This means no test in the row has two allocations, each consisting of pairwise disjoint wins for the players and e, whose occupied unions have disjoint traces on that test. A set H is active at x for e if adding P x restricted to either of two distinct tests of E e gives x a win. Write F e x for strength, meaning every cut of p e into two complementary pieces has an active side. Call a an anchor for x, color b and player set Y when every player of color b strong at a equals x and all members of Y have the opposite color and are strong at a. Fix x,b,Y, another set V of players opposite b, a label h strong at x, and two anchors a,e different from h, possibly equal to one another. Suppose that there do not exist two subsets of the contact C x intersect p h, each active at x for h and disjoint from every class in Y, whose traces are disjoint in each class in V. There is a player y in V with this property for each comparison g among a and e. Inside its class restricted to the union of the contact, p g and P y, it has two wins with disjoint traces on at least one of any two disjoint finite tests.
-/

set_option maxHeartbeats 1300000
namespace MmsForks
open MmsPins Finset
open scoped Classical
noncomputable section
variable {ι β α τ : Type} [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq τ]
variable [Fintype ι] [Fintype τ] {B : Board ι β α} {a e h : β} {x y : ι}
variable {E : β → τ → Finset α} {Y V : Finset ι} {b : Bool}

def restricted (B : Board ι β α) (E : β → τ → Finset α) (a h : β) (x y : ι) :=
  ∀ I J : Finset α, Disjoint I J →
    charged B E a ((B.C x ∩ B.p h) \ I) y ∨ charged B E a ((B.C x ∩ B.p h) \ J) y

lemma directional (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (n : h ≠ e)
    (w : ∀ I J : Finset α, Disjoint I J →
      charged B E a ((B.C x ∩ B.p h) \ I) y ∨ charged B E e ((B.C x ∩ B.p h) \ J) y) :
    restricted B E a h x y := by
  intro I J ij
  by_contra! p
  let U := B.C x ∩ B.p h
  have t (S : Finset α) (k : ¬ charged B E a (U \ S) y) :
      charged B E e (U ∩ S) y := by
    have v := (w S (U \ S) sdiff_disjoint.symm).resolve_left k
    change charged B E e (U \ (U \ S)) y at v
    rwa [sdiff_sdiff_self_left] at v
  obtain ⟨r,_,_,u,_⟩ := t _ p.1
  obtain ⟨l,m,v⟩ := hot.next (V:=B.W y) (H:=U ∩ J)
    (P:=B.p e ∪ B.P y) (E:=E e) (t _ p.2) r
  have d := ds e m
  have s := B.sep n
  have g := B.stay h y
  unfold bill at u
  apply ((B.dual y).2 _).mp u
  apply (B.dual y).1 _ _ _ ((mms_self_dual_local (B.dual y) _).mpr v)
  simp only [U,subset_iff,disjoint_left,mem_inter,mem_sdiff,mem_union] at d ij s g ⊢
  grind

lemma guarded (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (bad : ∀ a, ¬ works B a (E a))
    (p : anchor B E a x b Y) (q : anchor B E e x b Y)
    (s : strong B E h x) (n : h ≠ a) (k : h ≠ e)
    (out : ∀ z ∈ V, B.c z ≠ b)
    (one : ¬ twin B E h x Y V) :
    ∃ y ∈ V, restricted B E a h x y ∧ restricted B E e h x y := by
  let g := fun t : Bool => if t then e else a
  obtain ⟨y,m,u⟩ := exchange size ds bad g (x:=x) (Y:=Y) (b:=b)
    (by rintro (_|_) <;> first | exact p | exact q) s
    (by rintro (_|_) <;> first | exact n | exact k) out (by
      rintro ⟨L,r,w,v⟩
      exact one ⟨_,_,(r false).1,(r true).1,(r false).2,(r true).2,
        fun z l => ⟨w z l false,w z l true⟩,fun z l => v z l (by decide : false ≠ true)⟩)
  have cross (I J : Finset α) (d : Disjoint I J) :
      charged B E a ((B.C x ∩ B.p h) \ I) y ∨ charged B E e ((B.C x ∩ B.p h) \ J) y := by
    let T (t : Bool) := if t then J else I
    have v : Pairwise fun i j => Disjoint (T i) (T j) := by
      rintro (_|_) (_|_) w <;> first | exact (w rfl).elim | exact d | exact d.symm
    obtain ⟨t,r⟩ := u T v
    cases t
    · exact Or.inl r
    exact Or.inr r
  exact ⟨y,m,directional ds k cross,directional ds n (fun _ _ d => (cross _ _ d.symm).symm)⟩

def covers (B : Board ι β α) (E : β → τ → Finset α) (a h : β) (x y : ι) (I : Finset α) :=
  let A := B.C y ∩ ((B.C x ∩ B.p h) ∪ (B.p a ∪ B.P y))
  ∃ S T, S ⊆ A ∧ T ⊆ A ∧ B.W y S ∧ B.W y T ∧ Disjoint (S ∩ I) T

lemma recovery (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (n : h ≠ a) (p : restricted B E a h x y) {I J : Finset α} (ij : Disjoint I J) :
    covers B E a h x y I ∨ covers B E a h x y J := by
  have hit (L : Finset α) (w : charged B E a ((B.C x ∩ B.p h) \ L) y) :
      covers B E a h x y L := by
    obtain ⟨i,j,d,r,s⟩ := w
    let A (t : τ) := B.C y ∩ (((B.C x ∩ B.p h) \ L) ∪ ((B.p a ∪ B.P y) ∩ E a t))
    have sub (t) : A t ⊆ B.C y ∩ ((B.C x ∩ B.p h) ∪ (B.p a ∪ B.P y)) :=
      inter_subset_inter Subset.rfl (union_subset_union sdiff_subset inter_subset_left)
    refine ⟨_,_,sub i,sub j,(mms_self_dual_local (B.dual y) _).mpr r,
      (mms_self_dual_local (B.dual y) _).mpr s,?_⟩
    have v := ds a d
    simp only [A,disjoint_left,mem_inter,mem_union,mem_sdiff] at v ⊢
    grind
  exact (p _ _ ij).imp (hit _) (hit _)

end
end MmsForks

theorem mms_private_local_supply {ι β α τ : Type}
    [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq τ]
    [Fintype ι] [Fintype β] [Fintype τ]
    (C P : ι → Finset α) (W : ι → Finset α → Prop) (c : ι → Bool)
    (p : β → Finset α) (Q : β → Finset α) (Z : β → Finset α → Prop)
    (E : β → τ → Finset α) :
    Fintype.card ι + 2 ≤ Fintype.card τ →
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
    let active := fun (e : β) (x : ι) (L : Finset α) =>
      ∃ i j, i ≠ j ∧ W x (L ∪ (P x ∩ E e i)) ∧ W x (L ∪ (P x ∩ E e j))
    let F := fun (e : β) (x : ι) =>
      ∀ H : Finset α, active e x (p e ∩ H) ∨ active e x (p e \ H)
    let anchor := fun (a : β) (x : ι) (b : Bool) (Y : Finset ι) =>
      (∀ z, c z = b → F a z → z = x) ∧
      ∀ y ∈ Y, c y ≠ b ∧ F a y
    ∀ (x : ι) (b : Bool) (Y V : Finset ι) (h a e : β),
      anchor a x b Y → anchor e x b Y → F h x → h ≠ a → h ≠ e →
      (∀ z ∈ V, c z ≠ b) →
      (¬ ∃ L R : Finset α, L ⊆ C x ∩ p h ∧ R ⊆ C x ∩ p h ∧
        active h x L ∧ active h x R ∧
        (∀ y ∈ Y, Disjoint L (C y) ∧ Disjoint R (C y)) ∧
        ∀ y ∈ V, Disjoint (L ∩ C y) R) →
      ∃ y ∈ V, ∀ g, g = a ∨ g = e →
        let A := C y ∩ ((C x ∩ p h) ∪ (p g ∪ P y))
        let pair := fun I : Finset α =>
          ∃ S T, S ⊆ A ∧ T ⊆ A ∧ W y S ∧ W y T ∧ Disjoint (S ∩ I) T
        ∀ I J : Finset α, Disjoint I J → pair I ∨ pair J := by
  intro size dual own apart paint sep stay pq free guest ready ds bad
  let B : MmsPins.Board ι β α :=
    ⟨C,P,W,c,p,fun _ => ∅,Q,Z,dual,own,apart,paint,sep,stay,pq,free,guest,ready⟩
  try dsimp only
  intro x b Y V h a e p q s n k out one
  obtain ⟨y,m,r,t⟩ := MmsForks.guarded (B:=B) (x:=x) (Y:=Y) (b:=b)
    size ds bad p q s n k out one
  refine ⟨y,m,?_⟩
  intro g eq
  try dsimp only
  intro I J ij
  rcases eq with rfl|rfl
  · exact MmsForks.recovery ds n r ij
  exact MmsForks.recovery ds k t ij
