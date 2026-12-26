import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsPrivatePairContactReserve
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerMatching
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerCover
import AFTD.Kb.GameTheoryEconomics.MmsPrivateSaturatedStar
import AFTD.Kb.GameTheoryEconomics.MmsPrivateOptionCharge
import AFTD.Kb.GameTheoryEconomics.MmsPrivateCoordinatedCuts
import AFTD.Kb.GameTheoryEconomics.MmsPrivatePairSupplies

/-!
# mms_private_outside_options

Topic: fair_division   Node: 7bb49c8a2cac

Provenance: helper lemma. Helper for the private advance choice problem mms_private_many_contact_reserve, OP-4106 IN-2739. See state/campaigns/subadditive_half_mms/session10.md.

Fix types of fixed players, labels, goods and tests, all with decidable equality. The players, labels and tests are finite and there are at least two more tests than players. Each player x has a finite class C x, a monotone self-dual rule W x on it, and a winning subset P x missing every other class. Players have Boolean colors and classes within each color are pairwise disjoint. A label e has an extra part p e and a disjoint private part Q e, both finite, and a monotone self-dual rule Z e on their union winning on Q e. Each Q e misses every fixed class. Extra parts are pairwise disjoint and avoid all P x. For each e fix a row E e of pairwise disjoint finite tests that blocks e. This means no test in the row has two allocations, each consisting of pairwise disjoint wins for the players and e, whose occupied unions have disjoint traces on that test. A set H is active at x for e if adding P x restricted to either of two distinct tests of E e gives x a win. Write F e x for strength, meaning every cut of p e into two complementary pieces has an active side. Call a an anchor for x, color b and player set Y when every player of color b strong at a equals x and all members of Y have the opposite color and are strong at a. Fix x,b,Y and a set V of opposite-color players. Suppose there are three distinct anchors. Let J be a set of labels strong at x. Assume that for no label h in J can one find two portions of C x intersect p h, both active for h at x and disjoint from every class in Y, that have disjoint traces on each class in V. Then J has at most as many members as V.
-/

set_option maxHeartbeats 1400000
namespace MmsForks
open MmsPins Finset
open scoped Classical
noncomputable section
variable {ι β α τ : Type} [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq τ]
variable [Fintype ι] [Fintype τ] {B : Board ι β α} {a e h : β} {x y : ι}
variable {E : β → τ → Finset α} {Y V : Finset ι} {J : Finset β} {b : Bool}

lemma twoRows (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (bad : ∀ a, ¬ works B a (E a))
    (p : anchor B E a x b Y) (q : anchor B E e x b Y)
    (s : strong B E h x) (n : h ≠ a) (k : h ≠ e)
    (out : ∀ z ∈ V, B.c z ≠ b)
    (one : ¬ twin B E h x Y V) :
    ∃ y ∈ V, due B E a h y ∧ due B E e h y := by
  let g := fun t : Bool => if t then e else a
  obtain ⟨y,m,u⟩ := exchange size ds bad g (x:=x) (Y:=Y) (b:=b)
    (by rintro (_|_) <;> first | exact p | exact q) s
    (by rintro (_|_) <;> first | exact n | exact k) out (by
      rintro ⟨L,r,w,v⟩
      exact one ⟨_,_,(r false).1,(r true).1,(r false).2,(r true).2,
        fun z l => ⟨w z l false,w z l true⟩,fun z l => v z l (by decide : false ≠ true)⟩)
  have cross (I J : Finset α) (d : Disjoint I J) :
      charged B E a (B.p h \ I) y ∨ charged B E e (B.p h \ J) y := by
    let T (t : Bool) := if t then J else I
    have v : Pairwise fun i j => Disjoint (T i) (T j) := by
      rintro (_|_) (_|_) w <;> first | exact (w rfl).elim | exact d | exact d.symm
    obtain ⟨t,r⟩ := u T v
    have l : charged B E (g t) (B.p h \ T t) y := by
      refine chargeOn (B:=B) ?_ r
      intro z _ k
      obtain ⟨i,j⟩ := mem_sdiff.mp k
      exact mem_sdiff.mpr ⟨(mem_inter.mp i).2,j⟩
    cases t
    · exact Or.inl l
    exact Or.inr l
  exact ⟨y,m,dueOr ds k cross,dueOr ds n (fun _ _ d => (cross _ _ d.symm).symm)⟩

lemma triangle (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (bad : ∀ a, ¬ works B a (E a))
    {a₀ a₁ a₂ : β} (n₀ : a₀ ≠ a₁) (n₁ : a₁ ≠ a₂) (n₂ : a₂ ≠ a₀)
    (p : anchor B E a₀ x b Y) (q : anchor B E a₁ x b Y) (r : anchor B E a₂ x b Y)
    (out : ∀ z ∈ V, B.c z ≠ b)
    (strongJ : ∀ h ∈ J, strong B E h x)
    (thin : ∀ h ∈ J, ¬ twin B E h x Y V) :
    J.card ≤ V.card := by
  let token := fun a h y => h ≠ a ∧ due B E a h y
  have get (h) (m : h ∈ J) : ∃ y ∈ V,
      (token a₀ h y ∧ token a₁ h y) ∨
      (token a₁ h y ∧ token a₂ h y) ∨
      (token a₂ h y ∧ token a₀ h y) := by
    by_cases u : h = a₀
    · subst h
      obtain ⟨y,v,g⟩ := twoRows size ds bad q r (strongJ _ m) n₀ n₂.symm out (thin _ m)
      exact ⟨y,v,Or.inr (Or.inl ⟨⟨n₀,g.1⟩,n₂.symm,g.2⟩)⟩
    by_cases v : h = a₁
    · subst h
      obtain ⟨y,o,g⟩ := twoRows size ds bad r p (strongJ _ m) n₁ n₀.symm out (thin _ m)
      exact ⟨y,o,Or.inr (Or.inr ⟨⟨n₁,g.1⟩,n₀.symm,g.2⟩)⟩
    obtain ⟨y,o,g⟩ := twoRows size ds bad p q (strongJ _ m) u v out (thin _ m)
    exact ⟨y,o,Or.inl ⟨⟨u,g.1⟩,v,g.2⟩⟩
  let f : β → ι := fun h => if t : h ∈ J then (get h t).choose else x
  have pick (h) (m : h ∈ J) : f h ∈ V ∧ (
      (token a₀ h (f h) ∧ token a₁ h (f h)) ∨
      (token a₁ h (f h) ∧ token a₂ h (f h)) ∨
      (token a₂ h (f h) ∧ token a₀ h (f h))) := by
    simp only [f,dif_pos m]
    exact (get h m).choose_spec
  have inj : Set.InjOn f (↑J) := by
    intro h m g lmem eq
    have v := (pick h m).2
    rw [eq] at v
    have w := (pick g lmem).2
    have ha (a) (u : token a h (f g)) (t : token a g (f g)) : h = g :=
      by
        have l := fullCharge u.2
        have w := fullCharge t.2
        have c := out (f g) (pick g (show g ∈ J from lmem)).1
        exact distinctBill ds u.1 t.1 (b:=b)
          ⟨c,weakBill ds (B.sep u.1) (B.stay h _) l,l⟩
          ⟨c,weakBill ds (B.sep t.1) (B.stay g _) w,w⟩
    rcases v with ⟨i,k⟩|⟨i,k⟩|⟨i,k⟩ <;> rcases w with ⟨l,t⟩|⟨l,t⟩|⟨l,t⟩ <;>
      first | exact ha _ i l | exact ha _ i t | exact ha _ k l | exact ha _ k t
  rw [← card_image_of_injOn inj]
  exact card_le_card (image_subset_iff.mpr fun h m => (pick h m).1)

end
end MmsForks

theorem mms_private_outside_options {ι β α τ : Type}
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
    ∀ (x : ι) (b : Bool) (Y V : Finset ι) (J : Finset β) (a₀ a₁ a₂ : β),
      a₀ ≠ a₁ → a₁ ≠ a₂ → a₂ ≠ a₀ →
      anchor a₀ x b Y → anchor a₁ x b Y → anchor a₂ x b Y →
      (∀ z ∈ V, c z ≠ b) → (∀ h ∈ J, F h x) →
      (∀ h ∈ J, ¬ ∃ L R : Finset α, L ⊆ C x ∩ p h ∧ R ⊆ C x ∩ p h ∧
        active h x L ∧ active h x R ∧
        (∀ y ∈ Y, Disjoint L (C y) ∧ Disjoint R (C y)) ∧
        ∀ y ∈ V, Disjoint (L ∩ C y) R) →
      J.card ≤ V.card := by
  intro size dual own apart paint sep stay pq free guest ready ds bad
  let B : MmsPins.Board ι β α :=
    ⟨C,P,W,c,p,fun _ => ∅,Q,Z,dual,own,apart,paint,sep,stay,pq,free,guest,ready⟩
  dsimp only
  intro x b Y V J a₀ a₁ a₂ n₀ n₁ n₂ p₀ p₁ p₂ out s thin
  exact MmsForks.triangle (B:=B) (x:=x) (Y:=Y) (b:=b) size ds bad n₀ n₁ n₂
    p₀ p₁ p₂ out s thin
