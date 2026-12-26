import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsPrivatePairContactReserve
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerMatching
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerCover
import AFTD.Kb.GameTheoryEconomics.MmsPrivateSaturatedStar
import AFTD.Kb.GameTheoryEconomics.MmsPrivateParallelGrants

/-!
# mms_private_repeated_supports

Topic: fair_division   Node: ad2ad5bcafa2

Provenance: helper lemma. Helper for the private advance choice problem mms_private_many_contact_reserve, OP-4106 IN-2739. See state/campaigns/subadditive_half_mms/session10.md.

Fix types of fixed players, labels, goods and tests, all with decidable equality. The players, labels and tests are finite and there are at least two more tests than players. Each player x has a finite class C x, a monotone self-dual rule W x on it, and a winning subset P x missing every other class. Players have Boolean colors and classes within each color are pairwise disjoint. A label e has an extra part p e and a disjoint private part Q e, both finite, and a monotone self-dual rule Z e on their union winning on Q e. Each Q e misses every fixed class. Extra parts are pairwise disjoint and avoid all P x. For each e fix a row E e of pairwise disjoint finite tests that blocks e. This means no test in the row has two allocations, each consisting of pairwise disjoint wins for the players and e, whose occupied unions have disjoint traces on that test. A set H is active at x for e if adding P x restricted to either of two distinct tests of E e gives x a win. Write F e x for strength, meaning every cut of p e into two complementary pieces has an active side. Fix a finite index type with decidable equality, a label a, and a set M of players containing every true-color player strong at a. Each color has fewer players outside M than there are indices. Give each player x in M one label f x t for each index t, different from a and strong at x. The labels for a given player in M are distinct. It is impossible that for every x in M and t whose label h is also offered at any index to some opposite-color member of M, there is a comparison g different from h satisfying both conditions. Every player of x's color strong at g equals x. Every opposite-color member of M offered h is strong at g.
-/

set_option maxHeartbeats 1600000
namespace MmsParallel
open MmsPins Finset
open scoped Classical
noncomputable section
variable {ι β α τ δ : Type} [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq τ]
variable [Fintype ι] [Fintype τ] [Fintype δ] [DecidableEq δ]
variable {B : Board ι β α} {a e : β} {x y : ι} {E : β → τ → Finset α}
variable {M : Finset ι} {f : ι → δ → β}

def other (B : Board ι β α) (M : Finset ι) (f : ι → δ → β) (x : ι) (e : β) :=
  (M.filter fun z => B.c z ≠ B.c x ∧ ∃ t, f z t = e).biUnion B.C

lemma trimOther (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (bad : ∀ a, ¬ works B a (E a))
    (h : strong B E e x)
    (lock : ∀ y ∈ M, B.c y ≠ B.c x → ∀ u, f y u = e →
      ∃ g, e ≠ g ∧ (∀ z, B.c z = B.c x → strong B E g z → z = x) ∧
        ∀ z ∈ M, B.c z ≠ B.c x → ∀ t, f z t = e → strong B E g z) :
    hot (B.W x) (B.C x ∩ (B.p e \ other B M f x e)) (B.P x) (E e) := by
  refine project (B:=B) (E:=E) (a:=e) (x:=x)
    (L:=B.p e \ other B M f x e) (fun _ l v => mem_inter.mpr ⟨l,v⟩) ?_
  rcases h (other B M f x e) with v|v
  · have witness : (B.p e ∩ other B M f x e).Nonempty := by
      by_contra n
      obtain ⟨i,j,neq,r,t⟩ := v
      have o := ds e neq
      have w := not_nonempty_iff_eq_empty.mp n
      rw [w,empty_union] at r t
      apply ((B.dual x).2 _).mp r
      apply (B.dual x).1 _ _ _ ((mms_self_dual_local (B.dual x) _).mpr t)
      simp only [disjoint_left,subset_iff,mem_inter,mem_sdiff] at o ⊢
      grind
    obtain ⟨z,k⟩ := witness
    obtain ⟨y,c,_⟩ := mem_biUnion.mp (mem_inter.mp k).2
    obtain ⟨m,n,u,l⟩ := mem_filter.mp c
    obtain ⟨g,d,s,w⟩ := lock _ m n u l
    obtain ⟨q,p,bill⟩ := getBill size ds (bad g) s d h inter_subset_left v
    refine (hits ds bill ?_).elim
    apply disjoint_left.mpr
    intro z r t
    obtain ⟨j,k,a⟩ := mem_biUnion.mp (mem_inter.mp t).2
    obtain ⟨i,o,v,e⟩ := mem_filter.mp k
    have nj : q ≠ j := by
      intro eq
      exact p.2.1 (eq.symm ▸ w j i o v e)
    have same := (show ∀ u v b : Bool, u ≠ b → v ≠ b → u = v by decide) _ _ _ p.1 o
    exact disjoint_left.mp (B.paint _ _ nj same) r a
  exact v

lemma repeatSlots (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (bad : ∀ e, ¬ works B e (E e))
    (enough : ∀ b, (rest M B.c b).card < Fintype.card δ)
    (core : ∀ x, B.c x = true → strong B E a x → x ∈ M)
    (inj : ∀ x ∈ M, Function.Injective (f x))
    (avoid : ∀ x ∈ M, ∀ t, f x t ≠ a)
    (src : ∀ x ∈ M, ∀ t, strong B E (f x t) x)
    (lock : ∀ x ∈ M, ∀ t, ∀ y ∈ M, B.c y ≠ B.c x → ∀ u, f y u = f x t →
      ∃ g, f x t ≠ g ∧ (∀ z, B.c z = B.c x → strong B E g z → z = x) ∧
        ∀ z ∈ M, B.c z ≠ B.c x → ∀ v, f z v = f x t → strong B E g z) : False := by
  let A := fun x t => B.C x ∩ (B.p (f x t) \ other B M f x (f x t))
  have sub (x t) : A x t ⊆ B.p (f x t) := inter_subset_right.trans sdiff_subset
  apply contradiction (M:=M) (f:=f) (A:=A) size ds (bad a)
  refine ⟨fun b => ⟨univ,by rw [card_univ]; exact enough b,?_⟩,core,fun x _ t => inter_subset_inter Subset.rfl sdiff_subset,avoid,
    fun x m t => ⟨src _ m t,trimOther size ds bad (src _ m t) (lock x m t)⟩,?_⟩
  · intro x m _ y _ t _ u _ n
    exact (B.sep (show f x t ≠ f x u from fun e => n (inj x m e))).mono (inter_subset_left.trans (sub _ _)) (sub _ _)
  intro x m y _ c t u
  by_cases n : f x t = f y u
  · refine disjoint_left.mpr ?_
    intro z k l
    exact (mem_sdiff.mp (mem_inter.mp l).2).2
      (mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨m,c,t,n⟩,(mem_inter.mp k).1⟩)
  exact (B.sep n).mono inter_subset_right (sub _ _)

end
end MmsParallel

theorem mms_private_repeated_supports {ι β α τ δ : Type} [DecidableEq δ] [Fintype δ]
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
    ∀ (a : β) (M : Finset ι) (f : ι → δ → β),
      (∀ b, ((Finset.univ \ M).filter fun x => (!c x) = b).card < Fintype.card δ) →
      (∀ x, c x = true → F a x → x ∈ M) →
      (∀ x ∈ M, Function.Injective (f x)) →
      (∀ x ∈ M, ∀ t, f x t ≠ a) →
      (∀ x ∈ M, ∀ t, F (f x t) x) →
      ¬ (∀ x ∈ M, ∀ t, ∀ y ∈ M, c y ≠ c x → ∀ u, f y u = f x t →
        ∃ g, f x t ≠ g ∧ (∀ z, c z = c x → F g z → z = x) ∧
          ∀ z ∈ M, c z ≠ c x → ∀ v, f z v = f x t → F g z) := by
  intro size dual own apart paint sep stay pq free guest ready ds bad
  let B : MmsPins.Board ι β α :=
    ⟨C,P,W,c,p,fun _ => ∅,Q,Z,dual,own,apart,paint,sep,stay,pq,free,guest,ready⟩
  dsimp only
  intro a M f enough core inj ne src lock
  exact MmsParallel.repeatSlots (B:=B) (M:=M) (f:=f) (a:=a) size ds bad enough core inj ne src lock
