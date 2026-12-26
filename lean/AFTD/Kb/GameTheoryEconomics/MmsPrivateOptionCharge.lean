import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsPrivatePairContactReserve
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerMatching
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerCover
import AFTD.Kb.GameTheoryEconomics.MmsPrivateSaturatedStar
import AFTD.Kb.GameTheoryEconomics.MmsPrivateCoordinatedCuts

/-!
# mms_private_option_charge

Topic: fair_division   Node: d9360d74e8fc

Provenance: helper lemma. Helper for the private advance choice problem mms_private_many_contact_reserve, OP-4106 IN-2739. See state/campaigns/subadditive_half_mms/session10.md.

Fix types of fixed players, labels, goods and tests, all with decidable equality. The players, labels and tests are finite and there are at least two more tests than players. Each player x has a finite class C x, a monotone self-dual rule W x on it, and a winning subset P x missing every other class. Players have Boolean colors and classes within each color are pairwise disjoint. A label e has an extra part p e and a disjoint private part Q e, both finite, and a monotone self-dual rule Z e on their union winning on Q e. Each Q e misses every fixed class. Extra parts are pairwise disjoint and avoid all P x. For each e fix a row E e of pairwise disjoint finite tests that blocks e. This means no test in the row has two allocations, each consisting of pairwise disjoint wins for the players and e, whose occupied unions have disjoint traces on that test. A set H is active at x for e if adding P x restricted to either of two distinct tests of E e gives x a win. Write F e x for strength, meaning every cut of p e into two complementary pieces has an active side. A player pays for a set H at comparison a if it wins on H supplemented by the intersection of p a union its private win with either of two distinct tests of E a. Call a an anchor for x, color b and player set Y when every player of color b strong at a equals x and all members of Y have the opposite color and are strong at a. Fix any index type, x,b,Y and a set V of opposite-color players. Give x a strong label h and at each index t an anchor g t different from h. Suppose there is no indexed list L of active portions of C x intersect p h at x for h, all missing every class in Y, whose portions have pairwise disjoint traces on each class in V. Then some y in V works for every indexed list of pairwise disjoint cuts T. At some index t it pays for the portion of C x intersect p h outside T t at comparison g t.
-/

set_option maxHeartbeats 1400000
namespace MmsForks
open MmsPins Finset
open scoped Classical
noncomputable section
variable {ι β α τ : Type} [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq τ]
variable [Fintype ι] [Fintype τ] {B : Board ι β α} {a e h : β} {x y : ι}
variable {E : β → τ → Finset α} {Y V : Finset ι} {J : Finset β} {b : Bool}

def twin (B : Board ι β α) (E : β → τ → Finset α) (h : β) (x : ι) (Y V : Finset ι) :=
  ∃ L R : Finset α, L ⊆ B.C x ∩ B.p h ∧ R ⊆ B.C x ∩ B.p h ∧
    hot (B.W x) L (B.P x) (E h) ∧ hot (B.W x) R (B.P x) (E h) ∧
    (∀ y ∈ Y, Disjoint L (B.C y) ∧ Disjoint R (B.C y)) ∧
    ∀ y ∈ V, Disjoint (L ∩ B.C y) R

def anchor (B : Board ι β α) (E : β → τ → Finset α) (a : β) (x : ι) (b : Bool) (Y : Finset ι) :=
  (∀ z, B.c z = b → strong B E a z → z = x) ∧
  ∀ y ∈ Y, B.c y ≠ b ∧ strong B E a y

variable {δ : Type}
lemma exchange (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (bad : ∀ a, ¬ works B a (E a))
    (g : δ → β) (p : ∀ t, anchor B E (g t) x b Y)
    (s : strong B E h x) (n : ∀ t, h ≠ g t) (out : ∀ z ∈ V, B.c z ≠ b)
    (thin : ¬ ∃ L : δ → Finset α,
      (∀ t, L t ⊆ B.C x ∩ B.p h ∧ hot (B.W x) (L t) (B.P x) (E h)) ∧
      (∀ y ∈ Y, ∀ t, Disjoint (L t) (B.C y)) ∧
      ∀ y ∈ V, Pairwise fun i j => Disjoint (L i ∩ B.C y) (L j)) :
    ∃ y ∈ V, ∀ T : δ → Finset α, (Pairwise fun i j => Disjoint (T i) (T j)) →
      ∃ t, charged B E (g t) ((B.C x ∩ B.p h) \ T t) y := by
  by_contra no
  have get (y : ι) : ∃ T : δ → Finset α,
      (Pairwise fun i j => Disjoint (T i) (T j)) ∧
      (y ∈ V → ∀ t, ¬ charged B E (g t) ((B.C x ∩ B.p h) \ T t) y) := by
    by_cases m : y ∈ V
    · obtain ⟨T,u⟩ := not_forall.mp (show ¬∀ T : δ → Finset α,
          (Pairwise fun i j => Disjoint (T i) (T j)) →
          ∃ t, charged B E (g t) ((B.C x ∩ B.p h) \ T t) y from fun q => no ⟨y,m,q⟩)
      obtain ⟨v,k⟩ := Classical.not_imp.mp u
      exact ⟨T,v,fun _ t r => k ⟨t,r⟩⟩
    exact ⟨fun _ => ∅,fun _ _ _ => by simp,fun r => (m r).elim⟩
  choose T dis fail using get
  let D := fun t => Y.biUnion B.C ∪ V.biUnion (fun y => B.C y \ T y t)
  have act (t) : hot (B.W x) (B.p h \ D t) (B.P x) (E h) := by
    rcases s (D t) with w|w
    · have u : hot (B.W x) (B.C x ∩ (B.p h ∩ D t)) (B.P x) (E h) :=
        project (B:=B) (E:=E) (a:=h) (x:=x) (fun _ i j => mem_inter.mpr ⟨i,j⟩) w
      obtain ⟨z,i,r⟩ := getBill size ds (bad _) (p t).1 (n t) s
        (inter_subset_right.trans inter_subset_left) u
      have ne (y) (o : B.c y ≠ b) {l} (v : l ∈ B.C z) (j : l ∈ B.C y) : z = y := by
        by_contra m
        have same := (show ∀ u v b : Bool, u ≠ b → v ≠ b → u = v by decide) _ _ _ i.1 o
        exact disjoint_left.mp (B.paint z y m same) v j
      have clean {l} (v : l ∈ B.C z) (j : l ∈ D t) : z ∈ V ∧ l ∉ T z t := by
        rcases mem_union.mp j with q|q
        · obtain ⟨y,m,l⟩ := mem_biUnion.mp q
          have zy := ne y ((p t).2 y m).1 v l
          exact (i.2.1 (zy.symm ▸ ((p t).2 y m).2)).elim
        obtain ⟨y,m,k⟩ := mem_biUnion.mp q
        obtain ⟨c,d⟩ := mem_sdiff.mp k
        have zy := ne y (out _ m) v c
        subst y
        exact ⟨m,d⟩
      by_cases l : z ∈ V
      · refine (fail z l t (chargeOn (B:=B) ?_ r)).elim
        intro q v j
        obtain ⟨c,k⟩ := mem_inter.mp j
        obtain ⟨a,d⟩ := mem_inter.mp k
        exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨c,a⟩,(clean v d).2⟩
      apply (hits ds r (disjoint_left.mpr ?_)).elim
      intro q v j
      exact l (clean v (mem_inter.mp (mem_inter.mp j).2).2).1
    exact w
  refine thin ⟨fun t => B.C x ∩ (B.p h \ D t),?_,?_,?_⟩
  · intro t
    exact ⟨inter_subset_inter Subset.rfl sdiff_subset,
      project (B:=B) (E:=E) (a:=h) (x:=x) (fun _ i j => mem_inter.mpr ⟨i,j⟩) (act t)⟩
  · intro y m t
    refine disjoint_left.mpr ?_
    intro l i j
    exact (mem_sdiff.mp (mem_inter.mp i).2).2
      (mem_union_left _ (mem_biUnion.mpr ⟨y,m,j⟩))
  intro y m i j ij
  refine disjoint_left.mpr ?_
  intro l q k
  obtain ⟨r,u⟩ := mem_inter.mp q
  have hit (t) (v : l ∈ B.C x ∩ (B.p h \ D t)) : l ∈ T y t :=
    Classical.byContradiction fun e => (mem_sdiff.mp (mem_inter.mp v).2).2
      (mem_union_right _ (mem_biUnion.mpr ⟨y,m,mem_sdiff.mpr ⟨u,e⟩⟩))
  exact disjoint_left.mp (dis y ij) (hit _ r) (hit _ k)

end
end MmsForks

theorem mms_private_option_charge {ι β α τ δ : Type}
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
    ∀ (x : ι) (b : Bool) (Y V : Finset ι) (h : β) (g : δ → β),
      (∀ t, anchor (g t) x b Y) → F h x → (∀ t, h ≠ g t) → (∀ z ∈ V, c z ≠ b) →
      (¬ ∃ L : δ → Finset α, (∀ t, L t ⊆ C x ∩ p h ∧ active h x (L t)) ∧
        (∀ y ∈ Y, ∀ t, Disjoint (L t) (C y)) ∧
        ∀ y ∈ V, Pairwise fun i j => Disjoint (L i ∩ C y) (L j)) →
      ∃ y ∈ V, ∀ T : δ → Finset α, (Pairwise fun i j => Disjoint (T i) (T j)) →
        ∃ t, ∃ i j, i ≠ j ∧
          W y (((C x ∩ p h) \ T t) ∪ ((p (g t) ∪ P y) ∩ E (g t) i)) ∧
          W y (((C x ∩ p h) \ T t) ∪ ((p (g t) ∪ P y) ∩ E (g t) j)) := by
  intro size dual own apart paint sep stay pq free guest ready ds bad
  let B : MmsPins.Board ι β α :=
    ⟨C,P,W,c,p,fun _ => ∅,Q,Z,dual,own,apart,paint,sep,stay,pq,free,guest,ready⟩
  dsimp only
  intro x b Y V h g p s n out thin
  exact MmsForks.exchange (B:=B) (x:=x) (Y:=Y) (b:=b) (h:=h) size ds bad g p s n out thin
