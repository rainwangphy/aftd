import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsPrivatePairContactReserve
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerMatching
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerCover
import AFTD.Kb.GameTheoryEconomics.MmsPrivateSaturatedStar

/-!
# mms_private_coordinated_cuts

Topic: fair_division   Node: a2a9cbc8681a

Provenance: helper lemma. Helper for the private advance choice problem mms_private_many_contact_reserve, OP-4106 IN-2739. See state/campaigns/subadditive_half_mms/session10.md.

Fix types of fixed players, labels, goods and tests, all with decidable equality. The players, labels and tests are finite and there are at least two more tests than players. Each player x has a finite class C x, a monotone self-dual rule W x on it, and a winning subset P x missing every other class. Players have Boolean colors and classes within each color are pairwise disjoint. A label e has an extra part p e and a disjoint private part Q e, both finite, and a monotone self-dual rule Z e on their union winning on Q e. Each Q e misses every fixed class. Extra parts are pairwise disjoint and avoid all P x. For each e fix a row E e of pairwise disjoint finite tests that blocks e. This means no test in the row has two allocations, each consisting of pairwise disjoint wins for the players and e, whose occupied unions have disjoint traces on that test. A set H is active at x for e if adding P x restricted to either of two distinct tests of E e gives x a win. Write F e x for strength, meaning every cut of p e into two complementary pieces has an active side. A player pays for a set H at comparison a if it wins on H supplemented by the intersection of p a union its private win with either of two distinct tests of E a. Fix a finite index type with decidable equality. Fix a color b and a set V of players smaller than this index type. Give each x in V a label f x strong there. For each index t take a comparison g t different from every f x for x in V, such that every player of color b strong at g t belongs to V. Write A for the union of C x intersect p (f x) over x in V. Some opposite player y works for every list of pairwise disjoint cuts T indexed by this type. For some t it is weak at g t and pays for A minus T t at g t.
-/

set_option maxHeartbeats 1600000
namespace MmsPins
open Finset
open scoped Classical
noncomputable section
variable {ι β α τ δ : Type} [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq τ]
variable [Fintype ι] [Fintype τ] {B : Board ι β α} {a e : β} {x y : ι}
variable {E : β → τ → Finset α} {i j : τ} {Z K : Finset α} {b : Bool}

lemma wideOnce (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (apart : Disjoint Z (B.p a))
    (h : strong B E a x → ∃ e, e ≠ a ∧ strong B E e x ∧
      hot (B.W x) (B.p e ∩ Z) (B.P x) (E e))
    (p : ¬ ∃ U H, redPart B E a Z i x U H)
    (q : ¬ ∃ U H, redPart B E a Z j x U H) : i = j := by
  have ext (L : Finset α) (s : L ⊆ Z) (m : τ)
      (r : ¬ ∃ U H, redPart B E a Z m x U H) :
      ¬ ∃ U H, redPart B E a L m x U H := by
    rintro ⟨U,H,v,c,k,l,d,w⟩
    exact r ⟨U,H,v,c,k,l.trans (union_subset_union s Subset.rfl),
      d.trans (union_subset_union Subset.rfl s),w⟩
  by_cases g : strong B E a x
  · obtain ⟨f,n,w,t⟩ := h g
    have sub : B.p f ∩ Z ⊆ Z := inter_subset_right
    exact onePartial ds (apart.mono_left sub)
      (fun _ => ⟨f,n,inter_subset_left,w,t⟩) (ext _ sub i p) (ext _ sub j q)
  exact onePartial ds apart (fun k => (g k).elim) p q

lemma wideBill (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (bad : ¬ works B a (E a)) (apart : Disjoint Z (B.p a))
    (stay : ∀ x, Disjoint Z (B.P x))
    (supply : ∀ x, B.c x = b → strong B E a x → ∃ e, e ≠ a ∧ strong B E e x ∧
      hot (B.W x) (B.p e ∩ Z) (B.P x) (E e)) :
    ∃ x, B.c x ≠ b ∧ charged B E a Z x := by
  by_contra! ns
  let fail : Option ι → τ → Prop
    | none, _ => False
    | some y, j => if B.c y = b then ¬ ∃ U H, redPart B E a Z j y U H else bill B E a Z y j
  have uniq : ∀ x, ∀ i j, fail x i → fail x j → i = j := by
    rintro (_|x) i j u v
    · exact False.elim u
    by_cases h : B.c x = b
    · simp only [fail,if_pos h] at u v
      exact wideOnce ds apart (supply x h) u v
    simp only [fail,if_neg h] at u v
    exact Classical.byContradiction fun n => ns x h ⟨i,j,n,u,v⟩
  obtain ⟨i,r⟩ := pick size fail uniq
  apply coverPart (i:=i) (b:=b) (Z:=Z) size ds bad
  intro x
  have u := r (some x)
  by_cases h : B.c x = b
  · simpa only [fail,if_pos h,not_not] using u
  simp only [fail,if_neg h] at u ⊢
  exact blueOffer (stay x) u

lemma chargeOn (incl : ∀ z ∈ B.C x, z ∈ Z → z ∈ K)
    (w : charged B E a Z x) : charged B E a K x := by
  have le (r) (v : bill B E a Z x r) : bill B E a K x r := by
    apply (B.dual x).1 _ _ _ ((mms_self_dual_local (B.dual x) _).mpr v)
    intro z h
    obtain ⟨m,n⟩ := mem_inter.mp h
    exact mem_union.mpr ((mem_union.mp n).imp_left (incl _ m))
  obtain ⟨r,t,n,u,v⟩ := w
  exact ⟨r,t,n,le _ u,le _ v⟩

lemma trimOnce (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (s : strong B E e x) (d : Disjoint Z K)
    (p : ¬ hot (B.W x) (B.p e \ Z) (B.P x) (E e))
    (q : ¬ hot (B.W x) (B.p e \ K) (B.P x) (E e)) : False := by
  obtain ⟨k,_,_,r,_⟩ := (s Z).resolve_right p
  obtain ⟨l,n,t⟩ := ((s K).resolve_right q).next k
  have o := ds e n
  have v := B.stay e x
  apply ((B.dual x).2 _).mp r
  apply (B.dual x).1 _ _ _ ((mms_self_dual_local (B.dual x) _).mpr t)
  simp only [subset_iff,disjoint_left,mem_inter,mem_sdiff,mem_union] at d o v ⊢
  grind

variable [Fintype δ] [DecidableEq δ]

lemma manyTrims (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (bad : ∀ a, ¬ works B a (E a))
    (b : Bool) (V : Finset ι) (f : ι → β) (g : δ → β)
    (low : V.card < Fintype.card δ)
    (src : ∀ x ∈ V, strong B E (f x) x)
    (sep : ∀ x ∈ V, ∀ t, f x ≠ g t)
    (cover : ∀ t x, B.c x = b → strong B E (g t) x → x ∈ V) :
    let A := V.biUnion (fun x => B.C x ∩ B.p (f x))
    ∃ y, B.c y ≠ b ∧ ∀ T : δ → Finset α, (Pairwise fun i j => Disjoint (T i) (T j)) →
      ∃ t, ¬ strong B E (g t) y ∧ charged B E (g t) (A \ T t) y := by
  intro A
  by_contra no

  have get (y : ι) : ∃ T : δ → Finset α,
      (Pairwise fun i j => Disjoint (T i) (T j)) ∧
      (B.c y ≠ b → ∀ t, ¬ strong B E (g t) y → ¬ charged B E (g t) (A \ T t) y) := by
    by_cases h : B.c y = b
    · exact ⟨fun _ => ∅,fun _ _ _ => by simp,fun u => (u h).elim⟩
    obtain ⟨T,k⟩ := not_forall.mp (show ¬ ∀ T : δ → Finset α,
        (Pairwise fun i j => Disjoint (T i) (T j)) →
        ∃ t, ¬ strong B E (g t) y ∧ charged B E (g t) (A \ T t) y from
          fun q => no ⟨y,h,q⟩)
    obtain ⟨p,q⟩ := Classical.not_imp.mp k
    exact ⟨T,p,fun _ t n v => q ⟨t,n,v⟩⟩
  choose T dis fail using get
  let D := fun t => (opponent B b).biUnion (fun y => B.C y ∩ T y t)
  have clean : Pairwise fun i j => Disjoint (D i) (D j) := by
    intro i j n
    apply disjoint_left.mpr
    intro z h k
    obtain ⟨u,l,s⟩ := mem_biUnion.mp h
    obtain ⟨v,r,t⟩ := mem_biUnion.mp k
    by_cases g : u = v
    · subst v
      exact disjoint_left.mp (dis u n) (mem_inter.mp s).2 (mem_inter.mp t).2
    have d := (show ∀ u v b : Bool, u ≠ b → v ≠ b → u = v by decide)
      _ _ _ (mem_filter.mp l).2 (mem_filter.mp r).2
    exact disjoint_left.mp (B.paint _ _ g d) (mem_inter.mp s).1 (mem_inter.mp t).1
  let absent := fun x t => ¬ hot (B.W x) (B.p (f x) \ D t) (B.P x) (E (f x))
  obtain ⟨I,c,w⟩ := leave V absent (by
    intro x m i j u v
    exact Classical.byContradiction fun n => trimOnce ds (src x m) (clean n) u v)
  have h : I.card < (univ : Finset δ).card := by rw [card_univ]; exact c.trans_lt low
  obtain ⟨t,_,n⟩ := not_subset.mp (show ¬ univ ⊆ I from fun r => h.not_ge (card_le_card r))
  have away : Disjoint (A \ D t) (B.p (g t)) := by
    apply disjoint_left.mpr
    intro z v u
    obtain ⟨x,m,l⟩ := mem_biUnion.mp (mem_sdiff.mp v).1
    exact disjoint_left.mp (B.sep (sep x m t)) (mem_inter.mp l).2 u
  have stay (y) : Disjoint (A \ D t) (B.P y) := by
    apply disjoint_left.mpr
    intro z v u
    obtain ⟨x,_,l⟩ := mem_biUnion.mp (mem_sdiff.mp v).1
    exact disjoint_left.mp (B.stay (f x) y) (mem_inter.mp l).2 u
  obtain ⟨y,u,r⟩ := wideBill (b:=b) size ds (bad (g t)) away stay (by
    intro x p q
    have m := cover t x p q
    refine ⟨f x,sep x m t,src x m,?_⟩
    have v : hot (B.W x) (B.p (f x) \ D t) (B.P x) (E (f x)) :=
      Classical.byContradiction (w t n x m)
    refine project (B:=B) (E:=E) (a:=f x) (x:=x) ?_ v
    intro z k l
    obtain ⟨s,d⟩ := mem_sdiff.mp l
    exact mem_inter.mpr ⟨s,mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,m,mem_inter.mpr ⟨k,s⟩⟩,d⟩⟩)
  apply fail y u t (weakBill ds away (stay y) r)
  refine chargeOn ?_ r
  intro z k l
  obtain ⟨s,d⟩ := mem_sdiff.mp l
  exact mem_sdiff.mpr ⟨s,fun j => d (mem_biUnion.mpr
    ⟨y,mem_filter.mpr ⟨mem_univ _,u⟩,mem_inter.mpr ⟨k,j⟩⟩)⟩

end
end MmsPins

theorem mms_private_coordinated_cuts {ι β α τ δ : Type} [DecidableEq δ] [Fintype δ]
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
    ∀ (b : Bool) (V : Finset ι) (f : ι → β) (g : δ → β),
    V.card < Fintype.card δ →
    (∀ x ∈ V, F (f x) x) →
    (∀ x ∈ V, ∀ t, f x ≠ g t) →
    (∀ t x, c x = b → F (g t) x → x ∈ V) →
    let A := V.biUnion (fun x => C x ∩ p (f x))
    ∃ y, c y ≠ b ∧ ∀ T : δ → Finset α, (Pairwise fun i j => Disjoint (T i) (T j)) →
      ∃ t, ¬ F (g t) y ∧
        ∃ i j, i ≠ j ∧ W y ((A \ T t) ∪ ((p (g t) ∪ P y) ∩ E (g t) i)) ∧
          W y ((A \ T t) ∪ ((p (g t) ∪ P y) ∩ E (g t) j)) := by
  intro size dual own apart paint sep stay pq free guest ready ds bad
  let B : MmsPins.Board ι β α :=
    ⟨C,P,W,c,p,fun _ => ∅,Q,Z,dual,own,apart,paint,sep,stay,pq,free,guest,ready⟩
  dsimp only
  exact MmsPins.manyTrims (B:=B) size ds bad
