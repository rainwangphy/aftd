import AFTD.Prelude
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSharpFanUpperBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFanProjectionInequality
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFanProjectionCredit
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFanMarkerSynchronization
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTriangleLoss
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTwoBlockUpperBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleProjectedFanMarkers
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound

/-!
# two_weakly_compatible_fan_credit_equality

Topic: combinatorics   Node: 4a3fc7641059

Provenance: helper lemma. OP-3554. Extends the projected triangle count using the fan method of AFTD OP-2807 and the split obstruction in arXiv:2612.01710 section 2. See the two-point projection in campaign IN-3552.

Let S be a 2-weakly compatible split system on n labels containing A plus each tag as sides. A has m ≥ 4 elements, the set P of three tags is disjoint from A, and k ≥ 3 residual labels form the rest. Keep any pair K in A. Represent a split by its side with at most one tag. A row is such a side with at least three labels on both sides. A thick row uses at least two points of A and, if tagged, misses at least one point of A. The other rows are thin. For a residual i let r_i be the number of pairs differing only in i among thick rows after forgetting all other residuals, duplicates merged. In each pair take the member without i and restrict it to K and the tags. Count once each resulting set containing one tag and one point of K for which adding i gives no trace of a thin row after the same deletions keeping i, K and the tags. Denote this count by c_i. Assume all peripheral splits are represented. If r_i = 2(m−2) + c_i at a residual i then at two different tags, every x outside K in A has a nonempty active set missing x and is separated from each other element of A by an active set. A nonempty set B in A is active at a tag if two sides with A-part B and only that tag have opposite membership at i. At the remaining tag the only possible nonempty active sets are A and singletons from K.
-/

set_option maxHeartbeats 2400000
namespace SplitFixed
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture SplitAccount SplitThree SplitCredit
variable {n : ℕ} {S T : Finset (Finset (Fin n))} {i j p q r a b c d x y : Fin n}
  {A P K D U V W B C X : Finset (Fin n)}

open scoped Classical in
noncomputable def allSteps (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) (i p : Fin n) :=
  A.powerset.filter fun B => B.Nonempty ∧ Lift S A P i p B

end SplitFixed
namespace SplitFixed
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture SplitAccount SplitThree SplitCredit
variable {n : ℕ} {S T : Finset (Finset (Fin n))} {i j p q r a b c d x y : Fin n}
  {A P K D U V W B C X : Finset (Fin n)}

private lemma tightPair {F G H : Finset (Finset (Fin n))} {R T L : Finset (Fin n)}
    (m : Marked A K F R) (n' : Marked A K G T) (o : Marked A K H L)
    (uniq : ∀ u ∈ A \ K, ∀ v ∈ A \ K,
      (∀ y ∈ K, Sep F u y ∧ Sep G u y ∧ Sep H u y) →
      (∀ y ∈ K, Sep F v y ∧ Sep G v y ∧ Sep H v y) → u = v)
    (early : ∀ u ∈ A \ K, (∀ y ∈ K, Sep F u y ∧ Sep G u y ∧ Sep H u y) →
      ∀ y ∈ K, Earlier H u y)
    (big : 2*(A \ K).card ≤ R.card + T.card + L.card) :
    ∀ x ∈ A \ K, x ∈ R ∨ x ∈ T := by
  have triple (u : Fin n) (hu : u ∈ (R ∩ T) ∩ L) :
      u ∈ A \ K ∧ ∀ y ∈ K, Sep F u y ∧ Sep G u y ∧ Sep H u y := by
    simp only [mem_inter] at hu
    obtain ⟨⟨hr,ht⟩,hl⟩ := hu
    exact ⟨m.sub hr,fun y hy => ⟨m.sep u hr y hy,n'.sep u ht y hy,o.sep u hl y hy⟩⟩
  have small : ((R ∩ T) ∩ L).card ≤ 1 := by
    by_contra! h
    obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp h
    exact ne (uniq u (triple u hu).1 v (triple v hv).1 (triple u hu).2 (triple v hv).2)
  intro z hz
  by_contra miss
  have left : R ∪ T ⊆ A \ K := union_subset m.sub n'.sub
  have right : (R ∩ T) ∪ L ⊆ A \ K :=
    union_subset (fun _ h => m.sub (mem_inter.mp h).1) o.sub
  have lt : (R ∪ T).card < (A \ K).card := by
    by_contra! le
    exact miss (mem_union.mp (show z ∈ R ∪ T by
      rw [eq_of_subset_of_card_le left le]
      exact hz))
  have bound := card_le_card right
  have rt := card_union_add_card_inter R T
  have rl := card_union_add_card_inter (R ∩ T) L
  have full : (R ∩ T) ∪ L = A \ K := eq_of_subset_of_card_le right (by omega)
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < ((R ∩ T) ∩ L).card by omega)
  obtain ⟨ua,us⟩ := triple u hu
  have ul := (mem_inter.mp hu).2
  obtain ⟨w,wa,wl,we⟩ := o.spare u ul (early u ua us)
  have wt : w ∈ R ∩ T :=
    (mem_union.mp (show w ∈ (R ∩ T) ∪ L by rw [full]; exact wa)).resolve_right wl
  have eq : u = w := by
    apply uniq u ua w wa us
    intro y hy
    obtain ⟨B,hB,wb,yb⟩ := we y hy
    exact ⟨m.sep w (mem_inter.mp wt).1 y hy,n'.sep w (mem_inter.mp wt).2 y hy,
      ⟨B,hB,Or.inl ⟨wb,yb⟩⟩⟩
  exact wl (eq ▸ ul)

lemma tight {F G H : Finset (Finset (Fin n))} {R T L : Finset (Fin n)}
    (m : Marked A K F R) (n' : Marked A K G T) (o : Marked A K H L)
    (uniq : ∀ u ∈ A \ K, ∀ v ∈ A \ K,
      (∀ y ∈ K, Sep F u y ∧ Sep G u y ∧ Sep H u y) →
      (∀ y ∈ K, Sep F v y ∧ Sep G v y ∧ Sep H v y) → u = v)
    (early : ∀ u ∈ A \ K, (∀ y ∈ K, Sep F u y ∧ Sep G u y ∧ Sep H u y) →
      ∀ y ∈ K, Ahead F G H u y)
    (big : 2*(A \ K).card ≤ R.card + T.card + L.card) :
    ∀ x ∈ A \ K, (x ∈ R ∨ x ∈ T) ∧ (x ∈ T ∨ x ∈ L) ∧ (x ∈ L ∨ x ∈ R) := by
  have fromG {u : Fin n} (s : ∀ y ∈ K, Sep G u y ∧ Sep H u y ∧ Sep F u y) :
      ∀ y ∈ K, Sep F u y ∧ Sep G u y ∧ Sep H u y :=
    fun y hy => ⟨(s y hy).2.2,(s y hy).1,(s y hy).2.1⟩
  have fromH {u : Fin n} (s : ∀ y ∈ K, Sep H u y ∧ Sep F u y ∧ Sep G u y) :
      ∀ y ∈ K, Sep F u y ∧ Sep G u y ∧ Sep H u y :=
    fun y hy => ⟨(s y hy).2.1,(s y hy).2.2,(s y hy).1⟩
  intro x hx
  exact ⟨tightPair m n' o uniq (fun u hu s y hy => (early u hu s y hy).2.2) big x hx,
    tightPair n' o m
      (fun u hu v hv s t => uniq u hu v hv (fromG s) (fromG t))
      (fun u hu s y hy => (early u hu (fromG s) y hy).1) (by omega) x hx,
    tightPair o m n'
      (fun u hu v hv s t => uniq u hu v hv (fromH s) (fromH t))
      (fun u hu s y hy => (early u hu (fromH s) y hy).2.1) (by omega) x hx⟩

end SplitFixed
namespace SplitFixed
open Finset SplitThree SplitCredit

variable {n : ℕ} {A K : Finset (Fin n)} {x y z : Fin n}
  {F G H : Finset (Finset (Fin n))}

def Separates (A K : Finset (Fin n)) (F : Finset (Finset (Fin n))) :=
  ∀ x ∈ A \ K, Point A F x

def Small (A K : Finset (Fin n)) (H : Finset (Finset (Fin n))) :=
  ∀ B ∈ H, B = A ∨ (B.card = 1 ∧ B ⊆ K)

def Many (A K : Finset (Fin n)) (F G H : Finset (Finset (Fin n))) :=
  ∀ x ∈ A \ K, (Point A F x ∨ Point A G x) ∧ (Point A G x ∨ Point A H x) ∧
    (Point A H x ∨ Point A F x)

def Divided (A K : Finset (Fin n)) (F G H : Finset (Finset (Fin n))) :=
  (Separates A K F ∧ Separates A K G ∧ Small A K H) ∨
  (Separates A K G ∧ Separates A K H ∧ Small A K F) ∨
  (Separates A K H ∧ Separates A K F ∧ Small A K G)

structure Conditions (A K : Finset (Fin n)) (F G H : Finset (Finset (Fin n))) : Prop where
  cf : ChainOn A F
  cg : ChainOn A G
  ch : ChainOn A H
  nf : ∀ B ∈ F, B.Nonempty
  ng : ∀ B ∈ G, B.Nonempty
  nh : ∀ B ∈ H, B.Nonempty
  m : Many A K F G H
  agree : ∀ x ∈ A, ∀ y ∈ A, Sep F x y → Sep G x y → Sep H x y →
    Ahead F G H x y ∨ Ahead F G H y x
  block : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → Ahead F G H x z →
    Ahead F G H y z → False

private lemma rotate_ahead (e : Ahead F G H x y) : Ahead G H F x y :=
  ⟨e.2.1,e.2.2,e.1⟩

private lemma Conditions.rot (c : Conditions A K F G H) : Conditions A K G H F := by
  refine ⟨c.cg,c.ch,c.cf,c.ng,c.nh,c.nf,?_,?_,?_⟩
  · intro u hu
    obtain ⟨a,b,d⟩ := c.m u hu
    exact ⟨b,d,a⟩
  · intro u hu v hv g h f
    exact (c.agree u hu v hv f g h).imp rotate_ahead rotate_ahead
  · intro u hu v hv w hw uv a b
    exact c.block u hu v hv w hw uv (rotate_ahead (rotate_ahead a))
      (rotate_ahead (rotate_ahead b))

private lemma incompatible (cf : ChainOn A F) (a : Earlier F x y) (b : Earlier F y x) :
    False := by
  obtain ⟨B,hB,xb,yb⟩ := a
  obtain ⟨C,hC,yc,xc⟩ := b
  rcases cf.2 B hB C hC with s|s
  · exact xc (s xb)
  · exact yb (s yc)

private lemma precedes (e : Earlier F x y) (a : ¬Earlier F x z) : Earlier F z y := by
  obtain ⟨B,hB,xb,yb⟩ := e
  refine ⟨B,hB,?_,yb⟩
  by_contra zb
  exact a ⟨B,hB,xb,zb⟩

private lemma separated (e : Earlier F x y) : Sep F x y := by
  obtain ⟨B,hB,xb,yb⟩ := e
  exact ⟨B,hB,Or.inl ⟨xb,yb⟩⟩

private lemma separated_rev (e : Earlier F x y) : Sep F y x := by
  obtain ⟨B,hB,xb,yb⟩ := e
  exact ⟨B,hB,Or.inr ⟨xb,yb⟩⟩

private lemma earlier_ne (e : Earlier F x y) : x ≠ y := by
  obtain ⟨B,_,xb,yb⟩ := e
  exact ne_of_mem_of_not_mem xb yb

/-- Choose a predecessor in one of the two chains distinguishing x so
that the other also distinguishes y. A tie with x in H is harmless. -/
private lemma Conditions.forbid_pair (c : Conditions A K F G H)
    (hx : x ∈ A \ K) (hy : y ∈ A \ K) (xf : Point A F x) (xg : Point A G x)
    (e : Ahead F G H x y) : False := by
  have xa := (mem_sdiff.mp hx).1
  have ya := (mem_sdiff.mp hy).1
  have third (z) (za : z ∈ A) (zx : z ≠ x) (a : Earlier F z x ∨ Earlier G z x) :
      Earlier H z y := by
    apply precedes e.2.2
    intro bad
    rcases c.agree x xa z za (xf.1 z za zx.symm) (xg.1 z za zx.symm)
        (separated bad) with b|b
    · exact a.elim (incompatible c.cf b.1) (incompatible c.cg b.2.1)
    · exact incompatible c.ch b.2.2 bad
  have witness : ∃ z ∈ A, z ≠ x ∧ Sep F y z ∧ Sep G y z ∧ Earlier H z y := by
    rcases (c.m y hy).1 with yf|yg
    · obtain ⟨B,hB,⟨z,zb⟩,xb⟩ := xg.2
      have za := c.cg.1 B hB zb
      have zx : Earlier G z x := ⟨B,hB,zb,xb⟩
      have zy : Earlier G z y := precedes e.2.1 (fun a => incompatible c.cg a zx)
      exact ⟨z,za,earlier_ne zx,yf.1 z za (earlier_ne zy).symm,separated_rev zy,
        third z za (earlier_ne zx) (Or.inr zx)⟩
    · obtain ⟨B,hB,⟨z,zb⟩,xb⟩ := xf.2
      have za := c.cf.1 B hB zb
      have zx : Earlier F z x := ⟨B,hB,zb,xb⟩
      have zy : Earlier F z y := precedes e.1 (fun a => incompatible c.cf a zx)
      exact ⟨z,za,earlier_ne zx,separated_rev zy,yg.1 z za (earlier_ne zy).symm,
        third z za (earlier_ne zx) (Or.inl zx)⟩
  obtain ⟨z,za,zx,sf,sg,zh⟩ := witness
  rcases c.agree y ya z za sf sg (separated_rev zh) with a|a
  · exact incompatible c.ch a.2.2 zh
  · exact c.block z za x xa y ya zx a e

private lemma Conditions.forbid (c : Conditions A K F G H)
    (hx : x ∈ A \ K) (hy : y ∈ A \ K) (e : Ahead F G H x y) : False := by
  obtain ⟨fg,gh,hf⟩ := c.m x hx
  by_cases xf : Point A F x
  · rcases gh with xg|xh
    · exact c.forbid_pair hx hy xf xg e
    · exact c.rot.rot.forbid_pair hx hy xh xf (rotate_ahead (rotate_ahead e))
  · exact c.rot.forbid_pair hx hy (fg.resolve_left xf) (hf.resolve_right xf) (rotate_ahead e)

private lemma Conditions.pair (c : Conditions A K F G H)
    (ha : 2 ≤ (A \ K).card) (hx : x ∈ A \ K) (xf : Point A F x) (xg : Point A G x) :
    Separates A K F ∧ Separates A K G ∧ Small A K H := by
  have xa := (mem_sdiff.mp hx).1
  have tie (y) (hy : y ∈ A \ K) (B) (hB : B ∈ H) : x ∈ B ↔ y ∈ B := by
    by_cases xy : x = y
    · rw [xy]
    have ya := (mem_sdiff.mp hy).1
    have ns : ¬Sep H x y := by
      intro s
      rcases c.agree x xa y ya (xf.1 y ya xy) (xg.1 y ya xy) s with e|e
      · exact c.forbid hx hy e
      · exact c.forbid hy hx e
    constructor
    · intro xb
      by_contra yb
      exact ns ⟨B,hB,Or.inl ⟨xb,yb⟩⟩
    · intro yb
      by_contra xb
      exact ns ⟨B,hB,Or.inr ⟨yb,xb⟩⟩
  have both (y) (hy : y ∈ A \ K) : Point A F y ∧ Point A G y := by
    by_cases yx : y = x
    · subst y
      exact ⟨xf,xg⟩
    have nh : ¬Point A H y := by
      intro yh
      obtain ⟨B,hB,s|s⟩ := yh.1 x xa yx
      · exact s.2 ((tie y hy B hB).mpr s.1)
      · exact s.2 ((tie y hy B hB).mp s.1)
    exact ⟨(c.m y hy).2.2.resolve_left nh,(c.m y hy).2.1.resolve_right nh⟩
  refine ⟨fun y hy => (both y hy).1,fun y hy => (both y hy).2,?_⟩
  intro B hB
  have ba := c.ch.1 B hB
  by_cases xb : x ∈ B
  · left
    refine Subset.antisymm ba ?_
    intro u hu
    by_contra ub
    have all (y) (hy : y ∈ A \ K) : Ahead F G H y u := by
      have a : Earlier H y u := ⟨B,hB,(tie y hy B hB).mp xb,ub⟩
      obtain ⟨yf,yg⟩ := both y hy
      rcases c.agree y (mem_sdiff.mp hy).1 u hu (yf.1 u hu (earlier_ne a))
          (yg.1 u hu (earlier_ne a)) (separated a) with e|e
      · exact e
      · exact (incompatible c.ch a e.2.2).elim
    obtain ⟨y,hy,z,hz,yz⟩ := one_lt_card.mp ha
    exact c.block y (mem_sdiff.mp hy).1 z (mem_sdiff.mp hz).1 u hu yz (all y hy) (all z hz)
  · right
    have sub : B ⊆ K := by
      intro y yb
      by_contra yk
      exact xb ((tie y (mem_sdiff.mpr ⟨ba yb,yk⟩) B hB).mpr yb)
    have all (y) (yb : y ∈ B) : Ahead F G H y x := by
      have a : Earlier H y x := ⟨B,hB,yb,xb⟩
      rcases c.agree x xa y (ba yb) (xf.1 y (ba yb) (earlier_ne a).symm)
          (xg.1 y (ba yb) (earlier_ne a).symm) (separated_rev a) with e|e
      · exact (incompatible c.ch a e.2.2).elim
      · exact e
    refine ⟨?_,sub⟩
    have pos := card_pos.mpr (c.nh B hB)
    by_contra ne
    obtain ⟨y,hy,z,hz,yz⟩ := one_lt_card.mp (show 1 < B.card by omega)
    exact c.block y (ba hy) z (ba hz) x xa yz (all y hy) (all z hz)

lemma divide (ha : 2 ≤ (A \ K).card)
    (cf : ChainOn A F) (cg : ChainOn A G) (ch : ChainOn A H)
    (nf : ∀ B ∈ F, B.Nonempty) (ng : ∀ B ∈ G, B.Nonempty) (nh : ∀ B ∈ H, B.Nonempty)
    (m : Many A K F G H)
    (agree : ∀ x ∈ A, ∀ y ∈ A, Sep F x y → Sep G x y → Sep H x y →
      Ahead F G H x y ∨ Ahead F G H y x)
    (block : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → Ahead F G H x z →
      Ahead F G H y z → False) : Divided A K F G H := by
  have c : Conditions A K F G H := ⟨cf,cg,ch,nf,ng,nh,m,agree,block⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A \ K).card by omega)
  obtain ⟨fg,gh,hf⟩ := m x hx
  by_cases xf : Point A F x
  · rcases gh with xg|xh
    · exact Or.inl (c.pair ha hx xf xg)
    · exact Or.inr (Or.inr (c.rot.rot.pair ha hx xh xf))
  · exact Or.inr (Or.inl (c.rot.pair ha hx (fg.resolve_left xf) (hf.resolve_right xf)))

end SplitFixed
namespace SplitFixed
open scoped Classical
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture SplitAccount SplitThree SplitCredit
variable {n : ℕ} {S T : Finset (Finset (Fin n))} {i j p q r a b c d x y : Fin n}
  {A P K D U V W B C X : Finset (Fin n)}

lemma mem_allSteps : B ∈ allSteps S A P i p ↔ B.Nonempty ∧ Lift S A P i p B := by
  classical
  constructor
  · intro b; exact (mem_filter.mp b).2
  intro h
  exact mem_filter.mpr ⟨mem_powerset.mpr h.2.1.choose_spec.1.sub,h⟩

lemma all_chain (f : Data S A P K) (hi : i ∈ (A ∪ P)ᶜ) (p : Fin n) :
    ChainOn A (allSteps S A P i p) := by
  refine ⟨fun _ h => (mem_allSteps.mp h).2.1.choose_spec.1.sub,?_⟩
  intro B b C c
  obtain ⟨U,u,y⟩ := (mem_allSteps.mp b).2.1
  obtain ⟨V,v,z⟩ := (mem_allSteps.mp c).2.1
  exact u.nestA v f.fan f.ok hi y z

lemma fam_sub (f : Data S A P K) (hi : i ∈ (A ∪ P)ᶜ)
    (per : ∀ V : Finset (Fin n), V.card ≤ 2 → Side S V) (hp : p ∈ P) :
    family S A P K i p ⊆ allSteps S A P i p := by
  intro B b
  refine mem_allSteps.mpr ⟨card_pos.mp ?_,family_lift f hi per hp _ b⟩
  rcases mem_insert.mp b with rfl|b
  · have := f.ha; omega
  rcases mem_union.mp b with h|h
  · obtain ⟨W,w,rfl⟩ := mem_image.mp h
    have := (parts f hi w).2.1
    omega
  rw [(mem_filter.mp h).2.1]; decide

lemma point_mono {F G : Finset (Finset (Fin n))} (fg : F ⊆ G) (h : Point A F x) : Point A G x := by
  obtain ⟨s,B,b,m,n⟩ := h
  refine ⟨?_,B,fg b,m,n⟩
  intro y hy xy
  obtain ⟨C,c,q⟩ := s y hy xy
  exact ⟨C,fg c,q⟩

lemma rich_point (f : Data S A P K) (hi : i ∈ (A ∪ P)ᶜ)
    (per : ∀ V : Finset (Fin n), V.card ≤ 2 → Side S V)
    (eq : (lastFace S A P i).card = 2*(A.card-2) + (credit S A P K i).card)
    (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) (e : P = {p,q,r}) (hx : x ∈ A \ K) :
    (Point A (allSteps S A P i p) x ∨ Point A (allSteps S A P i q) x) ∧
    (Point A (allSteps S A P i q) x ∨ Point A (allSteps S A P i r) x) ∧
    (Point A (allSteps S A P i r) x ∨ Point A (allSteps S A P i p) x) := by
  obtain ⟨R,a,u,pa⟩ := family_marked f hi per hp x
  obtain ⟨T,b,v,pb⟩ := family_marked f hi per hq x
  obtain ⟨L,c,w,pc⟩ := family_marked f hi per hr x
  obtain ⟨uniq,early⟩ := order f hi hp hq hr pq pr qr a.order b.order c.order
    (family_lift f hi per hp) (family_lift f hi per hq) (family_lift f hi per hr)
  have big : 2*(A \ K).card ≤ R.card + T.card + L.card := by
    rw [card_sdiff_of_subset f.ka,f.sz]
    have l := three (R := lastFace S A P i) (fun W h => by
      obtain ⟨t,ht,tag,_⟩ := lifts f hi (notMem_erase _ _) (erase_subset i _) h
      exact ⟨t,ht,tag⟩) e pq pr qr
    have z := three (R := credit S A P K i) (fun W h => by
      obtain ⟨t,ht⟩ := card_eq_one.mp (mem_filter.mp h).2.1
      exact ⟨t,(mem_inter.mp (show t ∈ W ∩ P by rw [ht]; simp)).2,ht⟩) e pq pr qr
    have h₁ := at_tag f hi p
    have h₂ := at_tag f hi q
    have h₃ := at_tag f hi r
    unfold Cards at u v w
    omega
  obtain ⟨l,m,n⟩ := tight a b c uniq early big x hx
  have pp := fun u => point_mono (fam_sub f hi per hp) (pa u)
  have qq := fun u => point_mono (fam_sub f hi per hq) (pb u)
  have rr := fun u => point_mono (fam_sub f hi per hr) (pc u)
  exact ⟨l.imp pp qq,m.imp qq rr,n.imp rr pp⟩

def Profile (S : Finset (Finset (Fin n))) (A P K : Finset (Fin n)) (i : Fin n) :=
  ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P, [p,q,r].Nodup ∧
    Separates A K (allSteps S A P i p) ∧ Separates A K (allSteps S A P i q) ∧
    Small A K (allSteps S A P i r)

end SplitFixed

theorem two_weakly_compatible_fan_credit_equality {n : ℕ}
    {S : Finset (Finset (Fin n))} {A P K : Finset (Fin n)} {i : Fin n}
    (f : SplitAccount.Data S A P K) (hi : i ∈ (A ∪ P)ᶜ)
    (per : ∀ V : Finset (Fin n), V.card ≤ 2 → OP2807.Bridge.Side S V)
    (eq : (SplitAccount.lastFace S A P i).card =
      2*(A.card-2) + (SplitAccount.credit S A P K i).card) :
    SplitFixed.Profile S A P K i := by
  classical
  open Finset SplitCredit SplitThree SplitFixed in
    obtain ⟨p,q,r,pq,pr,qr,e⟩ := card_eq_three.mp f.fan.1
    have hp : p ∈ P := by rw [e]; simp
    have hq : q ∈ P := by rw [e]; simp
    have hr : r ∈ P := by rw [e]; simp
    have many : Many A K (allSteps S A P i p) (allSteps S A P i q) (allSteps S A P i r) :=
      fun _ hx => rich_point f hi per eq hp hq hr pq pr qr e hx
    have ha : 2 ≤ (A \ K).card := by
      rw [card_sdiff_of_subset f.ka,f.sz]
      have := f.ha
      omega
    have lf (t) (B) (hb : B ∈ allSteps S A P i t) := (mem_allSteps.mp hb).2
    have nf (t) (B) (hb : B ∈ allSteps S A P i t) := (mem_allSteps.mp hb).1
    have cf := all_chain f hi p
    have cg := all_chain f hi q
    have ch := all_chain f hi r
    have u := divide ha cf cg ch (nf p) (nf q) (nf r)
      many (by
        intro x hu y hy s t l
        rcases credit_choice s with a|a <;> rcases credit_choice t with b|b <;>
          rcases credit_choice l with c|c
        · exact Or.inl ⟨a,b,c⟩
        · exact (credit_conflict f hi hp hq hr pq pr qr (lf p) (lf q) (lf r) hu hy a b c).elim
        · exact (credit_conflict f hi hr hp hq pr.symm qr.symm pq (lf r) (lf p) (lf q) hu hy c a b).elim
        · exact (credit_conflict f hi hq hr hp qr pq.symm pr.symm (lf q) (lf r) (lf p) hy hu b c a).elim
        · exact (credit_conflict f hi hq hr hp qr pq.symm pr.symm (lf q) (lf r) (lf p) hu hy b c a).elim
        · exact (credit_conflict f hi hr hp hq pr.symm qr.symm pq (lf r) (lf p) (lf q) hy hu c a b).elim
        · exact (credit_conflict f hi hp hq hr pq pr qr (lf p) (lf q) (lf r) hy hu a b c).elim
        · exact Or.inr ⟨a,b,c⟩)
      (fun _ a _ b _ c => credit_block f hi hp hq hr pq pr qr cf cg ch (lf p) (lf q) (lf r) a b c)
    rcases u with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
    · exact ⟨p,hp,q,hq,r,hr,by simp [pq,pr,qr],a,b,c⟩
    · exact ⟨q,hq,r,hr,p,hp,by simp [pq.symm,pr.symm,qr],a,b,c⟩
    exact ⟨r,hr,p,hp,q,hq,by simp [pq,pr.symm,qr.symm],a,b,c⟩
