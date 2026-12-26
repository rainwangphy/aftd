import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsPrivatePairContactReserve
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerMatching
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerCover
import AFTD.Kb.GameTheoryEconomics.MmsPrivateSaturatedStar
import AFTD.Kb.GameTheoryEconomics.MmsPrivateCoordinatedCuts

/-!
# mms_private_parallel_grants

Topic: fair_division   Node: 9968d5106ace

Provenance: helper lemma. Helper for the private advance choice problem mms_private_many_contact_reserve, OP-4106 IN-2739. See state/campaigns/subadditive_half_mms/session10.md.

Fix types of fixed players, labels, goods and tests, all with decidable equality. The players, labels and tests are finite and there are at least two more tests than players. Each player x has a finite class C x, a monotone self-dual rule W x on it, and a winning subset P x missing every other class. Players have Boolean colors and classes within each color are pairwise disjoint. A label e has an extra part p e and a disjoint private part Q e, both finite, and a monotone self-dual rule Z e on their union winning on Q e. Each Q e misses every fixed class. Extra parts are pairwise disjoint and avoid all P x. For each e fix a row E e of pairwise disjoint finite tests that blocks e. This means no test in the row has two allocations, each consisting of pairwise disjoint wins for the players and e, whose occupied unions have disjoint traces on that test. A set H is active at x for e if adding P x restricted to either of two distinct tests of E e gives x a win. Write F e x for strength, meaning every cut of p e into two complementary pieces has an active side. Fix a finite index type with decidable equality, a label a, and a set M of players containing every true-color player strong at a. Each color has fewer players outside M than there are indices. Give each player x in M one label f x t for each index t, different from a and strong at x. For each x in M and t also choose an active portion A x t of C x intersect p (f x t) at x for that label. At each such x the portions for different indices have disjoint traces on each class outside M. Then there are opposite-color players x and y of M and indices t and u such that C x intersect p (f x t) meets A y u.
-/

set_option maxHeartbeats 1800000
set_option maxRecDepth 2000
namespace MmsParallel
open MmsPins Finset
open scoped Classical
noncomputable section
variable {ι β α τ δ : Type} [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq τ]
variable [Fintype ι] [Fintype τ] [Fintype δ] [DecidableEq δ]
variable {B : Board ι β α} {a e : β} {x y : ι} {E : β → τ → Finset α}
variable {i j : τ} {Z K : Bool → Finset α} {b : Bool}

-- Z contains the chosen grants of each color. K includes all options.
-- Only blue needs to protect the unused options on its tested trace.
structure Good (B : Board ι β α) (E : β → τ → Finset α) (a : β)
    (Z K : Bool → Finset α) (i : τ) (x : ι) (U H : Finset α) : Prop where
  play : choices (B.W x) U H (E a i) (B.c x)
  sub : U ⊆ B.C x
  low : H ⊆ U
  avoids : Disjoint U (Z (!B.c x))
  red : B.c x = true → H ⊆ B.P x ∪ Z true ∧
    ¬ hot (B.W x) (B.p a ∩ U) (B.P x) (E a) ∧
    U ∩ E a i ∩ K true ⊆ B.P x ∪ Z true
  blue : B.c x = false → H ⊆ B.P x ∪ Z false ∪ (E a i ∩ K true) ∧ Disjoint H (B.p a)

lemma run (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (bad : ¬ works B a (E a))
    (ok : ∀ x, ∃ U H, Good B E a Z K i x U H) : False := by
  choose U H v using ok
  have out := fun x => (v x).sub
  let R := (univ.filter (fun x => B.c x = true)).biUnion U
  have w := share size (ds a) bad true (B.p a \ R) (by
    intro x p q
    apply ((v x).red p).2.1
    refine project (B:=B) (E:=E) (a:=a) (x:=x) ?_ q
    intro z m u
    obtain ⟨k,l⟩ := mem_sdiff.mp u
    have h : z ∈ R := Classical.byContradiction fun n => l (mem_sdiff.mpr ⟨k,n⟩)
    obtain ⟨y,d,e⟩ := mem_biUnion.mp h
    have eq : x = y := Classical.byContradiction fun n =>
      disjoint_left.mp (B.paint x y n (p.trans (mem_filter.mp d).2.symm)) m (out y e)
    exact mem_inter.mpr ⟨k,eq.symm ▸ e⟩)
  let A := (B.p a \ R) ∪ B.Q a
  have ag : choices (B.Z a) A (B.Q a) (E a i) true := by
    obtain ⟨j,n,t⟩ := w.next i
    have p := B.pq a
    have d := ds a n
    refine single (B.ready a) t subset_union_right ?_ ?_ (by simp)
    all_goals
      simp only [A,subset_iff,disjoint_left,mem_inter,mem_union,mem_sdiff] at p d ⊢
      grind
  have side (x) (p : B.c x = true) : Disjoint (U x) A := by
    refine disjoint_union_right.mpr ⟨?_,(B.free a x).symm.mono_left (out x)⟩
    exact disjoint_left.mpr fun _ h m => (mem_sdiff.mp m).2
      (mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,p⟩,h⟩)
  have old (x y) (n : x ≠ y) (d : B.c x = B.c y) : Disjoint (U x) (U y) :=
    (B.paint _ _ n d).mono (out x) (out y)
  refine bad (finish B i U H B.c A true (fun x => (v x).play) ag ?_ old ?_ out side)
  · intro x y n
    have px := (B.apart n).mono_right (out y)
    have py := (B.apart n.symm).symm.mono_left ((v x).low.trans (out x))
    by_cases h : B.c x = B.c y
    · exact (old _ _ n h).mono_left (v x).low
    have dx := ((v x).avoids).mono_left (v x).low
    have dy := (v y).avoids.symm
    cases s : B.c x
    · have t : B.c y = true := by cases m : B.c y <;> grind
      have l := ((v x).blue s).1
      have k := ((v y).red t).2.2
      simp only [s,t,Bool.not_false,Bool.not_true,disjoint_left,subset_iff,mem_union,mem_inter]
        at dx dy px py l k ⊢
      grind
    · have t : B.c y = false := by cases m : B.c y <;> grind
      rw [t,Bool.not_false] at dy
      exact (disjoint_union_left.mpr ⟨px,dy⟩).mono_left ((v x).red s).1
  intro x
  cases t : B.c x
  · exact disjoint_union_right.mpr ⟨((v x).blue t).2.mono_right sdiff_subset,
      (B.free a x).symm.mono_left ((v x).low.trans (out x))⟩
  exact (side x t).mono_left (v x).low

variable {F : Bool → δ → Finset α} {t u : δ}

structure Menu (B : Board ι β α) (a : β) (F : Bool → δ → Finset α) : Prop where
  out : ∀ b t, Disjoint (F b t) (B.p a)
  stay : ∀ b t x, Disjoint (F b t) (B.P x)

def whole (F : Bool → δ → Finset α) (b : Bool) := univ.biUnion (F b)

lemma menuSub (b : Bool) (t : δ) : F b t ⊆ whole F b :=
  fun _ z => mem_biUnion.mpr ⟨t,mem_univ _,z⟩

lemma Menu.clear (m : Menu B a F) (b) : Disjoint (whole F b) (B.p a) := by
  apply disjoint_left.mpr
  intro z w v
  obtain ⟨t,_,h⟩ := mem_biUnion.mp w
  exact disjoint_left.mp (m.out b t) h v

-- The cost of leaving an unselected player in its own color.
def arm (B : Board ι β α) (a : β) (x : ι) :=
  if B.c x then B.p a else ∅

def cut (B : Board ι β α) (E : β → τ → Finset α) (a : β) (x : ι)
    (F : Bool → δ → Finset α) (t : δ) (D : Finset α) (i : τ) :=
  F (!B.c x) t ∪ (arm B a x ∩ D) ∪ (E a i \ (whole F (!B.c x) ∪ arm B a x))

def allowed (B : Board ι β α) (E : β → τ → Finset α) (a : β) (x : ι)
    (D : Finset α) :=
  B.c x = true → ¬ hot (B.W x) (B.p a \ D) (B.P x) (E a)

def lost (B : Board ι β α) (E : β → τ → Finset α) (a : β) (x : ι)
    (F : Bool → δ → Finset α) (t : δ) (i : τ) :=
  ∀ D, allowed B E a x D → B.W x (cut B E a x F t D i)

lemma loss (m : Menu B a F) (d : Pairwise fun i j => Disjoint (E a i) (E a j))
    (weak : B.c x = true → ¬ strong B E a x)
    (z : Disjoint (F (!B.c x) t ∩ B.C x) (F (!B.c x) u)) (p : lost B E a x F t i) (q : lost B E a x F u j) : i = j := by
  by_contra ne
  have ex : ∃ D, allowed B E a x D ∧ allowed B E a x (B.p a \ D) := by
    by_cases c : B.c x = true
    · obtain ⟨T,h⟩ := not_forall.mp (weak c)
      have r := not_or.mp h
      refine ⟨T,fun _ => r.2,fun _ => ?_⟩
      rw [sdiff_sdiff_self_left]
      exact r.1
    exact ⟨∅,fun k => (c k).elim,fun k => (c k).elim⟩
  obtain ⟨D,s,h⟩ := ex
  have w := p D s
  have v := q _ h
  have l := m.out (!B.c x) t
  have r := m.out (!B.c x) u
  have ij := d ne
  have v₁ := menuSub (F:=F) (!B.c x) t
  have v₂ := menuSub (F:=F) (!B.c x) u
  have g : arm B a x ⊆ B.p a := by unfold arm; split <;> simp
  apply ((B.dual x).2 _).mp w
  apply (B.dual x).1 _ _ _ ((mms_self_dual_local (B.dual x) _).mpr v)
  simp only [cut,subset_iff,disjoint_left,mem_inter,mem_sdiff,mem_union] at l r z ij v₁ v₂ g ⊢
  grind


variable {s : Bool → δ}

def take (F : Bool → δ → Finset α) (s : Bool → δ) (b : Bool) := F b (s b)

lemma ordinary (m : Menu B a F) (dis : Disjoint (B.C x) (whole F (B.c x)))
    (p : ¬ lost B E a x F (s (!B.c x)) i) :
    ∃ U H, Good B E a (take F s) (whole F) i x U H := by
  obtain ⟨D,h⟩ := not_forall.mp p
  obtain ⟨ok,no⟩ := Classical.not_imp.mp h
  let S := B.C x \ cut B E a x F (s (!B.c x)) D i
  let U := S ∪ B.P x
  have w : B.W x S := reduce (B.dual x) no
  have sub : U ⊆ B.C x := union_subset sdiff_subset (B.own x).1
  have away : Disjoint U (take F s (!B.c x)) := by
    have l := m.stay (!B.c x) (s (!B.c x)) x
    simp only [U,S,take,cut,disjoint_left,mem_union,mem_sdiff] at l ⊢
    grind
  have k : Disjoint (S ∩ E a i) (B.P x) := by
    have l : Disjoint (whole F (!B.c x)) (B.P x) := by
      refine disjoint_left.mpr ?_
      intro z r g
      obtain ⟨t,_,u⟩ := mem_biUnion.mp r
      exact disjoint_left.mp (m.stay _ t x) u g
    have v := B.stay a x
    have g : arm B a x ⊆ B.p a := by unfold arm; split <;> simp
    simp only [S,cut,disjoint_left,subset_iff,mem_union,mem_sdiff,mem_inter] at g v l ⊢
    grind
  cases c : B.c x
  · let H := S ∩ E a i ∪ B.P x
    have play : choices (B.W x) U H (E a i) (B.c x) := by
      rw [c]
      refine ⟨fun t => if t then B.P x else S,?_,?_,?_,?_,?_⟩
      · rintro (_|_)
        · exact w
        exact (B.own x).2
      · rintro (_|_)
        · exact subset_union_left
        exact subset_union_right
      · rintro (_|_) t
        · exact (t rfl).elim
        exact subset_union_right
      · exact subset_union_left
      exact k
    refine ⟨U,H,play,sub,union_subset_union inter_subset_left Subset.rfl,away,
      by simp [c],fun _ => ?_⟩
    have v := m.clear true
    have g := B.stay a x
    simp only [H,S,cut,arm,c,Bool.false_eq_true,↓reduceIte,Bool.not_false,subset_iff,
      disjoint_left,mem_union,mem_inter,mem_sdiff] at v g ⊢
    grind
  · have play : choices (B.W x) U (B.P x) (E a i) (B.c x) := by
      rw [c]
      exact single (B.own x).2 w subset_union_right subset_union_left k (by simp)
    refine ⟨U,B.P x,play,sub,subset_union_right,away,
      fun _ => ⟨subset_union_left,?_,?_⟩,by simp [c]⟩
    · intro u
      apply ok c
      refine project (B:=B) (E:=E) (a:=a) (x:=x) ?_ u
      intro z _ v
      have l := B.stay a x
      simp only [S,U,cut,arm,c,↓reduceIte,disjoint_left,mem_union,mem_inter,mem_sdiff] at v l ⊢
      grind
    intro z g
    rw [c] at dis
    exact (disjoint_left.mp dis (sub (mem_inter.mp (mem_inter.mp g).1).1)
      (mem_inter.mp g).2).elim

variable {R : Finset α}

lemma doubled (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (n : e ≠ a) (sub : R ⊆ B.p e)
    (own : R ⊆ Z (B.c x)) (clear : Disjoint (B.C x ∩ B.p e) (Z (!B.c x)))
    (pr : Disjoint (B.P x) (Z (!B.c x)))
    (p : hot (B.W x) R (B.P x) (E e))
    (q : hot (B.W x) (B.p e \ E a i) (B.P x) (E e)) :
    ∃ U H, Good B E a Z K i x U H := by
  let U := cutPool B x e (E a i) ∪ (B.C x ∩ (R ∪ B.P x))
  let H := B.C x ∩ (R ∪ B.P x)
  obtain ⟨r,_,_,u,_⟩ := p
  obtain ⟨s,t,w⟩ := q.next r
  let L := B.C x ∩ (R ∪ (B.P x ∩ E e r))
  let M := B.C x ∩ ((B.p e \ E a i) ∪ (B.P x ∩ E e s))
  have lh : L ⊆ H := inter_subset_inter Subset.rfl (union_subset_union Subset.rfl inter_subset_left)
  have mu : M ⊆ U := (inter_subset_inter Subset.rfl
    (union_subset_union Subset.rfl inter_subset_left)).trans subset_union_left
  have ok : choices (B.W x) U H (E a i) (B.c x) := by
    refine ⟨fun b => if b = B.c x then M else L,?_,?_,?_,?_,?_⟩
    · intro b
      dsimp only
      split
      · exact (mms_self_dual_local (B.dual x) _).mpr w
      exact (mms_self_dual_local (B.dual x) _).mpr u
    · intro b
      dsimp only
      split
      · exact mu
      exact lh.trans subset_union_right
    · intro b v
      simpa [v] using lh
    · dsimp only
      split
      · simp only [M,H,subset_iff,mem_inter,mem_sdiff,mem_union]
        grind
      exact inter_subset_left.trans lh
    have d := ds e t
    have z := B.stay e x
    cases B.c x <;>
      simp only [M,L,disjoint_left,mem_inter,mem_sdiff,mem_union,Bool.false_eq_true,
        Bool.true_eq_false,↓reduceIte] at d z ⊢ <;> grind
  have arms := B.sep n
  have sep := B.stay a x
  have away : Disjoint U (B.p a) := by
    simp only [U,cutPool,disjoint_left,subset_iff,mem_inter,mem_union,mem_sdiff] at arms sep sub ⊢
    grind
  have avoid : Disjoint U (Z (!B.c x)) := by
    simp only [U,cutPool,disjoint_left,subset_iff,mem_inter,mem_union,mem_sdiff] at clear sub pr ⊢
    grind
  have h : H ⊆ B.P x ∪ Z (B.c x) := by
    simp only [H,subset_iff,mem_inter,mem_union] at own ⊢
    grind
  refine ⟨U,H,ok,union_subset inter_subset_left inter_subset_left,subset_union_right,avoid,?_,?_⟩
  · intro c
    rw [c] at h
    refine ⟨h,?_,?_⟩
    · rintro ⟨l,m,d,p,q⟩
      have ij := ds a d
      apply ((B.dual x).2 _).mp p
      apply (B.dual x).1 _ _ _ ((mms_self_dual_local (B.dual x) _).mpr q)
      simp only [disjoint_left,subset_iff,mem_inter,mem_union,mem_sdiff] at away ij ⊢
      grind
    rw [c] at own
    simp only [U,cutPool,subset_iff,mem_inter,mem_sdiff,mem_union] at own ⊢
    grind
  intro c
  rw [c] at h
  exact ⟨h.trans subset_union_left,away.mono_left subset_union_right⟩


variable {M : Finset ι} {f : ι → δ → β} {A : ι → δ → Finset α}

def team (M : Finset ι) (c : ι → Bool) (b : Bool) := M.filter fun x => c x = b
def rest (M : Finset ι) (c : ι → Bool) (b : Bool) :=
  (univ \ M).filter fun x => (!c x) = b
def grants (M : Finset ι) (c : ι → Bool) (A : ι → δ → Finset α) (b : Bool) (t : δ) :=
  (team M c b).biUnion fun x => A x t

structure Scheme (B : Board ι β α) (E : β → τ → Finset α) (a : β) (M : Finset ι)
    (f : ι → δ → β) (A : ι → δ → Finset α) : Prop where
  enough : ∀ b, ∃ T : Finset δ, (rest M B.c b).card < T.card ∧
    ∀ x ∈ M, B.c x = b → ∀ y ∉ M, ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      Disjoint (A x i ∩ B.C y) (A x j)
  core : ∀ x, B.c x = true → strong B E a x → x ∈ M
  sub : ∀ x ∈ M, ∀ t, A x t ⊆ B.C x ∩ B.p (f x t)
  ne : ∀ x ∈ M, ∀ t, f x t ≠ a
  active : ∀ x ∈ M, ∀ t, strong B E (f x t) x ∧ hot (B.W x) (A x t) (B.P x) (E (f x t))
  sep : ∀ x ∈ M, ∀ y ∈ M, B.c x ≠ B.c y → ∀ t u, Disjoint (B.C x ∩ B.p (f x t)) (A y u)

lemma Scheme.menu (p : Scheme B E a M f A) : Menu B a (grants M B.c A) := by
  constructor
  · intro b t
    refine disjoint_left.mpr ?_
    intro z w h
    obtain ⟨x,c,l⟩ := mem_biUnion.mp w
    have m := (mem_filter.mp c).1
    exact disjoint_left.mp (B.sep (p.ne x m t)) (mem_inter.mp (p.sub x m t l)).2 h
  intro b t y
  refine disjoint_left.mpr ?_
  intro z w h
  obtain ⟨x,c,l⟩ := mem_biUnion.mp w
  exact disjoint_left.mp (B.stay _ y) (mem_inter.mp (p.sub x (mem_filter.mp c).1 t l)).2 h

lemma Scheme.outside (p : Scheme B E a M f A) (g : x ∉ M) :
    Disjoint (B.C x) (whole (grants M B.c A) (B.c x)) := by
  refine disjoint_left.mpr ?_
  intro z h w
  obtain ⟨t,_,l⟩ := mem_biUnion.mp w
  obtain ⟨y,c,k⟩ := mem_biUnion.mp l
  obtain ⟨m,n⟩ := mem_filter.mp c
  exact disjoint_left.mp (B.paint x y (fun e => g (e.symm ▸ m)) n.symm)
    h (mem_inter.mp (p.sub _ m t k)).1

lemma Scheme.cross (p : Scheme B E a M f A) (m : x ∈ M) (t u : δ) :
    Disjoint (B.C x ∩ B.p (f x t)) (grants M B.c A (!B.c x) u) := by
  refine disjoint_left.mpr ?_
  intro z h w
  obtain ⟨y,c,k⟩ := mem_biUnion.mp w
  obtain ⟨v,n⟩ := mem_filter.mp c
  exact disjoint_left.mp (p.sep _ m _ v (by rw [n]; simp) t u) h k

lemma Scheme.localSep (p : Scheme B E a M f A) (o : ι) (b : Bool)
    {i j : δ} (h : ∀ x ∈ M, B.c x = b → Disjoint (A x i ∩ B.C o) (A x j)) :
    Disjoint (grants M B.c A b i ∩ B.C o) (grants M B.c A b j) := by
  · have diff := h
    apply disjoint_left.mpr
    intro z w h
    obtain ⟨x,c,l⟩ := mem_biUnion.mp (mem_inter.mp w).1
    obtain ⟨y,d,r⟩ := mem_biUnion.mp h
    obtain ⟨u,v⟩ := mem_filter.mp c
    obtain ⟨g,k⟩ := mem_filter.mp d
    by_cases eq : x = y
    · subst y
      exact disjoint_left.mp (diff x u v) (mem_inter.mpr ⟨l,(mem_inter.mp w).2⟩) r
    exact disjoint_left.mp (B.paint _ _ eq (v.trans k.symm))
      (mem_inter.mp (p.sub x u i l)).1 (mem_inter.mp (p.sub y g j r)).1

lemma Scheme.options (p : Scheme B E a M f A) (d : Pairwise fun i j => Disjoint (E a i) (E a j)) :
    ∃ s : Bool → δ, ∀ x ∉ M, ∀ i j,
      lost B E a x (grants M B.c A) (s (!B.c x)) i →
      lost B E a x (grants M B.c A) (s (!B.c x)) j → i = j := by
  let F := grants M B.c A
  let spoil := fun x t => ∃ i j, i ≠ j ∧ lost B E a x F t i ∧ lost B E a x F t j
  have ex (b) : ∃ t, ∀ x ∈ rest M B.c b, ¬ spoil x t := by
    obtain ⟨T,low,diff⟩ := p.enough b
    have one (x) (m : x ∈ rest M B.c b) (t u)
        (j : t ∈ T ∧ spoil x t) (k : u ∈ T ∧ spoil x u) : t = u := by
      by_contra n
      have no := (mem_sdiff.mp (mem_filter.mp m).1).2
      have h (c : B.c x = true) : ¬ strong B E a x := fun v => no (p.core x c v)
      have sep := p.localSep x (!B.c x) (i:=t) (j:=u)
        (fun y v l => diff y v (l.trans (mem_filter.mp m).2) x no t j.1 u k.1 n)
      obtain ⟨i,j,v,z,w⟩ := j.2
      obtain ⟨l,_,_,r,_⟩ := k.2
      exact v ((loss p.menu d h sep z r).trans (loss p.menu d h sep w r).symm)
    obtain ⟨S,k,r⟩ := leave (rest M B.c b) (fun x t => t ∈ T ∧ spoil x t) one
    obtain ⟨t,m,n⟩ := not_subset.mp (show ¬ T ⊆ S from fun s => (k.trans_lt low).not_ge (card_le_card s))
    exact ⟨t,fun x h v => r t n x h ⟨m,v⟩⟩
  choose s v using ex
  exact ⟨s,fun x n i j l r => Classical.byContradiction fun ne =>
    v _ x (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,n⟩,rfl⟩) ⟨i,j,ne,l,r⟩⟩

lemma contradiction (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (bad : ¬ works B a (E a)) (p : Scheme B E a M f A) : False := by
  obtain ⟨s,u⟩ := p.options (ds a)
  let F := grants M B.c A
  let g (x) := s (B.c x)
  let e (x) := f x (g x)
  let fail (x : ι) (i : τ) := if x ∈ M then
    ¬ hot (B.W x) (B.p (e x) \ E a i) (B.P x) (E (e x))
    else lost B E a x F (s (!B.c x)) i
  have one (x) (_ : x ∈ (univ : Finset ι)) (i j : τ) (l : fail x i) (r : fail x j) : i = j := by
    by_cases m : x ∈ M
    · simp only [fail,if_pos m] at l r
      exact Classical.byContradiction fun n =>
        trimOnce ds (p.active x m (g x)).1 (ds a n) l r
    simp only [fail,if_neg m] at l r
    exact u x m i j l r
  obtain ⟨T,k,h⟩ := leave univ fail one
  have l : T.card < (univ : Finset τ).card := by simp only [card_univ] at k ⊢; omega
  obtain ⟨i,_,n⟩ := not_subset.mp (show ¬ univ ⊆ T from fun s => l.not_ge (card_le_card s))
  apply run (Z:=take F s) (K:=whole F) (i:=i) size ds bad
  intro x
  have v := h i n x (mem_univ _)
  by_cases m : x ∈ M
  · simp only [fail,if_pos m,not_not] at v
    exact doubled ds (p.ne x m (g x)) ((p.sub _ m _).trans inter_subset_right)
      (fun _ z => mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨m,rfl⟩,z⟩)
      (p.cross m _ (s (!B.c x))) (p.menu.stay _ _ _).symm (p.active _ m _).2 v
  simp only [fail,if_neg m] at v
  exact ordinary p.menu (p.outside m) v

end
end MmsParallel

theorem mms_private_parallel_grants {ι β α τ δ : Type} [DecidableEq δ] [Fintype δ]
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
    ∀ (a : β) (M : Finset ι) (f : ι → δ → β) (A : ι → δ → Finset α),
      (∀ b, ((Finset.univ \ M).filter fun x => (!c x) = b).card < Fintype.card δ) →
      (∀ x, c x = true → F a x → x ∈ M) →
      (∀ x ∈ M, ∀ y ∉ M, Pairwise fun t u => Disjoint (A x t ∩ C y) (A x u)) →
      (∀ x ∈ M, ∀ t, A x t ⊆ C x ∩ p (f x t)) →
      (∀ x ∈ M, ∀ t, f x t ≠ a) →
      (∀ x ∈ M, ∀ t, F (f x t) x ∧ active (f x t) x (A x t)) →
      ∃ x ∈ M, ∃ y ∈ M, c x ≠ c y ∧
        ∃ t u, ¬ Disjoint (C x ∩ p (f x t)) (A y u) := by
  intro size dual own apart paint sep stay pq free guest ready ds bad
  let B : MmsPins.Board ι β α :=
    ⟨C,P,W,c,p,fun _ => ∅,Q,Z,dual,own,apart,paint,sep,stay,pq,free,guest,ready⟩
  dsimp only
  intro a M f A enough core diff sub ne active
  by_contra no
  exact MmsParallel.contradiction (B:=B) (M:=M) (f:=f) (A:=A) size ds (bad a)
    ⟨fun b => ⟨Finset.univ,by rw [Finset.card_univ]; exact enough b,
       fun x m _ y n _ _ _ _ z => diff x m y n z⟩,core,sub,ne,active,fun x mx y my n t u =>
      Classical.byContradiction fun g => no ⟨x,mx,y,my,n,t,u,g⟩⟩
