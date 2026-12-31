import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxPriorityCompressedTour
import AFTD.Kb.GameTheoryEconomics.EfxPriorityClosedWalk
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.EfxPriorityDoubleInsertion
import AFTD.Kb.GameTheoryEconomics.EfxRainbowForcedOrder
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation

/-!
# efx_priority_same_donor

Topic: fair_division   Node: 6eab95773bab

Provenance: helper lemma. OP-7, IN-3640. Partial EFX via a fixed priority bundle. Compare arXiv:2102.10654, Sections 4 and 5.

Under the priority optimum assumptions with at least two designated spares and n equal to their number plus two, two transfers from ordinary donors to the priority agent with distinct spare labels must come from the same donor.
-/

-- No open simple segment using distinct labels can contain two passages through v.
set_option maxHeartbeats 2500000
namespace EfxPriorityPool
open Finset EfxReach EfxRainbow
variable {n m : ℕ} (u : Fin n → Fin m → ℝ) (X : Table n m) (v : Fin n)
def order (G : Bag m) (p : ℕ → Fin n) : Prop :=
  tour (others v) p ∧
    ∀ i : ℕ, ∀ g ∈ G, ∀ y ∈ others v, edge u X v (p i) g y ↔ y = p (i+1)

lemma order_move {G p} (ord : order u X v G p) (d : ℕ) :
    order u X v G (fun i => p (d+i)) := by
  refine ⟨shift ord.1 d,fun i g hg y hy => ?_⟩
  simpa only [Nat.add_assoc] using ord.2 (d+i) g hg y hy

lemma two_via (B : Best u X v) {G p} (ord : order u X v G p)
    (ss : G ⊆ spare X) (size : (others v).card = G.card + 1)
    (pos : 2 ≤ G.card) {g t} (hg : g ∈ G) (ht : t ∈ G) (ne : t ≠ g)
    (a : via u X v (insert g (X (p 0))) (p 1))
    {d} (dl : 0 < d) (du : d < G.card)
    (b : via u X v (insert t (X (p d))) (p (d+1))) : False := by
  let l := d+2
  have mem (i) := tour_mem ord.1 (by omega) i
  have sp : seqOn (others v) p l := by simpa using segment ord.1 0 (show l ≤ (others v).card by unfold l;omega)
  obtain ⟨lab,sl,first,last⟩ := labels (by omega : 2 ≤ G.card) (show d+1 ≤ G.card by omega) hg ht ne 0 d
  let D := fun i => insert (lab i) (X (p i))
  have clean : 0 < l := by unfold l;omega
  let q := fun i => if i = l then p 0 else p i
  have qi (i) (h : i < l) : q i = p i := if_neg h.ne
  have sq : seqOn (others v) q l :=
    ⟨fun i hi => by rw [qi _ hi];exact mem i,
     fun i hi j hj e => sp.2 i hi j hj (by rwa [qi _ hi,qi _ hj] at e)⟩
  have sub (i) (hi : i < d+1) : D i ⊆ fromBefore X q i := by
    unfold D
    rw [← qi i (by unfold l;omega)]
    exact aug_source X (ss (sl.1 _ hi))
  have dis : separateAt D (d+1) := fun i hi j hj ij => augmented_dis u X B.hx
    (fun e => ij (sp.2 i (by unfold l;omega) j (by unfold l;omega) e))
    (fun e => ij (sl.2 _ hi _ hj e)) (ss (sl.1 _ hi)) (ss (sl.1 _ hj))
  let mark (i : ℕ) := i=0 ∨ i=d
  have go (i) (hi : i < d+1) : run u X v q l D i (mark i) := by
    unfold run
    rw [qi (i+1) (by unfold l;omega)]
    have nv : ∀ j, j < l → q j ≠ v := fun j hj => (mem_erase.mp (sq.1 _ hj)).1
    by_cases h : mark i
    · refine Or.inr ⟨nv,?_⟩
      rcases h with rfl|rfl
      · unfold D;rw [first (by omega)];exact a
      unfold D;rw [last (by omega) (by omega)];exact b
    have step := (ord.2 i _ (sl.1 i hi) _ (mem (i+1))).mpr rfl
    rcases step with direct|via
    · exact Or.inl ⟨direct,h⟩
    exact Or.inr ⟨nv,via⟩
  have h := drive u X v B sq clean (steps:=d+1) sub dis mark go (d+1) le_rfl
    (fun i hi => Or.inr (by unfold l;omega))
  exact h.2.2.1 d (by omega) 0 dl (Or.inr rfl) (Or.inl rfl)
end EfxPriorityPool
-- Close a shorter cycle using the unused part of an earlier seat.
set_option maxHeartbeats 2500000
namespace EfxPriorityPool
open Finset EfxReach EfxRainbow
variable {n m : ℕ} (u : Fin n → Fin m → ℝ) (X : Table n m) (v : Fin n)

def ride (V : Finset (Fin n)) (D : Bag m) (j : Fin n) : Prop :=
  (∃ T ⊆ D, gets u X j T) ∨ (v ∉ V ∧ via u X v D j)

lemma ride_run {V : Finset (Fin n)} {p : ℕ → Fin n} {l} (sp : seqOn V p l)
    {D : ℕ → Bag m} {i} (a : ride u X v V (D i) (p (i+1))) : run u X v p l D i False := by
  rcases a with h|⟨out,h⟩
  · exact Or.inl ⟨h,not_false⟩
  exact Or.inr ⟨fun j hj eq => out (eq ▸ sp.1 j hj),h⟩

lemma shortcut (B : Best u X v) {l} {p : ℕ → Fin n} {V}
    (sp : seqOn V p (l+1)) (D : ℕ → Bag m)
    (sub : ∀ i, i < l → D i ⊆ X (p i) ∪ spare X)
    (dis : separateAt D l)
    (go : ∀ i, i < l → ride u X v V (D i) (p (i+1)))
    {L : Bag m} (stocked : L ⊆ fromBefore X p l)
    (free : ∀ i, i < l → Disjoint (D i) L)
    (last : ride u X v V L (p 0)) : False := by
  let q := fun i => if i = l+1 then p 0 else p i
  have qi (i) (h : i ≤ l) : q i = p i := if_neg (by omega)
  have sq : seqOn V q (l+1) :=
    ⟨fun i hi => by rw [qi _ (by omega)];exact sp.1 _ hi,
     fun i hi j hj e => sp.2 i hi j hj (by rwa [qi _ (by omega),qi _ (by omega)] at e)⟩
  have endq : q (l+1) = p 0 := if_pos rfl
  let C := fun i => if i = l then L else D i
  have ci (i) (h : i < l) : C i = D i := if_neg h.ne
  have cl : C l = L := if_pos rfl
  apply efx_priority_closed_walk u X v B (by omega) sq (by rw [endq,qi 0 (by omega)]) (D:=C)
  · intro i hi
    by_cases il : i = l
    · subst i;rw [cl]
      have eq : fromBefore X p l = fromBefore X q l := by
        unfold fromBefore
        congr 1
        exact biUnion_congr rfl fun j hj => by rw [qi _ (Nat.le_of_lt_succ (mem_range.mp hj))]
      rw [← eq];exact stocked
    rw [ci _ (by omega)]
    intro x hx
    rcases mem_union.mp (sub i (by omega) hx) with h|h
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),by rw [qi _ (by omega)];exact h⟩)
    exact mem_union_left _ h
  · intro i hi j hj ne
    by_cases il : i = l
    · subst i;rw [cl,ci _ (by omega)];exact (free _ (by omega)).symm
    by_cases jl : j = l
    · subst j;rw [cl,ci _ (by omega)];exact free _ (by omega)
    rw [ci _ (by omega),ci _ (by omega)]
    exact dis i (by omega) j (by omega) ne
  intro i hi
  apply ride_run u X v sq
  by_cases il : i = l
  · subst i;rw [cl,endq];exact last
  rw [ci _ (by omega),qi _ (by omega)];exact go _ (by omega)

lemma subset_dis (hx : pass u X) {i j} (ij : i ≠ j)
    {A} (ha : A ⊆ X i ∪ spare X) : Disjoint A (X j) := by
  apply disjoint_left.mpr
  intro x ax jx
  rcases mem_union.mp (ha ax) with ix|sx
  · exact disjoint_left.mp (hx.1 _ _ ij) ix jx
  exact (mem_filter.mp sx).2 j jx

lemma shortcut_mix (B : Best u X v) {l} {p : ℕ → Fin n} {V}
    (sp : seqOn V p (l+1)) (D : ℕ → Bag m)
    (sub : ∀ i, i < l → D i ⊆ X (p i) ∪ spare X)
    (dis : separateAt D l)
    (go : ∀ i, i < l → ride u X v V (D i) (p (i+1)))
    {t} (tl : t < l) {L : Bag m} (ls : L ⊆ X (p t)) (free : Disjoint (D t) L)
    (last : ∃ M ⊆ X (p l) ∪ L, gets u X (p 0) M) : False := by
  apply shortcut u X v B sp D sub dis go (L:=X (p l) ∪ L) _ _ (Or.inl last)
  · apply union_subset
    · exact fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨l,mem_range.mpr (by omega),h⟩)
    exact fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨t,mem_range.mpr (by omega),ls h⟩)
  intro i hi
  apply disjoint_union_right.mpr
  refine ⟨subset_dis u X B.hx (fun eq => by have := sp.2 i (by omega) l (by omega) eq;omega)
    (sub i hi),?_⟩
  by_cases it : i = t
  · subst i;exact free
  exact Disjoint.mono_right ls (subset_dis u X B.hx
    (fun eq => it (sp.2 i (by omega) t (by omega) eq)) (sub i hi))
end EfxPriorityPool
-- A free edge would already close the tour. Passages at distinct labels share one donor.
set_option maxHeartbeats 2500000
namespace EfxPriorityPool
open Finset EfxReach EfxRainbow
variable {n m : ℕ} (u : Fin n → Fin m → ℝ) (X : Table n m) (v : Fin n)
structure Env (G : Bag m) : Prop where
  best : Best u X v
  ss : G ⊆ spare X
  size : n = G.card + 2
  pos : 2 ≤ G.card
variable {u X v} {G : Bag m}
lemma Env.count (H : Env u X v G) : (others v).card = G.card + 1 := by
  have := H.size
  simp only [others,card_erase_of_mem (mem_univ v),card_univ,Fintype.card_fin];omega
lemma Env.pick (H : Env u X v G) (i) (hi : i ∈ others v) :
    ∃ p : ℕ → Fin n, p 0 = i ∧ order u X v G p :=
  efx_priority_compressed_tour u X v H.best G H.ss H.size (by have := H.pos;omega) i hi
lemma Env.diff (H : Env u X v G) {g} (hg : g ∈ G) : ∃ t ∈ G, t ≠ g := by
  have := H.pos
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (G.erase g).card by rw [card_erase_of_mem hg];omega)
  exact ⟨t,(mem_erase.mp ht).2,(mem_erase.mp ht).1⟩
lemma Env.some (H : Env u X v G) : ∃ t, t ∈ G := card_pos.mp (by have := H.pos;omega)
lemma Env.mem (H : Env u X v G) {p} (ord : order u X v G p) (i) :
    p i ∈ others v := tour_mem ord.1 (by rw [H.count];omega) i
lemma Env.nv (H : Env u X v G) {p} (ord : order u X v G p) (i) :
    p i ≠ v := (mem_erase.mp (H.mem ord i)).1
lemma Env.noFree (H : Env u X v G) {i} (hi : i ∈ others v) {j} (hj : j ∈ others v)
    (free : action u X v (X i) j) : False := by
  obtain ⟨p,rfl,ord⟩ := H.pick i hi
  have size := H.count
  have pos := H.pos
  obtain ⟨g,hg⟩ := H.some
  obtain ⟨t,ht,ne⟩ := H.diff hg
  obtain ⟨a,sa,_⟩ := labels (by omega : 2 ≤ G.card) (le_refl _) hg ht ne 0 0
  have eq : j = p 1 := by
    apply (ord.2 0 g hg j hj).mp
    rcases free with ⟨T,sub,ok⟩|⟨A,asub,ag,C,cs,ac,cg⟩
    · exact Or.inl ⟨T,sub.trans (subset_insert _ _),ok⟩
    exact Or.inr ⟨A,asub.trans (subset_insert _ _),ag,C,cs.trans
      (union_subset_union (Subset.refl _) (subset_insert _ _)),ac,cg⟩
  subst j
  let q := fun i => p (1+i)
  have sp : seqOn (others v) q (G.card+1) := segment ord.1 1 size.ge
  have endq : q G.card = p 0 := by
    unfold q;rw [add_comm,← size];simpa using ord.1.2.1 0
  let D := fun i => insert (a i) (X (q i))
  have subs (i) (il : i < G.card) : D i ⊆ X (q i) ∪ spare X :=
    insert_subset (mem_union_right _ (H.ss (sa.1 _ il))) subset_union_left
  have dis : separateAt D G.card := fun i hi j hj neq => augmented_dis u X H.best.hx
    (fun e => neq (sp.2 i (by omega) j (by omega) e)) (fun e => neq (sa.2 i hi j hj e))
    (H.ss (sa.1 _ hi)) (H.ss (sa.1 _ hj))
  have ride_of (A) (y) (e : action u X v A y) : ride u X v (others v) A y :=
    e.imp_right fun h => ⟨notMem_erase _ _,h⟩
  have go (i) (il : i < G.card) : ride u X v (others v) (D i) (q (i+1)) := by
    apply ride_of
    exact (ord.2 (1+i) _ (sa.1 i il) _ (H.mem ord _)).mpr (congrArg p (by omega))
  refine shortcut u X v H.best sp D subs dis go (L:=X (q G.card)) ?_ ?_ ?_
  · exact fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨G.card,mem_range.mpr (by omega),h⟩)
  · intro i il
    exact subset_dis u X H.best.hx (fun e => il.ne (sp.2 i (by omega) G.card (by omega) e)) (subs i il)
  rw [endq];exact ride_of _ _ free

end EfxPriorityPool
open Finset EfxReach EfxRainbow EfxPriorityPool
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

theorem efx_priority_same_donor {n m : ℕ} {u : Fin n → Fin m → ℝ} {X : Table n m} {v : Fin n} {G : Bag m}
    (H : Env u X v G) {i} (hi : i ∈ others v) {j} (hj : j ∈ others v)
    {g t} (hg : g ∈ G) (ht : t ∈ G) (ne : t ≠ g)
    (first : sends u X i g v) (last : sends u X j t v) : i = j := by
  by_contra neq
  obtain ⟨p,rfl,ord⟩ := H.pick i hi
  obtain ⟨d,dl,rfl⟩ := ord.1.2.2 _ hj
  obtain ⟨b,bm,bv⟩ := vip_edge u X v H.best (mem_erase.mp hi).1 (H.ss hg) first
  obtain ⟨c,cm,cv⟩ := vip_edge u X v H.best (mem_erase.mp hj).1 (H.ss ht) last
  have be := (ord.2 0 g hg b bm).mp (Or.inr bv)
  have ce := (ord.2 d t ht c cm).mp (Or.inr cv)
  subst b;subst c
  have size := H.count
  have pos := H.pos
  have dz : 0 < d := Nat.pos_of_ne_zero (by rintro rfl;exact neq rfl)
  by_cases h : d < G.card
  · exact two_via u X v H.best ord H.ss size pos hg ht ne bv dz h cv
  have eq : d+1 = (others v).card := by omega
  have f : via u X v (insert g (X (p (d+1)))) (p (d+(1+1))) := by
    rw [← add_assoc,eq,add_comm (others v).card 1,ord.1.2.1]
    simpa only [show p (others v).card = p 0 by simpa using ord.1.2.1 0] using bv
  exact two_via u X v H.best (order_move u X v ord d) H.ss size pos ht hg ne.symm cv
    (d:=1) (by omega) (by omega) f
