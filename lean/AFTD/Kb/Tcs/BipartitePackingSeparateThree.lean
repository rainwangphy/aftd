import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteHexagonHalfWidth
import AFTD.Kb.Tcs.BipartiteFreeHexagonSlide
import AFTD.Kb.Tcs.BipartiteSixLinkRepairOfTwelveCells
import AFTD.Kb.Tcs.BipartiteTilingOfOverlappingExtensions
import AFTD.Kb.Tcs.BipartiteMobileHexagonThreeRows

/-!
# bipartite_packing_separate_three

Topic: graphs   Node: 45c135d33a15

Provenance: original. Related work: OP-3897, arXiv:2612.27174 section 6. Original argument in state/campaigns/brualdi_shen_eulerian_bipartite_four_cycles_trident.md, session 6.

In any m by n Boolean matrix A, let S be a finite set of three row indices, e a member of S, and Q any finite set of column indices. Omit exactly the cells of (S minus {e}) times Q. Given an alternating rectangle packing L of this remaining board (Fits A S e Q L), there is a packing G reachable from L by additions and one-cell replacements (Grow A S e Q L G), with Fits A S e Q G and at least as many tiles as L. For every choice of Boolean g, rows a,b,x and columns p,q,y forming a free directed hexagon (Six A G g a b x p q y), IF all six of its cells are admissible, THEN at most one of a,b,x belongs to S. Explicitly, admissibility requires every (i,t) on Ring a b x p q y to satisfy Admissible S e Q i t, meaning t is outside Q or i is outside S or i equals e. The conclusion is the negation of Crowd S a b x. No condition is imposed on a hexagon using an omitted cell.
-/

namespace LinkSquare.Paving.Trident
open DistantSwitch Finset LinkSquare.Paving.Slide LinkSquare.Paving.Stride
variable {m n : ℕ} {A : Fin m → Fin n → Bool} {a b x h : Fin m} {p q y v : Fin n}
  {L G : Layout m n} {T : Pane m n} {g : Bool} {S : Finset (Fin m)}
  {U : Fin m → Fin n → Prop}

variable {F : Layout m n}
def Admissible (S : Finset (Fin m)) (e : Fin m) (Q : Finset (Fin n)) (i : Fin m) (u : Fin n) :=
  u ∉ Q ∨ i ∉ S ∨ i = e

def Fits (A : Fin m → Fin n → Bool) (S : Finset (Fin m)) (e : Fin m)
    (Q : Finset (Fin n)) (L : Layout m n) :=
  Lawful A L ∧ ∀ T ∈ L, ∀ i u, Appears T i u → Admissible S e Q i u

def Build (A : Fin m → Fin n → Bool) (S : Finset (Fin m)) (e : Fin m)
    (Q : Finset (Fin n)) (L G : Layout m n) :=
  Fits A S e Q G ∧ L.card ≤ G.card ∧
  ∃ i j u v, FreeSite L i v ∧ FreeSite L j v ∧ FreeSite L j u ∧
    ((FreeSite L i u ∧ G = insert (i,j,u,v) L) ∨
     ∃ T ∈ L, Appears T i u ∧ G = insert (i,j,u,v) (L.erase T))

abbrev Grow (A : Fin m → Fin n → Bool) (S : Finset (Fin m)) (e : Fin m)
    (Q : Finset (Fin n)) := Relation.ReflTransGen (Build A S e Q)

variable {e : Fin m} {Q : Finset (Fin n)}

lemma Frame.fits (f : Frame A U L g a b x p q y)
    (use : ∀ i t, U i t → Admissible S e Q i t) : Fits A S e Q L :=
  ⟨f.law,fun B l i t h => use _ _ ((f.cover i t).mpr (.inr ⟨B,l,h⟩))⟩

lemma to_grow (use : ∀ i t, U i t → Admissible S e Q i t)
    (r : Travel A U L G) : Grow A S e Q L G := by
  induction r with
  | refl => exact .refl
  | @tail J K _ st ih =>
    obtain ⟨g,a,b,x,p,q,y,f,u,T,l,d,rfl⟩ := st
    obtain ⟨h,v,alt,hp,xv,hv⟩ := open_tile f.law l d
    have z := f.pivot u l d alt hp xv hv
    have w := f.six
    apply ih.tail
    refine ⟨z.fits use,?_,x,b,p,q,w.fxq,w.fbq,w.fbp,.inr ⟨_,l,d,rfl⟩⟩
    have no : (x,b,p,q) ∉ J.erase T :=
      fun k => w.fbp _ (mem_of_mem_erase k) ⟨.inr rfl,.inl rfl⟩
    rw [card_insert_of_notMem no,card_erase_add_one l]

lemma fill (f : Frame A U L g a b x p q y)
    (use : ∀ i t, U i t → Admissible S e Q i t)
    (gap : FreeSite L x p) (ok : Admissible S e Q x p)
    (u : A x p = g) :
    Build A S e Q L (insert (x,b,p,q) L) := by
  have w := f.six
  have al : Alt A x b p q := by
    rw [DistantSwitch.Alt,u,w.bp,w.xq,w.bq]
    simp
  refine ⟨⟨new_law f.law al gap w.fxq w.fbp w.fbq,?_⟩,card_le_card (subset_insert _ _),
    x,b,p,q,w.fxq,w.fbq,w.fbp,.inl ⟨gap,rfl⟩⟩
  intro B l i t ap
  rcases mem_insert.mp l with rfl|lb
  · rcases ap with ⟨rfl|rfl,rfl|rfl⟩
    · exact ok
    · exact use _ _ ((f.cover _ _).mpr (.inl (.inr (.inl ⟨rfl,.inr rfl⟩))))
    · exact use _ _ ((f.cover _ _).mpr (.inl (.inl ⟨rfl,.inr rfl⟩)))
    · exact use _ _ ((f.cover _ _).mpr (.inl (.inr (.inl ⟨rfl,.inl rfl⟩))))
  · exact (f.fits use).2 _ lb _ _ ap

lemma grow_size (ok : Fits A S e Q L) (r : Grow A S e Q L G) :
    Fits A S e Q G ∧ L.card ≤ G.card := by
  induction r with
  | refl => exact ⟨ok,le_rfl⟩
  | tail _ z ih => exact ⟨z.1,ih.2.trans z.2.1⟩

open scoped Classical in
noncomputable def Mass (S : Finset (Fin m)) (L : Layout m n) :=
  (Finset.univ.filter (fun z : Fin m × Fin n => z.1 ∈ S ∧ FreeSite L z.1 z.2)).card

open scoped Classical in
lemma mass_formula (f : Frame A U L g a b x p q y) (S : Finset (Fin m)) :
    Mass S L =
      (Finset.univ.filter (fun z : Fin m × Fin n => z.1 ∈ S ∧ ¬ U z.1 z.2)).card +
      ((if a ∈ S then 2 else 0) + (if b ∈ S then 2 else 0) +
        (if x ∈ S then 2 else 0)) := by
  classical
  obtain ⟨ab,bx,ax,pq,qy,py⟩ := f.ne
  let outside := Finset.univ.filter (fun z : Fin m × Fin n => z.1 ∈ S ∧ ¬ U z.1 z.2)
  let wing (r : Fin m) (k l : Fin n) : Finset (Fin m × Fin n) :=
    if r ∈ S then {(r,k),(r,l)} else ∅
  have mem (r i : Fin m) (k l t : Fin n) :
      (i,t) ∈ wing r k l ↔ i ∈ S ∧ i = r ∧ (t = k ∨ t = l) := by
    by_cases h : r ∈ S <;> simp [wing,h] <;> grind only
  have size (r : Fin m) (k l : Fin n) (ne : k ≠ l) :
      (wing r k l).card = if r ∈ S then 2 else 0 := by
    by_cases h : r ∈ S <;> simp [wing,h,Finset.card_insert_of_notMem,ne]
  let R := (wing a p y ∪ wing b p q) ∪ wing x q y
  have memR (i : Fin m) (t : Fin n) :
      (i,t) ∈ R ↔ i ∈ S ∧ LinkSquare.Paving.Trident.Ring a b x p q y i t := by
    simp only [R,Finset.mem_union,mem,LinkSquare.Paving.Trident.Ring]
    grind only
  have d1 : Disjoint (wing a p y) (wing b p q) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,t⟩ h k
    exact ab (((mem _ _ _ _ _).mp h).2.1.symm.trans ((mem _ _ _ _ _).mp k).2.1)
  have d2 : Disjoint (wing a p y ∪ wing b p q) (wing x q y) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,t⟩ h k
    simp only [Finset.mem_union,mem] at h k
    grind only
  have d3 : Disjoint outside R := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,t⟩ h k
    exact (Finset.mem_filter.mp h).2.2 ((f.cover i t).mpr (.inl ((memR i t).mp k).2))
  have splitM : (Finset.univ.filter (fun z : Fin m × Fin n =>
      z.1 ∈ S ∧ FreeSite L z.1 z.2)) = outside ∪ R := by
    ext ⟨i,t⟩
    simp only [outside,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,memR]
    constructor
    · rintro ⟨si,h⟩
      by_cases hit : U i t
      · right
        refine ⟨si,?_⟩
        rcases (f.cover i t).mp hit with r|⟨B,l,e⟩
        · exact r
        · exact (h B l e).elim
      · exact .inl ⟨si,hit⟩
    · rintro (⟨si,h⟩|⟨si,h⟩)
      · exact ⟨si,fun B l e => h ((f.cover i t).mpr (.inr ⟨B,l,e⟩))⟩
      · refine ⟨si,?_⟩
        rcases h with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩
        · exact f.six.fap
        · exact f.six.fbp
        · exact f.six.fbq
        · exact f.six.fxq
        · exact f.six.fxy
        · exact f.six.fay
  unfold Mass
  rw [splitM,Finset.card_union_of_disjoint d3]
  unfold R
  rw [Finset.card_union_of_disjoint d2,Finset.card_union_of_disjoint d1,
    size _ _ _ py,size _ _ _ pq,size _ _ _ qy]

lemma mass_drop (f : Frame A U F g a b x p q y) {g' : Bool}
    {i j k : Fin m} {u v w : Fin n} (z : Frame A U G g' i j k u v w)
    (cc : Crowd S a b x) (nc : ¬ Crowd S i j k) : Mass S G < Mass S F := by
  have hi : 4 ≤ (if a ∈ S then 2 else 0) + (if b ∈ S then 2 else 0) +
      (if x ∈ S then 2 else 0) := by
    unfold Crowd at cc
    split_ifs <;> first | decide | tauto
  have lo : (if i ∈ S then 2 else 0) + (if j ∈ S then 2 else 0) +
      (if k ∈ S then 2 else 0) ≤ 2 := by
    unfold Crowd at nc
    split_ifs <;> first | decide | tauto
  rw [mass_formula z S,mass_formula f S]
  omega


lemma after_fill (f : Frame A U F g a b x p q y) {g' : Bool}
    {i j k : Fin m} {u v w : Fin n} (z : Frame A U G g' i j k u v w)
    (cc : Crowd S a b x) :
    Mass S (insert (k,j,u,v) G) < Mass S F := by
  classical
  let out := univ.filter (fun z : Fin m × Fin n => z.1 ∈ S ∧ ¬ U z.1 z.2)
  let rest : Finset (Fin m × Fin n) := {(i,u),(i,w),(k,w)}
  have sub : (univ.filter (fun z : Fin m × Fin n =>
      z.1 ∈ S ∧ FreeSite (insert (k,j,u,v) G) z.1 z.2)) ⊆ out ∪ rest := by
    rintro ⟨l,t⟩ h
    obtain ⟨_,sl,free⟩ := mem_filter.mp h
    have no : ¬ Appears (k,j,u,v) l t := free _ (mem_insert_self _ _)
    have fg : FreeSite G l t := keep_free free (subset_insert _ _)
    by_cases hit : U l t
    · apply mem_union.mpr
      right
      rcases (z.cover l t).mp hit with r|⟨B,lb,ap⟩
      · simp only [rest,mem_insert,mem_singleton,Prod.mk.injEq]
        unfold LinkSquare.Paving.Trident.Ring at r
        simp only [Appears] at no
        grind only
      · exact (fg _ lb ap).elim
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,sl,hit⟩))
  have ls : Mass S (insert (k,j,u,v) G) ≤ out.card + rest.card :=
    (card_le_card sub).trans (card_union_le _ _)
  have sz : rest.card ≤ 3 := by
    unfold rest
    have h1 := card_insert_le (i,u) ({(i,w),(k,w)} : Finset (Fin m × Fin n))
    have h2 := card_insert_le (i,w) ({(k,w)} : Finset (Fin m × Fin n))
    rw [card_singleton] at h2
    omega
  rw [mass_formula f]
  unfold out at ls
  unfold Crowd at cc
  split_ifs <;> first | omega | grind only

lemma improve (s : S.card = 3) (se : e ∈ S)
    (f : Frame A U L g a b x p q y)
    (use : ∀ i t, U i t → Admissible S e Q i t)
    (cc : Crowd S a b x) :
    ∃ G, Grow A S e Q L G ∧ Mass S G < Mass S L := by
  obtain ⟨G,r,g',i,j,k,u,v,w,z,out⟩ := bipartite_mobile_hexagon_three_rows s se f
  have gr := to_grow use r
  rcases out with nc|⟨gap,nt⟩
  · exact ⟨G,gr,mass_drop f z cc nc⟩
  have ok : Admissible S e Q k u := by
    unfold Admissible
    by_contra! h
    apply nt
    refine ⟨h.2.1,fun l sl ul => ?_⟩
    exact ((use _ _ ul).resolve_left (not_not.mpr h.1)).resolve_left (not_not.mpr sl)
  by_cases sign : A k u = g'
  · exact ⟨_,gr.tail (fill z use gap ok sign),after_fill f z cc⟩
  · exact ⟨_,gr.tail (fill z.flip use gap ok (Bool.eq_not_iff.mpr sign)),after_fill f z.flip cc⟩

end LinkSquare.Paving.Trident

open LinkSquare.Paving LinkSquare.Paving.Trident LinkSquare.Paving.Slide Finset in
/-- Choose three rows in a Boolean matrix and omit any common set of columns on two of them. From any packing of the remaining board by alternating rectangles, additions and one-cell replacements reach another packing of at least the same size in which each free directed hexagon lying entirely on the remaining board meets at most one of the three rows. -/
theorem bipartite_packing_separate_three {m n : ℕ} {A : Fin m → Fin n → Bool}
    {S : Finset (Fin m)} {e : Fin m} {Q : Finset (Fin n)} {L : Layout m n}
    (s : S.card = 3) (se : e ∈ S) (ok : Fits A S e Q L) :
    ∃ G, Grow A S e Q L G ∧ Fits A S e Q G ∧ L.card ≤ G.card ∧
      ∀ g a b x p q y, Six A G g a b x p q y →
        (∀ i t, LinkSquare.Paving.Trident.Ring a b x p q y i t → Admissible S e Q i t) →
        ¬ Crowd S a b x := by
  classical
  let all := univ.filter (Grow A S e Q L)
  have ne : all.Nonempty := ⟨L,mem_filter.mpr ⟨mem_univ _,.refl⟩⟩
  obtain ⟨G,mg,lo⟩ := exists_min_image all (Mass S) ne
  have r := (mem_filter.mp mg).2
  have ⟨law,sz⟩ := grow_size ok r
  refine ⟨G,r,law,sz,?_⟩
  intro g a b x p q y hx avail crowded
  let U (i : Fin m) (t : Fin n) :=
    LinkSquare.Paving.Trident.Ring a b x p q y i t ∨ ∃ T ∈ G, Appears T i t
  have f : Frame A U G g a b x p q y := ⟨law.1,hx,fun _ _ => Iff.rfl⟩
  have use : ∀ i t, U i t → Admissible S e Q i t := by
    rintro i t (h|⟨T,l,ap⟩)
    · exact avail _ _ h
    · exact law.2 _ l _ _ ap
  obtain ⟨J,z,drop⟩ := improve s se f use crowded
  exact drop.not_ge (lo J (mem_filter.mpr ⟨mem_univ _,r.trans z⟩))
