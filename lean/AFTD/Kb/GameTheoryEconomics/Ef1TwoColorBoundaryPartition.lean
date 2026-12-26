import AFTD.Prelude

/-!
# ef1_two_color_boundary_partition

Topic: fair_division   Node: 846390da648e

Provenance: helper lemma. OP-4560, arbitrary valuations and the identical-valuation question in Section 6 of https://hexagonmath.org/2612.03439v2. The two-color partition argument starts by pairing singletons on opposite sides of the empty value.

Let m,n be natural numbers and color all subsets of Fin m by two Boolean colors, with at most n singleton sets of each color. There exists a family D of at most n pairwise disjoint subsets of Fin m with union all of Fin m and a single color b such that every X in D has color b and contains an element whose removal leaves the empty set or changes the color to one different from b.
-/

namespace Ef1Boundary
open Finset
variable {m : ℕ}
abbrev Items (m : ℕ) := Finset (Fin m)
abbrev Family (m : ℕ) := Finset (Items m)
def Sep (D : Family m) : Prop := ∀ X ∈ D, ∀ Y ∈ D, X ≠ Y → Disjoint X Y

def Edge (c : Items m → Bool) (b : Bool) (X : Items m) : Prop :=
  c X = b ∧ ∃ x ∈ X, X.erase x = ∅ ∨ c (X.erase x) ≠ b

def Cover (c : Items m → Bool) (b : Bool) (U : Items m) (k : ℕ) : Prop :=
  ∃ D : Family m, Sep D ∧ D.biUnion id = U ∧ D.card ≤ k ∧ ∀ X ∈ D, Edge c b X

def Atom (c : Items m → Bool) (X : Items m) : Prop :=
  (∃ x, X = {x}) ∨ (∃ x y, X = {x,y} ∧ c {x} ≠ c {y})

variable {c : Items m → Bool} {b : Bool} {D E : Family m} {U V : Items m} {k l : ℕ}

theorem sepSub (hd : Sep D) (he : E ⊆ D) : Sep E :=
  fun X hx Y hy => hd X (he hx) Y (he hy)

theorem sepUnion (hd : Sep D) (he : Sep E)
    (h : Disjoint (D.biUnion id) (E.biUnion id)) : Sep (D ∪ E) := by
  intro X hx Y hy hne
  have sep (A : Items m) (ha : A ∈ D) (B : Items m) (hb : B ∈ E) : Disjoint A B :=
    (disjoint_biUnion_right _ _ _).mp ((disjoint_biUnion_left _ _ _).mp h A ha) B hb
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact hd X hx Y hy hne
  · exact sep X hx Y hy
  · exact (sep Y hy X hx).symm
  · exact he X hx Y hy hne

theorem combine (h : Disjoint U V) (hu : Cover c b U k) (hv : Cover c b V l) :
    Cover c b (U ∪ V) (k+l) := by
  obtain ⟨D,hd,rfl,hk,hD⟩ := hu
  obtain ⟨E,he,rfl,hl,hE⟩ := hv
  refine ⟨D ∪ E,sepUnion hd he h,union_biUnion, (card_union_le _ _).trans (Nat.add_le_add hk hl),?_⟩
  intro X hx
  exact (mem_union.mp hx).elim (hD X) (hE X)

theorem one (h : Edge c b U) (hk : 1 ≤ k) : Cover c b U k := by
  refine ⟨{U},?_,by simp,by simpa,?_⟩
  · simp [Sep]
  · simpa

theorem singleton (c : Items m → Bool) (x : Fin m) : Edge c (c {x}) {x} :=
  ⟨rfl,x,by simp,Or.inl (by simp)⟩

theorem atomEdge (h : Atom c U) : Edge c (c U) U := by
  rcases h with ⟨x,rfl⟩|⟨x,y,rfl,hxy⟩
  · exact singleton c x
  have hn : x ≠ y := by rintro rfl; exact hxy rfl
  refine ⟨rfl,?_⟩
  by_cases e : c {x} = c {x,y}
  · exact ⟨x,by simp,Or.inr (by simpa [hn,← e] using hxy.symm)⟩
  exact ⟨y,by simp,Or.inr (by rw [erase_insert_of_ne hn]; simpa using e)⟩

theorem sepErase (hd : Sep D) {X : Items m} (hx : X ∈ D) :
    Disjoint X ((D.erase X).biUnion id) := by
  rw [disjoint_biUnion_right]
  exact fun Y hy => hd X hx Y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm

theorem unionErase {X : Items m} (hx : X ∈ D) :
    X ∪ (D.erase X).biUnion id = D.biUnion id := by
  simpa only [biUnion_insert,id_eq] using
    congrArg (fun E : Family m => E.biUnion id) (insert_erase hx)

theorem eraseRest (x : Fin m) (h : x ∉ V) : (insert x V).erase x = V := by simp [h]

theorem peel (hk : 2 ≤ k) (h : ¬ Cover c (c U) U k) {x y : Fin m}
    (hxy : x ≠ y) (hx : x ∉ V) (hy : y ∉ V) (e : U = insert x (insert y V))
    (hc : c {x} = c U) : c V = c U := by
  have he : U.erase x = insert y V := by rw [e,eraseRest]; simp [hx,hxy]
  have eq : c (insert y V) = c U := by
    by_contra hh
    exact h (one ⟨rfl,x,by rw [e]; simp,Or.inr (by rwa [he])⟩ (by omega))
  by_contra hh
  apply h
  have h1 : Cover c (c U) {x} 1 := one (hc ▸ singleton c x) (by omega)
  have h2 : Cover c (c U) (insert y V) (k-1) :=
    one ⟨eq,y,by simp,Or.inr (by rwa [eraseRest y hy])⟩ (by omega)
  have hh' := combine (by simp [hx,hxy]) h1 h2
  rw [singleton_union,← e,show 1+(k-1) = k by omega] at hh'
  exact hh'

theorem unchanged (hk : 2 ≤ k) (h : ¬ Cover c (c U) U k) (ha : Atom c V)
    {W : Items m} (hd : Disjoint V W) (e : V ∪ W = U) : c W = c U := by
  rcases ha with ⟨x,rfl⟩|⟨x,y,rfl,hxy⟩
  · have hx : x ∉ W := disjoint_left.mp hd (by simp)
    rw [singleton_union] at e
    by_contra h'
    apply h
    exact one ⟨rfl,x,by rw [← e]; simp,Or.inr (by
      rw [← e,eraseRest x hx,e]; exact h')⟩ (by omega)
  have hn : x ≠ y := by rintro rfl; exact hxy rfl
  have hx : x ∉ W := disjoint_left.mp hd (by simp)
  have hy : y ∉ W := disjoint_left.mp hd (by simp)
  rw [insert_union,singleton_union] at e
  by_cases eh : c {x} = c U
  · exact peel hk h hn hx hy e.symm eh
  have ey : c {y} = c U := by
    cases ex : c {x} <;> cases ey : c {y} <;> cases eu : c U <;> simp_all
  rw [insert_comm] at e
  exact peel hk h hn.symm hy hx e.symm ey

theorem mergeAtoms (hd : Sep D) (ha : ∀ X ∈ D, Atom c X) (hc : ∀ X ∈ D, c X = b) :
    Cover c b (D.biUnion id) D.card := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases h : D = ∅
    · subst D
      exact ⟨∅,by simp [Sep],rfl,le_rfl,by simp⟩
    obtain ⟨X,hx⟩ := nonempty_iff_ne_empty.mpr h
    have hi := ih _ (erase_ssubset hx) (sepSub hd (erase_subset _ _))
      (fun Y hy => ha Y (mem_of_mem_erase hy)) (fun Y hy => hc Y (mem_of_mem_erase hy))
    have ho : Cover c b X 1 := one (by rw [← hc X hx]; exact atomEdge (ha X hx)) (by omega)
    have hm := combine (sepErase hd hx) ho hi
    rw [unionErase hx,card_erase_of_mem hx,show 1+(D.card-1)=D.card by
      have := card_pos.mpr ⟨X,hx⟩; omega] at hm
    exact hm

theorem own (hd : Sep D) (ha : ∀ X ∈ D, Atom c X)
    (hunique : ∀ E ⊆ D, E.Nonempty → ¬ (∀ b, Cover c b (E.biUnion id) E.card)) :
    Cover c (c (D.biUnion id)) (D.biUnion id) D.card := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases h : D.card ≤ 1
    · by_cases h' : D = ∅
      · subst D
        exact ⟨∅,by simp [Sep],rfl,le_rfl,by simp⟩
      have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr h')
      obtain ⟨X,rfl⟩ := card_eq_one.mp (show D.card = 1 by omega)
      have he := atomEdge (ha X (by simp))
      simpa using one he (k:=1) le_rfl
    by_contra hno
    have smaller (X : Items m) (hx : X ∈ D) :
        Cover c (c (D.biUnion id)) ((D.erase X).biUnion id) (D.erase X).card := by
      have hi := ih _ (erase_ssubset hx) (sepSub hd (erase_subset _ _))
        (fun Y hy => ha Y (mem_of_mem_erase hy))
        (fun E he => hunique E (he.trans (erase_subset _ _)))
      rw [unchanged (by omega) hno (ha X hx) (sepErase hd hx) (unionErase hx)] at hi
      exact hi
    have opp (X : Items m) (hx : X ∈ D) : c X ≠ c (D.biUnion id) := by
      intro e
      have ho : Cover c (c (D.biUnion id)) X 1 :=
        one (by rw [← e]; exact atomEdge (ha X hx)) le_rfl
      have hm := combine (sepErase hd hx) ho (smaller X hx)
      rw [unionErase hx,card_erase_of_mem hx,show 1+(D.card-1)=D.card by omega] at hm
      exact hno hm
    obtain ⟨X,hx⟩ := card_pos.mp (show 0 < D.card by omega)
    refine hunique (D.erase X) (erase_subset _ _) (card_pos.mp (by
      rw [card_erase_of_mem hx]; omega)) (fun b => ?_)
    by_cases hb : b = c (D.biUnion id)
    · rw [hb]; exact smaller X hx
    apply mergeAtoms (sepSub hd (erase_subset _ _)) (fun Y hy => ha Y (mem_of_mem_erase hy))
    intro Y hy
    have hne := opp Y (mem_of_mem_erase hy)
    cases e : c (D.biUnion id) <;> cases f : c Y <;> cases b <;> simp_all

theorem uniform (hd : Sep D) (ha : ∀ X ∈ D, Atom c X) :
    ∃ b, Cover c b (D.biUnion id) D.card := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases h : ∀ E ⊆ D, E.Nonempty → ¬ (∀ b, Cover c b (E.biUnion id) E.card)
    · exact ⟨_,own hd ha h⟩
    push Not at h
    obtain ⟨E,he,hne,hu⟩ := h
    obtain ⟨X,hx⟩ := hne
    have hs : D \ E ⊂ D :=
      ⟨sdiff_subset,fun hg => (mem_sdiff.mp (hg (he hx))).2 hx⟩
    obtain ⟨b,hb⟩ := ih _ hs (sepSub hd sdiff_subset) (fun Y hy => ha Y (mem_sdiff.mp hy).1)
    have hh : Disjoint (E.biUnion id) ((D \ E).biUnion id) := by
      rw [disjoint_biUnion_left]
      intro Y hy
      rw [disjoint_biUnion_right]
      intro Z hz
      exact hd Y (he hy) Z (mem_sdiff.mp hz).1 (by
        intro e; exact (mem_sdiff.mp hz).2 (e ▸ hy))
    have hm := combine hh (hu b) hb
    rw [← union_biUnion,union_sdiff_of_subset he,card_sdiff_of_subset he,
        Nat.add_sub_of_le (card_le_card he)] at hm
    exact ⟨b,hm⟩
end Ef1Boundary

namespace Ef1Boundary
open Finset
variable {m n : ℕ}

theorem slots (c : Items m → Bool)
    (hc : ∀ b, (univ.filter (fun x : Fin m => c {x} = b)).card ≤ n) :
    ∃ D : Family m, Sep D ∧ D.biUnion id = univ ∧ D.card ≤ n ∧
      ∀ X ∈ D, Atom c X := by
  let S (b : Bool) := univ.filter (fun x : Fin m => c {x} = b)
  have he (b : Bool) : Nonempty (↥(S b) ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, Fintype.card_fin]; exact hc b)
  let e (b : Bool) := Classical.choice (he b)
  let f (x : Fin m) := e (c {x}) ⟨x, by simp [S]⟩
  have inj (x y : Fin m) (h : f x = f y) (h' : c {x} = c {y}) : x = y := by
    have eq (b : Bool) (z : Fin m) (hz : c {z} = b) :
        f z = e b ⟨z,by simp [S,hz]⟩ := by subst b; rfl
    rw [eq _ x h',eq _ y rfl] at h
    exact congrArg Subtype.val ((e _).injective h)
  let X (i : Fin n) := univ.filter (fun z => f z = i)
  let D := (univ.image X).erase ∅
  have sub (Y : Items m) (hy : Y ∈ D) : ∃ i, Y = X i := by
    obtain ⟨i,_,hi⟩ := mem_image.mp (mem_of_mem_erase hy)
    exact ⟨i,hi.symm⟩
  have hx (i : Fin n) (x : Fin m) : x ∈ X i ↔ f x = i := by simp [X]
  refine ⟨D,?_,?_,?_,?_⟩
  · intro U hu V hv hne
    obtain ⟨i,rfl⟩ := sub U hu
    obtain ⟨j,rfl⟩ := sub V hv
    exact disjoint_left.mpr fun x hxi hxj => hne
      (congrArg X (((hx i x).mp hxi).symm.trans ((hx j x).mp hxj)))
  · exact eq_univ_of_forall fun x => mem_biUnion.mpr ⟨X (f x),
      mem_erase.mpr ⟨nonempty_iff_ne_empty.mp ⟨x,(hx _ _).mpr rfl⟩,
        mem_image.mpr ⟨f x,mem_univ _,rfl⟩⟩,(hx _ _).mpr rfl⟩
  · exact (card_le_card (erase_subset _ _)).trans (card_image_le.trans (by simp))
  intro U hu
  obtain ⟨i,rfl⟩ := sub U hu
  obtain ⟨x,hx'⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp hu).1
  have hsame (a : Fin m) (ha : a ∈ X i) (b : Fin m) (hb : b ∈ X i)
      (heq : c {a} = c {b}) : a = b :=
    inj _ _ (((hx i a).mp ha).trans ((hx i b).mp hb).symm) heq
  by_cases h : ∀ y ∈ X i, y = x
  · exact Or.inl ⟨x,by ext y; rw [mem_singleton]; exact ⟨h y,fun e => e.symm ▸ hx'⟩⟩
  push Not at h
  obtain ⟨y,hy,hyx⟩ := h
  have hne : c {x} ≠ c {y} := fun e => hyx (hsame x hx' y hy e).symm
  refine Or.inr ⟨x,y,?_,hne⟩
  ext z
  rw [mem_insert,mem_singleton]
  constructor
  · intro hz
    have ez : c {z} = c {x} ∨ c {z} = c {y} := by
      revert hne
      cases c {z} <;> cases c {x} <;> cases c {y} <;> decide
    exact ez.imp (hsame z hz x hx') (hsame z hz y hy)
  rintro (rfl|rfl) <;> assumption

end Ef1Boundary

open Finset

theorem ef1_two_color_boundary_partition {m n : ℕ} (c : Finset (Fin m) → Bool)
    (hc : ∀ b, (Finset.univ.filter (fun x : Fin m => c {x} = b)).card ≤ n) :
    ∃ D : Finset (Finset (Fin m)), D.card ≤ n ∧ D.biUnion id = Finset.univ ∧
      (∀ X ∈ D, ∀ Y ∈ D, X ≠ Y → Disjoint X Y) ∧
      ∃ b, ∀ X ∈ D, c X = b ∧ ∃ x ∈ X, X.erase x = ∅ ∨ c (X.erase x) ≠ b := by
  obtain ⟨F,hs,hu,hc',ha⟩ := Ef1Boundary.slots c hc
  obtain ⟨b,D,hd,he,hk,h⟩ := Ef1Boundary.uniform hs ha
  exact ⟨D,hk.trans hc',he.trans hu,hd,b,h⟩
