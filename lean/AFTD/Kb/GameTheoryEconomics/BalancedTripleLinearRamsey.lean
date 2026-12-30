import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedTriplePivotDichotomy

/-!
# balanced_triple_linear_ramsey

Topic: fair_division   Node: d9562a625dbc

Provenance: original. Related work: IN-3445, OP-3985, Balanced Fair Division, arXiv:2612.29275 §7. Towards balanced_triple_disjoint_rank_single_bad for four items per owner. Exact matching threshold for the mixed triples in the linear regions of the maximum-matching argument. See linear3445.md and obstruction3445.md. It supplies owner triples that cannot be extended to attacking quartets when each such quartet is contained in a region. Compare arXiv:2101.04701 on matching Ramsey numbers and arXiv:1805.11421 on restricted disjointness colorings.

Let V be a set of 4n elements, where n is a natural number. Let B be a finite family of finite sets in the same universe, any two distinct members having at most one point in common. Every member of B contains at most 2n+1 points of V if and only if the following holds. For every predicate L on finite sets there are n pairwise disjoint triples of V, none contained in a member of B, that either all satisfy L or all fail L.
-/

open Finset Pivot3290
set_option maxHeartbeats 1200000

namespace Linear3445
variable {α : Type} [DecidableEq α] {V e f A W : Finset α} {B : Family α}
  {n : ℕ} {L P : Finset α → Prop}

def linear (B : Family α) : Prop :=
  ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → (X ∩ Y).card ≤ 1

def mixed (B : Family α) (V e : Finset α) : Prop :=
  e ⊆ V ∧ e.card = 3 ∧ ∀ X ∈ B, ¬ e ⊆ X

def stepOK (n : ℕ) (B : Family α) (V e : Finset α) : Prop :=
  ∀ X ∈ B, ((V \ e) ∩ X).card ≤ 2*n+1

def split (A W e : Finset α) : Prop :=
  e ⊆ A ∪ W ∧ e.card = 3 ∧ (e ∩ A).card = 2

def links (P : Finset α → Prop) : Prop :=
  ∀ e, P e → ∀ f, P f → ∀ x ∈ f, x ∉ e → ∃ y ∈ e, y ∉ f ∧ P (insert x (e.erase y))

def sizeP (P : Finset α → Prop) (n : ℕ) : Prop :=
  ∃ M : Family α, M.card = n ∧ apart M ∧ ∀ e ∈ M, P e

lemma extend {e : Finset α} (z : e ≠ ∅) (he : P e) (h : sizeP (fun t => P t ∧ Disjoint t e) n) :
    sizeP P (n+1) := by
  obtain ⟨M,cm,ap,row⟩ := h
  have fresh : e ∉ M := fun h => z ((disjoint_self_iff_empty _).mp (row _ h).2)
  refine ⟨insert e M,by rw [card_insert_of_notMem fresh,cm],?_,?_⟩
  · intro a ha b hb ne
    rcases mem_insert.mp ha with rfl|ma
    · exact (row b ((mem_insert.mp hb).resolve_left ne.symm)).2.symm
    rcases mem_insert.mp hb with rfl|mb
    · exact (row _ ma).2
    exact ap _ ma _ mb ne
  · intro a ha
    rcases mem_insert.mp ha with rfl|h
    · exact he
    exact (row _ h).1

omit [DecidableEq α] in
lemma sizeMono {Q : Finset α → Prop} (h : sizeP P n) (le : ∀ e, P e → Q e) : sizeP Q n := by
  obtain ⟨M,c,a,m⟩ := h
  exact ⟨M,c,a,fun e he => le _ (m e he)⟩

lemma monoColor (hs : ∀ e, P e → e ⊆ V) (ct : ∀ e, P e → e.card = 3)
    (conn : links P)
    (agree : ∀ e, P e → L e → ∀ f, P f → ¬ L f → (e ∪ f).card ≤ 4 → False)
    (e : Finset α) (he : P e) (le : L e) (f : Finset α) (hf : P f) : L f := by
  classical
  let F := V.powerset.filter fun t => P t ∧ L t
  obtain ⟨g,hg,best⟩ := exists_max_image F (fun g => (g ∩ f).card)
    ⟨e,mem_filter.mpr ⟨mem_powerset.mpr (hs _ he),he,le⟩⟩
  obtain ⟨-,pg,lg⟩ := mem_filter.mp hg
  by_cases sub : f ⊆ g
  · exact (eq_of_subset_of_card_le sub (by rw [ct _ pg,ct _ hf])).symm ▸ lg
  obtain ⟨x,xf,xg⟩ := not_subset.mp sub
  obtain ⟨y,yg,yf,p⟩ := conn _ pg _ hf _ xf xg
  let t := insert x (g.erase y)
  have c : (g ∪ t).card ≤ 4 := by
    have a : g ∪ t ⊆ insert x g := union_subset (subset_insert _ _)
      (insert_subset_insert x (erase_subset ..))
    refine (card_le_card a).trans ?_
    rw [card_insert_of_notMem xg,ct _ pg]
  have tl : L t := by
    by_contra bad
    exact agree _ pg lg _ p bad c
  have lose := best t (mem_filter.mpr ⟨mem_powerset.mpr (hs _ p),p,tl⟩)
  apply False.elim
  apply lose.not_gt
  apply card_lt_card
  constructor
  · intro a h
    obtain ⟨ag,af⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr
      ⟨by rintro rfl; exact yf af,ag⟩),af⟩
  · intro sub
    exact xg (mem_inter.mp (sub (mem_inter.mpr ⟨mem_insert_self ..,xf⟩))).1

lemma mixLinks (b : linear B) : links (mixed B V) := by
  classical
  intro e he f hf x xf xe
  obtain ⟨ev,ce,me⟩ := he
  obtain ⟨fv,cf,mf⟩ := hf
  let T (y : α) := insert x (e.erase y)
  have prop (y : α) (ye : y ∈ e) : T y ⊆ V ∧ (T y).card = 3 := by
    exact ⟨insert_subset (fv xf) ((erase_subset ..).trans ev),pmCard ce ye xe⟩
  have miss : ¬ e ⊆ f := by
    intro sub
    have h := eq_of_subset_of_card_le sub (by omega)
    exact xe (h.symm ▸ xf)
  obtain ⟨y,ye,yf⟩ := not_subset.mp miss
  by_contra! bad
  have forced (a) (ae : a ∈ e) (af : a ∉ f) : ∃ X ∈ B, T a ⊆ X := by
    by_contra! none
    exact bad a ae af ⟨(prop _ ae).1,(prop _ ae).2,none⟩
  obtain ⟨Y,hy,sy⟩ := forced y ye yf
  have miss' : ¬ e.erase y ⊆ f := by
    intro sub
    have tf : T y ⊆ f := insert_subset xf sub
    have eq := eq_of_subset_of_card_le tf (by rw [(prop _ ye).2,cf])
    exact mf _ hy (eq ▸ sy)
  obtain ⟨z,ze,zf⟩ := not_subset.mp miss'
  obtain ⟨zy,ze⟩ := mem_erase.mp ze
  obtain ⟨Z,hz,sz⟩ := forced z ze zf
  have eq : Y = Z := by
    by_contra ne
    have both := (card_le_card (show T y ∩ T z ⊆ Y ∩ Z from inter_subset_inter sy sz)).trans
      (b _ hy _ hz ne)
    have cv := card_union_add_card_inter (T y) (T z)
    have u := card_le_card (show T y ∪ T z ⊆ insert x e from
      union_subset (insert_subset_insert x (erase_subset ..)) (insert_subset_insert x (erase_subset ..)))
    rw [card_insert_of_notMem xe] at u
    rw [(prop _ ye).2,(prop _ ze).2] at cv
    omega
  subst Z
  apply me Y hy
  intro a ha
  by_cases ay : a = y
  · exact sz (mem_insert_of_mem (mem_erase.mpr ⟨by rw [ay]; exact zy.symm,ha⟩))
  exact sy (mem_insert_of_mem (mem_erase.mpr ⟨ay,ha⟩))

lemma splitLinks (A W : Finset α) : links (split A W) := by
  intro e he f hf x xf xe
  obtain ⟨eV,ce,ea⟩ := he
  obtain ⟨fV,cf,fa⟩ := hf
  have select : ∃ y ∈ e, y ∉ f ∧ (y ∈ A ↔ x ∈ A) := by
    by_cases xa : x ∈ A
    · have miss : ¬ e ∩ A ⊆ f ∩ A := by
        intro sub
        have eq := eq_of_subset_of_card_le sub (by omega)
        exact xe (mem_inter.mp (eq.symm ▸ (mem_inter.mpr ⟨xf,xa⟩ : x ∈ f ∩ A))).1
      obtain ⟨y,h,m⟩ := not_subset.mp miss
      obtain ⟨ye,ya⟩ := mem_inter.mp h
      exact ⟨y,ye,fun h => m (mem_inter.mpr ⟨h,ya⟩),iff_of_true ya xa⟩
    have miss : ¬ e \ A ⊆ f \ A := by
      intro sub
      have eq := eq_of_subset_of_card_le sub (by
        have := card_sdiff_add_card_inter e A
        have := card_sdiff_add_card_inter f A
        omega)
      exact xe (mem_sdiff.mp (eq.symm ▸ (mem_sdiff.mpr ⟨xf,xa⟩ : x ∈ f \ A))).1
    obtain ⟨y,h,m⟩ := not_subset.mp miss
    obtain ⟨ye,ya⟩ := mem_sdiff.mp h
    exact ⟨y,ye,fun h => m (mem_sdiff.mpr ⟨h,ya⟩),iff_of_false ya xa⟩
  obtain ⟨y,ye,yf,h⟩ := select
  refine ⟨y,ye,yf,insert_subset (fV xf) ((erase_subset ..).trans eV),pmCard ce ye xe,?_⟩
  by_cases xa : x ∈ A
  · have eq : insert x (e.erase y) ∩ A = insert x ((e ∩ A).erase y) := by
      ext u
      simp only [mem_insert,mem_inter,mem_erase]
      grind only
    rw [eq,card_insert_of_notMem (by simp [xe]),card_erase_of_mem (mem_inter.mpr ⟨ye,h.mpr xa⟩),ea]
  · have ya := mt h.mp xa
    have eq : insert x (e.erase y) ∩ A = e ∩ A := by
      ext u
      simp only [mem_insert,mem_inter,mem_erase]
      grind only
    rw [eq,ea]


lemma splitPack (n : ℕ) (a : 2*n ≤ A.card) (w : n ≤ W.card) (dis : Disjoint A W) :
    sizeP (split A W) n := by
  induction n generalizing A W with
  | zero => exact ⟨∅,by simp,by simp [apart],by simp⟩
  | succ n ih =>
    obtain ⟨Y,ya,cy⟩ := exists_subset_card_eq (show 2 ≤ A.card by omega)
    obtain ⟨x,xw⟩ := card_pos.mp (show 0 < W.card by omega)
    have xa := disjoint_right.mp dis xw
    have xy : x ∉ Y := fun h => xa (ya h)
    have sz : (insert x Y).card = 3 := by rw [card_insert_of_notMem xy,cy]
    have sub : insert x Y ⊆ A ∪ W := insert_subset (mem_union_right _ xw) (ya.trans subset_union_left)
    have eq : insert x Y ∩ A = Y := by
      ext y
      simp only [mem_inter,mem_insert]
      exact ⟨fun h => h.1.resolve_left (by rintro rfl; exact xa h.2),
        fun h => ⟨.inr h,ya h⟩⟩
    have step : split A W (insert x Y) := ⟨sub,sz,by rw [eq,cy]⟩
    have prev := ih (A := A \ Y) (W := W.erase x)
      (by rw [card_sdiff_of_subset ya,cy]; omega)
      (by rw [card_erase_of_mem xw]; omega) (dis.mono sdiff_subset (erase_subset ..))
    refine extend (by intro h; rw [h,card_empty] at sz; omega) step (sizeMono prev ?_)
    rintro e ⟨s,c,k⟩
    have clean : Disjoint e (insert x Y) := by
      refine disjoint_left.mpr ?_
      intro y hy
      rw [mem_insert]
      rcases mem_union.mp (s hy) with h|h
      · obtain ⟨ha,no⟩ := mem_sdiff.mp h
        exact not_or.mpr ⟨by rintro rfl; exact xa ha,no⟩
      obtain ⟨ne,m⟩ := mem_erase.mp h
      exact not_or.mpr ⟨ne,fun a => disjoint_right.mp dis m (ya a)⟩
    have eqA : e ∩ A = e ∩ (A \ Y) := by
      ext y
      simp only [mem_inter,mem_sdiff]
      exact ⟨fun h => ⟨h.1,h.2,fun m => disjoint_left.mp clean h.1 (mem_insert_of_mem m)⟩,
        fun h => ⟨h.1,h.2.1⟩⟩
    exact ⟨⟨s.trans (union_subset_union sdiff_subset (erase_subset ..)),c,by rw [eqA,k]⟩,clean⟩

lemma two (b : linear B) (x : A ∈ B) (eV : e ⊆ V) (ce : e.card = 3)
    (ae : (e ∩ A).card = 2) : mixed B V e := by
  refine ⟨eV,ce,?_⟩
  intro Y y s
  by_cases ne : Y = A
  · subst Y
    rw [inter_eq_left.mpr s,ce] at ae
    omega
  have := (card_le_card (inter_subset_inter s (Subset.refl A))).trans (b _ y _ x ne)
  omega

lemma existsMixed (n : ℕ) (b : linear B) (cv : V.card = 4*(n+1))
    (cap : ∀ X ∈ B, (V ∩ X).card ≤ 2*(n+1)+1) : ∃ e, mixed B V e := by
  obtain ⟨e,s,c⟩ := exists_subset_card_eq (show 3 ≤ V.card by omega)
  by_cases m : ∀ X ∈ B, ¬ e ⊆ X
  · exact ⟨e,s,c,m⟩
  push Not at m
  obtain ⟨X,m,sx⟩ := m
  have no : ¬ V ⊆ X := by
    intro h
    have a := cap _ m
    rw [inter_eq_left.mpr h] at a
    omega
  obtain ⟨x,hx,nx⟩ := not_subset.mp no
  obtain ⟨A,a,ca⟩ := exists_subset_card_eq (show 2 ≤ e.card by omega)
  have xa : x ∉ A := fun h => nx (sx (a h))
  refine ⟨_,two b m (insert_subset hx (a.trans s)) (by rw [card_insert_of_notMem xa,ca]) ?_⟩
  have eq : insert x A ∩ X = A := by
    ext u
    simp only [mem_inter,mem_insert]
    exact ⟨fun h => h.1.resolve_left (by rintro rfl; exact nx h.2),
      fun h => ⟨.inr h,sx (a h)⟩⟩
  rw [eq,ca]

lemma keep (m : mixed B V e) {Q : Finset α} (s : e ⊆ Q) (_q : Q ⊆ V)
    (p : sizeP (fun t => mixed B (V \ Q) t ∧ L t) n) (le : L e) :
    sizeP (fun t => mixed B V t ∧ L t) (n+1) := by
  refine extend (e := e) (by intro h; have := m.2.1; simp [h] at this) ⟨m,le⟩ (sizeMono p ?_)
  rintro t ⟨⟨sub,c,h⟩,l⟩
  exact ⟨⟨⟨sub.trans sdiff_subset,c,h⟩,l⟩,(disjoint_sdiff.mono s sub).symm⟩

lemma sizeLeft (V X e : Finset α) (ev : e ⊆ V) :
    ((V \ e) ∩ X).card + (e ∩ X).card = (V ∩ X).card := by
  have h : (V ∩ X) \ (e ∩ X) = (V \ e) ∩ X := by
    ext u
    simp only [mem_inter,mem_sdiff]
    tauto
  rw [← h,card_sdiff_add_card_eq_card (inter_subset_inter ev (Subset.refl X))]


lemma countTwo {X Y : Finset α} (b : linear B) (hx : X ∈ B) (hy : Y ∈ B) (ne : X ≠ Y) :
    (V ∩ X).card + (V ∩ Y).card ≤ V.card + 1 := by
  have h := card_union_add_card_inter (V ∩ X) (V ∩ Y)
  have v := card_le_card (show V ∩ X ∪ V ∩ Y ⊆ V from union_subset inter_subset_left inter_subset_left)
  have c := (card_le_card (inter_subset_inter (inter_subset_right : V ∩ X ⊆ X)
    (inter_subset_right : V ∩ Y ⊆ Y))).trans (b _ hx _ hy ne)
  omega

lemma countThree {X Y Z : Finset α} (b : linear B) (hx : X ∈ B) (hy : Y ∈ B) (hz : Z ∈ B)
    (xy : X ≠ Y) (xz : X ≠ Z) (yz : Y ≠ Z) :
    (V ∩ X).card + (V ∩ Y).card + (V ∩ Z).card ≤ V.card + 3 := by
  have h := card_union_add_card_inter (V ∩ X) (V ∩ Y)
  have k := card_union_add_card_inter (V ∩ X ∪ V ∩ Y) (V ∩ Z)
  have v := card_le_card (show (V ∩ X ∪ V ∩ Y) ∪ V ∩ Z ⊆ V from
    union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left)
  have c := (card_le_card (inter_subset_inter (inter_subset_right : V ∩ X ⊆ X)
    (inter_subset_right : V ∩ Y ⊆ Y))).trans (b _ hx _ hy xy)
  have d := (card_le_card (inter_subset_inter (inter_subset_right : V ∩ X ⊆ X)
    (inter_subset_right : V ∩ Z ⊆ Z))).trans (b _ hx _ hz xz)
  have f := (card_le_card (inter_subset_inter (inter_subset_right : V ∩ Y ⊆ Y)
    (inter_subset_right : V ∩ Z ⊆ Z))).trans (b _ hy _ hz yz)
  rw [union_inter_distrib_right] at k
  have := card_union_le (V ∩ X ∩ (V ∩ Z)) (V ∩ Y ∩ (V ∩ Z))
  omega

lemma largeBlock (n : ℕ) (hn : 0 < n) (b : linear B) (cv : V.card = 4*(n+1))
    (cap : ∀ X ∈ B, (V ∩ X).card ≤ 2*(n+1)+1)
    (big : ∃ X ∈ B, 2*(n+1) ≤ (V ∩ X).card) :
    ∃ (P : Finset α → Prop), links P ∧ sizeP P (n+1) ∧
      ∀ e, P e → mixed B V e ∧ stepOK n B V e := by
  classical
  obtain ⟨X,x,cx⟩ := big
  obtain ⟨A,a,mx⟩ := exists_max_image B (fun Y => (V ∩ Y).card) ⟨X,x⟩
  have large := cx.trans (mx _ x)
  have ca := cap _ a
  have rem : ∃ W ⊆ V \ A, n+1 ≤ W.card ∧
      ∀ Y ∈ B, Y ≠ A → 2*(n+1) ≤ (V ∩ Y).card → W ⊆ Y ∧ (V ∩ Y).card = 2*(n+1) := by
    by_cases other : ∃ Y ∈ B, Y ≠ A ∧ 2*(n+1) ≤ (V ∩ Y).card
    · obtain ⟨Y,y,ne,cy⟩ := other
      have t := countTwo (V := V) b y a ne
      have my := mx _ y
      refine ⟨(V ∩ Y) \ A,sdiff_subset_sdiff inter_subset_left (Subset.refl A),?_,?_⟩
      · have s := card_sdiff_add_card_inter (V ∩ Y) A
        have d := (card_le_card (inter_subset_inter (inter_subset_right : V ∩ Y ⊆ Y)
          (Subset.refl A))).trans (b _ y _ a ne)
        omega
      intro Z z na cz
      have eq : Y = Z := by
        by_contra nz
        have := countThree (V := V) b y a z ne nz na.symm
        omega
      subst Z
      exact ⟨sdiff_subset.trans inter_subset_right,by omega⟩
    refine ⟨V \ A,Subset.refl _,?_,?_⟩
    · have := card_sdiff_add_card_inter V A
      omega
    exact fun Y y ne h => (other ⟨Y,y,ne,h⟩).elim
  obtain ⟨W,s,c,cond⟩ := rem
  have aw : Disjoint (V ∩ A) W := disjoint_sdiff.mono inter_subset_right s
  refine ⟨split (V ∩ A) W,splitLinks _ _,splitPack _ large c aw,?_⟩
  rintro e ⟨sub,ce,ea⟩
  have ev := sub.trans (union_subset inter_subset_left (s.trans sdiff_subset))
  have eq : e ∩ A = e ∩ (V ∩ A) := by
    ext u
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1,ev h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  rw [← eq] at ea
  refine ⟨two b a ev ce ea,?_⟩
  intro Y y
  have sz := sizeLeft V Y e ev
  by_cases ne : Y = A
  · subst Y
    omega
  by_cases cy : 2*(n+1) ≤ (V ∩ Y).card
  · obtain ⟨wy,cy⟩ := cond _ y ne cy
    have left : (e ∩ Y).Nonempty := by
      have miss : ¬ e ⊆ A := by
        intro h
        rw [inter_eq_left.mpr h] at ea
        omega
      obtain ⟨u,ue,ua⟩ := not_subset.mp miss
      exact ⟨u,mem_inter.mpr ⟨ue,wy ((mem_union.mp (sub ue)).resolve_left
        (fun h => ua (mem_inter.mp h).2))⟩⟩
    have := card_pos.mpr left
    omega
  omega


def wins (n : ℕ) (L : Finset α → Prop) (B : Family α) (V : Finset α) :=
  sizeP (fun e => mixed B V e ∧ L e) n ∨ sizeP (fun e => mixed B V e ∧ ¬ L e) n

lemma ramsey (n : ℕ) (b : linear B) (cv : V.card = 4*n)
    (cap : ∀ X ∈ B, (V ∩ X).card ≤ 2*n+1) : wins n L B V := by
  classical
  induction n generalizing V with
  | zero => exact .inl ⟨∅,by simp,by simp [apart],by simp⟩
  | succ n ih =>
    obtain ⟨e,m⟩ := existsMixed n b cv cap
    by_cases z : n = 0
    · subst n
      by_cases h : L e
      · exact .inl ⟨{e},by simp,by simp [apart],by simpa using And.intro m h⟩
      exact .inr ⟨{e},by simp,by simp [apart],by simpa using And.intro m h⟩
    have prep : ∃ (P : Finset α → Prop), links P ∧ sizeP P (n+1) ∧
        ∀ e, P e → mixed B V e ∧ stepOK n B V e := by
      by_cases big : ∃ X ∈ B, 2*(n+1) ≤ (V ∩ X).card
      · exact largeBlock n (by omega) b cv cap big
      have small (U : Finset α) (u : U ⊆ V) (X) (x : X ∈ B) : (U ∩ X).card ≤ 2*n+1 := by
        have h : ¬ 2*(n+1) ≤ (V ∩ X).card := fun h => big ⟨X,x,h⟩
        have := card_le_card (inter_subset_inter u (Subset.refl X))
        omega
      refine ⟨mixed B V,mixLinks b,?_,fun t mt => ⟨mt,small _ sdiff_subset⟩⟩
      obtain ⟨Q,s,q,cq⟩ := exists_subsuperset_card_eq m.1
        (show e.card ≤ 4 by rw [m.2.1]; decide) (by omega)
      have p : sizeP (mixed B (V \ Q)) n := by
        rcases ih (V := V \ Q) (by rw [card_sdiff_of_subset q]; omega) (small _ sdiff_subset)
          with h|h
        · exact sizeMono h fun _ a => a.1
        exact sizeMono h fun _ a => a.1
      refine extend (e := e) (by intro h; have := m.2.1; simp [h] at this) m (sizeMono p ?_)
      rintro t ⟨sub,c,h⟩
      exact ⟨⟨sub.trans sdiff_subset,c,h⟩,(disjoint_sdiff.mono s sub).symm⟩
    obtain ⟨P,conn,pack,ok⟩ := prep
    by_contra deny
    have same (u : Finset α) (a : P u) (la : L u) (v : Finset α) (d : P v)
        (ld : ¬ L v) (c : (u ∪ v).card ≤ 4) : False := by
      obtain ⟨Q,s,q,cq⟩ := exists_subsuperset_card_eq
        (union_subset (ok _ a).1.1 (ok _ d).1.1) c (by omega)
      have uQ := subset_union_left.trans s
      have vQ := subset_union_right.trans s
      have small (X) (x : X ∈ B) : ((V \ Q) ∩ X).card ≤ 2*n+1 :=
        (card_le_card (inter_subset_inter (sdiff_subset_sdiff (Subset.refl V) uQ)
          (Subset.refl X))).trans ((ok _ a).2 _ x)
      rcases ih (V := V \ Q) (by rw [card_sdiff_of_subset q]; omega) small with h|h
      · exact deny (.inl (keep (ok _ a).1 uQ q h la))
      exact deny (.inr (keep (ok _ d).1 vQ q h ld))
    apply deny
    by_cases high : ∃ t, P t ∧ L t
    · obtain ⟨t,p,l⟩ := high
      refine .inl (sizeMono pack ?_)
      intro f h
      exact ⟨(ok _ h).1,monoColor (fun _ z => (ok _ z).1.1)
        (fun _ z => (ok _ z).1.2.1) conn same t p l f h⟩
    exact .inr (sizeMono pack fun e h => ⟨(ok _ h).1,fun l => high ⟨e,h,l⟩⟩)

end Linear3445


namespace Linear3445
variable {α : Type} [DecidableEq α]

lemma hits {M : Family α} (d : apart M) (X : Finset α) (h : ∀ e ∈ M, (e ∩ X).Nonempty) :
    M.card ≤ X.card := by
  have sub : M.biUnion (fun e => e ∩ X) ⊆ X := biUnion_subset.mpr fun _ _ => inter_subset_right
  have c := card_le_card sub
  rw [card_biUnion (fun e he f hf ne => (d e he f hf ne).mono inter_subset_left inter_subset_left)] at c
  have a : ∑ _e ∈ M, 1 ≤ ∑ e ∈ M, (e ∩ X).card :=
    sum_le_sum fun e he => card_pos.mpr (h _ he)
  simpa using a.trans c

end Linear3445

theorem balanced_triple_linear_ramsey {α : Type} [DecidableEq α]
    (n : ℕ) (V : Finset α) (cv : V.card = 4*n)
    (B : Finset (Finset α))
    (linear : ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → (X ∩ Y).card ≤ 1) :
    (∀ X ∈ B, (V ∩ X).card ≤ 2*n+1) ↔
    ∀ L : Finset α → Prop, ∃ M : Finset (Finset α), M.card = n ∧
      (∀ e ∈ M, e ⊆ V ∧ e.card = 3 ∧ ∀ X ∈ B, ¬ e ⊆ X) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
      ((∀ e ∈ M, L e) ∨ (∀ e ∈ M, ¬ L e)) := by
  constructor
  · intro cap L
    rcases Linear3445.ramsey (L := L) n linear cv cap with
      ⟨M,c,a,r⟩|⟨M,c,a,r⟩
    · exact ⟨M,c,fun e he => (r _ he).1,a,.inl fun e he => (r _ he).2⟩
    exact ⟨M,c,fun e he => (r _ he).1,a,.inr fun e he => (r _ he).2⟩
  intro all X hx
  by_contra! large
  have cnt := Finset.card_sdiff_add_card_inter V X
  obtain ⟨A,s,a⟩ := Finset.exists_subset_card_eq (min_le_right (n-1) (V \ X).card)
  obtain ⟨M,c,row,d,col⟩ := all (fun e => (e ∩ A).Nonempty)
  rcases col with h|h
  · have := Linear3445.hits d A h
    omega
  have b := Linear3445.hits d ((V \ X) \ A) (by
    intro e he
    obtain ⟨y,m,ny⟩ := Finset.not_subset.mp ((row _ he).2.2 _ hx)
    exact ⟨y,Finset.mem_inter.mpr ⟨m,Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨(row _ he).1 m,ny⟩,fun q => h e he ⟨y,Finset.mem_inter.mpr ⟨m,q⟩⟩⟩⟩⟩)
  rw [Finset.card_sdiff_of_subset s] at b
  omega
