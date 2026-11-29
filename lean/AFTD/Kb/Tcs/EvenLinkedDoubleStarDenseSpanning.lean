import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStar

/-!
# even_linked_double_star_dense_spanning

Topic: combinatorics   Node: bd5bca86b5bc

Provenance: helper lemma. https://arxiv.org/abs/2611.19632; structural lemma for OP-1853.

In a host graph take a set C of exactly 2p+n+m vertices, p≥2, such that every vertex of C misses at most p−2 edges to other vertices of C. Each ordered pair of distinct members of C can be the first and last centers of a spanning copy of the linked double star of path order 2p and arms n,m.
-/

open SimpleGraph Classical
open scoped BigOperators

private def ds1310_dense_spanning_rev {N : ℕ} (l r : ℕ) (hr : r < N) (i : Fin N) : Fin N :=
  if h : l < i.val ∧ i.val ≤ r then ⟨l+r+1-i.val,by omega⟩ else i

private theorem ds1310_dense_spanning_rev_val {N l r : ℕ} (hr : r < N) (i : Fin N) :
    (ds1310_dense_spanning_rev l r hr i).val = if l < i.val ∧ i.val ≤ r then l+r+1-i.val else i.val := by
  dsimp [ds1310_dense_spanning_rev]; split <;> rfl

private def ds1310_dense_spanning_rev_equiv {N : ℕ} (l r : ℕ) (hr : r < N) : Fin N ≃ Fin N where
  toFun := ds1310_dense_spanning_rev l r hr
  invFun := ds1310_dense_spanning_rev l r hr
  left_inv i := by apply Fin.ext; simp only [ds1310_dense_spanning_rev_val]; split_ifs <;> omega
  right_inv i := by apply Fin.ext; simp only [ds1310_dense_spanning_rev_val]; split_ifs <;> omega

private theorem ds1310_dense_spanning_uncross {V : Type*} {N : ℕ} (P : Fin N ≃ V) (R : V → V → Prop)
    (hs : Symmetric R) (l r : ℕ) (hl : l < r) (hr : r+1 < N)
    (hold : ∀ i j : Fin N, i.val+1=j.val → i.val ≠ l → i.val ≠ r → R (P i) (P j))
    (h1 : R (P ⟨l,by omega⟩) (P ⟨r,by omega⟩))
    (h2 : R (P ⟨l+1,by omega⟩) (P ⟨r+1,by omega⟩)) :
    ∃ Q : Fin N ≃ V, (∀ i : Fin N, i.val=0 ∨ i.val+1=N → Q i=P i) ∧
      ∀ i j : Fin N, i.val+1=j.val → R (Q i) (Q j) := by
  let f := ds1310_dense_spanning_rev_equiv l r (by omega : r < N)
  have hval (i : Fin N) : (f i).val = if l < i.val ∧ i.val ≤ r then l+r+1-i.val else i.val :=
    ds1310_dense_spanning_rev_val (by omega) i
  refine ⟨f.trans P,?_,?_⟩
  · intro i hi
    change P (f i)=P i
    congr 1; apply Fin.ext; rw [hval]; split <;> omega
  · intro i j hij
    change R (P (f i)) (P (f j))
    by_cases he : i.val=l
    · have hi : f i = ⟨l,by omega⟩ := Fin.ext (by rw [hval]; dsimp; split <;> omega)
      have hj : f j = ⟨r,by omega⟩ := Fin.ext (by rw [hval]; dsimp; split <;> omega)
      rw [hi,hj]; exact h1
    by_cases hf : i.val=r
    · have hi : f i = ⟨l+1,by omega⟩ := Fin.ext (by rw [hval]; dsimp; split <;> omega)
      have hj : f j = ⟨r+1,by omega⟩ := Fin.ext (by rw [hval]; dsimp; split <;> omega)
      rw [hi,hj]; exact h2
    by_cases hin : l < i.val ∧ i.val < r
    · apply hs; apply hold
      all_goals simp only [hval]; split_ifs <;> omega
    · apply hold
      all_goals simp only [hval]; split_ifs <;> omega

private theorem ds1310_dense_spanning_initial_order {V : Type*} [Fintype V] {N : ℕ} (hN : Fintype.card V=N)
    (a b : Fin N) (hab : a ≠ b) (x y : V) (hxy : x ≠ y) :
    ∃ P : Fin N ≃ V, P a=x ∧ P b=y := by
  classical
  let e := (Fintype.equivFinOfCardEq hN).symm
  let Q := e.trans (Equiv.swap (e a) x)
  have ha : Q a=x := by simp [Q]
  have hne : x ≠ Q b := fun h => hab (Q.injective (ha.trans h))
  refine ⟨Q.trans (Equiv.swap (Q b) y),?_,by simp⟩
  simpa only [Equiv.trans_apply,ha] using Equiv.swap_apply_of_ne_of_ne hne hxy

private theorem ds1310_dense_spanning_dense_reconnect {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (p : ℕ) (hp : 2 ≤ p) (hMiss : ∀ v, (Finset.univ.filter (Gᶜ.Adj v)).card ≤ p-2)
    (P : Fin (2*p) ≃ V) (i : Fin (2*p-1)) :
    ∃ j : Fin (2*p-1), G.Adj (P ⟨i.val,by omega⟩) (P ⟨j.val,by omega⟩) ∧
      G.Adj (P ⟨i.val+1,by omega⟩) (P ⟨j.val+1,by omega⟩) := by
  classical
  let e (δ : ℕ) (hδ : δ ≤ 1) : Fin (2*p-1) ↪ V :=
    ⟨fun j => P ⟨j.val+δ,by omega⟩,fun _ _ h => Fin.ext (by have hh := congrArg Fin.val (P.injective h); dsimp at hh; omega)⟩
  let bad (δ) (hδ : δ ≤ 1) := Finset.univ.filter (fun j => ¬G.Adj (e δ hδ i) (e δ hδ j))
  have bound (δ) (hδ : δ ≤ 1) : (bad δ hδ).card ≤ p-1 := by
    let x := e δ hδ i
    let S := Finset.univ.filter (Gᶜ.Adj x)
    have hsub : (bad δ hδ).map (e δ hδ) ⊆ insert x S := by
      intro v hv; obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hv
      by_cases h : e δ hδ j=x
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm h,(Finset.mem_filter.mp hj).2⟩))
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_map] at h1
    have h2 := Finset.card_insert_le x S
    have h3 : S.card ≤ p-2 := hMiss x
    omega
  let B := bad 0 (by decide) ∪ bad 1 (by decide)
  have hB : B.card < (Finset.univ : Finset (Fin (2*p-1))).card := by
    have h := Finset.card_union_le (bad 0 (by decide)) (bad 1 (by decide))
    have h0 := bound 0 (by decide); have h1 := bound 1 (by decide)
    simp only [Finset.card_univ,Fintype.card_fin]; dsimp only [B]; omega
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hB
  have h0 : j ∉ bad 0 (by decide) := fun h => hj (Finset.mem_union_left _ h)
  have h1 : j ∉ bad 1 (by decide) := fun h => hj (Finset.mem_union_right _ h)
  simp only [bad,Finset.mem_filter,Finset.mem_univ,true_and,not_not] at h0 h1
  exact ⟨j,by simpa [e] using h0,h1⟩

private theorem ds1310_dense_spanning_dense_hamilton {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (p : ℕ) (hp : 2 ≤ p) (hN : Fintype.card V=2*p)
    (hMiss : ∀ v, (Finset.univ.filter (Gᶜ.Adj v)).card ≤ p-2)
    (x y : V) (hxy : x ≠ y) :
    ∃ P : Fin (2*p) ≃ V, P ⟨0,by omega⟩=x ∧ P ⟨2*p-1,by omega⟩=y ∧
      ∀ i j : Fin (2*p), i.val+1=j.val → G.Adj (P i) (P j) := by
  classical
  let a : Fin (2*p) := ⟨0,by omega⟩
  let b : Fin (2*p) := ⟨2*p-1,by omega⟩
  let ok (F : Finset (V×V)) (u v : V) := G.Adj u v ∨ ((u,v) ∉ F ∧ (v,u) ∉ F)
  have build (F : Finset (V×V)) : ∃ P : Fin (2*p) ≃ V, P a=x ∧ P b=y ∧
      ∀ i j : Fin (2*p), i.val+1=j.val → ok F (P i) (P j) := by
    induction F using Finset.induction_on with
    | empty =>
      obtain ⟨P,hP,hQ⟩ := ds1310_dense_spanning_initial_order hN a b (by intro he; have := congrArg Fin.val he; dsimp [a,b] at this; omega) x y hxy
      exact ⟨P,hP,hQ,by simp [ok]⟩
    | @insert z F hz ih =>
      obtain ⟨P,hPa,hPb,hpath⟩ := ih
      let R := ok (insert z F)
      have rs : Symmetric R := by
        intro u v h
        exact h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
      by_cases allok : ∀ i j : Fin (2*p), i.val+1=j.val → R (P i) (P j)
      · exact ⟨P,hPa,hPb,allok⟩
      push Not at allok
      obtain ⟨u,v,huv,hu⟩ := allok
      have noedge : ¬G.Adj (P u) (P v) := fun h => hu (Or.inl h)
      have zid : z=(P u,P v) ∨ z=(P v,P u) := by
        by_contra! h
        obtain h'|h' := hpath u v huv
        · exact noedge h'
        · apply hu; right; simp only [Finset.mem_insert,not_or]
          exact ⟨⟨Ne.symm h.1,h'.1⟩,⟨Ne.symm h.2,h'.2⟩⟩
      have old (i j : Fin (2*p)) (hij : i.val+1=j.val) (hi : i.val ≠ u.val) : R (P i) (P j) := by
        obtain hg|hf := hpath i j hij
        · exact Or.inl hg
        right; simp only [Finset.mem_insert,not_or]
        have hne1 : (P i,P j) ≠ z := by
          rcases zid with h|h <;> rw [h] <;> intro he
          all_goals have h1 := congrArg Fin.val (P.injective (Prod.mk.inj he).1)
          all_goals have h2 := congrArg Fin.val (P.injective (Prod.mk.inj he).2)
          all_goals omega
        have hne2 : (P j,P i) ≠ z := by
          rcases zid with h|h <;> rw [h] <;> intro he
          all_goals have h1 := congrArg Fin.val (P.injective (Prod.mk.inj he).1)
          all_goals have h2 := congrArg Fin.val (P.injective (Prod.mk.inj he).2)
          all_goals omega
        exact ⟨⟨hne1,hf.1⟩,⟨hne2,hf.2⟩⟩
      obtain ⟨j,ha,hb⟩ := ds1310_dense_spanning_dense_reconnect G p hp hMiss P ⟨u.val,by omega⟩
      have hj : j.val ≠ u.val := by
        intro h
        have he : (⟨j.val,by omega⟩ : Fin (2*p))=u := Fin.ext h
        rw [he] at ha; exact ha.ne rfl
      have get : ∃ Q : Fin (2*p) ≃ V, (∀ i : Fin (2*p), i.val=0 ∨ i.val+1=2*p → Q i=P i) ∧
          ∀ i j : Fin (2*p), i.val+1=j.val → R (Q i) (Q j) := by
        by_cases h : u.val < j.val
        · exact ds1310_dense_spanning_uncross P R rs u.val j.val h (by omega) (fun i j he hi _ => old i j he hi) (Or.inl ha) (Or.inl hb)
        · exact ds1310_dense_spanning_uncross P R rs j.val u.val (by omega) (by omega) (fun i j he _ hi => old i j he hi) (Or.inl ha.symm) (Or.inl hb.symm)
      obtain ⟨Q,hQ,hq⟩ := get
      exact ⟨Q,(hQ a (Or.inl rfl)).trans hPa,(hQ b (Or.inr (by dsimp [b]; omega))).trans hPb,hq⟩
  obtain ⟨P,hx,hy,hp'⟩ := build Finset.univ
  exact ⟨P,hx,hy,fun i j h => by simpa [ok] using hp' i j h⟩

private theorem ds1310_dense_spanning_dense_leaf_bank {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (p n m : ℕ) (hp : 2 ≤ p) (C : Finset V) (hC : C.card=2*p+n+m)
    (hMiss : ∀ v ∈ C, (C.filter (Gᶜ.Adj v)).card ≤ p-2)
    (x y : V) (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    ∃ L R : Finset V, L ⊆ C ∧ R ⊆ C ∧ Disjoint L R ∧ L.card=n ∧ R.card=m ∧
      x ∉ L ∧ x ∉ R ∧ y ∉ L ∧ y ∉ R ∧ (∀ l ∈ L, G.Adj x l) ∧ (∀ r ∈ R, G.Adj y r) := by
  classical
  let S := (C.erase x).erase y
  have hy' : y ∈ C.erase x := Finset.mem_erase.mpr ⟨hxy.symm,hy⟩
  have hc : S.card+2=C.card := by
    have h1 := Finset.card_erase_add_one hx
    have h2 := Finset.card_erase_add_one hy'
    dsimp [S]; omega
  have hSC : S ⊆ C := Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hnS (v) (hv : v ∈ S) : v ≠ x ∧ v ≠ y :=
    ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1,(Finset.mem_erase.mp hv).1⟩
  have pool (z : V) (hz : z=x ∨ z=y) : n+m ≤ (S.filter (G.Adj z)).card := by
    have hzC : z ∈ C := hz.elim (fun h => h ▸ hx) (fun h => h ▸ hy)
    have sub : S \ (C.filter (Gᶜ.Adj z)) ⊆ S.filter (G.Adj z) := by
      intro v hv
      obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp hv
      refine Finset.mem_filter.mpr ⟨hs,?_⟩
      by_contra h
      have hne : z ≠ v := hz.elim (fun he => he ▸ (hnS v hs).1.symm) (fun he => he ▸ (hnS v hs).2.symm)
      exact hn (Finset.mem_filter.mpr ⟨hSC hs,hne,h⟩)
    have hh := Finset.card_le_card sub
    have hb := Finset.le_card_sdiff (C.filter (Gᶜ.Adj z)) S
    have hm := hMiss z hzC; omega
  obtain ⟨L,hL,hl⟩ := Finset.exists_subset_card_eq (le_trans (by omega : n ≤ n+m) (pool x (Or.inl rfl)))
  have hr : m ≤ ((S.filter (G.Adj y)) \ L).card := by
    have h := Finset.le_card_sdiff L (S.filter (G.Adj y))
    have h' := pool y (Or.inr rfl); omega
  obtain ⟨R,hR,hr'⟩ := Finset.exists_subset_card_eq hr
  have hLS : L ⊆ S := hL.trans (Finset.filter_subset _ _)
  have hRS : R ⊆ S := hR.trans (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
  exact ⟨L,R,hLS.trans hSC,hRS.trans hSC,Finset.disjoint_left.mpr (fun _ hl hr => (Finset.mem_sdiff.mp (hR hr)).2 hl),
    hl,hr',fun h => (hnS _ (hLS h)).1 rfl,fun h => (hnS _ (hRS h)).1 rfl,
    fun h => (hnS _ (hLS h)).2 rfl,fun h => (hnS _ (hRS h)).2 rfl,
    fun _ h => (Finset.mem_filter.mp (hL h)).2,fun _ h => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hR h)).1).2⟩

private def ds1310_dense_spanning_exact_copy {V : Type*} {G : SimpleGraph V} {p n m : ℕ}
    (path : Fin (2*p) → V) (left : Fin n → V) (right : Fin m → V)
    (hinj : Function.Injective (Sum.elim path (Sum.elim left right)))
    (hp : ∀ i j : Fin (2*p), i.val+1=j.val → G.Adj (path i) (path j))
    (hl : ∀ i : Fin (2*p), i.val=0 → ∀ l, G.Adj (path i) (left l))
    (hr : ∀ i : Fin (2*p), i.val+1=2*p → ∀ l, G.Adj (path i) (right l)) :
    (even_linked_double_star p n m).Copy G := by
  let f := Sum.elim path (Sum.elim left right)
  refine ⟨⟨f,?_⟩,hinj⟩
  intro x y h
  rcases h.2 with h | h <;>
    rcases h with ⟨i,j,rfl,rfl,h|h⟩ | ⟨i,j,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ | ⟨i,j,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  all_goals dsimp [f]
  all_goals first
    | exact hp _ _ (by assumption)
    | exact (hp _ _ (by assumption)).symm
    | exact hl _ (by assumption) _
    | exact (hl _ (by assumption) _).symm
    | exact hr _ (by assumption) _
    | exact (hr _ (by assumption) _).symm

private theorem ds1310_dense_spanning_sum_inj {α β γ : Type*} {f : α → γ} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) (h : ∀ i j, f i ≠ g j) :
    Function.Injective (Sum.elim f g) := by
  rintro (x|x) (y|y) he
  · exact congrArg Sum.inl (hf he)
  · exact (h x y he).elim
  · exact (h y x he.symm).elim
  · exact congrArg Sum.inr (hg he)

theorem even_linked_double_star_dense_spanning {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (p n m : ℕ) (hp : 2 ≤ p) (C : Finset V) (hc : C.card=2*p+n+m)
    (hMiss : ∀ v ∈ C, (C.filter (Gᶜ.Adj v)).card ≤ p-2)
    (x y : V) (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    ∃ f : (even_linked_double_star p n m).Copy G, (∀ v, f v ∈ C) ∧
      f (.inl ⟨0,by omega⟩)=x ∧ f (.inl ⟨2*p-1,by omega⟩)=y := by
  classical
  obtain ⟨L,R,hLC,hRC,hdis,hl,hr,hxl,hxr,hyl,hyr,hL,hR⟩ := ds1310_dense_spanning_dense_leaf_bank G p n m hp C hc hMiss x y hx hy hxy
  let S := C \ (L∪R)
  have hSC : S ⊆ C := Finset.sdiff_subset
  have hN : Fintype.card ↥S=2*p := by
    have hu := Finset.union_subset hLC hRC
    simp only [Fintype.card_coe]
    change (C \ (L ∪ R)).card = _
    rw [Finset.card_sdiff_of_subset hu,Finset.card_union_of_disjoint hdis,hl,hr,hc]; omega
  let X : ↥S := ⟨x,Finset.mem_sdiff.mpr ⟨hx,fun h => (Finset.mem_union.mp h).elim hxl hxr⟩⟩
  let Y : ↥S := ⟨y,Finset.mem_sdiff.mpr ⟨hy,fun h => (Finset.mem_union.mp h).elim hyl hyr⟩⟩
  let H := G.induce (S : Set V)
  have miss (v : ↥S) : (Finset.univ.filter (Hᶜ.Adj v)).card ≤ p-2 := by
    let e := Function.Embedding.subtype (fun z : V => z ∈ S)
    have sub : (Finset.univ.filter (Hᶜ.Adj v)).map e ⊆ C.filter (Gᶜ.Adj v.val) := by
      intro z hz; obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨hne,hna⟩ := (H.compl_adj _ _).mp (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨hSC j.property,fun h => hne (Subtype.ext h),hna⟩
    simpa using (Finset.card_le_card sub).trans (hMiss _ (hSC v.property))
  obtain ⟨P,ha,hb,hpath⟩ := ds1310_dense_spanning_dense_hamilton H p hp hN miss X Y (fun h => hxy (congrArg Subtype.val h))
  let A := (Finset.equivFinOfCardEq hl).symm
  let B := (Finset.equivFinOfCardEq hr).symm
  let path (i) : V := (P i).val
  let left (i) : V := (A i).val
  let right (i) : V := (B i).val
  have hi : Function.Injective (Sum.elim path (Sum.elim left right)) := by
    apply ds1310_dense_spanning_sum_inj (Subtype.val_injective.comp P.injective)
    · apply ds1310_dense_spanning_sum_inj (Subtype.val_injective.comp A.injective) (Subtype.val_injective.comp B.injective)
      intro i j he
      change (A i).val=(B j).val at he
      exact Finset.disjoint_left.mp hdis (A i).property (he ▸ (B j).property)
    · rintro i (j|j) he
      · change (P i).val=(A j).val at he
        exact (Finset.mem_sdiff.mp (P i).property).2 (Finset.mem_union_left _ (he ▸ (A j).property))
      · change (P i).val=(B j).val at he
        exact (Finset.mem_sdiff.mp (P i).property).2 (Finset.mem_union_right _ (he ▸ (B j).property))
  have hfirst (i : Fin (2*p)) (h : i.val=0) : path i=x := by
    have he : i=⟨0,by omega⟩ := Fin.ext h
    rw [he]; exact congrArg Subtype.val ha
  have hlast (i : Fin (2*p)) (h : i.val+1=2*p) : path i=y := by
    have he : i=⟨2*p-1,by omega⟩ := Fin.ext (by dsimp; omega)
    rw [he]; exact congrArg Subtype.val hb
  let f := ds1310_dense_spanning_exact_copy path left right hi hpath (fun i h j => (hfirst i h) ▸ hL _ (A j).property)
    (fun i h j => (hlast i h) ▸ hR _ (B j).property)
  refine ⟨f,?_,hfirst _ rfl,hlast _ (by dsimp; omega)⟩
  rintro (i|j|j)
  · exact hSC (P i).property
  · exact hLC (A j).property
  · exact hRC (B j).property
