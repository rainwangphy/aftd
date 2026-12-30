import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedTripleNoFiveSweep
import AFTD.Kb.GameTheoryEconomics.BalancedTriplePivotDichotomy

/-!
# balanced_triple_exposure_lines

Topic: fair_division   Node: 06bbf3b0cdef

Provenance: helper lemma. IN-3445, OP-3985, Balanced Fair Division, arXiv:2612.29275 §7. Structure of the residual high family after fixing a largest safe subset of a maximum matching. See irreducible3445.md. The protected-point sweep allows an arbitrary number of fixed exterior rows.

Let H be a predicate on subsets of a finite type. Suppose every nonempty submatching N of every maximum matching of H triples contains a row e with two distinct points unused by N each making all triples in the four-set obtained by adjoining it to e high (in H). There is a family B of blocks meeting pairwise in at most one point. Each block has at least five points and can be partitioned into H triples after deleting any two points. Each H triple lies in some block. For every set D with at most three points, there exists a maximum matching of H triples avoiding D if and only if D meets every block in at most two points.
-/

open Finset Pivot3290 Frozen3369
set_option maxHeartbeats 1150000
namespace Expose3445

variable {α : Type} [Fintype α] [DecidableEq α]
variable {H : Finset α → Prop} {N M K : Family α} {A B D Y : Finset α} {p q x y z : α}

def stuck (H : Finset α → Prop) :=
  ∀ M : Family α, optimal H (spare M) M →
  ∀ N ⊆ M, N.Nonempty → ∃ e ∈ N, double H (spare N) e

def free (H : Finset α → Prop) (D : Finset α) :=
  ∃ M : Family α, optimal H (spare M) M ∧ D ⊆ spare M

def flat (H : Finset α → Prop) (A : Finset α) :=
  ∀ T ⊆ A, T.card = 3 → ¬ free H T

lemma untouched (sub : N ⊆ M) (h : D ⊆ spare M) {e : Finset α} (he : e ∈ N)
    (hx : x ∈ e) : x ∉ D :=
  fun dx => (unused _ _).mp (h dx) _ (sub he) hx

lemma relay (hm : optimal H (spare M) M) (sub : N ⊆ M)
    {e : Finset α} (he : e ∈ N) (tipd : tip H e x) (hx : x ∈ spare M)
    (s : D ⊆ spare M) (xd : x ∉ D) (hy : y ∈ e) :
    ∃ K : Family α, optimal H (spare K) K ∧ N.erase e ⊆ K ∧ insert y D ⊆ spare K := by
  let f := insert x (e.erase y)
  have ce := (hm.1 _ (sub he)).1
  have cf : f.card = 3 := pmCard ce hy ((unused _ _).mp hx _ (sub he))
  have hf := tipd f (insert_subset_insert _ (erase_subset ..)) cf
  obtain ⟨a,b⟩ := maxSwap hm (sub he) hy hx cf hf rfl
  refine ⟨_,a,?_,?_⟩
  · intro g hg
    obtain ⟨ne,h⟩ := mem_erase.mp hg
    exact mem_insert_of_mem (mem_erase.mpr ⟨ne,sub h⟩)
  rw [b]
  apply insert_subset_insert
  intro w hw
  exact mem_erase.mpr ⟨by intro eq; exact xd (eq ▸ hw),s hw⟩

/-- Every point outside a guarded set can be reached starting at an
initial spare. Each witness can choose one of several sets of other
spares to leave free. Retained rows are shared across the witnesses. -/
lemma reach (h : stuck H) (hm : optimal H (spare M) M)
    (sub : N ⊆ M) (few : ∀ e ∈ N, ¬ double H A e)
    (F : Finset α → Prop)
    (first : ∀ x ∈ spare N, x ∉ A →
      ∃ D, F D ∧ x ∉ D ∧ insert x D ⊆ spare M)
    (guard : ∀ x ∈ A, ∀ D, F D → x ∉ D → ¬ free H (insert x D)) :
    (∀ e ∈ N, Disjoint e A) ∧
    ∀ x, x ∉ A → ∃ D, F D ∧ x ∉ D ∧ free H (insert x D) := by
  classical
  let live (L : Family α) (a : α) :=
    ∃ D, F D ∧ a ∉ D ∧ D ⊆ spare M ∧
      ∃ K, optimal H (spare K) K ∧ L ⊆ K ∧ insert a D ⊆ spare K
  let goodSet (L : Family α) : Prop :=
    (∀ e ∈ N, e ∉ L → Disjoint e A) ∧ ∀ x ∈ spare L, x ∉ A → live L x
  let P := N.powerset.filter goodSet
  have memP (L) : L ∈ P ↔ L ⊆ N ∧ goodSet L := by
    simp only [P,mem_filter,mem_powerset]
  have start : N ∈ P := by
    refine (memP _).mpr ⟨Subset.refl _,fun _ h no => (no h).elim,?_⟩
    intro x hx xa
    obtain ⟨D,f,d,k⟩ := first _ hx xa
    exact ⟨D,f,d,(subset_insert _ _).trans k,M,hm,sub,k⟩
  obtain ⟨L,m,minL⟩ := exists_min_image P card ⟨N,start⟩
  obtain ⟨ln,away,now⟩ := (memP _).mp m
  rcases L.eq_empty_or_nonempty with empty|pos
  · subst L
    refine ⟨fun e he => away _ he (notMem_empty _),?_⟩
    intro x xa
    obtain ⟨D,f,d,_,K,a,_,s⟩ := now x (by simp [spare]) xa
    exact ⟨D,f,d,K,a,s⟩
  obtain ⟨e,he,p,hp,q,hq,ne,tp,tq⟩ := h M hm _ (ln.trans sub) pos
  obtain ⟨d,hd,da,td⟩ : ∃ d ∈ spare L, d ∉ A ∧ tip H e d := by
    by_cases pa : p ∈ A
    · exact ⟨q,hq,fun qa => few _ (ln he) ⟨p,pa,q,qa,ne,tp,tq⟩,tq⟩
    exact ⟨p,hp,pa,tp⟩
  obtain ⟨D,f,dD,ds,K,k,lk,s⟩ := now _ hd da
  have move (y) (hy : y ∈ e) : live (L.erase e) y := by
    obtain ⟨hd',ds'⟩ := insert_subset_iff.mp s
    exact ⟨D,f,untouched (ln.trans sub) ds he hy,ds,relay k lk he td hd' ds' dD hy⟩
  have good : Disjoint e A := by
    refine disjoint_left.mpr ?_
    intro y hy ya
    obtain ⟨Y,fy,ny,_,Z,w,_,c⟩ := move y hy
    exact guard y ya _ fy ny ⟨Z,w,c⟩
  have better : L.erase e ∈ P := by
    refine (memP _).mpr ⟨(erase_subset ..).trans ln,?_,?_⟩
    · intro a ha no
      by_cases ae : a = e
      · exact ae.symm ▸ good
      exact away _ ha (fun w => no (mem_erase.mpr ⟨ae,w⟩))
    intro a ha na
    by_cases ae : a ∈ e
    · exact move a ae
    have al : a ∈ spare L := by
      refine (unused _ _).mpr ?_
      intro u hu
      by_cases eq : u = e
      · exact eq.symm ▸ ae
      exact (unused _ _).mp ha u (mem_erase.mpr ⟨eq,hu⟩)
    obtain ⟨Y,g,y,b,Z,t,v,u⟩ := now a al na
    exact ⟨Y,g,y,b,Z,t,(erase_subset ..).trans v,u⟩
  have := minL _ better
  have := card_erase_add_one he
  omega

lemma anyOne (h : stuck H) (x : α) : free H {x} := by
  obtain ⟨M,a⟩ := start H
  have b := reach (N := M) (A := ∅) h a (Subset.refl _)
    (by simp [double]) (fun Y => Y = ∅) (by
      intro u hu _
      exact ⟨∅,rfl,notMem_empty _,by simpa using hu⟩) (by simp)
  obtain ⟨Y,rfl,_,u⟩ := b.2 x (notMem_empty _)
  exact u

lemma anyTwo (h : stuck H) (p q : α) : free H {p,q} := by
  by_cases eq : q = p
  · subst q
    simpa using anyOne h p
  obtain ⟨M,a,m⟩ := anyOne h p
  have b := reach (N := M) (A := {p}) h a (Subset.refl _)
    (by simp [double]) (fun Y => Y = {p}) (by
      intro u hu np
      exact ⟨{p},rfl,np,insert_subset hu m⟩)
    (by rintro x hx D rfl no; exact (no hx).elim)
  obtain ⟨Y,rfl,_,u⟩ := b.2 q (by simp [eq])
  rw [Finset.pair_comm p q]
  exact u

lemma trans (h : stuck H) (xz : x ≠ z) (xy : ¬ free H {p,x,y}) (yz : ¬ free H {p,y,z}) :
    ¬ free H {p,x,z} := by
  rintro ⟨M,a,m⟩
  have np : y ≠ p := by
    rintro rfl
    apply xy
    rw [insert_comm]
    simpa using anyTwo h x y
  have sub₁ : ({p,x} : Finset α) ⊆ spare M := (by simp only [insert_subset_iff,singleton_subset_iff] at m ⊢; tauto)
  have sub₂ : ({p,z} : Finset α) ⊆ spare M := (by simp only [insert_subset_iff,singleton_subset_iff] at m ⊢; tauto)
  have b := reach (N := M) (A := {p}) h a (Subset.refl _)
    (by simp [double]) (fun Y => Y = {p,x} ∨ Y = {p,z}) (by
      intro u hu un
      by_cases eq : u = x
      · exact ⟨{p,z},.inr rfl,by simp only [mem_insert,mem_singleton] at un ⊢; grind only,
          insert_subset hu sub₂⟩
      exact ⟨{p,x},.inl rfl,by simp only [mem_insert,mem_singleton] at un ⊢; grind only,
        insert_subset hu sub₁⟩)
    (by rintro u hu D (rfl|rfl) no <;> exact (no (mem_insert.mpr (.inl (mem_singleton.mp hu)))).elim)
  obtain ⟨Y,rfl|rfl,_,u⟩ := b.2 y (by simp [np])
  · apply xy
    rwa [insert_comm y p,Finset.pair_comm y x] at u
  · apply yz
    rwa [insert_comm y p] at u


lemma triple (f : flat H A) (hp : p ∈ A) (hx : x ∈ A) (hy : y ∈ A)
    (px : p ≠ x) (py : p ≠ y) (xy : x ≠ y) : ¬ free H {p,x,y} :=
  f _ (by simp [insert_subset_iff,hp,hx,hy]) (card_eq_three.mpr ⟨_,_,_,px,py,xy,rfl⟩)

lemma fromPair (h : stuck H) (p q : α)
    (line : ∀ x ∈ A, x ≠ p → x ≠ q → ¬ free H {p,q,x}) : flat H A := by
  have through (x) (hx : x ∈ A) (xp : x ≠ p) (y) (hy : y ∈ A) (yp : y ≠ p)
      (xy : x ≠ y) : ¬ free H {p,x,y} := by
    by_cases xq : x = q
    · subst x
      exact line y hy yp xy.symm
    by_cases yq : y = q
    · subst y
      rw [Finset.pair_comm x q]
      exact line x hx xp xq
    apply trans (y := q) h xy _ (line y hy yp yq)
    rw [Finset.pair_comm x q]
    exact line x hx xp xq
  intro T s c
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp c
  obtain ⟨a,b,d⟩ : x ∈ A ∧ y ∈ A ∧ z ∈ A := by simpa [insert_subset_iff] using s
  by_cases xp : x = p
  · subst x
    exact through y b xy.symm z d xz.symm yz
  by_cases yp : y = p
  · subst y
    rw [insert_comm x p]
    exact through x a xp z d yz.symm xz
  by_cases zp : z = p
  · subst z
    rw [Finset.pair_comm y p,insert_comm x p]
    exact through x a xp y b yp xy
  apply trans (y := p) h yz
  · rw [Finset.pair_comm y p,insert_comm x p]
    exact through x a xp y b yp xy
  · rw [insert_comm x p]
    exact through x a xp z d zp xz

def block (H : Finset α → Prop) (A : Finset α) : Prop :=
  3 ≤ A.card ∧ flat H A ∧ ∀ X, A ⊆ X → flat H X → X ⊆ A

lemma under (h : stuck H) (b : block H A) (f : flat H B)
    (pa : p ∈ A) (qa : q ∈ A) (pb : p ∈ B) (qb : q ∈ B) (ne : p ≠ q) : B ⊆ A := by
  refine subset_union_right.trans (b.2.2 (A ∪ B) subset_union_left (fromPair h p q ?_))
  intro x hx xp xq
  rcases mem_union.mp hx with a|d
  · exact triple b.2.1 pa qa a ne xp.symm xq.symm
  exact triple f pb qb d ne xp.symm xq.symm

lemma highFlat {T : Finset α} (card : T.card = 3) (hi : H T) : flat H T := by
  intro Y s c m
  have eq := eq_of_subset_of_card_le s (by omega)
  subst Y
  obtain ⟨M,a,p⟩ := m
  exact lowU a p card hi

lemma robust (h : stuck H) (b : block H A) (sub : D ⊆ A) (cd : D.card = 2) :
    tiles H (A \ D) := by
  classical
  obtain ⟨p,q,ne,rfl⟩ := card_eq_two.mp cd
  obtain ⟨pa,qa⟩ : p ∈ A ∧ q ∈ A := by simpa [insert_subset_iff] using sub
  obtain ⟨M,a,m⟩ := anyTwo h p q
  let N := M.filter (fun e => ¬ e ⊆ A)
  have few (e) (he : e ∈ N) : ¬ double H A e := by
    obtain ⟨em,no⟩ := mem_filter.mp he
    rintro ⟨x,hx,y,hy,xy,tx,ty⟩
    apply no
    intro z hz
    by_cases za : z ∈ A
    · exact za
    -- The two tips need not themselves form a high triple with z.
    have mix (u) (tu : tip H e u) : flat H (insert u e) := by
      intro T s c
      exact highFlat c (tu T s c) T (Subset.refl _) c
    obtain ⟨v,w,g,k⟩ := card_eq_two.mp (show (e.erase z).card = 2 by
      rw [card_erase_of_mem hz,(a.1 e em).1])
    have ve : v ∈ e := (mem_erase.mp (show v ∈ e.erase z by simp [k])).2
    have we : w ∈ e := (mem_erase.mp (show w ∈ e.erase z by simp [k])).2
    have union : flat H (insert x e ∪ insert y e) := by
      apply fromPair h v w
      intro t mt tv tw
      rcases mem_union.mp mt with r|r
      · exact triple (mix x tx) (mem_insert_of_mem ve) (mem_insert_of_mem we) r g tv.symm tw.symm
      exact triple (mix y ty) (mem_insert_of_mem ve) (mem_insert_of_mem we) r g tv.symm tw.symm
    have s := under h b union hx hy (mem_union_left _ (mem_insert_self ..))
      (mem_union_right _ (mem_insert_self ..)) xy
    exact s (mem_union_left _ (mem_insert_of_mem hz))
  have init (x) (hx : x ∈ spare N) (xa : x ∉ A) : x ∈ spare M := by
    refine (unused _ _).mpr ?_
    intro e he hx'
    exact (unused _ _).mp hx _ (mem_filter.mpr ⟨he,fun s => xa (s hx')⟩) hx'
  have dis := (reach h a (filter_subset _ _) few (fun D => D = {p,q}) (by
    intro x hx xa
    refine ⟨_,rfl,fun c => xa (sub c),insert_subset (init _ hx xa) m⟩) (by
    rintro x xa D rfl nd
    have xp : x ≠ p := fun e => nd (by simp [e])
    have xq : x ≠ q := fun e => nd (by simp [e])
    exact triple b.2.1 xa pa qa xp xq ne)).1
  let K := M.filter (fun e => e ⊆ A)
  refine ⟨K,fun e he => ⟨(a.1 _ (mem_filter.mp he).1).1,(a.1 _ (mem_filter.mp he).1).2.1⟩,
    fun e he f hf => a.2.1 _ (mem_filter.mp he).1 _ (mem_filter.mp hf).1,?_⟩
  ext x
  rw [mem_sdiff,mem_biUnion]
  constructor
  · rintro ⟨e,he,hx⟩
    obtain ⟨em,ea⟩ := mem_filter.mp he
    exact ⟨ea hx,fun c => (unused _ _).mp (m c) e em hx⟩
  rintro ⟨xa,xd⟩
  have notfree : x ∉ spare M := by
    intro xm
    have xp : x ≠ p := fun e => xd (by simp [e])
    have xq : x ≠ q := fun e => xd (by simp [e])
    exact triple b.2.1 xa pa qa xp xq ne ⟨M,a,insert_subset xm m⟩
  rw [unused] at notfree
  push Not at notfree
  obtain ⟨e,he,xe⟩ := notfree
  refine ⟨e,mem_filter.mpr ⟨he,?_⟩,xe⟩
  by_contra no
  exact disjoint_left.mp (dis e (mem_filter.mpr ⟨he,no⟩)) xe xa

end Expose3445


open Expose3445

theorem balanced_triple_exposure_lines {α : Type} [Fintype α] [DecidableEq α]
    (H : Finset α → Prop)
    (irreducible : ∀ M : Finset (Finset α),
      (∀ e ∈ M, e.card = 3 ∧ H e) →
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) →
      (∀ K : Finset (Finset α), (∀ e ∈ K, e.card = 3 ∧ H e) →
        (∀ e ∈ K, ∀ f ∈ K, e ≠ f → Disjoint e f) → K.card ≤ M.card) →
      ∀ N ⊆ M, N.Nonempty → ∃ e ∈ N, ∃ p q : α, p ≠ q ∧
        (∀ g ∈ N, p ∉ g) ∧ (∀ g ∈ N, q ∉ g) ∧
        (∀ T ⊆ insert p e, T.card = 3 → H T) ∧
        (∀ T ⊆ insert q e, T.card = 3 → H T)) :
    ∃ B : Finset (Finset α),
      (∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → (X ∩ Y).card ≤ 1) ∧
      (∀ X ∈ B, 5 ≤ X.card ∧ ∀ D ⊆ X, D.card = 2 →
        ∃ K : Finset (Finset α), (∀ e ∈ K, e.card = 3 ∧ H e) ∧
          (∀ e ∈ K, ∀ f ∈ K, e ≠ f → Disjoint e f) ∧ K.biUnion id = X \ D) ∧
      (∀ T : Finset α, T.card = 3 → H T → ∃ X ∈ B, T ⊆ X) ∧
      ∀ D : Finset α, D.card ≤ 3 →
        ((∀ X ∈ B, (D ∩ X).card ≤ 2) ↔
          ∃ M : Finset (Finset α), (∀ e ∈ M, e.card = 3 ∧ H e ∧ Disjoint e D) ∧
            (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
            ∀ K : Finset (Finset α), (∀ e ∈ K, e.card = 3 ∧ H e) →
              (∀ e ∈ K, ∀ f ∈ K, e ≠ f → Disjoint e f) → K.card ≤ M.card) := by
  classical
  have h : Expose3445.stuck H := by
    intro M hm N s pos
    obtain ⟨e,he,p,q,ne,u,v,a,b⟩ := irreducible M
      (fun e he => ⟨(hm.1 e he).1,(hm.1 e he).2.1⟩) hm.2.1 hm.2.2 N s pos
    exact ⟨_,he,p,(unused _ _).mpr u,q,(unused _ _).mpr v,ne,a,b⟩
  let B := univ.filter (Expose3445.block H)
  have cover (T : Finset α) (ct : T.card = 3) (bad : ¬ Expose3445.free H T) : ∃ X ∈ B, T ⊆ X := by
    let sets := univ.filter (fun A => T ⊆ A ∧ Expose3445.flat H A)
    have non : T ∈ sets := by
      refine mem_filter.mpr ⟨mem_univ _,Subset.refl _,?_⟩
      intro Y s c
      rwa [eq_of_subset_of_card_le s (by omega)]
    obtain ⟨X,m,mx⟩ := exists_max_image sets card ⟨T,non⟩
    obtain ⟨_,s,f⟩ := mem_filter.mp m
    refine ⟨X,mem_filter.mpr ⟨mem_univ _,ct ▸ card_le_card s,f,?_⟩,s⟩
    intro Y xy fy
    exact (eq_of_subset_of_card_le xy (mx Y
      (mem_filter.mpr ⟨mem_univ _,s.trans xy,fy⟩))).ge
  refine ⟨B,?_,?_,fun T c hi => cover T c (Expose3445.highFlat c hi T (Subset.refl _) c),?_⟩
  · intro X x Y y ne
    by_contra! large
    obtain ⟨D,q,d⟩ := exists_subset_card_eq (show 2 ≤ (X ∩ Y).card from large)
    obtain ⟨p,z,pz,rfl⟩ := card_eq_two.mp d
    obtain ⟨xp,yp⟩ := mem_inter.mp (q (mem_insert_self ..))
    obtain ⟨xz,yz⟩ := mem_inter.mp (q (mem_insert_of_mem (mem_singleton_self _)))
    have bx : Expose3445.block H X := (mem_filter.mp x).2
    have by' : Expose3445.block H Y := (mem_filter.mp y).2
    exact ne (Subset.antisymm (Expose3445.under h by' bx.2.1 yp yz xp xz pz)
      (Expose3445.under h bx by'.2.1 xp xz yp yz pz))
  · intro X x
    have bx : Expose3445.block H X := (mem_filter.mp x).2
    refine ⟨?_,fun _ s c => Expose3445.robust h bx s c⟩
    obtain ⟨D,s,c⟩ := exists_subset_card_eq ((show 2 ≤ 3 by decide).trans bx.1)
    obtain ⟨K,a,b,t⟩ := Expose3445.robust h bx s c
    have u := size_tiles a b
    rw [t,card_sdiff_of_subset s,c] at u
    have := bx.1
    omega
  intro D cd
  constructor
  · intro few
    have ok : Expose3445.free H D := by
      by_cases three : D.card = 3
      · by_contra bad
        obtain ⟨X,m,s⟩ := cover _ three bad
        have := few _ m
        rw [inter_eq_left.mpr s] at this
        omega
      rcases D.eq_empty_or_nonempty with rfl|pos
      · obtain ⟨M,w⟩ := start H
        exact ⟨M,w,empty_subset _⟩
      have cp := card_pos.mpr pos
      by_cases one : D.card = 1
      · obtain ⟨p,rfl⟩ := card_eq_one.mp one
        exact Expose3445.anyOne h p
      obtain ⟨p,q,_,rfl⟩ := card_eq_two.mp (show D.card = 2 by omega)
      exact Expose3445.anyTwo h p q
    obtain ⟨M,m,s⟩ := ok
    exact ⟨M,fun e he => ⟨(m.1 _ he).1,(m.1 _ he).2.1,
      (m.1 _ he).2.2.mono_right s⟩,m.2⟩
  · rintro ⟨M,a,d,m⟩ X hx
    by_contra! bad
    obtain ⟨T,s,c⟩ := exists_subset_card_eq (show 3 ≤ (D ∩ X).card from bad)
    have bx : Expose3445.block H X := (mem_filter.mp hx).2
    refine bx.2.1 T (s.trans inter_subset_right) c ⟨M,⟨?_,d,m⟩,?_⟩
    · exact fun e he => ⟨(a _ he).1,(a _ he).2.1,
        disjoint_right.mpr (fun z hz => (unused _ _).mp hz _ he)⟩
    intro z hz
    exact (unused _ _).mpr fun e he => disjoint_right.mp (a _ he).2.2 (mem_inter.mp (s hz)).1
