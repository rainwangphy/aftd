import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedTriplePivotDichotomy

/-!
# balanced_triple_boundary_blocks

Topic: fair_division   Node: 0610c98d25ab

Provenance: original. Related work: IN-3369, OP-3985. Balanced Fair Division, arXiv:2612.29275 §7. Two ranks for balanced fair allocation. Compare the classical two-color matching Ramsey bound, which supplies a matching avoiding one color. Here two colors are restricted and each block must admit both labels or an uncolored triple. See the campaign note blocks.md and experiments 91343 and 91355 on the stronger shared-spare variant.

Let α be a type with decidable equality, n a natural number and V a finite subset of α with exactly 4n elements. Let H and L be predicates on finite subsets of α that may overlap. Suppose for each P equal to H or L that every family of pairwise disjoint three-element subsets of V satisfying P has fewer than n members. There is a family A of n pairwise disjoint four-element subsets whose union is V. For every Q in A, either Q contains both a triple satisfying H and a triple satisfying L (these two triples may coincide), or Q contains a triple satisfying neither H nor L.
-/

open Finset Pivot3290
set_option maxHeartbeats 1100000
namespace Border3369
variable {α : Type} [DecidableEq α]
variable {X Y V U T Q : Finset α} {H G L : Finset α → Prop}
    {F M : Family α} {n k : ℕ}

def pack (k : ℕ) (P : Finset α → Prop) (V : Finset α) (F : Family α) :=
  (∀ e ∈ F, e.card = k ∧ e ⊆ V ∧ P e) ∧ apart F

lemma push (p : pack k G V M) (le : V ⊆ T) (off : Disjoint X V)
    (cx : X.card = k) (pos : 0 < k) (xt : X ⊆ T) (gx : G X) :
    ∃ N : Family α, pack k G T N ∧ N.card = M.card+1 := by
  have sep (e) (he : e ∈ M) := off.mono_right (p.1 _ he).2.1
  have new : X ∉ M := by
    intro hx
    obtain ⟨x,h⟩ := card_pos.mp (show 0 < X.card by omega)
    exact disjoint_left.mp (sep X hx) h h
  refine ⟨insert X M,⟨?_,?_⟩,card_insert_of_notMem new⟩
  · intro e he
    rcases mem_insert.mp he with rfl|he
    · exact ⟨cx,xt,gx⟩
    obtain ⟨c,s,g⟩ := p.1 _ he
    exact ⟨c,s.trans le,g⟩
  · intro e he f hf ne
    rcases mem_insert.mp he with rfl|hm <;> rcases mem_insert.mp hf with rfl|hf
    · exact (ne rfl).elim
    · exact sep f hf
    · exact (sep e hm).symm
    · exact p.2 e hm f hf ne

lemma cut (c : X.card = 3) (d : Y.card = 3) (x : H X) (y : ¬ H Y) :
    ∃ Q ⊆ X ∪ Y, Q.card = 4 ∧ (∃ e ⊆ Q, e.card = 3 ∧ H e) ∧
      (∃ e ⊆ Q, e.card = 3 ∧ ¬ H e) := by
  classical
  let W := ((X ∪ Y).powersetCard 3).filter fun e => ¬ H e
  obtain ⟨e,he,mn⟩ := exists_min_image W (fun e => (e \ X).card)
    ⟨Y, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_union_right,d⟩,y⟩⟩
  obtain ⟨h,neg⟩ := mem_filter.mp he
  obtain ⟨sub,ce⟩ := mem_powersetCard.mp h
  have ne : e ≠ X := fun eq => neg (eq.symm ▸ x)
  obtain ⟨a,ae,ax⟩ := not_subset.mp (show ¬ e ⊆ X from
    fun h => ne (eq_of_subset_of_card_le h (by omega)))
  obtain ⟨b,bx,be⟩ := not_subset.mp (show ¬ X ⊆ e from
    fun h => ne (eq_of_subset_of_card_le h (by omega)).symm)
  let f := insert b (e.erase a)
  have cf : f.card = 3 := by
    unfold f
    rw [card_insert_of_notMem (fun z => be (mem_of_mem_erase z)),card_erase_of_mem ae,ce]
  refine ⟨insert b e,insert_subset (mem_union_left _ bx) sub,
    by rw [card_insert_of_notMem be,ce],⟨f,insert_subset_insert _ (erase_subset ..),cf,?_⟩,
    e,subset_insert ..,ce,neg⟩
  by_contra bad
  have ok : f ∈ W := mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨insert_subset (mem_union_left _ bx) ((erase_subset ..).trans sub),cf⟩,bad⟩
  apply (not_lt_of_ge (mn f ok))
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨e1,nx⟩ := mem_sdiff.mp hz
    have e2 := (mem_insert.mp e1).resolve_left (fun eq => nx (eq.symm ▸ bx))
    exact mem_sdiff.mpr ⟨mem_of_mem_erase e2,nx⟩
  · intro le
    have ea := (mem_sdiff.mp (le (mem_sdiff.mpr ⟨ae,ax⟩))).1
    exact (mem_erase.mp ((mem_insert.mp ea).resolve_left (fun eq => ax (eq.symm ▸ bx)))).1 rfl

def mixed (H L : Finset α → Prop) (Q : Finset α) :=
  (∃ e ⊆ Q, e.card = 3 ∧ H e) ∧ (∃ e ⊆ Q, e.card = 3 ∧ L e)

def plain (H L : Finset α → Prop) (e : Finset α) := ¬ H e ∧ ¬ L e

lemma uniform (sep : ∀ Q ⊆ V, Q.card = 4 → ¬ mixed H L Q)
    (sub : U ⊆ V) (mono : ∀ e ⊆ U, e.card = 3 → ¬ plain H L e)
    (seed : ∃ e ⊆ U, e.card = 3 ∧ H e) :
    ∀ e ⊆ U, e.card = 3 → H e := by
  obtain ⟨x,hx,cx,px⟩ := seed
  intro e he ce
  by_contra ne
  obtain ⟨Q,s,c,h,f,hf,cf,nf⟩ := cut cx ce px ne
  have su := s.trans (union_subset hx he)
  exact sep Q (su.trans sub) c ⟨h,f,hf,cf,by
    by_contra bad
    exact mono f (hf.trans su) cf ⟨nf,bad⟩⟩

def rest (V : Finset α) (M : Family α) := V \ M.biUnion id

lemma gaps (p : pack 3 G V M) (mx : ∀ A, pack 3 G V A → A.card ≤ M.card) :
    (rest V M).card = V.card - 3 * M.card ∧
    ∀ e ⊆ rest V M, e.card = 3 → ¬ G e := by
  have sub : M.biUnion id ⊆ V := biUnion_subset.mpr fun e h => (p.1 e h).2.1
  have h : ∀ e ∈ M, e.card = 3 ∧ G e := fun e h => ⟨(p.1 e h).1,(p.1 e h).2.2⟩
  constructor
  · unfold rest
    rw [card_sdiff_of_subset sub,size_tiles h p.2]
  intro e he ce ge
  have inside : pack 3 G (M.biUnion id) M := by
    refine ⟨?_,p.2⟩
    intro f hf
    exact ⟨(h _ hf).1,fun _ a => mem_biUnion.mpr ⟨f,hf,a⟩,(h _ hf).2⟩
  have off : Disjoint e (M.biUnion id) := disjoint_left.mpr fun _ a => (mem_sdiff.mp (he a)).2
  obtain ⟨N,a,b⟩ := push inside sub off ce (by decide) (he.trans sdiff_subset) ge
  have := mx _ a
  omega

lemma edge (A B : Finset α) (a : 3 ≤ A.card) (b : 3 ≤ B.card)
    (two : 2 ≤ (A ∩ B).card) (sub : A ⊆ V) (sub' : B ⊆ V)
    (p : ∀ X ⊆ A, X.card = 3 → H X)
    (m : ∀ X ⊆ B, X.card = 3 → ¬ plain H L X)
    (sep : ∀ Q ⊆ V, Q.card = 4 → ¬ mixed H L Q) :
    ∃ e ⊆ B, e.card = 3 ∧ H e := by
  obtain ⟨D,sd,cd⟩ := exists_subset_card_eq two
  have da := sd.trans inter_subset_left
  have db := sd.trans inter_subset_right
  obtain ⟨x,hx,nx⟩ := exists_mem_notMem_of_card_lt_card (show D.card < A.card by omega)
  obtain ⟨y,hy,ny⟩ := exists_mem_notMem_of_card_lt_card (show D.card < B.card by omega)
  have cx : (insert x D).card = 3 := by rw [card_insert_of_notMem nx,cd]
  have cy : (insert y D).card = 3 := by rw [card_insert_of_notMem ny,cd]
  have h := p _ (insert_subset hx da) cx
  refine ⟨insert y D,insert_subset hy db,cy,?_⟩
  by_contra no
  have ne : x ≠ y := fun eq => no (eq ▸ h)
  have ly : L (insert y D) := by
    by_contra bad
    exact m _ (insert_subset hy db) cy ⟨no,bad⟩
  exact sep (insert x (insert y D))
    (insert_subset (sub hx) ((insert_subset hy db).trans sub'))
    (by rw [card_insert_of_notMem (show x ∉ insert y D from fun h => nx ((mem_insert.mp h).resolve_left ne)),cy])
    ⟨⟨_,insert_subset_insert _ (subset_insert ..),cx,h⟩,_,subset_insert ..,cy,ly⟩

lemma oneColor (n : ℕ) (size : V.card = 4*n)
    (sep : ∀ Q ⊆ V, Q.card = 4 → ¬ mixed H L Q)
    (p : pack 3 (plain H L) V M)
    (mx : ∀ A, pack 3 (plain H L) V A → A.card ≤ M.card) (small : M.card < n)
    (seed : ∃ e ⊆ rest V M, e.card = 3 ∧ H e) :
    ∃ A, pack 3 H V A ∧ A.card = n := by
  induction n generalizing V M with
  | zero => omega
  | succ n ih =>
    let U := rest V M
    have sub : U ⊆ V := sdiff_subset
    obtain ⟨len,mono⟩ := gaps p mx
    have lu : U.card = V.card - 3*M.card := len
    have all := uniform sep sub mono seed
    by_cases emp : M = ∅
    · have eq : U = V := by simp [U,rest,emp]
      obtain ⟨T,ts,tc⟩ := exists_subset_card_eq (show 3*(n+1) ≤ U.card by rw [eq]; omega)
      obtain ⟨A,ha,ap,es⟩ := tiles_triples (P := H) (n+1) tc
        (fun e h => all e (h.trans ts))
      refine ⟨A,⟨?_,ap⟩,?_⟩
      · intro e he
        have s : e ⊆ A.biUnion id := fun _ h => mem_biUnion.mpr ⟨e,he,h⟩
        rw [es] at s
        exact ⟨(ha _ he).1,s.trans (ts.trans sub),(ha _ he).2⟩
      · have eq' := size_tiles ha ap
        rw [es,tc] at eq'
        omega
    obtain ⟨g,hg⟩ := nonempty_iff_ne_empty.mpr emp
    obtain ⟨cg,gs,hgn⟩ := p.1 g hg
    have big : 5 ≤ U.card := by have := card_pos.mpr ⟨g,hg⟩; omega
    obtain ⟨X,hX,cX⟩ := exists_subset_card_eq (show 3 ≤ U.card by omega)
    obtain ⟨Q,q,cq,red,Y,sy,cy,ny⟩ := cut cX cg (all _ hX cX) hgn.1
    have qv := q.trans (union_subset (hX.trans sub) gs)
    have gy : plain H L Y := ⟨ny,fun h => sep Q qv cq ⟨red,Y,sy,cy,h⟩⟩
    let W := V \ Q
    let N := M.erase g
    have sn : N ⊆ M := erase_subset ..
    have size' : W.card = 4*n := by
      unfold W
      rw [card_sdiff_of_subset qv,cq,size]
      omega
    have cn : N.card = M.card - 1 := card_erase_of_mem hg
    have pn : pack 3 (plain H L) W N := by
      refine ⟨?_,fun i hi j hj => p.2 i (sn hi) j (sn hj)⟩
      intro f hf
      obtain ⟨cf,sf,pf⟩ := p.1 _ (sn hf)
      refine ⟨cf,?_,pf⟩
      intro z hz
      refine mem_sdiff.mpr ⟨sf hz,fun m => ?_⟩
      rcases mem_union.mp (q m) with a|a
      · exact (mem_sdiff.mp (hX a)).2 (mem_biUnion.mpr ⟨f,sn hf,hz⟩)
      · exact disjoint_left.mp (p.2 f (sn hf) g hg (mem_erase.mp hf).1) hz a
    have max' (A) (ha : pack 3 (plain H L) W A) : A.card ≤ N.card := by
      have d : Disjoint Y W := disjoint_left.mpr fun _ h m => (mem_sdiff.mp m).2 (sy h)
      obtain ⟨B,hb,bc⟩ := push ha sdiff_subset d cy (by decide) (sy.trans qv) gy
      have := mx _ hb
      omega
    have restsub : rest W N ⊆ V := sdiff_subset.trans sdiff_subset
    obtain ⟨len',mono'⟩ := gaps pn max'
    have overlap : 2 ≤ (U ∩ rest W N).card := by
      have bound := card_le_card (show U ∩ Q ⊆ X by
        intro z hz
        obtain ⟨zu,zq⟩ := mem_inter.mp hz
        exact (mem_union.mp (q zq)).resolve_right (fun h =>
          (mem_sdiff.mp zu).2 (mem_biUnion.mpr ⟨g,hg,h⟩)))
      have count := card_sdiff_add_card_inter U Q
      refine le_trans (show 2 ≤ (U \ Q).card by omega) (card_le_card ?_)
      intro z hz
      obtain ⟨a,b⟩ := mem_sdiff.mp hz
      refine mem_inter.mpr ⟨a,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨sub a,b⟩,fun h => ?_⟩⟩
      obtain ⟨f,hf,sf⟩ := mem_biUnion.mp h
      exact (mem_sdiff.mp a).2 (mem_biUnion.mpr ⟨f,sn hf,sf⟩)
    have sn0 : N.card < n := by have := card_pos.mpr ⟨g,hg⟩; omega
    have next := edge U (rest W N) (by omega) (by omega) overlap sub restsub all mono' sep
    obtain ⟨A,pa,ca⟩ := ih size' (fun Q q => sep Q (q.trans sdiff_subset)) pn max' sn0 next
    obtain ⟨e,he,ce,pe⟩ := red
    obtain ⟨B,pb,cb⟩ := push pa sdiff_subset
      (show Disjoint e W from disjoint_left.mpr (fun _ h m => (mem_sdiff.mp m).2 (he h)))
      ce (by decide) (he.trans qv) pe
    exact ⟨B,pb,by omega⟩

def block (H L : Finset α → Prop) (Q : Finset α) :=
  mixed H L Q ∨ ∃ e ⊆ Q, e.card = 3 ∧ plain H L e

lemma fillBlocks (sz : V.card = 4*n) (p : pack 3 (plain H L) V M) (c : M.card = n) :
    ∃ A, pack 4 (block H L) V A ∧ A.card = n := by
  classical
  let U := rest V M
  have sub : M.biUnion id ⊆ V := biUnion_subset.mpr fun e h => (p.1 e h).2.1
  have h : ∀ e ∈ M, e.card = 3 ∧ plain H L e := fun e h => ⟨(p.1 e h).1,(p.1 e h).2.2⟩
  have len : U.card = n := by
    unfold U rest
    rw [card_sdiff_of_subset sub,size_tiles h p.2,sz,c]
    omega
  let f : ↥M ≃ ↥U := equivOfCardEq (c.trans len.symm)
  let A := fun e : ↥M => insert (f e).val e.val
  have out (e g : ↥M) : (f e).val ∉ g.val := fun h =>
    (mem_sdiff.mp (f e).property).2 (mem_biUnion.mpr ⟨_,g.property,h⟩)
  have sep (e g : ↥M) (ne : e ≠ g) : Disjoint (A e) (A g) := by
    apply disjoint_left.mpr
    intro z he hg
    rcases mem_insert.mp he with rfl|u <;> rcases mem_insert.mp hg with eq|v
    · exact ne (f.injective (Subtype.ext eq))
    · exact out e g v
    · exact out g e (eq ▸ u)
    · exact disjoint_left.mp (p.2 _ e.property _ g.property (fun h => ne (Subtype.ext h))) u v
  have inj : Function.Injective A := by
    intro e g eq
    by_contra ne
    exact disjoint_left.mp (sep e g ne) (mem_insert_self ..)
      (show (f e).val ∈ A g from eq ▸ mem_insert_self ..)
  refine ⟨M.attach.image A,⟨?_,?_⟩,by rw [card_image_of_injective _ inj,card_attach,c]⟩
  · intro Q hQ
    obtain ⟨e,_,rfl⟩ := mem_image.mp hQ
    obtain ⟨ce,s,g⟩ := p.1 _ e.property
    exact ⟨by unfold A; rw [card_insert_of_notMem (out e e),ce],
      insert_subset (mem_sdiff.mp (f e).property).1 s,Or.inr ⟨e.val,subset_insert ..,ce,g⟩⟩
  · intro Q hQ R hR ne
    obtain ⟨e,_,rfl⟩ := mem_image.mp hQ
    obtain ⟨g,_,rfl⟩ := mem_image.mp hR
    exact sep e g (fun h => ne (congrArg A h))

def thin (H : Finset α → Prop) (V : Finset α) (n : ℕ) :=
  ∀ M, pack 3 H V M → M.card < n

lemma separate (sz : V.card = 4*n) (sep : ∀ Q ⊆ V, Q.card = 4 → ¬ mixed H L Q)
    (r : thin H V n) (b : thin L V n) :
    ∃ M, pack 3 (plain H L) V M ∧ M.card = n := by
  classical
  let S := V.powerset.powerset.filter (pack 3 (plain H L) V)
  have non : S.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [pack,apart]⟩⟩
  obtain ⟨M,hm,maxM⟩ := exists_max_image S card non
  have p := (mem_filter.mp hm).2
  have mx (A) (h : pack 3 (plain H L) V A) : A.card ≤ M.card :=
    maxM _ (mem_filter.mpr ⟨mem_powerset.mpr fun e he => mem_powerset.mpr (h.1 e he).2.1,h⟩)
  by_cases le : n ≤ M.card
  · obtain ⟨N,nm,cn⟩ := exists_subset_card_eq le
    exact ⟨N,⟨fun e h => p.1 e (nm h), fun e he f hf => p.2 e (nm he) f (nm hf)⟩,cn⟩
  have lt := lt_of_not_ge le
  obtain ⟨len,mono⟩ := gaps p mx
  obtain ⟨e,he,ce⟩ := exists_subset_card_eq (show 3 ≤ (rest V M).card by omega)
  by_cases yes : H e
  · obtain ⟨A,a,c⟩ := oneColor n sz sep p mx lt ⟨e,he,ce,yes⟩
    have := r A a
    omega
  have blue : L e := by
    by_contra no
    exact mono _ he ce ⟨yes,no⟩
  have rev (Q) (h : Q ⊆ V) (c : Q.card = 4) : ¬ mixed L H Q :=
    fun m => sep Q h c ⟨m.2,m.1⟩
  have p' : pack 3 (plain L H) V M := by simpa only [pack,plain,and_comm] using p
  have mx' (A) (h : pack 3 (plain L H) V A) : A.card ≤ M.card :=
    mx A (by simpa only [pack,plain,and_comm] using h)
  obtain ⟨A,a,c⟩ := oneColor n sz rev p' mx' lt ⟨e,he,ce,blue⟩
  have := b A a
  omega

lemma dropColor (r : thin H V (n+1)) (qv : Q ⊆ V)
    (h : ∃ e ⊆ Q, e.card = 3 ∧ H e) : thin H (V \ Q) n := by
  intro M p
  obtain ⟨e,he,ce,y⟩ := h
  obtain ⟨A,a,c⟩ := push p sdiff_subset (disjoint_sdiff.mono_left he) ce (by decide) (he.trans qv) y
  have := r A a
  omega

lemma split (n : ℕ) (sz : V.card = 4*n) (r : thin H V n) (b : thin L V n) :
    ∃ A, pack 4 (block H L) V A ∧ A.card = n := by
  induction n generalizing V with
  | zero => exact ⟨∅,by simp [pack,apart]⟩
  | succ n ih =>
    by_cases sep : ∀ Q ⊆ V, Q.card = 4 → ¬ mixed H L Q
    · obtain ⟨M,p,c⟩ := separate sz sep r b
      exact fillBlocks sz p c
    push Not at sep
    obtain ⟨Q,qv,cq,m⟩ := sep
    have len : (V \ Q).card = 4*n := by rw [card_sdiff_of_subset qv,cq,sz]; omega
    obtain ⟨A,a,c⟩ := ih len (dropColor r qv m.1) (dropColor b qv m.2)
    obtain ⟨B,b,cb⟩ := push a sdiff_subset disjoint_sdiff cq (by decide) qv (Or.inl m)
    exact ⟨B,b,by omega⟩

end Border3369

theorem balanced_triple_boundary_blocks {α : Type} [DecidableEq α]
    (n : ℕ) (V : Finset α) (size : V.card = 4*n) (H L : Finset α → Prop)
    (rank : ∀ P, P = H ∨ P = L → ∀ M : Finset (Finset α),
      (∀ e ∈ M, e.card = 3 ∧ e ⊆ V ∧ P e) →
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) → M.card < n) :
    ∃ A : Finset (Finset α), A.card = n ∧ A.biUnion id = V ∧
      (∀ e ∈ A, ∀ f ∈ A, e ≠ f → Disjoint e f) ∧
      ∀ Q ∈ A, Q.card = 4 ∧
        ((∃ e ⊆ Q, e.card = 3 ∧ H e) ∧ (∃ e ⊆ Q, e.card = 3 ∧ L e) ∨
          ∃ e ⊆ Q, e.card = 3 ∧ ¬ H e ∧ ¬ L e) := by
  obtain ⟨A,p,c⟩ := Border3369.split n size (H := H) (L := L)
    (fun M h => rank H (.inl rfl) M h.1 h.2) (fun M h => rank L (.inr rfl) M h.1 h.2)
  refine ⟨A,c,?_,p.2,fun Q h => ⟨(p.1 Q h).1,(p.1 Q h).2.2⟩⟩
  refine eq_of_subset_of_card_le (biUnion_subset.mpr fun Q h => (p.1 Q h).2.1) ?_
  rw [card_biUnion (t := id) (fun i hi j hj => p.2 i hi j hj)]
  have eq : ∑ a ∈ A, (id a).card = ∑ _a ∈ A, 4 := sum_congr rfl (fun a h => (p.1 a h).1)
  rw [eq,sum_const,smul_eq_mul,c,size,mul_comm]
