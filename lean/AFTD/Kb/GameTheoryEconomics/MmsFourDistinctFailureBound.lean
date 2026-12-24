import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsMatchedFourFailureBound
import AFTD.Kb.GameTheoryEconomics.MmsTwoWinsCommonDeletionBound
import AFTD.Kb.GameTheoryEconomics.MmsThreeDistinctFailureBound
import AFTD.Kb.Tcs.Order

/-!
# mms_four_distinct_failure_bound

Topic: fair_division   Node: a997f02c5581

Provenance: helper lemma. OP-4106, session 4 of subadditive_half_mms, proposed intermediate step in the label counting route. For three agents see mms_three_distinct_failure_bound and mms_three_label_extension. Compare arXiv:2502.05141, Theorem 1 for four-agent existence, arXiv:2612.31277 §4. Experiments 75865 and 75866 test the broader extension question.

Consider four agents each having n pairwise disjoint classes on m goods with one monotone self-dual winning rule per class. Consider tuples of one label per agent with four pairwise distinct winning predicates on the whole ground set, but for which it is impossible to give the four agents pairwise disjoint winning sets for those labels. There is an absolute natural constant c such that for every such instance, the size of any set of these failed tuples is at most c times n squared.
-/

set_option maxHeartbeats 480000
set_option maxRecDepth 10000
namespace MmsQuad
open MmsTrio Classical Finset
noncomputable section

variable {α : Type} [DecidableEq α] {n : ℕ}

def Fail (x y u v : Rule α) :=
  u.W ≠ v.W ∧ ¬∃ A B L M,
      x.W A ∧ y.W B ∧ u.W L ∧ v.W M ∧
      Disjoint A B ∧ Disjoint A L ∧ Disjoint A M ∧ Disjoint B L ∧ Disjoint B M ∧ Disjoint L M

abbrev Box := Fin 10 × Fin 60
abbrev Quad (n : ℕ) := Fin 4 → Fin n

def stack (a : Fin n) (w : Fin 10 → Fin n) (f : Box → Fin n) : Finset (Triple n) :=
  univ.image fun p => (a,w p.1,f p)

lemma stack_limit (x : Rule α) (Y : Row α n) (R : Fin n → Finset α)
    (dis : Pairwise fun i j => Disjoint (R i) (R j))
    (a : Fin n) (w : Fin 10 → Fin n) (hw : Function.Injective w)
    (f : Box → Fin n) (T : Finset (Triple n)) (sub : T ⊆ stack a w f)
    (loses : ∀ p ∈ T, ¬trimmed x (Y.atL p.2.1) (R p.2.2)) :
    T.card ≤ 110 := by
  let B := univ.filter fun i => 6 ≤ (cuts x R (Y.atL (w i))).card
  have sb : B.card ≤ 1 := card_le_one.mpr fun _ h _ g =>
    hw (single_large x Y R dis (mem_filter.mp h).2 (mem_filter.mp g).2)
  let F (i : Fin 10) := T.filter fun p => p.2.1 = w i
  have u : T ⊆ univ.biUnion F := by
    intro p hp
    obtain ⟨t,_,ht⟩ := mem_image.mp (sub hp)
    exact mem_biUnion.mpr ⟨t.1,mem_univ _,mem_filter.mpr ⟨hp,by rw [←ht]⟩⟩
  have lim (i : Fin 10) : (F i).card ≤ 5 + if i ∈ B then 60 else 0 := by
    split
    · have sub' : F i ⊆ (univ : Finset (Fin 60)).image (fun t => (a,w i,f (i,t))) := by
        intro p hp
        obtain ⟨h,g⟩ := mem_filter.mp hp
        obtain ⟨⟨j,t⟩,_,rfl⟩ := mem_image.mp (sub h)
        have : j = i := hw g
        subst j
        exact mem_image.mpr ⟨t,mem_univ _,rfl⟩
      exact (card_le_card sub').trans (card_image_le.trans (by simp))
    next h =>
      have c : (cuts x R (Y.atL (w i))).card < 6 :=
        Nat.lt_of_not_le fun b => h (mem_filter.mpr ⟨mem_univ _,b⟩)
      apply le_trans _ (show (cuts x R (Y.atL (w i))).card ≤ 5+0 by omega)
      refine card_le_card_of_injOn (fun p => p.2.2) ?_ ?_
      · intro p hp
        obtain ⟨s,t⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem_univ _,by rw [←t]; exact loses _ s⟩
      intro p hp q hq r
      obtain ⟨s,t⟩ := mem_filter.mp hp
      obtain ⟨d,e⟩ := mem_filter.mp hq
      obtain ⟨u,_,pu⟩ := mem_image.mp (sub s)
      obtain ⟨v,_,qv⟩ := mem_image.mp (sub d)
      exact Prod.ext (by rw [←pu,←qv]) (Prod.ext (t.trans e.symm) r)
  have b := sum_le_sum (s:=univ) fun i _ => lim i
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,card_univ,Fintype.card_fin,
    filter_mem_eq_inter,univ_inter,smul_eq_mul,smul_eq_mul] at b
  exact (card_le_card u).trans (card_biUnion_le.trans (b.trans (by omega)))

lemma stack_size (a : Fin n) (w : Fin 10 → Fin n) (f : Box → Fin n) (hf : Function.Injective f) :
    (stack a w f).card = 600 := by
  unfold stack
  rw [card_image_of_injective _ (show Function.Injective (fun p : Box => (a,w p.1,f p)) from
    fun _ _ e => hf (congrArg (fun p => p.2.2) e)),card_univ]
  simp [Box]

lemma stack_abstract (x : Rule α) (Y U Z : Row α n)
    (a : Fin n) (w : Fin 10 → Fin n) (hw : Function.Injective w)
    (f : Box → Fin n) (S : Finset (Triple n)) (sub : S ⊆ stack a w f)
    (bad : ∀ p ∈ S, Fail x (Y.atL p.2.1) (U.atL p.2.2) (Z.atL p.2.2)) :
    S.card ≤ 5*110 := by
  let ok (R : Fin n → Finset α) (i : Fin n) := fit (U.atL i) (Z.atL i) (R i)
  have limit (R : Fin n → Finset α) (rd : Pairwise fun i j => Disjoint (R i) (R j)) :
      (S.filter fun p => ok R p.2.2).card ≤ 110 := by
    apply stack_limit x Y R rd a w hw f _ ((filter_subset _ _).trans sub)
    intro p hp
    obtain ⟨e,L,M,l,m,ds,sl,sm⟩ := mem_filter.mp hp
    rintro ⟨A,B,aa,b,ab,ar,br⟩
    exact (bad _ e).2 ⟨A,B,L,M,aa,b,l,m,ab,ar.mono_right sl,ar.mono_right sm,
      br.mono_right sl,br.mono_right sm,ds⟩
  have q := mark_count (L:=110) S (fun b => ok (area U Z b)) (ok (fun i => (Z.atL i).C))
    (fun p hp b hb => area_choice U Z _ (bad p hp).1 b hb)
    (fun b => limit _ (area_dis U Z b)) (limit _ (fun i j e => Z.sep i j e))
  exact q

lemma stack_mem (a : Fin n) (w : Fin 10 → Fin n) (f : Box → Fin n) {p : Triple n}
    (hp : p ∈ stack a w f) : ∃ t : Box, (a,w t.1,f t) = p := by
  obtain ⟨t,_,e⟩ := mem_image.mp hp
  exact ⟨t,e⟩

lemma stack_no {S : Finset (Triple n)} (sz : S.card = 600) (ub : S.card ≤ 5*110) : False := by omega

lemma stack_impossible (x : Rule α) (Y U V : Row α n)
    (a : Fin n) (w : Fin 10 → Fin n) (hw : Function.Injective w)
    (f g : Box → Fin n) (hf : Function.Injective f) (hg : Function.Injective g)
    (h : ∀ t, Fail x (Y.atL (w t.1)) (U.atL (f t)) (V.atL (g t))) : False := by
  obtain ⟨σ,hs⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  let Z : Row α n := ⟨fun i => V.atL (σ i),fun _ _ e => V.sep _ _ (σ.injective.ne e)⟩
  apply stack_no (stack_size a w f hf)
  apply stack_abstract x Y U Z a w hw f _ (Subset.refl _)
  intro p hp
  obtain ⟨t,e⟩ := stack_mem a w f hp
  rw [←e]
  change Fail x (Y.atL (w t.1)) (U.atL (f t)) (V.atL (σ (f t)))
  rw [hs]
  exact h t

def Rich (E : Finset (Quad n)) (i j k l : Fin 4) (a b : Fin n) :=
  ∀ A B : Finset (Fin n), A.card ≤ 600 → B.card ≤ 600 →
    ∃ p ∈ E, p i = a ∧ p j = b ∧ p k ∉ A ∧ p l ∉ B

lemma stack_choice (E : Finset (Quad n)) (i j k l : Fin 4) (a : Fin n)
    (w : Fin 10 → Fin n) (h : ∀ r, Rich E i j k l a (w r)) :
    ∃ p : Box → Quad n, (∀ t, p t ∈ E ∧ p t i = a ∧ p t j = w t.1) ∧
      Function.Injective (fun t => p t k) ∧ Function.Injective (fun t => p t l) := by
  have choose (T : Finset Box) : ∃ p : Box → Quad n,
      (∀ t ∈ T, p t ∈ E ∧ p t i = a ∧ p t j = w t.1) ∧
      Set.InjOn (fun t => p t k) T ∧ Set.InjOn (fun t => p t l) T := by
    induction T using Finset.induction_on with
    | empty => exact ⟨fun _ _ => a,by simp⟩
    | @insert t T ht ih =>
      obtain ⟨p,ph,hk,hl⟩ := ih
      have st : T.card ≤ 600 := (card_le_univ _).trans (by simp [Box])
      obtain ⟨q,hq,qa,qb,nk,nl⟩ := h t.1 (T.image fun v => p v k) (T.image fun v => p v l)
        (card_image_le.trans st) (card_image_le.trans st)
      let r (v : Box) := if v = t then q else p v
      have old (v) (hv : v ∈ T) : r v = p v := if_neg fun e : v = t => ht (e ▸ hv)
      have new : r t = q := if_pos rfl
      have inj (z : Fin 4) (a1 : Set.InjOn (fun v => p v z) T)
          (a2 : q z ∉ T.image (fun v => p v z)) :
          Set.InjOn (fun v => r v z) (insert t T : Finset Box) := by
        intro u hu v hv e
        change r u z = r v z at e
        rcases mem_insert.mp hu with rfl|s <;> rcases mem_insert.mp hv with rfl|d
        · rfl
        · rw [new,old _ d] at e
          exact (a2 (mem_image.mpr ⟨v,d,e.symm⟩)).elim
        · rw [old _ s,new] at e
          exact (a2 (mem_image.mpr ⟨u,s,e⟩)).elim
        rw [old _ s,old _ d] at e
        exact a1 s d e
      refine ⟨r,?_,inj _ hk nk,inj _ hl nl⟩
      intro v hv
      rcases mem_insert.mp hv with rfl|s
      · rw [new]
        exact ⟨hq,qa,qb⟩
      rw [old _ s]
      exact ph v s
  obtain ⟨p,b,c,d⟩ := choose univ
  exact ⟨p,fun t => b t (mem_univ _), fun _ _ e => c (mem_univ _) (mem_univ _) e,
    fun _ _ e => d (mem_univ _) (mem_univ _) e⟩


def Order (i j k l : Fin 4) := i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
  ∀ r, r = i ∨ r = j ∨ r = k ∨ r = l

instance (i j k l : Fin 4) : Decidable (Order i j k l) := by unfold Order; infer_instance

def Excluded (F : Fin 4 → Row α n) (E : Finset (Quad n)) :=
  ∀ p ∈ E, (Pairwise fun i j => ((F i).atL (p i)).W ≠ ((F j).atL (p j)).W) ∧
    ¬∃ X : Fin 4 → Finset α, (∀ i, ((F i).atL (p i)).W (X i)) ∧
      Pairwise fun i j => Disjoint (X i) (X j)

lemma unpack {F : Fin 4 → Row α n} {E : Finset (Quad n)} {i j k l : Fin 4}
    (h : Excluded F E) (o : Order i j k l) {p : Quad n} (hp : p ∈ E) :
    Fail ((F i).atL (p i)) ((F j).atL (p j)) ((F k).atL (p k)) ((F l).atL (p l)) := by
  obtain ⟨ij,ik,il,jk,jl,kl,all⟩ := o
  refine ⟨(h p hp).1 kl,?_⟩
  rintro ⟨A,B,L,M,a,b,d,e,ab,al,am,bl,bm,lm⟩
  let X (r : Fin 4) := if r = i then A else if r = j then B else if r = k then L else M
  have ai : X i = A := by simp [X]
  have bj : X j = B := by simp [X,ij.symm]
  have lk : X k = L := by simp [X,ik.symm,jk.symm]
  have ml : X l = M := by simp [X,il.symm,jl.symm,kl.symm]
  apply (h p hp).2
  refine ⟨X,?_,?_⟩
  · intro r
    rcases all r with rfl|rfl|rfl|rfl
    · rwa [ai]
    · rwa [bj]
    · rwa [lk]
    rwa [ml]
  intro r s rs
  rcases all r with rfl|rfl|rfl|rfl <;> rcases all s with rfl|rfl|rfl|rfl <;>
    first | exact (rs rfl).elim | (simp only [ai,bj,lk,ml]; first | assumption | symm; assumption)

lemma rich_limit {F : Fin 4 → Row α n} {E : Finset (Quad n)} {i j k l : Fin 4}
    (h : Excluded F E) (o : Order i j k l) (a : Fin n) :
    (univ.filter fun b => Rich E i j k l a b).card ≤ 10 := by
  let B := univ.filter fun b => Rich E i j k l a b
  by_contra! u
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin 10) (β:=↥B)
    (by rw [Fintype.card_fin,Fintype.card_coe]; exact u.le)
  let w (t) := (e t).val
  have s (t) : Rich E i j k l a (w t) := (mem_filter.mp (e t).property).2
  obtain ⟨p,r,v,d⟩ := stack_choice E i j k l a w s
  apply stack_impossible ((F i).atL a) (F j) (F k) (F l) a w
    (fun _ _ eq => e.injective (Subtype.ext eq)) _ _ v d
  intro t
  have m := unpack h o (r t).1
  rw [(r t).2.1,(r t).2.2] at m
  exact m

lemma inject {p q : Quad n} {i j k l : Fin 4} (o : Order i j k l)
    (a : p i = q i) (b : p j = q j) (c : p k = q k) (d : p l = q l) : p = q := by
  funext t
  rcases o.2.2.2.2.2.2 t with rfl|rfl|rfl|rfl <;> assumption

lemma same_pair {F : Fin 4 → Row α n} {E : Finset (Quad n)} {i j k l : Fin 4}
    (h : Excluded F E) (o : Order i j k l) (T : Finset (Quad n)) (sub : T ⊆ E)
    (pairing : ∀ p ∈ T, ∀ q ∈ T, p i = q i ↔ p j = q j) :
    T.card ≤ 30*n^2 := by
  let D := T.image fun p => (p i,p j)
  have prop (u : ↥D) (v : ↥D) : u.val.1 = v.val.1 ↔ u.val.2 = v.val.2 := by
    obtain ⟨p,r,t⟩ := mem_image.mp u.property
    obtain ⟨q,s,d⟩ := mem_image.mp v.property
    rw [←t,←d]
    exact pairing p r q s
  obtain ⟨σ,hs⟩ := Equiv.Perm.exists_extending_pair (fun u : ↥D => u.val.1)
    (fun u => u.val.2) (fun u v e => Subtype.ext (Prod.ext e ((prop u v).mp e)))
    (fun u v e => Subtype.ext (Prod.ext ((prop u v).mpr e) e))
  let t (p : Quad n) := (p k,p l,p i)
  have eq : (T.image t).card = T.card := by
    refine card_image_of_injOn ?_
    intro p hp q hq u
    have pi : p i = q i := congrArg (fun r => r.2.2) u
    exact inject o pi ((pairing p hp q hq).mp pi) (congrArg Prod.fst u) (congrArg (fun r => r.2.1) u)
  rw [←eq]
  apply mms_matched_four_failure_bound n
    (fun a => ((F k).atL a).C) (fun a => ((F l).atL a).C)
    (fun a => ((F i).atL a).C) (fun a => ((F j).atL (σ a)).C)
    (fun a => ((F k).atL a).W) (fun a => ((F l).atL a).W)
    (fun a => ((F i).atL a).W) (fun a => ((F j).atL (σ a)).W)
    (fun a b => (F l).sep a b) (fun a b => (F i).sep a b)
    (fun _ _ e => (F j).sep _ _ (σ.injective.ne e))
    (fun _ => ((F k).atL _).dual) (fun _ => ((F l).atL _).dual)
    (fun _ => ((F i).atL _).dual) (fun _ => ((F j).atL _).dual)
  intro r hr
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
  have g : σ (p i) = p j := hs ⟨(p i,p j),mem_image.mpr ⟨p,hp,rfl⟩⟩
  change Fail ((F k).atL (p k)) ((F l).atL (p l)) ((F i).atL (p i)) ((F j).atL (σ (p i)))
  rw [g]
  apply unpack h _ (sub hp)
  obtain ⟨a,b,c,d,e,f,g⟩ := o
  exact ⟨f,b.symm,d.symm,c.symm,e.symm,a,fun r => by specialize g r; tauto⟩


lemma index_sets {β : Type} (A : β → Finset (Fin n)) {m : ℕ} (pos : 0 < m)
    (size : ∀ b, (A b).card ≤ m) :
    ∃ f : β → Fin n → Fin m, ∀ b, Set.InjOn (f b) (A b) := by
  have get (b) : ∃ f : Fin n → Fin m, Set.InjOn f (A b) := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=↥(A b)) (β:=Fin m)
      (by simpa using size b)
    refine ⟨fun a => if h : a ∈ A b then e ⟨a,h⟩ else ⟨0,pos⟩,?_⟩
    intro a ha c hc eq
    simp only [dif_pos (show a ∈ A b from ha),dif_pos (show c ∈ A b from hc)] at eq
    exact congrArg Subtype.val (e.injective eq)
  choose f h using get
  exact ⟨f,h⟩

lemma rich_bound {F : Fin 4 → Row α n} {E : Finset (Quad n)} {i j k l : Fin 4}
    (h : Excluded F E) (o : Order i j k l) :
    (E.filter fun p => Rich E i j k l (p i) (p j)).card ≤ 3000*n^2 := by
  have rev : Order j i k l := by
    obtain ⟨a,b,c,d,e,f,g⟩ := o
    exact ⟨a.symm,d,e,b,c,f,fun r => by specialize g r; tauto⟩
  obtain ⟨f,hf⟩ := index_sets _ (by decide : 0 < 10) (rich_limit h o)
  obtain ⟨g,hg⟩ := index_sets _ (by decide : 0 < 10) (rich_limit h rev)
  let T := E.filter fun p => Rich E i j k l (p i) (p j)
  have te : T ⊆ E := filter_subset _ _
  have s (p) (hp : p ∈ T) : Rich E i j k l (p i) (p j) := (mem_filter.mp hp).2
  have t (p) (hp : p ∈ T) : Rich E j i k l (p j) (p i) := by
    intro A B a b
    obtain ⟨r,c,d,e,u,v⟩ := s p hp A B a b
    exact ⟨r,c,e,d,u,v⟩
  let col (p : Quad n) := (f (p i) (p j), g (p j) (p i))
  let S (z) := T.filter fun p => col p = z
  have eq : T.card = ∑ z, (S z).card := card_eq_sum_card_fiberwise (f:=col) (fun _ _ => mem_univ _)
  have lim (z) : (S z).card ≤ 30*n^2 := by
    apply same_pair h o _ ((filter_subset _ _).trans te)
    intro p hp q hq
    obtain ⟨a,b⟩ := mem_filter.mp hp
    obtain ⟨c,d⟩ := mem_filter.mp hq
    have e : f (p i) (p j) = f (q i) (q j) := congrArg Prod.fst (b.trans d.symm)
    have r : g (p j) (p i) = g (q j) (q i) := congrArg Prod.snd (b.trans d.symm)
    constructor
    · intro u
      rw [←u] at e
      exact hf _ (mem_filter.mpr ⟨mem_univ _,s p a⟩)
        (mem_filter.mpr ⟨mem_univ _,by rw [u]; exact s q c⟩) e
    intro u
    rw [←u] at r
    exact hg _ (mem_filter.mpr ⟨mem_univ _,t p a⟩)
      (mem_filter.mpr ⟨mem_univ _,by rw [u]; exact t q c⟩) r
  rw [eq]
  have b := sum_le_sum (s:=univ) fun z _ => lim z
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul] at b
  exact b.trans_eq (by ring)


abbrev Menus (n : ℕ) := Fin n × Fin n → Finset (Fin n)

def small (A : Menus n) := ∀ z, (A z).card ≤ 600

def arrowAt (i j : Fin 4) (A : Menus n) (p : Quad n) := p j ∈ A (p 0,p i)

lemma split {F : Fin 4 → Row α n} {E : Finset (Quad n)} {i j k : Fin 4}
    (h : Excluded F E) (o : Order 0 i j k) :
    ∃ (A B : Menus n) (T : Finset (Quad n)), small A ∧ small B ∧ T.card ≤ 3000*n^2 ∧
      ∀ p ∈ E, p ∈ T ∨ arrowAt i j A p ∨ arrowAt i k B p := by
  have c (z : Fin n × Fin n) : ∃ A B : Finset (Fin n), A.card ≤ 600 ∧ B.card ≤ 600 ∧
      (¬Rich E 0 i j k z.1 z.2 → ∀ p ∈ E, p 0 = z.1 → p i = z.2 → p j ∈ A ∨ p k ∈ B) := by
    by_cases r : Rich E 0 i j k z.1 z.2
    · exact ⟨∅,∅,by simp,by simp,fun u => (u r).elim⟩
    unfold Rich at r
    push Not at r
    obtain ⟨A,B,a,b,u⟩ := r
    refine ⟨A,B,a,b,fun _ p hp e f => ?_⟩
    by_cases x : p j ∈ A
    · exact Or.inl x
    exact Or.inr (u p hp e f x)
  choose A B a b d using c
  refine ⟨A,B,_,a,b,rich_bound h o,?_⟩
  intro p hp
  by_cases r : Rich E 0 i j k (p 0) (p i)
  · exact Or.inl (mem_filter.mpr ⟨hp,r⟩)
  exact Or.inr (d (p 0,p i) r p hp rfl rfl)

def path (E : Finset (Quad n)) (i j k : Fin 4) (A B : Menus n) :=
  E.filter fun p => arrowAt i j A p ∧ arrowAt j k B p

lemma path_bound (E : Finset (Quad n)) {i j k : Fin 4} (o : Order 0 i j k)
    {A B : Menus n} (a : small A) (b : small B) :
    (path E i j k A B).card ≤ 360000*n^2 := by
  obtain ⟨f,hf⟩ := index_sets A (by decide : 0 < 600) a
  obtain ⟨g,hg⟩ := index_sets B (by decide : 0 < 600) b
  let t (p : Quad n) := ((p 0,p i), f (p 0,p i) (p j),g (p 0,p j) (p k))
  have q : (path E i j k A B).card ≤ (univ : Finset ((Fin n × Fin n) × Fin 600 × Fin 600)).card := by
    refine card_le_card_of_injOn t (fun _ _ => mem_univ _) ?_
    intro p hp r hr e
    obtain ⟨_,x,y⟩ := mem_filter.mp hp
    obtain ⟨_,v,w⟩ := mem_filter.mp hr
    unfold arrowAt at x y v w
    have ab : (p 0,p i) = (r 0,r i) := congrArg Prod.fst e
    have z : p 0 = r 0 := congrArg Prod.fst ab
    have s : p i = r i := congrArg Prod.snd ab
    have j1 : f (p 0,p i) (p j) = f (r 0,r i) (r j) := congrArg (fun t => t.2.1) e
    have k1 : g (p 0,p j) (p k) = g (r 0,r j) (r k) := congrArg (fun t => t.2.2) e
    rw [ab] at x j1
    have j2 : p j = r j := hf _ x v j1
    rw [z,j2] at y k1
    exact inject o z s j2 (hg _ y w k1)
  rw [card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin] at q
  exact q.trans_eq (by ring)


lemma nine {β : Type} [DecidableEq β] (E A B C D H J K L M : Finset β)
    (m r : ℕ) (a : A.card ≤ m) (b : B.card ≤ m) (c : C.card ≤ m)
    (d : D.card ≤ r) (h : H.card ≤ r) (j : J.card ≤ r) (k : K.card ≤ r)
    (l : L.card ≤ r) (u : M.card ≤ r)
    (all : ∀ p ∈ E, p ∈ A ∨ p ∈ B ∨ p ∈ C ∨ p ∈ D ∨ p ∈ H ∨ p ∈ J ∨
      p ∈ K ∨ p ∈ L ∨ p ∈ M) : E.card ≤ 3*m + 6*r := by
  have w : E ⊆ A ∪ (B ∪ (C ∪ (D ∪ (H ∪ (J ∪ (K ∪ (L ∪ M))))))) := by
    intro p hp
    simp only [mem_union]
    exact all p hp
  apply (card_le_card w).trans
  rw [show 3*m+6*r = m+(m+(m+(r+(r+(r+(r+(r+r))))))) by ring]
  apply (card_union_le _ _).trans
  apply Nat.add_le_add a
  apply (card_union_le _ _).trans
  apply Nat.add_le_add b
  apply (card_union_le _ _).trans
  apply Nat.add_le_add c
  apply (card_union_le _ _).trans
  apply Nat.add_le_add d
  apply (card_union_le _ _).trans
  apply Nat.add_le_add h
  apply (card_union_le _ _).trans
  apply Nat.add_le_add j
  apply (card_union_le _ _).trans
  apply Nat.add_le_add k
  exact (card_union_le _ _).trans (Nat.add_le_add l u)

lemma bound (F : Fin 4 → Row α n) (E : Finset (Quad n)) (h : Excluded F E) :
    E.card ≤ 2169000*n^2 := by
  obtain ⟨ab,ac,X,x,y,u,w⟩ := split h (by decide : Order 0 1 2 3)
  obtain ⟨ba,bc,Y,b,c,v,r⟩ := split h (by decide : Order 0 2 1 3)
  obtain ⟨ca,cb,Z,d,e,t,s⟩ := split h (by decide : Order 0 3 1 2)
  rw [show 2169000*n^2 = 3*(3000*n^2) + 6*(360000*n^2) by ring]
  apply nine E X Y Z _ _ _ _ _ _ _ _ u v t
    (path_bound E (by decide : Order 0 1 2 3) x c)
    (path_bound E (by decide : Order 0 1 3 2) y e)
    (path_bound E (by decide : Order 0 2 1 3) b y)
    (path_bound E (by decide : Order 0 2 3 1) c d)
    (path_bound E (by decide : Order 0 3 1 2) d x)
    (path_bound E (by decide : Order 0 3 2 1) e b)
  intro p hp
  simp only [path,mem_filter,hp,true_and]
  specialize w p hp
  specialize r p hp
  specialize s p hp
  tauto

end
end MmsQuad

theorem mms_four_distinct_failure_bound :
    ∃ c : ℕ, ∀ (n m : ℕ)
      (C : Fin 4 → Fin n → Finset (Fin m))
      (W : Fin 4 → Fin n → Finset (Fin m) → Prop),
      (∀ i, Pairwise fun j k => Disjoint (C i j) (C i k)) →
      (∀ i j, mms_self_dual (C i j) (W i j)) →
      ∀ E : Finset (Fin 4 → Fin n),
      (∀ p ∈ E, (Pairwise fun i j => W i (p i) ≠ W j (p j)) ∧
        ¬∃ X : Fin 4 → Finset (Fin m), (∀ i, W i (p i) (X i)) ∧
          Pairwise fun i j => Disjoint (X i) (X j)) →
      E.card ≤ c*n^2 := by
  refine ⟨2169000,?_⟩
  intro n m C W sep dual E bad
  let F (i) := MmsTrio.make n (C i) (W i) (sep i) (dual i)
  exact MmsQuad.bound F E bad
