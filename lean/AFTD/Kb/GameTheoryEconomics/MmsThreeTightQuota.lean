import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsThreeTightReplacement
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks

/-!
# mms_three_tight_quota

Topic: fair_division   Node: e53d11abbf30

Provenance: helper lemma. OP-4106, IN-2838, session 1 of subadditive_half_mms_five. Related results in arXiv:2502.05141 and arXiv:2612.31277 §4. See state/campaigns/subadditive_half_mms_five/quota.md and experiment 80553. Compare mms_three_equal_wins at 3k classes.

There are three rows of arbitrary winning predicates on finite subsets of a finite set. Each row has 3k−1 pairwise disjoint classes for a natural k. On every split of each class at least one part wins, and the empty set never wins. Suppose two distinct rows can take 2k and k wins, respectively, all disjoint. Then all three can take k disjoint wins each, with all 3k wins mutually disjoint.
-/

namespace MmsDouble
open Finset
open scoped Classical
noncomputable section

variable {α β : Type} [DecidableEq α]
variable {n k : ℕ}
variable {G H S T U : Finset α}

section
variable {ι : Type} {W : ι → Finset α → Prop} {i : ι}

def Pack (W : ι → Finset α → Prop) (n : ℕ) (i : ι) (G : Finset α) :=
  ∃ f : Fin n → Finset α, (∀ t, W i (f t)) ∧ (∀ t, f t ⊆ G) ∧
    Pairwise fun a b => Disjoint (f a) (f b)

omit [DecidableEq α] in
theorem Pack.up (s : Pack W n i G) (u : G ⊆ H) : Pack W n i H := by
  obtain ⟨f,w,h,d⟩ := s
  exact ⟨f,w,fun t => (h t).trans u,d⟩

omit [DecidableEq α] in
theorem pick {L : Finset β} (f : β → Finset α) (c : k ≤ L.card)
    (d : Pairwise fun a b => Disjoint (f a) (f b))
    (w : ∀ t ∈ L, W i (f t)) (s : ∀ t ∈ L, f t ⊆ S) : Pack W k i S := by
  obtain ⟨A,a,b⟩ := exists_subset_card_eq c
  let e : Fin k ≃ ↥A := (Fintype.equivFinOfCardEq (by simp [b])).symm
  refine ⟨fun x => f (e x),fun x => w _ (a (e x).property),fun x => s _ (a (e x).property),?_⟩
  exact fun _ _ h => d (fun eq => h (e.injective (Subtype.ext eq)))

theorem subfamily {f : Fin n → Finset α}
    (w : ∀ t, W i (f t)) (d : Pairwise fun a b => Disjoint (f a) (f b))
    {L : Finset (Fin n)} (c : k ≤ L.card) : Pack W k i (L.biUnion f) :=
  pick f c d (fun t _ => w t) (fun _ h => subset_biUnion_of_mem f h)

end
variable {W : Fin 3 → Finset α → Prop} {i j l : Fin 3}

def Stop (W : Fin 3 → Finset α → Prop) (k : ℕ) :=
  ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
    ∀ A B D, Pack W k i A → Pack W k j B → Pack W k l D →
      Disjoint A B → Disjoint A D → Disjoint B D → False

def Stock (W : Fin 3 → Finset α → Prop) (k : ℕ)
    (G : Finset α) (i j : Fin 3) :=
  ∃ A B, A ∪ B ⊆ G ∧ Pack W (2*k) i A ∧ Pack W k j B ∧ Disjoint A B

def Least (W : Fin 3 → Finset α → Prop) (k : ℕ) (G : Finset α) :=
  ∀ H ⊆ G, ∀ i j, i ≠ j → Stock W k H i j → G ⊆ H

def touch {n : ℕ} (C : Fin n → Finset α) (G : Finset α) :=
  univ.filter fun a => ¬ Disjoint (C a) G

theorem touched {n : ℕ} {C : Fin n → Finset α} {t} :
    t ∈ touch C S ↔ ¬ Disjoint (C t) S := by simp [touch]

theorem touch_up {n : ℕ} {C : Fin n → Finset α} (u : S ⊆ G) :
    touch C S ⊆ touch C G :=
  fun _ h => touched.mpr fun d => touched.mp h (d.mono_right u)

theorem thin {n : ℕ} {C : Fin n → Finset α}
    (d : Pairwise fun a b => Disjoint (C a) (C b))
    {L : Finset (Fin n)} (s : S ⊆ L.biUnion C) : touch C S ⊆ L := by
  intro t h
  by_contra no
  apply touched.mp h
  exact Disjoint.mono_right s ((disjoint_biUnion_right _ _ _).mpr fun a ha =>
    d (fun e => no (e.symm ▸ ha)))

theorem gather {n : ℕ} (C : Fin n → Finset α) (A B : Finset α)
    (f : Fin (2*k) → Finset α) (incl : A ⊆ univ.biUnion f ∪ B)
    (b : k + 1 ≤ (touch C B).card)
    (h : ∀ L : Finset (Fin (2*k)), L.card = k →
      (touch C (L.biUnion f ∪ B)).card ≤ 2*k) :
    (touch C A).card ≤ 2*k := by
  have le : (touch C B).card ≤ 2*k := by
    obtain ⟨L,_,e⟩ := exists_subset_card_eq
      (show k ≤ (univ : Finset (Fin (2*k))).card by simp; omega)
    exact (card_le_card (touch_up subset_union_right)).trans (h L e)
  by_contra! big
  let Z := touch C A \ touch C B
  have z : 2*k + 1 - (touch C B).card ≤ Z.card := by
    have := le_card_sdiff (touch C B) (touch C A)
    unfold Z
    omega
  obtain ⟨J,u,e⟩ := exists_subset_card_eq z
  have hit (t : ↥J) : ∃ a, ¬ Disjoint (C t) (f a) := by
    obtain ⟨v,w⟩ := mem_sdiff.mp (u t.property)
    obtain ⟨p,q,r⟩ := not_disjoint_iff.mp (touched.mp v)
    have nb := not_not.mp (mt touched.mpr w)
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp ((mem_union.mp (incl r)).resolve_right
      (disjoint_left.mp nb q))
    exact ⟨a,not_disjoint_iff.mpr ⟨p,q,ha⟩⟩
  choose g hg using hit
  have small : (univ.image g).card ≤ k := card_image_le.trans (by rw [card_univ,Fintype.card_coe]; omega)
  obtain ⟨L,r,_,c⟩ := exists_subsuperset_card_eq (subset_univ _) small
    (by simp; omega)
  have cov : J ∪ touch C B ⊆ touch C (L.biUnion f ∪ B) := by
    apply union_subset _ (touch_up subset_union_right)
    intro a ha
    let t : ↥J := ⟨a,ha⟩
    have m := r (mem_image_of_mem g (mem_univ t))
    exact touched.mpr fun q => hg t (q.mono_right
      ((subset_biUnion_of_mem f m).trans subset_union_left))
  have count := (card_le_card cov).trans (h L c)
  rw [card_union_of_disjoint (Disjoint.mono_left u sdiff_disjoint)] at count
  omega

variable {C : Fin 3 → Fin (3*k-1) → Finset α}

def labels (W : Fin 3 → Finset α → Prop) (C : Fin 3 → Fin (3*k-1) → Finset α)
    (i : Fin 3) (S : Finset α) := univ.filter fun t => W i (C i t ∩ S)

theorem inlabels {t} : t ∈ labels W C i S ↔ W i (C i t ∩ S) := by simp [labels]

theorem labels_touch (ne : ∀ i, ¬ W i ∅) :
    labels W C i S ⊆ touch (C i) S := by
  intro t ht
  apply touched.mpr
  intro d
  exact ne _ ((disjoint_iff_inter_eq_empty.mp d) ▸ inlabels.mp ht)

theorem force (cut : mms_cut_blocks W C) (bad : Stop W k)
    (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (p : Pack W k i S) (q : Pack W k j T) (st : Disjoint S T) :
    2*k ≤ (labels W C l (S ∪ T)).card := by
  by_contra! no
  let L := labels W C l (S ∪ T)
  have big : k ≤ ((univ : Finset (Fin (3*k-1))) \ L).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    unfold L
    omega
  let f (t) := C l t \ (S ∪ T)
  let M := (univ \ L).biUnion f
  have r : Pack W k l M := by
    apply pick f big (fun _ _ h => Disjoint.mono sdiff_subset sdiff_subset ((cut l).1 h))
    · exact fun t h => ((cut l).2 t _).resolve_left fun w =>
        (mem_sdiff.mp h).2 (inlabels.mpr w)
    exact fun _ h => subset_biUnion_of_mem f h
  have d : Disjoint (S ∪ T) M := (disjoint_biUnion_right _ _ _).mpr fun _ _ => disjoint_sdiff
  exact bad i j l ij il jl S T M p q r st (disjoint_union_left.mp d).1 (disjoint_union_left.mp d).2

theorem slice (cut : mms_cut_blocks W C) {L : Finset (Fin (3*k-1))}
    (u : L ⊆ labels W C i S) (e : n ≤ L.card) :
    Pack W n i ((L.biUnion (C i)) ∩ S) := by
  apply pick (fun t => C i t ∩ S) e
    (fun _ _ h => Disjoint.mono inter_subset_left inter_subset_left ((cut i).1 h))
    (fun _ h => inlabels.mp (u h))
  exact fun t h => inter_subset_inter (subset_biUnion_of_mem _ h) (Subset.refl _)

theorem move (cut : mms_cut_blocks W C) (bad : Stop W k) (mn : Least W k G)
    (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (p : Pack W k i S) (q : Pack W k j T) (r : Pack W k i U)
    (st : Disjoint S T) (su : Disjoint S U) (tu : Disjoint T U)
    (g : S ∪ T ∪ U ⊆ G) :
    Stock W k G l i ∧ (touch (C l) (S ∪ T)).card ≤ 2*k ∧
      k + 1 ≤ (touch (C l) T).card := by
  obtain ⟨L,u,c⟩ := exists_subset_card_eq (force cut bad ij il jl p q st)
  let A := L.biUnion (C l) ∩ (S ∪ T)
  have a : Pack W (2*k) l A := slice cut u c.ge
  have au : Disjoint A U := Disjoint.mono_left inter_subset_right (disjoint_union_left.mpr ⟨su,tu⟩)
  have sub : A ∪ U ⊆ G := (union_subset_union inter_subset_right (Subset.refl _)).trans g
  have cover := mn _ sub l i il.symm ⟨A,U,Subset.rfl,a,r,au⟩
  have incl : S ∪ T ⊆ L.biUnion (C l) := by
    intro x hx
    have h := cover (g (mem_union_left _ hx))
    exact (mem_inter.mp ((mem_union.mp h).resolve_right
      (disjoint_left.mp (disjoint_union_left.mpr ⟨su,tu⟩) hx))).1
  refine ⟨⟨A,U,sub,a,r,au⟩,(card_le_card (thin (cut l).1 incl)).trans c.le,?_⟩
  by_contra! low
  have many : k ≤ (L \ touch (C l) T).card := by
    have := le_card_sdiff (touch (C l) T) L
    omega
  have z := slice cut (sdiff_subset.trans u) many
  have dt : Disjoint T ((L \ touch (C l) T).biUnion (C l)) := by
    refine (disjoint_biUnion_right _ _ _).mpr fun x h => ?_
    exact (not_not.mp (mt touched.mpr (mem_sdiff.mp h).2)).symm
  exact bad j i l ij.symm jl il T U _ q r z tu (dt.mono_right inter_subset_left)
    (Disjoint.mono_right inter_subset_right (disjoint_union_left.mpr ⟨su,tu⟩).symm)

theorem rotate (cut : mms_cut_blocks W C) (bad : Stop W k) (mn : Least W k G)
    (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (stock : Stock W k G i j) :
    Stock W k G l i ∧ (touch (C l) G).card ≤ 2*k ∧
      ∃ S T U, S ⊆ G ∧ T ⊆ G ∧ U ⊆ G ∧ Pack W k i S ∧ Pack W k i T ∧ Pack W k j U ∧
        Disjoint S T ∧ Disjoint S U ∧ Disjoint T U := by
  obtain ⟨A,B,ag,⟨f,w,s,d⟩,q,ab⟩ := stock
  have sub (J : Finset (Fin (2*k))) : J.biUnion f ⊆ A :=
    biUnion_subset.mpr fun t _ => s t
  have incl : G ⊆ univ.biUnion f ∪ B := by
    apply mn _ ((union_subset_union (sub _) (Subset.refl _)).trans ag) i j ij
    exact ⟨_,_,Subset.rfl,subfamily w d (by simp),q,ab.mono_left (sub _)⟩
  have aux (J : Finset (Fin (2*k))) (c : J.card = k) :
      Stock W k G l i ∧ (touch (C l) (J.biUnion f ∪ B)).card ≤ 2*k ∧
      k + 1 ≤ (touch (C l) B).card ∧
      Pack W k i (J.biUnion f) ∧ Pack W k i ((univ \ J).biUnion f) ∧
      Disjoint (J.biUnion f) ((univ \ J).biUnion f) := by
    have p := subfamily w d c.ge
    have r := subfamily w d (show k ≤ (univ \ J).card by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,c]
      omega)
    have st : Disjoint (J.biUnion f) ((univ \ J).biUnion f) := by
      refine (disjoint_biUnion_left _ _ _).mpr fun a ha => (disjoint_biUnion_right _ _ _).mpr fun b hb => ?_
      exact d fun e => (mem_sdiff.mp hb).2 (e ▸ ha)
    have g : J.biUnion f ∪ B ∪ (univ \ J).biUnion f ⊆ G :=
      (union_subset (union_subset_union (sub _) (Subset.refl _))
        ((sub _).trans subset_union_left)).trans ag
    have h := move cut bad mn ij il jl p q r (ab.mono_left (sub _)) st
      (ab.symm.mono_right (sub _)) g
    exact ⟨h.1,h.2.1,h.2.2,p,r,st⟩
  obtain ⟨J,_,c⟩ := exists_subset_card_eq
    (show k ≤ (univ : Finset (Fin (2*k))).card by simp; omega)
  obtain ⟨b,_,h,p,r,st⟩ := aux J c
  obtain ⟨a1,a2⟩ := union_subset_iff.mp ag
  exact ⟨b,gather _ _ _ f incl h (fun L e => (aux L e).2.1),_,_,B,(sub _).trans a1,
    (sub _).trans a1,a2,p,r,q,st,ab.mono_left (sub _),ab.mono_left (sub _)⟩

theorem divide (cut : mms_cut_blocks W C) (bad : Stop W k) (ne : ∀ i, ¬ W i ∅)
    (mn : Least W k G) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (stock : Stock W k G i j) :
    False := by
  obtain ⟨stock2,bl,S,T,U,s,t,u,p,q,r,st,su,tu⟩ := rotate cut bad mn ij il jl stock
  obtain ⟨stock3,bj,_⟩ := rotate cut bad mn il.symm jl.symm ij stock2
  obtain ⟨_,bi,_⟩ := rotate cut bad mn jl ij.symm il.symm stock3
  have bound (x : Fin 3) : (touch (C x) G).card ≤ 2*k := by
    rcases (show x = i ∨ x = j ∨ x = l by omega) with e|e|e <;> rw [e] <;> assumption
  have enough (x : Fin 3) : 2*k ≤ (touch (C x) G).card := by
    have lower {a b z} (ab : a ≠ b) (az : a ≠ z) (bz : b ≠ z)
        (h : Stock W k G a b) : 2*k ≤ (touch (C z) G).card := by
      obtain ⟨_,_,M,_,N,v,_,w,m,_,n,_,d,_⟩ := rotate cut bad mn ab az bz h
      exact (force cut bad ab az bz m n d).trans
        (card_le_card ((labels_touch ne).trans (touch_up (union_subset v w))))
    rcases (show x = i ∨ x = j ∨ x = l by omega) with e|e|e
    · rw [e]; exact lower jl ij.symm il.symm stock3
    · rw [e]; exact lower il.symm jl.symm ij stock2
    · rw [e]; exact lower ij il jl stock
  choose J sub card using fun x => exists_subset_card_eq (show k ≤ (touch (C x) G).card by
    have := enough x; omega)
  let L (x : Fin 3) (b : Bool) := if b then J x else touch (C x) G \ J x
  let D (x : Fin 3) (b : Bool) := (L x b).biUnion (C x)
  have dd (x) : Pairwise fun a b => Disjoint (D x a) (D x b) := by
    have g : Disjoint (D x true) (D x false) := by
      simp only [D,L,if_true,Bool.false_eq_true,if_false]
      refine (disjoint_biUnion_left _ _ _).mpr fun a ha => (disjoint_biUnion_right _ _ _).mpr fun b hb => ?_
      exact (cut x).1 fun e => (mem_sdiff.mp hb).2 (e ▸ ha)
    intro a b ab
    cases a <;> cases b <;> first | exact (ab rfl).elim | exact g | exact g.symm
  apply mms_three_tight_replacement (Pack W k) D G dd _ _ i j l ij il jl S T U
    s t u p q r st su tu
  · exact fun a b c ab ac bc X Y Z _ _ _ => bad a b c ab ac bc X Y Z
  · intro a b z ab az bz X Y x y m n xy
    have low := force cut bad ab az bz m n xy
    have eq : labels W C z (X ∪ Y) = touch (C z) G :=
      eq_of_subset_of_card_le ((labels_touch ne).trans (touch_up (union_subset x y)))
        ((bound z).trans low)
    refine ⟨true,false,by decide,?_,?_⟩
    · apply slice (L := J z) cut _ (card z).ge
      rw [eq]
      exact sub z
    · apply slice (L := touch (C z) G \ J z) cut
      · rw [eq]; exact sdiff_subset
      rw [card_sdiff_of_subset (sub z),card z]
      have := enough z
      omega

end
end MmsDouble

open MmsDouble Finset

theorem mms_three_tight_quota {α : Type} [DecidableEq α] [Fintype α] {k : ℕ}
    {W : Fin 3 → Finset α → Prop} {C : Fin 3 → Fin (3*k-1) → Finset α}
    (cut : mms_cut_blocks W C) (ne : ∀ i, ¬ W i ∅)
    {i j : Fin 3} (ij : i ≠ j) {A B : Finset α}
    (a : Pack W (2*k) i A) (b : Pack W k j B) (ab : Disjoint A B) :
    ∃ p q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      ∃ S T U, Pack W k p S ∧ Pack W k q T ∧ Pack W k r U ∧
        Disjoint S T ∧ Disjoint S U ∧ Disjoint T U := by
  classical
  by_contra no
  have bad : Stop W k := fun p q r pq pr qr S T U s t u st su tu =>
    no ⟨p,q,r,pq,pr,qr,S,T,U,s,t,u,st,su,tu⟩
  let L := (univ : Finset α).powerset.filter fun G => ∃ p q, p ≠ q ∧ Stock W k G p q
  have e : (A ∪ B) ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
    i,j,ij,A,B,Subset.rfl,a,b,ab⟩
  obtain ⟨G,g,h⟩ := exists_min_image L Finset.card ⟨_,e⟩
  obtain ⟨p,q,pq,w⟩ := (mem_filter.mp g).2
  have ex : ∀ i j : Fin 3, ∃ l : Fin 3, i ≠ l ∧ j ≠ l := by decide
  obtain ⟨r,pr,qr⟩ := ex p q
  have mn : Least W k G := fun H sub x y xy f =>
    (eq_of_subset_of_card_le sub (h H (mem_filter.mpr
      ⟨mem_powerset.mpr (subset_univ _),x,y,xy,f⟩))).symm.subset
  exact divide cut bad ne mn pq pr qr w
