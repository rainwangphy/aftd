import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesProjectionLossAndSquares
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound

/-!
# two_weakly_compatible_triangle_loss

Topic: combinatorics   Node: d180585fa209

Provenance: helper lemma. OP-3554. The forbidden configuration is from arXiv:2612.01710 §2. Uses the puncture method of Appendix A and the AFTD technique note 2026-12-13-op-2807-3 on sharp cardinalities. The triangle-link estimate is suggested by the derivative exclusions in the technique note, tested in experiment 79525. It excludes any three triples on four labels if every label costs at least 3n−5.

Let S be a 2-weakly compatible family of subsets of Fin n, all omitting r. If p differs from r and p,a,b,c are distinct, and each of the triples pab, pac and pbc occurs as one side of a split in S, then the deletion derivative in direction p has at most 3n−6 members.
-/

namespace SplitThree
open Finset

variable {α : Type} [DecidableEq α] {R : Finset α} {A B C : Finset (Finset α)}

def Sep (A : Finset (Finset α)) (i j : α) : Prop :=
  ∃ T ∈ A, (i ∈ T ∧ j ∉ T) ∨ (j ∈ T ∧ i ∉ T)

def ChainOn (R : Finset α) (A : Finset (Finset α)) : Prop :=
  (∀ X ∈ A, X ⊆ R) ∧ ∀ X ∈ A, ∀ Y ∈ A, X ⊆ Y ∨ Y ⊆ X

def NoTriple (R : Finset α) (A B C : Finset (Finset α)) : Prop :=
  ∀ i ∈ R, ∀ j ∈ R, ∀ k ∈ R, i ≠ j → i ≠ k → j ≠ k →
    Sep A i j → Sep A i k → Sep A j k →
    Sep B i j → Sep B i k → Sep B j k →
    Sep C i j → Sep C i k → Sep C j k → False

/-- A nonempty member contains an element missing from every lower member. -/
lemma fresh (h : ChainOn R A) {X : Finset α} (ne : X ≠ ∅) :
    ∃ i ∈ X, ∀ Y ∈ A, Y ⊂ X → i ∉ Y := by
  let F := A.filter (fun Y => Y ⊂ X)
  by_cases hf : F.Nonempty
  · obtain ⟨B,hB,hm⟩ := exists_max_image F Finset.card hf
    obtain ⟨hb,hx⟩ := mem_filter.mp hB
    obtain ⟨i,hi,hn⟩ := exists_of_ssubset hx
    refine ⟨i,hi,?_⟩
    intro Y hy hyx hiy
    apply hn
    rcases h.2 Y hy B hb with l|l
    · exact l hiy
    · have q := hm Y (mem_filter.mpr ⟨hy,hyx⟩)
      exact (eq_of_subset_of_card_le l q).symm.subset hiy
  · obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ne
    exact ⟨i,hi,fun Y hy hyx _ => hf ⟨Y,mem_filter.mpr ⟨hy,hyx⟩⟩⟩

/-- Choosing the new elements at each step gives a separated set. -/
lemma representatives (h : ChainOn R A) :
    ∃ P ⊆ R, A.card ≤ P.card + 1 ∧ ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Sep A i j := by
  let F := A.erase ∅
  have picks (X : ↥F) : ∃ i ∈ X.val, ∀ Y ∈ A, Y ⊂ X.val → i ∉ Y :=
    fresh h (mem_erase.mp X.property).1
  choose f hf using picks
  have mem (X : ↥F) : X.val ∈ A := (mem_erase.mp X.property).2
  have diff (X Y : ↥F) (ne : X ≠ Y) : Sep A (f X) (f Y) := by
    have d : X.val ≠ Y.val := fun e => ne (Subtype.ext e)
    rcases h.2 _ (mem X) _ (mem Y) with l|l
    · exact ⟨X.val,mem X,Or.inl ⟨(hf X).1,
        (hf Y).2 _ (mem X) (Finset.ssubset_iff_subset_ne.mpr ⟨l,d⟩)⟩⟩
    · exact ⟨Y.val,mem Y,Or.inr ⟨(hf Y).1,
        (hf X).2 _ (mem Y) (Finset.ssubset_iff_subset_ne.mpr ⟨l,d.symm⟩)⟩⟩
  have inj : Function.Injective f := by
    intro X Y e
    by_contra d
    obtain ⟨T,_,z⟩ := diff X Y d
    simp [e] at z
  refine ⟨F.attach.image f,?_,?_,?_⟩
  · intro i hi
    obtain ⟨X,_,rfl⟩ := mem_image.mp hi
    exact h.1 _ (mem X) (hf X).1
  · rw [card_image_of_injective _ inj,card_attach]
    by_cases e : (∅ : Finset α) ∈ A
    · exact (card_erase_add_one e).symm.le
    · simp [F,erase_eq_of_notMem e]
  · intro i hi j hj ne
    obtain ⟨X,_,rfl⟩ := mem_image.mp hi
    obtain ⟨Y,_,rfl⟩ := mem_image.mp hj
    exact diff X Y (fun e => ne (congrArg f e))

lemma few {P Q T : Finset α} (h : NoTriple R A B C)
    (hp : P ⊆ R)
    (sp : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Sep A i j)
    (sq : ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → Sep B i j)
    (st : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Sep C i j) : ((P ∩ Q) ∩ T).card ≤ 2 := by
    by_contra! big
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < ((P ∩ Q) ∩ T).card by omega)
    have e := card_erase_add_one hi
    obtain ⟨j,hj,k,hk,jk⟩ := one_lt_card.mp
      (show 1 < (((P ∩ Q) ∩ T).erase i).card by omega)
    obtain ⟨ji,hj⟩ := mem_erase.mp hj
    obtain ⟨ki,hk⟩ := mem_erase.mp hk
    simp only [mem_inter] at hi hj hk
    obtain ⟨⟨ip,iq⟩,it⟩ := hi
    obtain ⟨⟨jp,jq⟩,jt⟩ := hj
    obtain ⟨⟨kp,kq⟩,kt⟩ := hk
    exact h i (hp ip) j (hp jp) k (hp kp) ji.symm ki.symm jk
      (sp _ ip _ jp ji.symm) (sp _ ip _ kp ki.symm) (sp _ jp _ kp jk)
      (sq _ iq _ jq ji.symm) (sq _ iq _ kq ki.symm) (sq _ jq _ kq jk)
      (st _ it _ jt ji.symm) (st _ it _ kt ki.symm) (st _ jt _ kt jk)

def common (A B C : Finset (Finset α)) (i j : α) : Prop :=
  Sep A i j ∧ Sep B i j ∧ Sep C i j

lemma eitherSep {i j k : α} (e : Sep A i j) : Sep A i k ∨ Sep A j k := by
  obtain ⟨U,m,q⟩ := e
  by_cases s : (i ∈ U ∧ k ∉ U) ∨ (k ∈ U ∧ i ∉ U)
  · exact Or.inl ⟨U,m,s⟩
  · exact Or.inr ⟨U,m,by tauto⟩

lemma spread (a : ChainOn R A) (b : ChainOn R B) (c : ChainOn R C) (h : NoTriple R A B C)
    (sz : 2 * R.card + 5 ≤ A.card + B.card + C.card) :
    ∃ i ∈ R, ∃ j ∈ R, i ≠ j ∧ common A B C i j ∧
      ∀ k ∈ R, i ≠ k → j ≠ k → common A B C i k ∨ common A B C j k := by
  obtain ⟨P,hp,ap,sp⟩ := representatives a
  obtain ⟨Q,hq,bq,sq⟩ := representatives b
  obtain ⟨T,ht,ct,st⟩ := representatives c
  have small := few h hp sp sq st
  have pq := card_union_add_card_inter P Q
  have qt := card_union_add_card_inter (P ∩ Q) T
  have u : (P ∪ Q).card ≤ R.card := card_le_card (union_subset hp hq)
  have v : ((P ∩ Q) ∪ T).card ≤ R.card :=
    card_le_card (union_subset (fun _ m => hp (mem_inter.mp m).1) ht)
  have eu : P ∪ Q = R := eq_of_subset_of_card_le (union_subset hp hq) (by omega)
  have ev : (P ∩ Q) ∪ T = R := eq_of_subset_of_card_le
    (union_subset (fun _ m => hp (mem_inter.mp m).1) ht) (by omega)
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp (show 1 < ((P ∩ Q) ∩ T).card by omega)
  simp only [mem_inter] at hi hj
  obtain ⟨⟨ip,iq⟩,it⟩ := hi
  obtain ⟨⟨jp,jq⟩,jt⟩ := hj
  have ap' := sp i ip j jp ij
  have bq' := sq i iq j jq ij
  have ct' := st i it j jt ij
  refine ⟨i,hp ip,j,hp jp,ij,⟨ap',bq',ct'⟩,?_⟩
  intro k hk ik jk
  have f : k ∈ P ∨ k ∈ Q := mem_union.mp (eu.symm ▸ hk : k ∈ P ∪ Q)
  have g : k ∈ P ∩ Q ∨ k ∈ T := mem_union.mp (ev.symm ▸ hk : k ∈ P ∩ Q ∪ T)
  rcases g with g|g
  · obtain ⟨p,q⟩ := mem_inter.mp g
    rcases eitherSep (k := k) ct' with z|z
    · exact Or.inl ⟨sp i ip k p ik,sq i iq k q ik,z⟩
    · exact Or.inr ⟨sp j jp k p jk,sq j jq k q jk,z⟩
  rcases f with p|q
  · rcases eitherSep (k := k) bq' with z|z
    · exact Or.inl ⟨sp i ip k p ik,z,st i it k g ik⟩
    · exact Or.inr ⟨sp j jp k p jk,z,st j jt k g jk⟩
  · rcases eitherSep (k := k) ap' with z|z
    · exact Or.inl ⟨z,sq i iq k q ik,st i it k g ik⟩
    · exact Or.inr ⟨z,sq j jq k q jk,st j jt k g jk⟩

lemma bound (a : ChainOn R A) (b : ChainOn R B) (c : ChainOn R C) (h : NoTriple R A B C) :
    A.card + B.card + C.card ≤ 2 * R.card + 5 := by
  obtain ⟨P,hp,ap,sp⟩ := representatives a
  obtain ⟨Q,hq,bq,sq⟩ := representatives b
  obtain ⟨T,ht,ct,st⟩ := representatives c
  have small := few h hp sp sq st
  have pq := card_union_add_card_inter P Q
  have qt := card_union_add_card_inter (P ∩ Q) T
  have u : (P ∪ Q).card ≤ R.card := card_le_card (union_subset hp hq)
  have v : ((P ∩ Q) ∪ T).card ≤ R.card :=
    card_le_card (union_subset (fun _ m => hp (mem_inter.mp m).1) ht)
  omega

end SplitThree

namespace SplitTriangle
open Finset SplitPuncture OP2807.Bridge SplitThree
variable {n : ℕ} {S : Finset (Finset (Fin n))} {R U V W : Finset (Fin n)}
  {p a b c i j k : Fin n}

structure Triangle (S : Finset (Finset (Fin n))) (R : Finset (Fin n)) (p a b c : Fin n) : Prop where
  ok : split_sides_two_weakly_compatible S
  dist : [p,a,b,c].Nodup
  out : ∀ i ∈ R, i ≠ p ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c
  ab : Side S {p,a,b}
  ac : Side S {p,a,c}
  bc : Side S {p,b,c}

lemma Triangle.rot (t : Triangle S R p a b c) : Triangle S R p b c a := by
  refine ⟨t.ok,?_,?_,t.bc,?_,?_⟩
  · have := t.dist; simp at *; grind
  · intro i hi; have := t.out i hi; tauto
  · rw [show ({p,b,a} : Finset (Fin n)) = {p,a,b} by ext; simp [or_comm]]
    exact t.ab
  · rw [show ({p,c,a} : Finset (Fin n)) = {p,a,c} by ext; simp [or_comm]]
    exact t.ac

def caps (S : Finset (Finset (Fin n))) (R : Finset (Fin n)) (p a : Fin n) :=
  R.powerset.filter (fun B => (insert a B ∈ S ∨ (insert a B)ᶜ ∈ S) ∧
    (insert p (insert a B) ∈ S ∨ (insert p (insert a B))ᶜ ∈ S))

lemma mem_caps : U ∈ caps S R p a ↔ U ⊆ R ∧
    Side S (insert a U) ∧ Side S (insert p (insert a U)) := by
  simp only [caps,mem_filter,mem_powerset,Side]

lemma Triangle.miss (t : Triangle S R p a b c) (u : U ⊆ R) :
    p ∉ U ∧ a ∉ U ∧ b ∉ U ∧ c ∉ U :=
  ⟨fun h => (t.out p (u h)).1 rfl,fun h => (t.out a (u h)).2.1 rfl,
    fun h => (t.out b (u h)).2.2.1 rfl,fun h => (t.out c (u h)).2.2.2 rfl⟩

set_option maxHeartbeats 1000000

lemma Triangle.chain (t : Triangle S R p a b c) : ChainOn R (caps S R p a) := by
  refine ⟨fun _ m => (mem_caps.mp m).1,?_⟩
  intro U hU V hV
  obtain ⟨u,_,hu⟩ := mem_caps.mp hU
  obtain ⟨v,_,hv⟩ := mem_caps.mp hV
  by_contra! z
  obtain ⟨i,iu,iv⟩ := not_subset.mp z.1
  obtain ⟨j,jv,ju⟩ := not_subset.mp z.2
  have di := t.out i (u iu)
  have dj := t.out j (v jv)
  have du := t.miss u
  have dv := t.miss v
  have dd := t.dist; simp at dd
  apply four (a := b) (b := c) (c := i) (d := j) t.ok (show p ≠ a by grind)
    t.ab t.ac hu hv
  all_goals (try simp only [mem_insert,mem_singleton]) <;> grind

/-- Two chains cannot favor i while the third favors j. -/
lemma Triangle.conflict (t : Triangle S R p a b c) (hi : i ∈ R) (hj : j ∈ R)
    (u : U ∈ caps S R p a) (v : V ∈ caps S R p b) (w : W ∈ caps S R p c)
    (iu : i ∈ U) (ju : j ∉ U) (iv : i ∈ V) (jv : j ∉ V)
    (iw : i ∉ W) (jw : j ∈ W) : False := by
  obtain ⟨u',_,hu⟩ := mem_caps.mp u
  obtain ⟨v',_,hv⟩ := mem_caps.mp v
  obtain ⟨w',_,hw⟩ := mem_caps.mp w
  have di := t.out i hi
  have dj := t.out j hj
  have du := t.miss u'
  have dv := t.miss v'
  have dw := t.miss w'
  have dd := t.dist; simp at dd
  apply four (a := i) (b := b) (c := a) (d := p) t.ok (show c ≠ j by grind)
    t.ab.flip hu.flip hv.flip hw
  all_goals (try simp only [mem_compl,mem_insert,mem_singleton]) <;> grind

/-- All three chains cannot contain sets selecting i and j over k. -/
lemma Triangle.block (t : Triangle S R p a b c) (hi : i ∈ R) (hj : j ∈ R)
    (hk : k ∈ R) (ij : i ≠ j)
    (u : U ∈ caps S R p a) (v : V ∈ caps S R p b) (w : W ∈ caps S R p c)
    (iu : i ∈ U) (ju : j ∈ U) (ku : k ∉ U)
    (iv : i ∈ V) (jv : j ∈ V) (kv : k ∉ V)
    (iw : i ∈ W) (jw : j ∈ W) (kw : k ∉ W) : False := by
  obtain ⟨u',hu,_⟩ := mem_caps.mp u
  obtain ⟨v',hv,_⟩ := mem_caps.mp v
  obtain ⟨w',_,hw⟩ := mem_caps.mp w
  have di := t.out i hi
  have dj := t.out j hj
  have dk := t.out k hk
  have du := t.miss u'
  have dv := t.miss v'
  have dw := t.miss w'
  have dd := t.dist; simp at dd
  apply four (a := k) (b := a) (c := b) (d := p) t.ok ij
    t.ab.flip hu hv hw
  all_goals (try simp only [mem_compl,mem_insert,mem_singleton]) <;> grind

lemma Triangle.small (t : Triangle S R p a b c) (sub : U ⊆ R)
    (h : Side S (insert p U)) : U.card ≤ 1 := by
  by_contra! many
  obtain ⟨i,iu,j,ju,ij⟩ := one_lt_card.mp many
  have di := t.out i (sub iu)
  have dj := t.out j (sub ju)
  have du := t.miss sub
  have dd := t.dist; simp at dd
  apply four (a := c) (b := b) (c := a) (d := p) t.ok ij
    t.ab.flip t.ac.flip t.bc.flip h
  all_goals (try simp only [mem_compl,mem_insert,mem_singleton]) <;> grind

end SplitTriangle

namespace SplitTriangle
open Finset SplitThree
variable {n : ℕ} {S A : Finset (Finset (Fin n))} {R : Finset (Fin n)}
  {p a b c i j k : Fin n}

def before (A : Finset (Finset (Fin n))) (i j : Fin n) : Prop :=
  ∃ T ∈ A, i ∈ T ∧ j ∉ T

def early (S : Finset (Finset (Fin n))) (R : Finset (Fin n)) (p a b c i j : Fin n) : Prop :=
  before (caps S R p a) i j ∧ before (caps S R p b) i j ∧ before (caps S R p c) i j

lemma Triangle.unanimous (t : Triangle S R p a b c) (hi : i ∈ R) (hj : j ∈ R)
    (ha : Sep (caps S R p a) i j) (hb : Sep (caps S R p b) i j)
    (hc : Sep (caps S R p c) i j) :
    early S R p a b c i j ∨ early S R p a b c j i := by
  obtain ⟨U,u,⟨iu,ju⟩|⟨ju,iu⟩⟩ := ha
  all_goals obtain ⟨V,v,⟨iv,jv⟩|⟨jv,iv⟩⟩ := hb
  all_goals obtain ⟨W,w,⟨iw,jw⟩|⟨jw,iw⟩⟩ := hc
  · exact Or.inl ⟨⟨U,u,iu,ju⟩,⟨V,v,iv,jv⟩,⟨W,w,iw,jw⟩⟩
  · exact (t.conflict hi hj u v w iu ju iv jv iw jw).elim
  · exact (t.rot.rot.conflict hi hj w u v iw jw iu ju iv jv).elim
  · exact (t.rot.conflict hj hi v w u jv iv jw iw ju iu).elim
  · exact (t.rot.conflict hi hj v w u iv jv iw jw iu ju).elim
  · exact (t.rot.rot.conflict hj hi w u v jw iw ju iu jv iv).elim
  · exact (t.conflict hj hi u v w ju iu jv iv jw iw).elim
  · exact Or.inr ⟨⟨U,u,ju,iu⟩,⟨V,v,jv,iv⟩,⟨W,w,jw,iw⟩⟩

lemma together (h : ChainOn R A) (l : before A i k) (m : before A j k) :
    ∃ T ∈ A, i ∈ T ∧ j ∈ T ∧ k ∉ T := by
  obtain ⟨U,u,iu,ku⟩ := l
  obtain ⟨V,v,jv,kv⟩ := m
  rcases h.2 U u V v with s|s
  · exact ⟨V,v,s iu,jv,kv⟩
  · exact ⟨U,u,iu,s jv,ku⟩

lemma Triangle.last (t : Triangle S R p a b c) (hi : i ∈ R) (hj : j ∈ R)
    (hk : k ∈ R) (ij : i ≠ j)
    (u : early S R p a b c i k) (v : early S R p a b c j k) : False := by
  obtain ⟨U,hU,iu,ju,ku⟩ := together t.chain u.1 v.1
  obtain ⟨V,hV,iv,jv,kv⟩ := together t.rot.chain u.2.1 v.2.1
  obtain ⟨W,hW,iw,jw,kw⟩ := together t.rot.rot.chain u.2.2 v.2.2
  exact t.block hi hj hk ij hU hV hW iu ju ku iv jv kv iw jw kw

lemma before.trans (h : ChainOn R A) (l : before A i j) (m : before A j k) : before A i k := by
  obtain ⟨U,u,iu,ju⟩ := l
  obtain ⟨V,v,jv,kv⟩ := m
  rcases h.2 U u V v with s|s
  · exact ⟨V,v,s iu,kv⟩
  · exact (ju (s jv)).elim

lemma Triangle.trans (t : Triangle S R p a b c)
    (u : early S R p a b c i j) (v : early S R p a b c j k) :
    early S R p a b c i k :=
  ⟨before.trans t.chain u.1 v.1,before.trans t.rot.chain u.2.1 v.2.1,
   before.trans t.rot.rot.chain u.2.2 v.2.2⟩

lemma Triangle.noTrip (t : Triangle S R p a b c) :
    NoTriple R (caps S R p a) (caps S R p b) (caps S R p c) := by
  intro i hi j hj k hk ij ik jk a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃
  rcases t.unanimous hi hj a₁ b₁ c₁ with u|u
  · rcases t.unanimous hj hk a₃ b₃ c₃ with v|v
    · exact t.last hi hj hk ij (t.trans u v) v
    · exact t.last hi hk hj ik u v
  · rcases t.unanimous hi hk a₂ b₂ c₂ with v|v
    · exact t.last hj hi hk ij.symm (t.trans u v) v
    · exact t.last hj hk hi jk u v

lemma Triangle.size (t : Triangle S R p a b c) :
    (caps S R p a).card + (caps S R p b).card + (caps S R p c).card ≤ 2 * R.card + 5 :=
  SplitThree.bound t.chain t.rot.chain t.rot.rot.chain t.noTrip
end SplitTriangle

namespace SplitTriangle
open Finset SplitPuncture OP2807.Bridge
variable {n : ℕ} {S : Finset (Finset (Fin n))} {R U : Finset (Fin n)}
  {p a b c r : Fin n}

def tagged (S : Finset (Finset (Fin n))) (R : Finset (Fin n)) (p a : Fin n) :=
  (caps S R p a).image fun B => insert a B

def packed (S : Finset (Finset (Fin n))) (R : Finset (Fin n)) (p a b c : Fin n) :=
  insert ∅ (R.image fun i => ({i} : Finset (Fin n))) ∪
    tagged S R p a ∪ tagged S R p b ∪ tagged S R p c

lemma weight0 (S : Finset (Finset (Fin n))) (R : Finset (Fin n)) (p a b c : Fin n) :
    (packed S R p a b c).card ≤ R.card + 1 + ((caps S R p a).card + (caps S R p b).card + (caps S R p c).card) := by
  let T := insert ∅ (R.image fun i => ({i} : Finset (Fin n)))
  have g : T.card ≤ R.card + 1 := (card_insert_le _ _).trans (Nat.succ_le_succ card_image_le)
  have h (x : Fin n) : (tagged S R p x).card ≤ (caps S R p x).card := card_image_le
  have a' := h a
  have b' := h b
  have c' := h c
  have j := card_union_le T (tagged S R p a)
  have l := card_union_le (T ∪ tagged S R p a) (tagged S R p b)
  have m := card_union_le (T ∪ tagged S R p a ∪ tagged S R p b) (tagged S R p c)

  change (T ∪ tagged S R p a ∪ tagged S R p b ∪ tagged S R p c).card ≤ _
  omega

lemma put (e : R = ({p,a,b,c} : Finset (Fin n))ᶜ)
    (lo : Side S U) (hi : Side S (insert p U)) (pu : p ∉ U)
    (au : a ∈ U) (bu : b ∉ U) (cu : c ∉ U) : U ∈ tagged S R p a := by
  have sub : U.erase a ⊆ R := by
    intro i h
    obtain ⟨ia,iu⟩ := mem_erase.mp h
    simp [e]
    grind
  apply mem_image.mpr
  refine ⟨U.erase a,mem_caps.mpr ⟨sub,?_⟩,insert_erase au⟩
  rw [insert_erase au]
  exact ⟨lo,hi⟩

lemma Triangle.place (t : Triangle S R p a b c) (e : R = ({p,a,b,c} : Finset (Fin n))ᶜ)
    (lo : Side S U) (hi : Side S (insert p U)) (pu : p ∉ U)
    (light : (a ∉ U ∧ b ∉ U) ∨ (a ∉ U ∧ c ∉ U) ∨ (b ∉ U ∧ c ∉ U)) :
    U ∈ packed S R p a b c := by
  simp only [packed,mem_union]
  by_cases au : a ∈ U
  · exact Or.inl (Or.inl (Or.inr (put e lo hi pu au (by tauto) (by tauto))))
  by_cases bu : b ∈ U
  · have f : R = ({p,b,c,a} : Finset (Fin n))ᶜ := by
      rw [e]; ext; simp only [mem_compl,mem_insert,mem_singleton]; tauto
    exact Or.inl (Or.inr (put f lo hi pu bu (by tauto) au))
  by_cases cu : c ∈ U
  · have f : R = ({p,c,a,b} : Finset (Fin n))ᶜ := by
      rw [e]; ext; simp only [mem_compl,mem_insert,mem_singleton]; tauto
    exact Or.inr (put f lo hi pu cu au bu)
  refine Or.inl (Or.inl (Or.inl ?_))
  have sub : U ⊆ R := by
    intro i iu
    simp [e]
    grind
  have sm := t.small sub hi
  by_cases hu : U = ∅
  · simp [hu]
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr hu)
  obtain ⟨j,rfl⟩ := card_eq_one.mp (show U.card = 1 by omega)
  exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨j,sub (mem_singleton_self j),rfl⟩))

def normalize (p r : Fin n) (U : Finset (Fin n)) :=
  if r ∈ U then (insert p U)ᶜ else U

lemma Triangle.cover (t : Triangle S R p a b c) (e : R = ({p,a,b,c} : Finset (Fin n))ᶜ)
    (pr : p ≠ r) (hr : ∀ B ∈ S, r ∉ B) :
    face S p ⊆ (packed S R p a b c).image (normalize p r) := by
  intro U m
  obtain ⟨lo,pu,hi⟩ := mem_face.mp m
  have ru := hr _ lo
  by_cases l : (a ∉ U ∧ b ∉ U) ∨ (a ∉ U ∧ c ∉ U) ∨ (b ∉ U ∧ c ∉ U)
  · exact mem_image.mpr ⟨U,t.place e (Or.inl lo) (Or.inl hi) pu l,by simp [normalize,ru]⟩
  have back : insert p (insert p U)ᶜ = Uᶜ := by
    ext i
    by_cases ip : i = p
    · simp [ip,pu]
    simp [ip]
  apply mem_image.mpr
  refine ⟨(insert p U)ᶜ,t.place e (Side.flip (Or.inl hi)) ?_ (by simp) ?_,?_⟩
  · rw [back]; exact Side.flip (Or.inl lo)
  · have d := t.dist
    simp at d
    simp only [mem_compl,mem_insert,not_not]
    tauto
  · have rU : r ∈ (insert p U)ᶜ := by simp [ru,pr.symm]
    rw [normalize,if_pos rU,back,compl_compl]

end SplitTriangle

theorem two_weakly_compatible_triangle_loss {n : ℕ}
    (S : Finset (Finset (Fin n))) (p a b c r : Fin n)
    (hs : split_sides_two_weakly_compatible S)
    (pr : p ≠ r) (hr : ∀ U ∈ S, r ∉ U) (hd : [p,a,b,c].Nodup)
    (h₁ : OP2807.Bridge.Side S {p,a,b})
    (h₂ : OP2807.Bridge.Side S {p,a,c})
    (h₃ : OP2807.Bridge.Side S {p,b,c}) :
    (SplitPuncture.face S p).card ≤ 3*n - 6 := by
  open Finset SplitTriangle in
    let R := ({p,a,b,c} : Finset (Fin n))ᶜ
    have t : Triangle S R p a b c := ⟨hs,hd,by simp [R],h₁,h₂,h₃⟩
    have h := (card_le_card (t.cover rfl pr hr)).trans card_image_le
    have d : ({p,a,b,c} : Finset (Fin n)).card = 4 := by
      simp at hd
      rw [card_insert_of_notMem (show p ∉ ({a,b,c} : Finset (Fin n)) by simp; grind),
        card_insert_of_notMem (show a ∉ ({b,c} : Finset (Fin n)) by simp; grind),
        card_insert_of_notMem (show b ∉ ({c} : Finset (Fin n)) by simp; grind),card_singleton]
    have m : R.card + 4 = n := by
      unfold R
      rw [← d,card_compl_add_card,Fintype.card_fin]
    have z := t.size
    exact (h.trans (weight0 S R p a b c)).trans (by omega)
