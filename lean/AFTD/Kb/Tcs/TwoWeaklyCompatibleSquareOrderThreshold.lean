import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesProjectionLossAndSquares
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSquareBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSquareOrder
import AFTD.Kb.Tcs.TwoWeaklyCompatibleNineDeletionObstruction
import AFTD.Kb.Tcs.SplitSidesRunCompatibility

/-!
# two_weakly_compatible_square_order_threshold

Topic: combinatorics   Node: 2df07b58a6bd

Provenance: original. Related work: OP-3554. The forbidden configuration is from arXiv:2612.01710 §2. Uses the puncture method of Appendix A and the AFTD technique note 2026-12-13-op-2807-3 on sharp cardinalities. The prior directional square result counts the bases. The uniform threshold for ordering them and the obstruction with four nonempty bases come from experiments 79575 and 79580. Reuses the six-label checker from the AFTD construction.

For every n ≥ 7, the following threshold is sharp. Let S be any 2-weakly compatible family of subsets of Fin n omitting a common label r, with x,y,r pairwise distinct. If at least five nonempty bases have all four lifts under x,y, then the remaining labels admit a common natural-valued ranking for which every square base is an initial or final segment, with a strict inequality between ranks on opposite sides. For every such n there exist S,x,y,r as above with exactly four nonempty bases for which no such ranking exists.
-/

namespace SplitFourExample
open SplitRun
def raw : List ℕ := [0,1,2,3,4,5,6,7,40,41,42,43,48,49,50,51,32,33,34,35]
def base := raw.toFinset.image SplitNine.side
def traces (L : List ℕ) := raw.map (fun t => L.map t.testBit)
def ok (L : List ℕ) := check (bits (traces L))
set_option maxHeartbeats 1000000 in
lemma cert : ((List.range 9).sublistsLen 6).all ok = true := by decide +kernel
lemma absent (L : List ℕ) (hL : L ∈ (List.range 9).sublistsLen 6) (p q : ℕ)
    (hp : p < 6) (hq : q < 6) (hpq : p ≠ q) :
    ∃ k : ℕ, k < 6 ∧ k ≠ p ∧ k ≠ q ∧ ∀ v, target p q k v ∉ traces L := by
  have h := List.all_eq_true.mp cert L hL
  unfold ok check at h
  have z := List.all_eq_true.mp (List.all_eq_true.mp h p (List.mem_range.mpr hp)) q
    (List.mem_range.mpr hq)
  simp only [Bool.or_eq_true, beq_iff_eq, hpq, false_or, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at z
  obtain ⟨k,hk,⟨⟨a,b⟩,c⟩,d⟩ := z
  refine ⟨k,hk,a,b,?_⟩
  intro v hv
  have e := include_bit hv
  cases v
  · simp [c] at e
  · simp [d] at e

lemma works : split_sides_two_weakly_compatible base := by
  rintro ⟨p,q,A,hpq,hp,hq,ha,h⟩
  let T := insert p (insert q A)
  have hc : T.card = 6 := by simp [T, hpq, hp, hq, ha]
  obtain ⟨L,hL,len,hd,ft,tf⟩ := SplitNine.collect T hc
  obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp (ft p (by simp [T]))
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp (ft q (by simp [T]))
  have ij : i ≠ j := by
    rintro rfl
    exact hpq (Fin.ext (ei.symm.trans ej))
  obtain ⟨k,hk,ki,kj,miss⟩ := absent L hL i j (len ▸ hi) (len ▸ hj) ij
  have hk' : k < L.length := by omega
  obtain ⟨a,hat,ek⟩ := tf _ (List.getElem_mem hk')
  have he : a ∈ A := by
    simp only [T,Finset.mem_insert] at hat
    rcases hat with rfl | rfl | ha'
    · exact (ki ((List.getElem_inj hd).mp (ek.symm.trans ei.symm))).elim
    · exact (kj ((List.getElem_inj hd).mp (ek.symm.trans ej.symm))).elim
    · exact ha'
  obtain ⟨B,hB,hsame,hb⟩ := h a he
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hB
  have hex : L.map (t.testBit) = target i j k (t.testBit p.val) := by
    apply realize tf hd len hi hj hk' ei ej ek.symm
    intro x hx
    rw [Bool.eq_iff_iff,← SplitNine.member (x := x),← SplitNine.member (x := p)]
    simp only [T,Finset.mem_insert] at hx
    rcases hx with rfl|rfl|hx
    · simp
    · simp [hsame]
    · have hxp : x ≠ p := fun e => hp (e ▸ hx)
      have hxq : x ≠ q := fun e => hq (e ▸ hx)
      simp only [hxp,hxq,false_or,hb x hx]
  apply miss (t.testBit p.val)
  rw [← hex]
  exact List.mem_map.mpr ⟨t,List.mem_toFinset.mp ht,rfl⟩

end SplitFourExample
namespace SplitFourExample
open Finset SplitPuncture

lemma blank : ∀ U ∈ base, (6 : Fin 9) ∉ U ∧ (7 : Fin 9) ∉ U := by decide +kernel

variable {n : ℕ}

def code (i : Fin n) : Fin 9 := ⟨min i.val 6,by omega⟩
def pre (n : ℕ) (U : Finset (Fin 9)) : Finset (Fin n) :=
  univ.filter (fun i => code i ∈ U)
def family (n : ℕ) := base.image (pre n)

lemma member {i : Fin n} {U : Finset (Fin 9)} :
    i ∈ pre n U ↔ code i ∈ U := by simp [pre]

def move (p i : Fin n) : Fin 9 := if i = p ∧ 6 ≤ i.val then 7 else code i

lemma faithful {p i : Fin n} {U : Finset (Fin 9)} (m : U ∈ base) :
    move p i ∈ U ↔ i ∈ pre n U := by
  rw [member,move]
  split
  · next h =>
      have e : code i = 6 := Fin.ext (min_eq_right h.2)
      simp [e,(blank _ m).1,(blank _ m).2]
  · exact Iff.rfl

lemma separate {p q : Fin n} (pq : p ≠ q) : move p p ≠ move p q := by
  have qn := pq.symm
  simp only [move,qn,false_and,if_false,true_and]
  intro eq
  split at eq <;> have z := congrArg Fin.val eq <;> simp only [code,Fin.val_ofNat] at z <;> omega

set_option maxHeartbeats 700000 in
lemma compatible (n : ℕ) : split_sides_two_weakly_compatible (family n) := by
  rintro ⟨p,q,V,pq,pv,qv,sz,h⟩
  let f := move p
  have diff (i j : Fin n) (hi : i ∈ V) (hj : j ∈ V) (ne : i ≠ j) : f i ≠ f j := by
    obtain ⟨B,m,_,g⟩ := h i hi
    obtain ⟨U,u,rfl⟩ := mem_image.mp m
    intro eq
    have a := (g i hi).mpr rfl
    have b : j ∈ pre n U ↔ p ∈ pre n U := by
      rw [← faithful (p := p) (i := j) u,← show move p i = move p j from eq,faithful u]
      exact a
    exact ne ((g j hj).mp b).symm
  have apart (i : Fin n) (hi : i ∈ V) : f i ≠ f p ∧ f i ≠ f q := by
    obtain ⟨j,hj,ne⟩ : ∃ j ∈ V, j ≠ i := by
      have z := card_erase_add_one hi
      obtain ⟨j,m⟩ := card_pos.mp (show 0 < (V.erase i).card by omega)
      exact ⟨j,(mem_erase.mp m).2,(mem_erase.mp m).1⟩
    obtain ⟨B,m,u,g⟩ := h j hj
    obtain ⟨U,w,rfl⟩ := mem_image.mp m
    have z : ¬(f i ∈ U ↔ f p ∈ U) := by
      unfold f
      rw [faithful w,faithful w,g i hi]
      exact ne.symm
    have d : f p ∈ U ↔ f q ∈ U := by
      unfold f
      rw [faithful w,faithful w]
      exact u
    constructor
    · intro e; exact z (by rw [e])
    · intro e; exact z (by rw [e]; exact d.symm)
  apply works
  refine ⟨f p,f q,V.image f,separate pq,?_,?_,?_,?_⟩
  · intro m
    obtain ⟨i,hi,e⟩ := mem_image.mp m
    exact (apart _ hi).1 e
  · intro m
    obtain ⟨i,hi,e⟩ := mem_image.mp m
    exact (apart _ hi).2 e
  · rw [card_image_of_injOn,sz]
    intro i hi j hj e
    exact by_contradiction (fun ne => diff i j hi hj ne e)
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    obtain ⟨B,m,u,g⟩ := h i hi
    obtain ⟨U,w,rfl⟩ := mem_image.mp m
    refine ⟨U,w,?_,?_⟩
    · unfold f; rw [faithful w,faithful w]; exact u
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    unfold f
    rw [faithful w,faithful w,g j hj]
    exact ⟨fun e => congrArg _ e,fun e => by_contradiction (fun ne => diff j i hj hi ne e)⟩
end SplitFourExample

namespace SplitFourExample
open Finset SplitPuncture

def cuts : Finset (Finset (Fin 9)) := {{2},{3,5},{4,5},{5}}

lemma lifted : ∀ A ∈ cuts, A ∈ face (face base 0) 1 := by decide +kernel
lemma small : ∀ A ∈ cuts, A ≠ ∅ ∧ ∀ j ∈ A, j.val < 6 := by decide +kernel

variable {n : ℕ}

lemma at_own (i : Fin n) (hi : i.val < 6) : code i = ⟨i.val,by omega⟩ :=
  Fin.ext (min_eq_left hi.le)

lemma cod (i : Fin n) (j : Fin 9) (hj : j.val < 6) : code i = j ↔ i.val = j.val := by
  rw [Fin.ext_iff]
  simp only [code]
  omega

lemma pull (U : Finset (Fin 9)) (i : Fin n) (j : Fin 9) (hj : j.val < 6) (e : i.val = j.val) :
    pre n (insert j U) = insert i (pre n U) := by
  ext a
  simp only [member,mem_insert,cod a j hj,← e,Fin.ext_iff]

lemma pull_face (x y : Fin n) (hx : x.val = 0) (hy : y.val = 1)
    (A : Finset (Fin 9)) (m : A ∈ cuts) : pre n A ∈ face (face (family n) x) y := by
  have h := lifted A m
  simp only [mem_face] at h ⊢
  obtain ⟨⟨u,v,w⟩,k,l,_,b⟩ := h
  have ix : code x = 0 := (cod _ _ (by decide)).mpr hx
  have iy : code y = 1 := (cod _ _ (by decide)).mpr hy
  have r (B) (g : B ∈ base) : pre n B ∈ family n := mem_image_of_mem _ g
  rw [← pull A x 0 (by decide) hx,← pull A y 1 (by decide) hy,
    ← pull (insert 1 A) x 0 (by decide) hx]
  refine ⟨⟨r _ u,by simpa [member,ix] using v,r _ w⟩,by simpa [member,iy] using k,
    r _ l,?_,r _ b⟩
  simp [member,ix,v]

lemma hit (hn : 7 ≤ n) (j : Fin 9) (h : j.val < 6) : ∃ i : Fin n, code i = j :=
  ⟨⟨j.val,by omega⟩,(cod _ _ h).mpr rfl⟩

lemma many (hn : 7 ≤ n) (x y : Fin n) (hx : x.val = 0) (hy : y.val = 1) :
    4 ≤ ((face (face (family n) x) y).erase ∅).card := by
  have inj : Set.InjOn (pre n) (↑cuts : Set (Finset (Fin 9))) := by
    intro A hA B hB eq
    ext j
    by_cases l : j.val < 6
    · obtain ⟨i,rfl⟩ := hit hn j l
      rw [← member,← member,eq]
    exact iff_of_false (fun u => l ((small _ hA).2 _ u)) (fun u => l ((small _ hB).2 _ u))
  have sub : cuts.image (pre n) ⊆ (face (face (family n) x) y).erase ∅ := by
    intro A hA
    obtain ⟨B,m,rfl⟩ := mem_image.mp hA
    refine mem_erase.mpr ⟨?_,pull_face x y hx hy _ m⟩
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr (small _ m).1
    obtain ⟨i,rfl⟩ := hit hn _ ((small _ m).2 j hj)
    exact (show (pre n B).Nonempty from ⟨i,member.mpr hj⟩).ne_empty
  have h := card_le_card sub
  rwa [card_image_of_injOn inj,show cuts.card = 4 by decide] at h

def ordered (S : Finset (Finset (Fin n))) (x y : Fin n) :=
  ∃ f : Fin n → ℕ, ∀ A ∈ face (face S x) y,
    (∀ i ∈ A, ∀ j ∈ SplitFour.rest x y, j ∉ A → f i < f j) ∨
    (∀ i ∈ A, ∀ j ∈ SplitFour.rest x y, j ∉ A → f j < f i)

lemma unordered (hn : 7 ≤ n) (x y : Fin n) (hx : x.val = 0) (hy : y.val = 1) :
    ¬ordered (family n) x y := by
  rintro ⟨f,g⟩
  obtain ⟨a,ha⟩ := hit hn 2 (by decide)
  obtain ⟨b,hb⟩ := hit hn 3 (by decide)
  obtain ⟨c,hc⟩ := hit hn 4 (by decide)
  have u : code x = 0 := (cod _ _ (by decide)).mpr hx
  have v : code y = 1 := (cod _ _ (by decide)).mpr hy
  have ar : a ∈ SplitFour.rest x y := SplitFour.rest_mem.mpr (by grind)
  have br : b ∈ SplitFour.rest x y := SplitFour.rest_mem.mpr (by grind)
  have cr : c ∈ SplitFour.rest x y := SplitFour.rest_mem.mpr (by grind)
  have iso (U : Finset (Fin 9)) (h : U ∈ cuts) (i j k : Fin n)
      (jr : j ∈ SplitFour.rest x y) (kr : k ∈ SplitFour.rest x y)
      (ii : code i ∈ U) (jj : code j ∉ U) (kk : code k ∉ U) :
      (f i < f j ∧ f i < f k) ∨ (f j < f i ∧ f k < f i) := by
    rcases g _ (pull_face x y hx hy _ h) with h|h
    · exact Or.inl ⟨h i (member.mpr ii) j jr (fun p => jj (member.mp p)),
        h i (member.mpr ii) k kr (fun p => kk (member.mp p))⟩
    · exact Or.inr ⟨h i (member.mpr ii) j jr (fun p => jj (member.mp p)),
        h i (member.mpr ii) k kr (fun p => kk (member.mp p))⟩
  have m := iso {2} (by decide) a b c br cr (by rw [ha]; decide) (by rw [hb]; decide) (by rw [hc]; decide)
  have l := iso {3,5} (by decide) b c a cr ar (by rw [hb]; decide) (by rw [hc]; decide) (by rw [ha]; decide)
  have k := iso {4,5} (by decide) c a b ar br (by rw [hc]; decide) (by rw [ha]; decide) (by rw [hb]; decide)
  omega
end SplitFourExample

theorem two_weakly_compatible_square_order_threshold (n : ℕ) (hn : 7 ≤ n) :
    (∀ (S : Finset (Finset (Fin n))) (x y r : Fin n),
      split_sides_two_weakly_compatible S → x ≠ y → r ≠ x → r ≠ y → (∀ B ∈ S, r ∉ B) →
      5 ≤ ((SplitPuncture.face (SplitPuncture.face S x) y).erase ∅).card →
      SplitFourExample.ordered S x y) ∧
    (∃ (S : Finset (Finset (Fin n))) (x y r : Fin n),
      split_sides_two_weakly_compatible S ∧ x ≠ y ∧ r ≠ x ∧ r ≠ y ∧ (∀ B ∈ S, r ∉ B) ∧
      ((SplitPuncture.face (SplitPuncture.face S x) y).erase ∅).card = 4 ∧
      ¬SplitFourExample.ordered S x y) := by
  open Finset SplitFourExample in
    refine ⟨fun S x y r h => two_weakly_compatible_square_order S h x y r,?_⟩
    let x : Fin n := ⟨0,by omega⟩
    let y : Fin n := ⟨1,by omega⟩
    let r : Fin n := ⟨6,by omega⟩
    have xy : x ≠ y := by simp [x,y]
    have rx : r ≠ x := by simp [x,r]
    have ry : r ≠ y := by simp [y,r]
    have hr : ∀ B ∈ family n, r ∉ B := by
      intro B hB
      obtain ⟨U,u,rfl⟩ := mem_image.mp hB
      rw [member,show code r = 6 by apply Fin.ext; simp [code,r]]
      exact (blank _ u).1
    have no := unordered hn x y rfl rfl
    refine ⟨family n,x,y,r,compatible n,xy,rx,ry,hr,le_antisymm ?_ (many hn x y rfl rfl),no⟩
    by_contra! sz
    exact no (two_weakly_compatible_square_order _ (compatible n) x y r xy rx ry hr sz)
