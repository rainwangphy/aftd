import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# not_ulam_clone_two_bits

Topic: combinatorics   Node: daba1b08be71

Provenance: original. Related work: IN-3904, OP-4544. Experiments 101689 and 101697 from the voting route to uniform stability at t=3. See state/campaigns/ulam_three_anticode/clones.md, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6.

Consider permutations of the five symbols 0,1,2,3,4. For each of the symbols i=1,4 say its test passes if 0 precedes i and i precedes both 2 and 3. Call a word eligible if at least one test passes. Its signal is the comparison of 2 and 3 together with the two test results, in the order 1 then 4. The following claim is false. For every family F of eligible words in which every pair shares an ordered triple there exists a family G of at least that size, also consisting of eligible words with every pair sharing an ordered triple, such that every permutation with the same signal as any member of G belongs to G.
-/

open UBound Finset
namespace UClones

def hit (x : Fin 5) (a : Word 5) :=
  pos a 0 < pos a x ∧ pos a x < pos a 2 ∧ pos a x < pos a 3

instance (x : Fin 5) (a : Word 5) : Decidable (hit x a) := by
  unfold hit
  infer_instance

def signal (a : Word 5) : Bool × Bool × Bool :=
  (decide (pos a 2 < pos a 3),decide (hit 1 a),decide (hit 4 a))

def code (a : Word 5) : Bool × Fin 5 :=
  if hit 1 a then (decide (pos a 2 < pos a 3),a.symm 4)
  else (decide (pos a 3 < pos a 2),a.symm 1)

lemma diff (a : Word 5) (x y : Fin 5) (h : x ≠ y) : pos a x ≠ pos a y :=
  fun e => h (a.symm.injective (Fin.ext e))

private lemma slots {a b c d y A B C D : Fin 5}
    (u : a < b) (v : b < c) (w : c < d) (e : y ≠ a) (f : y ≠ b) (g : y ≠ c) (l : y ≠ d)
    (u' : A < B) (v' : B < C) (w' : C < D) (e' : y ≠ A) (f' : y ≠ B)
    (g' : y ≠ C) (l' : y ≠ D) : a = A ∧ b = B ∧ c = C ∧ d = D := by
  omega

private lemma one (a b : Word 5) (i j z t : Fin 5)
    (cover : ∀ k, k = 0 ∨ k = i ∨ k = j ∨ k = z ∨ k = t)
    (ne : j ≠ 0 ∧ j ≠ i ∧ j ≠ z ∧ j ≠ t)
    (ha : pos a 0 < pos a i ∧ pos a i < pos a z ∧ pos a z < pos a t)
    (hb : pos b 0 < pos b i ∧ pos b i < pos b z ∧ pos b z < pos b t)
    (h : a.symm j = b.symm j) : a = b := by
  have la (x) (hx : j ≠ x) := a.symm.injective.ne hx
  have lb' (x) (hx : j ≠ x) : a.symm j ≠ b.symm x := by
    rw [h]
    exact b.symm.injective.ne hx
  obtain ⟨e,f,g,k⟩ := slots (a:=a.symm 0) (b:=a.symm i) (c:=a.symm z) (d:=a.symm t)
    (A:=b.symm 0) (B:=b.symm i) (C:=b.symm z) (D:=b.symm t)
    ha.1 ha.2.1 ha.2.2 (la _ ne.1) (la _ ne.2.1) (la _ ne.2.2.1) (la _ ne.2.2.2)
    hb.1 hb.2.1 hb.2.2 (lb' _ ne.1) (lb' _ ne.2.1) (lb' _ ne.2.2.1) (lb' _ ne.2.2.2)
  suffices e' : a.symm = b.symm from congrArg Equiv.symm e'
  apply Equiv.ext
  intro x
  rcases cover x with rfl|rfl|rfl|rfl|rfl <;> assumption

private lemma middle {a b c d y : Fin 5} (u : a < b) (v : b < c) (w : b < d)
    (ne : c ≠ d) (e : y ≠ a) (f : y ≠ b) (g : y ≠ c) (l : y ≠ d) :
    (a < y ∧ y < c ∧ y < d) ↔ y.val = 1 ∨ y.val = 2 := by
  omega

lemma hit_extra (a : Word 5) (i j : Fin 5) (hi : hit i a)
    (ne : j ≠ 0 ∧ j ≠ i ∧ j ≠ 2 ∧ j ≠ 3) :
    hit j a ↔ pos a j = 1 ∨ pos a j = 2 :=
  middle (a:=a.symm 0) (b:=a.symm i) (c:=a.symm 2) (d:=a.symm 3) (y:=a.symm j)
    hi.1 hi.2.1 hi.2.2 (a.symm.injective.ne (by decide))
    (a.symm.injective.ne ne.1) (a.symm.injective.ne ne.2.1)
    (a.symm.injective.ne ne.2.2.1) (a.symm.injective.ne ne.2.2.2)

private def first : Fin 12 → Fin 5 → Fin 5 :=
  ![![1,2,3,4,0], ![0,2,3,4,1], ![0,1,3,4,2], ![0,1,2,4,3], ![0,1,2,3,4], ![0,3,2,4,1],
    ![1,2,4,3,0], ![0,2,4,3,1], ![0,1,4,3,2], ![0,1,4,2,3], ![0,1,3,2,4], ![0,3,4,2,1]]

private lemma bij (i : Fin 12) : Function.Bijective (first i) := by
  have h : ∀ i, ∀ x y, first i x = first i y → x = y := by decide +kernel
  exact Finite.injective_iff_bijective.mp fun x y => h i x y

private noncomputable def row (i : Fin 12) : Word 5 := (Equiv.ofBijective (first i) (bij i)).symm

private def last : Bool → Fin 5 → Fin 5
  | true => ![0,4,3,2,1]
  | false => ![0,4,2,3,1]

private lemma lb (i : Bool) : Function.Bijective (last i) := by
  have h : ∀ i, ∀ x y, last i x = last i y → x = y := by decide +kernel
  exact Finite.injective_iff_bijective.mp fun x y => h i x y

private noncomputable def high (b : Bool) : Word 5 := (Equiv.ofBijective (last b) (lb b)).symm
private noncomputable def low (b : Bool) : Word 5 := if b then row 4 else row 10

private lemma apart (b : Bool) : ¬ 3 ≤ ulam_lcs 5 (low b) (high b) := by
  have no : ∀ q : Bool, ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j →
      ¬ (pos (low q) i < pos (low q) j ↔ pos (high q) i < pos (high q) j) := by
    decide +kernel
  suffices h : ulam_lcs 5 (low b) (high b) ≤ 2 by omega
  apply Finset.sup_le
  intro S h
  have ok : Same (low b) (high b) S := (mem_filter.mp h).2
  have bound : (S \ {0}).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    have a := mem_sdiff.mp hi
    have c := mem_sdiff.mp hj
    by_contra e
    exact no b i j (by simpa using a.2) (by simpa using c.2) e (ok _ a.1 _ c.1)
  have w := card_le_card (show S ⊆ (S \ {0}) ∪ {0} by
    intro x hx
    by_cases e : x ∈ ({0} : Pool 5)
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,e⟩))
  have l := card_union_le (S \ {0}) {0}
  rw [card_singleton] at l
  omega

lemma separate (G : Fam 5) (good : Anti G 2)
    (closed : ∀ a ∈ G, ∀ b, signal a = signal b → b ∈ G)
    (a b : Word 5) (ha : a ∈ G) (hb : b ∈ G) (x : hit 1 a) (y : hit 4 b)
    (hy : ¬ hit 1 b) (eq : code a = code b) : False := by
  simp only [code,if_pos x,if_neg hy,Prod.mk.injEq] at eq
  have q := congrArg Fin.val eq.2
  change pos a 4 = pos b 1 at q
  have hx : ¬ hit 4 a := by
    rw [hit_extra a 1 4 x (by decide),q,← hit_extra b 4 1 y (by decide)]
    exact hy
  let t := decide (pos a 2 < pos a 3)
  have l : ∀ z, signal (low z) = (z,true,false) := by decide +kernel
  have r : ∀ z, signal (high z) = (!z,false,true) := by decide +kernel
  have e : decide (pos b 2 < pos b 3) = !t := by
    unfold t
    rw [eq.1]
    have := diff b 2 3 (by decide)
    by_cases w : pos b 2 < pos b 3
    · rw [decide_eq_true w, decide_eq_false (not_lt.mpr w.le)]
      rfl
    rw [decide_eq_false w, decide_eq_true (by omega : pos b 3 < pos b 2)]
    rfl
  have u := closed a ha (low t) (by rw [l]; simp [signal,t,x,hx])
  have v := closed b hb (high t) (by rw [r]; simp [signal,e,hy,y])
  exact apart t (good _ u _ v)

lemma equal_slot (a b : Word 5) (i j : Fin 5)
    (cover : ∀ k, k = 0 ∨ k = i ∨ k = j ∨ k = 2 ∨ k = 3)
    (ne : j ≠ 0 ∧ j ≠ i ∧ j ≠ 2 ∧ j ≠ 3)
    (x : hit i a) (y : hit i b)
    (ori : pos a 2 < pos a 3 ↔ pos b 2 < pos b 3)
    (slot : a.symm j = b.symm j) : a = b := by
  by_cases lt : pos a 2 < pos a 3
  · exact one a b i j 2 3 cover ne ⟨x.1,x.2.1,lt⟩ ⟨y.1,y.2.1,ori.mp lt⟩ slot
  have u := diff a 2 3 (by decide)
  have v := diff b 2 3 (by decide)
  exact one a b i j 3 2 (by intro l; specialize cover l; tauto) (by tauto)
    ⟨x.1,x.2.2,by omega⟩ ⟨y.1,y.2.2,by omega⟩ slot

lemma upper (G : Fam 5) (good : Anti G 2)
    (passes : ∀ a ∈ G, hit 1 a ∨ hit 4 a)
    (closed : ∀ a ∈ G, ∀ b, signal a = signal b → b ∈ G) : G.card ≤ 10 := by
  have h : Set.InjOn code (↑G : Set (Word 5)) := by
    intro a ha b hb eq
    by_cases x : hit 1 a
    · by_cases y : hit 1 b
      · simp only [code,if_pos x,if_pos y,Prod.mk.injEq] at eq
        exact equal_slot a b 1 4 (by decide) (by decide) x y (by simpa using eq.1) eq.2
      exact (separate G good closed a b ha hb x ((passes b hb).resolve_left y) y eq).elim
    by_cases y : hit 1 b
    · exact (separate G good closed b a hb ha y ((passes a ha).resolve_left x) x eq.symm).elim
    simp only [code,if_neg x,if_neg y,Prod.mk.injEq] at eq
    have u := diff a 2 3 (by decide)
    have v := diff b 2 3 (by decide)
    have ori : pos a 3 < pos a 2 ↔ pos b 3 < pos b 2 := by simpa using eq.1
    exact equal_slot a b 4 1 (by decide) (by decide) ((passes a ha).resolve_left x)
      ((passes b hb).resolve_left y) (by omega) eq.2
  rw [← card_image_of_injOn h]
  exact (card_le_univ _).trans (by decide)

local instance  aftdLocal_1c078eac4e74c366_0 (a b : Word 5) (S : Pool 5) : Decidable (Same a b S) := by
  unfold Same
  infer_instance

set_option maxHeartbeats 900000 in
private lemma triple (i j : Fin 12) : 3 ≤ ulam_lcs 5 (row i) (row j) := by
  have test : ∀ u v, Same (row u) (row v) {0,1,2} ∨
      Same (row u) (row v) {0,1,3} ∨ Same (row u) (row v) {0,4,2} := by
    decide +kernel
  have ok (U : Pool 5) (h : Same (row i) (row j) U) (c : U.card = 3) :
      3 ≤ ulam_lcs 5 (row i) (row j) := by
    rw [← c]
    exact Finset.le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_univ _,h⟩)
  rcases test i j with h|h|h <;> exact ok _ h (by decide +kernel)
end UClones
open UClones

theorem not_ulam_clone_two_bits :
    ¬ ∀ F : UBound.Fam 5, UBound.Anti F 2 →
      (∀ a ∈ F, UClones.hit 1 a ∨ UClones.hit 4 a) →
      ∃ G : UBound.Fam 5, UBound.Anti G 2 ∧ (∀ a ∈ G, UClones.hit 1 a ∨ UClones.hit 4 a) ∧
        (∀ a ∈ G, ∀ b, UClones.signal a = UClones.signal b → b ∈ G) ∧ F.card ≤ G.card := by
  intro all
  have inj : Function.Injective row := by
    have e : ∀ i j, (row i).symm 0 = (row j).symm 0 → (row i).symm 1 = (row j).symm 1 →
        (row i).symm 2 = (row j).symm 2 → (row i).symm 3 = (row j).symm 3 →
        (row i).symm 4 = (row j).symm 4 → i = j := by decide +kernel
    intro i j h
    exact e i j (by rw [h]) (by rw [h]) (by rw [h]) (by rw [h]) (by rw [h])
  have pass : ∀ i, hit 1 (row i) ∨ hit 4 (row i) := by decide +kernel
  obtain ⟨G,g,p,c,w⟩ := all (univ.image row) (by
    intro a ha b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact triple i j) (by
      intro a ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact pass i)
  have k := w.trans (upper G g p c)
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at k
  omega
