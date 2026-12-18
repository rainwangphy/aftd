import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesProjectionLossAndSquares
import AFTD.Kb.Tcs.F

/-!
# split_four_label_trace_card

Topic: combinatorics   Node: 522f8d8e1486

Provenance: helper lemma. OP-3554, arXiv:2612.01710 §6 and Appendix A, arXiv:2608.23275 §2. The AFTD technique note 2026-12-13-op-2807-3 proposed bounding the complete squares by puncturing the double derivative. Experiments 67448, 67468 and 67475 led to a proof with only two four-label exclusions.

Let U be a finite set of at least five elements of a type with decidable equality and let T be a finite family of subsets of U, all omitting the same element r of U. Suppose that on every four distinct points, considering complementary restrictions as the same unordered split, T exhibits neither all four singleton splits nor two singleton splits together with the split grouping those two points against the remaining two (SplitFour.clean). Then the cardinality of T is at most the cardinality of U.
-/

namespace SplitFour
open Finset
variable {α : Type} [DecidableEq α]

def flag (T : Finset (Finset α)) (a b c d : α) (s : Bool) : Prop :=
  ∃ A ∈ T, ((b ∈ A ↔ a ∈ A) ↔ s = true) ∧ ¬ (c ∈ A ↔ a ∈ A) ∧ ¬ (d ∈ A ↔ a ∈ A)

def clean (U : Finset α) (T : Finset (Finset α)) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U, a ≠ b → a ≠ c → a ≠ d →
    b ≠ c → b ≠ d → c ≠ d → flag T a b c d false → flag T b a c d false →
    ¬flag T a b c d true ∧ ¬(flag T c d a b false ∧ flag T d c a b false)

open SplitPuncture

lemma restrict_clean {U : Finset α} {T : Finset (Finset α)} (h : clean U T) (x : α) :
    clean (U.erase x) (del T x) := by
  have lift {a b c d : α} {s : Bool} (ha : a ≠ x) (hb : b ≠ x) (hc : c ≠ x) (hd : d ≠ x)
      (g : flag (del T x) a b c d s) : flag T a b c d s := by
    obtain ⟨A,hm,e⟩ := g
    obtain ⟨B,hb',rfl⟩ := mem_image.mp hm
    exact ⟨B,hb',by simpa [ha,hb,hc,hd] using e⟩
  intro a ha b hb c hc d hd e f g i j k l m
  obtain ⟨xa,ua⟩ := mem_erase.mp ha
  obtain ⟨xb,ub⟩ := mem_erase.mp hb
  obtain ⟨xc,uc⟩ := mem_erase.mp hc
  obtain ⟨xd,ud⟩ := mem_erase.mp hd
  have z := h a ua b ub c uc d ud e f g i j k (lift xa xb xc xd l) (lift xb xa xc xd m)
  exact ⟨fun v => z.1 (lift xa xb xc xd v),fun v => z.2
    ⟨lift xc xd xa xb v.1,lift xd xc xa xb v.2⟩⟩

lemma same {U : Finset α} {T : Finset (Finset α)} (h : clean U T)
    {x : α} (hx : x ∈ U) {A B : Finset α} (a : A ∈ face T x) (b : B ∈ face T x)
    {p q : α} (ph : p ∈ U.erase x) (qh : q ∈ U.erase x) (pq : p ≠ q)
    (e : p ∈ A ↔ q ∈ A) (f : p ∈ B ↔ q ∈ B) {k : α} (kh : k ∈ U.erase x)
    (ek : k ∈ A ↔ p ∈ A) : k ∈ B ↔ p ∈ B := by
  by_contra ne
  obtain ⟨xp,up⟩ := mem_erase.mp ph
  obtain ⟨xq,uq⟩ := mem_erase.mp qh
  obtain ⟨xk,uk⟩ := mem_erase.mp kh
  have kp : k ≠ p := by rintro rfl; simp at ne
  have kq : k ≠ q := by rintro rfl; exact ne f.symm
  obtain ⟨a,a₀,a₁⟩ := mem_face.mp a
  obtain ⟨b,b₀,b₁⟩ := mem_face.mp b
  have u : flag T x k p q false := by
    by_cases j : p ∈ A
    · exact ⟨A,a,by simp [a₀,ek.mpr j,j,e.mp j]⟩
    · exact ⟨insert x A,a₁,by simp [xk,xp,xq,mt ek.mp j,j,mt e.mpr j]⟩
  apply (h x hx k uk p up q uq xk.symm xp.symm xq.symm kp kq pq u ?_).1
  · by_cases j : p ∈ B
    · have l : k ∉ B := fun t => ne (iff_of_true t j)
      exact ⟨B,b,by simp [b₀,l,j,f.mp j]⟩
    · have l : k ∈ B := by by_contra t; exact ne (iff_of_false t j)
      exact ⟨insert x B,b₁,by simp [xk,xp,xq,l,j,mt f.mpr j]⟩
  · by_cases j : p ∈ B
    · have l : k ∉ B := fun t => ne (iff_of_true t j)
      exact ⟨insert x B,b₁,by simp [xk,xp,xq,l,j,f.mp j]⟩
    · have l : k ∈ B := by by_contra t; exact ne (iff_of_false t j)
      exact ⟨B,b,by simp [b₀,l,j,mt f.mpr j]⟩

lemma unique_face {U : Finset α} {T : Finset (Finset α)} (h : clean U T)
    (big : 6 ≤ U.card) (sub : ∀ B ∈ T, B ⊆ U) {r : α} (hr : r ∈ U)
    (root : ∀ B ∈ T, r ∉ B) {x : α} (hx : x ∈ U) (xr : x ≠ r) :
    (face T x).card ≤ 1 := by
  apply card_le_one.mpr
  intro A ha B hb
  have a := (mem_face.mp ha).1
  have b := (mem_face.mp hb).1
  let f := fun i : α => (decide (i ∈ A),decide (i ∈ B))
  have hsize : (univ : Finset (Bool × Bool)).card < (U.erase x).card := by
    rw [card_erase_of_mem hx]
    simp; omega
  obtain ⟨p,hp,q,hq,pq,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hsize
    (f := f) (fun _ _ => mem_univ _)
  simp [f] at he
  have eq (k : α) (hk : k ∈ U.erase x) : (k ∈ A ↔ p ∈ A) ↔ (k ∈ B ↔ p ∈ B) :=
    ⟨same h hx ha hb hp hq pq he.1 he.2 hk,same h hx hb ha hp hq pq he.2 he.1 hk⟩
  have e := eq r (mem_erase.mpr ⟨xr.symm,hr⟩)
  simp [root A a,root B b] at e
  ext k
  by_cases hk : k ∈ U.erase x
  · have := eq k hk
    tauto
  · have a' : k ∉ A := fun m => hk (mem_erase.mpr
      ⟨by rintro rfl; exact (mem_face.mp ha).2.1 m,sub A a m⟩)
    have b' : k ∉ B := fun m => hk (mem_erase.mpr
      ⟨by rintro rfl; exact (mem_face.mp hb).2.1 m,sub B b m⟩)
    simp [a',b']

end SplitFour

namespace SplitFour
abbrev Quad := Fin 5 × Fin 5 × Fin 5 × Fin 5

def tests : List Quad :=
  [(1,2,3,4),
   (1,3,2,4),
   (1,4,2,3),
   (2,3,1,4),
   (2,4,1,3),
   (3,4,1,2),
   (0,2,3,4),
   (0,3,2,4),
   (0,4,2,3),
   (2,3,0,4),
   (2,4,0,3),
   (3,4,0,2),
   (0,1,3,4),
   (0,3,1,4),
   (0,4,1,3),
   (1,3,0,4),
   (1,4,0,3),
   (3,4,0,1),
   (0,1,2,4),
   (0,2,1,4),
   (0,4,1,2),
   (1,2,0,4),
   (1,4,0,2),
   (2,4,0,1),
   (0,1,2,3),
   (0,2,1,3),
   (0,3,1,2),
   (1,2,0,3),
   (1,3,0,2),
   (2,3,0,1)]

def detect (l : List ℕ) (a b c d : Fin 5) (s : Bool) : Bool :=
  l.any fun t => ((t.testBit b.val == t.testBit a.val) == s) &&
    t.testBit c.val != t.testBit a.val && t.testBit d.val != t.testBit a.val

def caught (l : List ℕ) (r : Quad) : Bool :=
  let (a,b,c,d) := r
  detect l a b c d false && detect l b a c d false &&
    (detect l a b c d true || (detect l c d a b false && detect l d c a b false))

def distinct (r : Quad) : Prop :=
  r.1 ≠ r.2.1 ∧ r.1 ≠ r.2.2.1 ∧ r.1 ≠ r.2.2.2 ∧ r.2.1 ≠ r.2.2.1 ∧
    r.2.1 ≠ r.2.2.2 ∧ r.2.2.1 ≠ r.2.2.2

instance (r : Quad) : Decidable (distinct r) := by unfold distinct; infer_instance

theorem distinct_tests : ∀ r ∈ tests, distinct r := by decide +kernel

def codes : List ℕ := (List.range 16).filter (fun i => i != 0)

def tag (a b c d : Bool) : ℕ := a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat

lemma tag_lt : ∀ a b c d, tag a b c d < 16 := by decide +kernel

lemma tag_index : ∀ a b c d, ∀ i : Fin 5, (tag a b c d).testBit i.val =
    (![a,b,c,d,false] : Fin 5 → Bool) i := by decide +kernel

end SplitFour

namespace SplitFour

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8000 in
lemma small_check : (codes.sublistsLen 5).all (fun l => tests.any (caught l)) = true :=
  by decide +kernel


end SplitFour

namespace SplitFour
open Finset
variable {α : Type} [DecidableEq α] {U : Finset α} {T : Finset (Finset α)}

def encode (e : Fin 5 → α) (A : Finset α) :=
  tag (decide (e 0 ∈ A)) (decide (e 1 ∈ A)) (decide (e 2 ∈ A)) (decide (e 3 ∈ A))

lemma tag_mem {e : Fin 5 → α} {A : Finset α} (hr : e 4 ∉ A) (i : Fin 5) :
    (encode e A).testBit i.val = true ↔ e i ∈ A := by
  rw [encode,tag_index]
  fin_cases i <;> simp [hr]

lemma flag_of_test {e : Fin 5 → α} (hr : ∀ A ∈ T, e 4 ∉ A) {l : List ℕ}
    (sub : ∀ k ∈ l, k ∈ T.image (encode e)) {a b c d : Fin 5} {s : Bool}
    (test : detect l a b c d s = true) : flag T (e a) (e b) (e c) (e d) s := by
  obtain ⟨k,hk,h⟩ := List.any_eq_true.mp test
  obtain ⟨A,ha,rfl⟩ := mem_image.mp (sub k hk)
  refine ⟨A,ha,?_⟩
  have hiff (i j : Fin 5) :
      ((encode e A).testBit i.val = (encode e A).testBit j.val) ↔ (e i ∈ A ↔ e j ∈ A) := by
    rw [Bool.eq_iff_iff,tag_mem (hr A ha),tag_mem (hr A ha)]
  simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq,Ne,hiff] at h
  obtain ⟨⟨x,y⟩,z⟩ := h
  refine ⟨?_,y,z⟩
  rw [← x,beq_iff_eq,hiff]

lemma five_bound (g : clean U T) (e : Fin 5 → α) (he : Function.Injective e)
    (inside : ∀ i, e i ∈ U) (onto : ∀ x ∈ U, ∃ i, e i = x)
    (hr : ∀ A ∈ T, e 4 ∉ A) (su : ∀ A ∈ T, A ⊆ U) : T.card ≤ 5 := by
  let F := T.image (encode e)
  have inj : F.card = T.card := by
    apply card_image_of_injOn
    intro A ha B hb h
    change encode e A = encode e B at h
    ext x
    by_cases hx : x ∈ U
    · obtain ⟨i,rfl⟩ := onto x hx
      rw [← tag_mem (hr A ha) i,← tag_mem (hr B hb) i,h]
    · simp [show x ∉ A from fun t => hx (su A ha t),show x ∉ B from fun t => hx (su B hb t)]
  let L := codes.filter (fun k => decide (k ∈ F))
  have len : L.length = (F.erase 0).card := by
    have nd : L.Nodup := (List.nodup_range.filter _).filter _
    rw [← List.toFinset_card_of_nodup nd]
    congr 1
    ext k
    simp only [L,codes,List.mem_toFinset,List.mem_filter,List.mem_range,bne_iff_ne,
      decide_eq_true_eq,mem_erase]
    refine ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨?_,h.1⟩,h.2⟩⟩
    obtain ⟨A,_,rfl⟩ := mem_image.mp h.2
    exact tag_lt _ _ _ _
  by_contra h
  have len' : 5 ≤ L.length := by
    rw [len]
    by_cases hz : 0 ∈ F
    · rw [card_erase_of_mem hz]; omega
    · rw [erase_eq_of_notMem hz]; omega
  have key : L.take 5 ∈ codes.sublistsLen 5 := List.mem_sublistsLen.mpr
    ⟨(List.take_sublist _ _).trans List.filter_sublist,by simp [List.length_take,len']⟩
  obtain ⟨⟨a,b,c,d⟩,ht,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp small_check _ key)
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := distinct_tests _ ht
  have lift {i j k l : Fin 5} {s : Bool} (z : detect (L.take 5) i j k l s = true) :
      flag T (e i) (e j) (e k) (e l) s := by
    apply flag_of_test hr _ z
    intro w hw
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hw)).2
  simp only [caught,Bool.and_eq_true,Bool.or_eq_true] at hit
  have bad := g (e a) (inside a) (e b) (inside b) (e c) (inside c) (e d) (inside d)
    (he.ne ab) (he.ne ac) (he.ne ad) (he.ne bc) (he.ne bd) (he.ne cd)
    (lift hit.1.1) (lift hit.1.2)
  exact hit.2.elim (fun j => bad.1 (lift j)) (fun j => bad.2 ⟨lift j.1,lift j.2⟩)
end SplitFour

namespace SplitFour
open Finset SplitPuncture
variable {α : Type} [DecidableEq α]

lemma bound (U : Finset α) (T : Finset (Finset α)) (r : α) (hu : 5 ≤ U.card)
    (hr : r ∈ U) (root : ∀ A ∈ T, r ∉ A) (sub : ∀ A ∈ T, A ⊆ U)
    (g : clean U T) : T.card ≤ U.card := by
  induction U using Finset.strongInductionOn generalizing T with
  | _ U ih =>
    by_cases e : U.card = 5
    · let ψ := (Fintype.equivFinOfCardEq (by simpa using e : Fintype.card U = 5)).symm
      let z : U := ⟨r,hr⟩
      let w := (Equiv.swap (4 : Fin 5) (ψ.symm z)).trans ψ
      let f : Fin 5 → α := fun i => w i
      have hf : f 4 = r := by simp [f,w,z]
      rw [e]
      apply five_bound g f (Subtype.val_injective.comp w.injective)
        (fun i => (w i).property) _ (by simpa [hf] using root) sub
      intro x hx
      obtain ⟨i,a⟩ := w.surjective ⟨x,hx⟩
      exact ⟨i,congrArg Subtype.val a⟩
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (U.erase r).card by rw [card_erase_of_mem hr]; omega)
    obtain ⟨xr,xu⟩ := mem_erase.mp hx
    have u := unique_face g (by omega) sub hr root xu xr
    have t := card_erase_of_mem xu
    have a : (del T x).card ≤ (U.erase x).card := by
      apply ih (U.erase x) (erase_ssubset xu) _ (by omega) (mem_erase.mpr ⟨xr.symm,hr⟩)
        _ _ (restrict_clean g x)
      · intro A h
        obtain ⟨B,hb,rfl⟩ := mem_image.mp h
        exact fun j => root B hb (mem_erase.mp j).2
      · intro A h
        obtain ⟨B,hb,rfl⟩ := mem_image.mp h
        intro k hk
        exact mem_erase.mpr ⟨(mem_erase.mp hk).1,sub B hb (mem_erase.mp hk).2⟩
    rw [SplitPuncture.partition T x]
    omega

end SplitFour

theorem split_four_label_trace_card {α : Type} [DecidableEq α] (U : Finset α)
    (T : Finset (Finset α)) (r : α) (hu : 5 ≤ U.card)
    (hr : r ∈ U) (root : ∀ A ∈ T, r ∉ A) (sub : ∀ A ∈ T, A ⊆ U)
    (g : SplitFour.clean U T) : T.card ≤ U.card := by
  exact SplitFour.bound U T r hu hr root sub g
