import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_merge_orders

Topic: combinatorics   Node: 080a7ef2e2db

Provenance: helper lemma. IN-3659, OP-4544. Conjecture 1 in arXiv:2403.02276. Theorems 1.1 and 1.2 and §6 of arXiv:2612.40620 give an exponential sufficient threshold and ask to lower it. Helper for ulam_polynomial_anticode. Counts the merge choices of two partial orders. The two sides outside their overlap have at most u labels each.

Let a nonempty family F of permutations have common orders on Y minus A and on Y minus B. If each of the two set differences of A,B has size at most u, some nonempty G⊆F with |F|≤4^u|G| has a common order on Y minus the intersection of A,B.
-/

namespace UBound
open Finset
variable {n : ℕ}

lemma pin {α β : Type} (F : Finset α) (hf : F.Nonempty) (f : α → β)
    (S : Finset β) (inside : ∀ a ∈ F, f a ∈ S) {m : ℕ} (small : S.card ≤ m) :
    ∃ b ∈ S, ∃ G ⊆ F, G.Nonempty ∧ F.card ≤ m * G.card ∧ ∀ a ∈ G, f a = b := by
  classical
  have sn : S.Nonempty := by
    obtain ⟨a,ha⟩ := hf
    exact ⟨_,inside a ha⟩
  let g (b : β) := F.filter fun a => f a = b
  obtain ⟨b,hb,mx⟩ := S.exists_max_image (fun b => (g b).card) sn
  have bd : F.card ≤ m * (g b).card := by
    calc
      _ = ∑ x ∈ S, (g x).card := by
        have he : (F.filter fun a => f a ∈ S) = F := filter_true_of_mem inside
        exact ((sum_card_fiberwise_eq_card_filter F S f).trans (congrArg card he)).symm
      _ ≤ ∑ _x ∈ S, (g b).card := sum_le_sum mx
      _ = S.card * (g b).card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ small
  exact ⟨b,hb,g b,filter_subset _ _,card_pos.mp (Nat.pos_of_mul_pos_left
    ((card_pos.mpr hf).trans_le bd)),bd,fun a ha => (mem_filter.mp ha).2⟩

lemma pinVals {α β : Type} (F : Finset α) (hf : F.Nonempty) (A : Pool n)
    (f : α → Fin n → β) (B : Fin n → Finset β) (m : ℕ)
    (inside : ∀ a ∈ F, ∀ x ∈ A, f a x ∈ B x) (small : ∀ x ∈ A, (B x).card ≤ m) :
    ∃ G ⊆ F, G.Nonempty ∧ F.card ≤ m^A.card * G.card ∧
      ∀ a ∈ G, ∀ b ∈ G, ∀ x ∈ A, f a x = f b x := by
  classical
  induction A using Finset.induction_on generalizing F with
  | empty => exact ⟨F,Subset.rfl,hf,by simp,by simp⟩
  | @insert x A hx ih =>
    obtain ⟨v,_,L,lf,ln,ls,lv⟩ := pin F hf (fun a => f a x) (B x)
      (fun a ha => inside a ha x (mem_insert_self _ _)) (small x (mem_insert_self _ _))
    obtain ⟨G,gl,gn,gs,gv⟩ := ih L ln
      (fun a ha y hy => inside a (lf ha) y (mem_insert_of_mem hy))
      (fun y hy => small y (mem_insert_of_mem hy))
    refine ⟨G,gl.trans lf,gn,?_,fun a ha b hb y hy => ?_⟩
    · rw [card_insert_of_notMem hx, pow_succ', mul_assoc]
      exact ls.trans (Nat.mul_le_mul_left _ gs)
    rcases mem_insert.mp hy with rfl | hh
    · exact (lv a (gl ha)).trans (lv b (gl hb)).symm
    exact gv a ha b hb y hh

def atMost (S : Pool n) (t : ℕ) : Finset (Pool n) :=
  (range (t+1)).biUnion fun i => S.powersetCard i

lemma atMost_mem {S U : Pool n} {t : ℕ} (h : U ⊆ S) (ht : U.card ≤ t) :
    U ∈ atMost S t :=
  mem_biUnion.mpr ⟨U.card,mem_range.mpr (by omega),mem_powersetCard.mpr ⟨h,rfl⟩⟩

lemma atMost_bound (S : Pool n) (t m : ℕ) (hm : 0 < m) (hs : S.card ≤ m) :
    (atMost S t).card ≤ (2*m)^t := by
  have ts : t+1 ≤ 2^t := by
    clear hs
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ]; omega
  calc
    _ ≤ ∑ i ∈ range (t+1), (S.powersetCard i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range (t+1), m^t := by
      refine sum_le_sum fun i hi => ?_
      rw [card_powersetCard]
      exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left hs _).trans
        (Nat.pow_le_pow_right hm (Nat.le_of_lt_succ (mem_range.mp hi))))
    _ = (t+1)*m^t := by simp
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_right _ ts
end UBound

namespace UBound
open Finset
variable {n : ℕ}

noncomputable def rk (a : Word n) (S : Pool n) (x : Fin n) : ℕ :=
  (S.filter fun y => pos a y < pos a x).card

lemma pos_inj (a : Word n) {x y : Fin n} (h : pos a x = pos a y) : x = y :=
  a.symm.injective (Fin.ext h)

lemma rk_lt {a : Word n} {S : Pool n} {x y : Fin n} (hx : x ∈ S) (hy : y ∈ S) :
    rk a S x < rk a S y ↔ pos a x < pos a y := by
  constructor
  · intro h
    by_contra! e
    exact h.not_ge (card_le_card (fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,lt_of_lt_of_le (mem_filter.mp hi).2 e⟩))
  intro h
  apply card_lt_card
  have s : (S.filter fun z => pos a z < pos a x) ⊆ (S.filter fun z => pos a z < pos a y) :=
    fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,lt_trans (mem_filter.mp hi).2 h⟩
  exact (ssubset_iff_of_subset s).mpr
    ⟨x, mem_filter.mpr ⟨hx,h⟩,by simp⟩

private lemma fillRank_one (a b : Word n) (S D : Pool n) (h : Same a b (S \ D))
    (p : ∀ x ∈ S ∩ D, rk a S x = rk b S x)
    (x : Fin n) (hx : x ∈ S) (xd : x ∈ D) (y : Fin n) (hy : y ∈ S) (yd : y ∉ D)
    (lt : pos a x < pos a y) : pos b x < pos b y := by
  by_contra! ge
  have xy : pos b y < pos b x := ge.lt_of_ne (fun e => yd (pos_inj b e ▸ xd))
  have sub : (S.filter fun z => pos a z < pos a x) ⊆
      (S.filter fun z => pos b z < pos b x) := by
    intro z hz
    obtain ⟨zs,zx⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨zs,?_⟩
    by_cases zd : z ∈ D
    · rw [← rk_lt zs hx, ← p z (mem_inter.mpr ⟨zs,zd⟩), ← p x (mem_inter.mpr ⟨hx,xd⟩)]
      exact (rk_lt zs hx).mpr zx
    exact ((h z (mem_sdiff.mpr ⟨zs,zd⟩) y (mem_sdiff.mpr ⟨hy,yd⟩)).mp
      (zx.trans lt)).trans xy
  have bad : rk a S x < rk b S x := card_lt_card ((ssubset_iff_of_subset sub).mpr
    ⟨y, mem_filter.mpr ⟨hy,xy⟩,fun he => lt.asymm (mem_filter.mp he).2⟩)
  exact bad.ne (p x (mem_inter.mpr ⟨hx,xd⟩))

lemma fillRank (a b : Word n) (S D : Pool n) (h : Same a b (S \ D))
    (p : ∀ x ∈ S ∩ D, rk a S x = rk b S x) : Same a b S := by
  have mixed (x : Fin n) (hx : x ∈ S) (xd : x ∈ D) (y : Fin n) (hy : y ∈ S)
      (yd : y ∉ D) : pos a x < pos a y ↔ pos b x < pos b y :=
    ⟨fillRank_one a b S D h p x hx xd y hy yd,
      fillRank_one b a S D h.symm (fun z hz => (p z hz).symm) x hx xd y hy yd⟩
  intro x hx y hy
  by_cases xd : x ∈ D
  · by_cases yd : y ∈ D
    · rw [← rk_lt hx hy, ← rk_lt hx hy, p x (mem_inter.mpr ⟨hx,xd⟩),
        p y (mem_inter.mpr ⟨hy,yd⟩)]
    exact mixed x hx xd y hy yd
  by_cases yd : y ∈ D
  · have e := mixed y hy yd x hx xd
    have ex : pos a x ≠ pos a y := fun h => xd (pos_inj a h ▸ yd)
    have ey : pos b x ≠ pos b y := fun h => xd (pos_inj b h ▸ yd)
    omega
  exact h x (mem_sdiff.mpr ⟨hx,xd⟩) y (mem_sdiff.mpr ⟨hy,yd⟩)

lemma fill (a b : Word n) (D : Pool n) (h : Same a b (univ \ D))
    (p : ∀ x ∈ D, pos a x = pos b x) : a = b := by
  have e : Same a b univ := fillRank a b univ D h (by
    intro x hx
    unfold rk
    rw [count_preceding, count_preceding]
    exact p x (mem_inter.mp hx).2)
  suffices he : a.symm = b.symm from congrArg Equiv.symm he
  ext x
  change pos a x = pos b x
  rw [← count_preceding, ← count_preceding b]
  congr 1
  exact filter_congr fun i hi => e i hi x (mem_univ _)

end UBound

namespace UBound
open Finset

-- Keep the zero fibre if it has half the mass. Otherwise decrease each positive label.
private lemma pinNat_aux {α : Type} (m : ℕ) :
    ∀ (F : Finset α), F.Nonempty → ∀ f : α → ℕ, (∀ a ∈ F, f a ≤ m) →
      ∃ k : ℕ, ∃ G ⊆ F, G.Nonempty ∧ F.card ≤ 2^(k+1)*G.card ∧ ∀ a ∈ G, f a = k := by
  classical
  induction m with
  | zero =>
    intro F hn f bound
    refine ⟨0,F,Subset.rfl,hn,?_,fun a ha => Nat.eq_zero_of_le_zero (bound a ha)⟩
    simp only [zero_add, pow_one]
    omega
  | succ m ih =>
    intro F hn f bound
    let L := F.filter fun a => f a = 0
    let R := F.filter fun a => ¬ f a = 0
    have sum : L.card + R.card = F.card :=
      card_filter_add_card_filter_not (s := F) (fun a => f a = 0)
    have pos := card_pos.mpr hn
    by_cases big : F.card ≤ 2 * L.card
    · refine ⟨0,L,filter_subset _ _,card_pos.mp (by omega),?_,
        fun a ha => (mem_filter.mp ha).2⟩
      simpa using big
    have rn : R.Nonempty := card_pos.mp (by omega)
    have smaller : ∀ a ∈ R, f a - 1 ≤ m := by
      intro a ha
      have e := bound a (mem_filter.mp ha).1
      omega
    obtain ⟨k,G,gr,gn,bd,val⟩ := ih R rn (fun a => f a - 1) smaller
    refine ⟨k+1,G,gr.trans (filter_subset _ _),gn,?_,?_⟩
    · rw [pow_succ' 2 (k+1),mul_assoc]
      omega
    intro a ha
    have hne : f a ≠ 0 := (mem_filter.mp (gr ha)).2
    have e : f a - 1 = k := val a ha
    omega

lemma pinNat {α : Type} (F : Finset α) (hn : F.Nonempty) (f : α → ℕ) :
    ∃ k : ℕ, ∃ G ⊆ F, G.Nonempty ∧ F.card ≤ 2^(k+1)*G.card ∧ ∀ a ∈ G, f a = k :=
  pinNat_aux (F.sup f) F hn f fun _ ha => Finset.le_sup (f := f) ha

lemma pinH {n h : ℕ} (F : Fam n) (hn : F.Nonempty) (H : Word n → Pool n)
    (he : ∀ a ∈ F, (H a).card = h) :
    ∃ L : Pool n, L.card = h ∧ ∃ G ⊆ F,
      G.Nonempty ∧ 2^h*F.card ≤ 2*n^h*G.card ∧ ∀ a ∈ G, H a = L := by
  have size : ((univ : Pool n).powersetCard h).card ≤ n.choose h := by
    rw [card_powersetCard,card_univ,Fintype.card_fin]
  obtain ⟨L,hl,G,gf,gn,bd,val⟩ := pin F hn H ((univ : Pool n).powersetCard h)
    (fun a ha => mem_powersetCard.mpr ⟨subset_univ _,he a ha⟩) size
  refine ⟨L,(mem_powersetCard.mp hl).2,G,gf,gn,?_,val⟩
  have fac : 2^h ≤ 2*h.factorial := by
    cases h with
    | zero => simp
    | succ k =>
      have e : 2^k ≤ (k+1).factorial := by
        simpa [Nat.add_comm] using (Nat.factorial_mul_pow_le_factorial (m := 1) (n := k))
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ e
  have mult : 2^h*n.choose h ≤ 2*n^h := by
    refine (Nat.mul_le_mul_right _ fac).trans ?_
    rw [mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
  calc
    2^h*F.card ≤ 2^h*(n.choose h*G.card) := Nat.mul_le_mul_left _ bd
    _ = (2^h*n.choose h)*G.card := (mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ mult

end UBound

namespace UBound
open Finset

-- A first strict increase would have to receive its old rank from an earlier increase.
private lemma rank_image_le {n : ℕ} {a b : Word n} {S D : Pool n} (sd : S ⊆ D)
    (same : Same a b S) (inc : S.image (rk a D) ⊆ S.image (rk b D)) :
    ∀ x ∈ S, rk b D x ≤ rk a D x := by
  intro x hx
  by_contra! bad
  let C := S.filter fun i => rk a D i < rk b D i
  have ne : C.Nonempty := ⟨x,mem_filter.mpr ⟨hx,bad⟩⟩
  obtain ⟨y,hy,least⟩ := C.exists_min_image (rk a D) ne
  obtain ⟨ys,lt⟩ := mem_filter.mp hy
  obtain ⟨z,zs,eq⟩ := mem_image.mp (inc (mem_image_of_mem (rk a D) ys))
  have before : rk b D z < rk b D y := eq.trans_lt lt
  have earlier : rk a D z < rk a D y := (rk_lt (sd zs) (sd ys)).mpr
    ((same z zs y ys).mpr ((rk_lt (sd zs) (sd ys)).mp before))
  have zc : z ∈ C := mem_filter.mpr ⟨zs, earlier.trans_eq eq.symm⟩
  exact earlier.not_ge (least z zc)

end UBound

open Finset UBound

theorem ulam_merge_orders {n u : ℕ} (F : Fam n) (A B Y : Pool n) (hn : F.Nonempty)
    (ha : (A \ B).card ≤ u) (hb : (B \ A).card ≤ u)
    (hx : ∀ a ∈ F, ∀ b ∈ F, Same a b (Y \ A) ∧ Same a b (Y \ B)) :
    ∃ G ⊆ F, G.Nonempty ∧ F.card ≤ 4^u * G.card ∧
      ∀ a ∈ G, ∀ b ∈ G, Same a b (Y \ (A ∩ B)) := by
  let S := Y ∩ (A \ B)
  let T := Y ∩ (B \ A)
  let D := S ∪ T
  have sd : S ⊆ D := subset_union_left
  have cap : D.card ≤ 2*u := by
    have sa : S.card ≤ u := (card_le_card inter_subset_right).trans ha
    have tb : T.card ≤ u := (card_le_card inter_subset_right).trans hb
    exact (card_union_le S T).trans ((Nat.add_le_add sa tb).trans (two_mul u).symm.le)
  let code (a : Word n) := S.image (rk a D)
  have inside (a : Word n) (_ : a ∈ F) : code a ∈ (range (2*u)).powerset := by
    apply mem_powerset.mpr
    intro k hk
    obtain ⟨x,xs,rfl⟩ := mem_image.mp hk
    have lt : rk a D x < D.card := by
      unfold rk
      apply card_lt_card
      exact ⟨filter_subset _ _,fun back => (lt_irrefl _) (mem_filter.mp (back (sd xs))).2⟩
    exact mem_range.mpr (lt.trans_le cap)
  have count : (range (2*u)).powerset.card ≤ 4^u := by
    rw [card_powerset,card_range,pow_mul] <;> exact le_rfl
  obtain ⟨_,_,G,gf,gn,bd,fixed⟩ := pin F hn code _ inside count
  refine ⟨G,gf,gn,bd,?_⟩
  intro a ag b bg
  obtain ⟨left,right⟩ := hx a (gf ag) b (gf bg)
  have ss : Same a b S := right.mono (by intro i hi; simp [S] at hi ⊢; tauto)
  have eq : S.image (rk a D) = S.image (rk b D) := (fixed a ag).trans (fixed b bg).symm
  have dd : Same a b D := by
    refine fillRank a b D S (left.mono ?_) ?_
    · intro i hi
      simp [D,S,T] at hi ⊢
      tauto
    intro i hi
    have h := (mem_inter.mp hi).2
    exact le_antisymm (rank_image_le sd ss.symm eq.ge i h) (rank_image_le sd ss eq.le i h)
  intro x xh y yh
  have casesXY :
      (x ∈ Y \ A ∧ y ∈ Y \ A) ∨ (x ∈ Y \ B ∧ y ∈ Y \ B) ∨ (x ∈ D ∧ y ∈ D) := by
    simp only [D,S,T,mem_inter,mem_sdiff,mem_union] at xh yh ⊢
    tauto
  rcases casesXY with ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩
  · exact left x i y j
  · exact right x i y j
  exact dd x i y j
