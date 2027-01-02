import AFTD.Prelude
import AFTD.Kb.Tcs.UlamBloomDeficit
import AFTD.Kb.Tcs.UlamBloomPlace
import AFTD.Kb.Tcs.UlamBloomTwo
import AFTD.Kb.Tcs.UlamAvoidBlocks
import AFTD.Kb.Tcs.UlamBlockReversal
import AFTD.Kb.Tcs.UlamPetalBlocks
import AFTD.Kb.Tcs.SunflowerBound
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.IsSunflower

/-!
# ulam_many_order_balls

Topic: combinatorics   Node: ccf81c41ba75

Provenance: original. Related work: IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/choices-4048.md

For each natural t≥5 there exists a natural K such that for all n≥t the following holds. Let F be a family of permutations of n letters sharing at least t letters in order in pairs. Let A be at least K distinct sets Q of size t+1 such that on each Q all members of F have deletion distance at most one from a fixed order depending on Q. Then there are t labels S and a subfamily G of F with at most one word for each layout of the letters outside S and with 2|F| ≤ n! / t! + |G|. Here a layout records the exact position of every letter outside S.
-/

set_option maxHeartbeats 1300000
open UBound Finset UBloom
namespace UBloom
open scoped Classical

def Rich {n : ℕ} (F : Fam n) (S : Pool n) : Prop :=
  ∃ w : Word n, ∀ a ∈ F, UBound.dist w a S ≤ 1

def Select {n : ℕ} (t : ℕ) (F : Fam n) : Prop :=
  ∃ (S : Pool n) (G : Fam n), S.card = t ∧ G ⊆ F ∧
    (∀ a ∈ G, ∀ b ∈ G, (∀ i ∉ S, pos a i = pos b i) → a = b) ∧
    2 * F.card ≤ n.descFactorial (n-t) + G.card

lemma select_of_gap {n : ℕ} (w : Word n) (S X : Pool n) (ht : 5 ≤ S.card)
    (dis : Disjoint S X) (many : 8 * cost S.card ≤ X.card)
    (gap : ∀ x ∈ X, ∀ y ∈ X, profile w S x = profile w S y)
    (F : Fam n) (ha : Anti F (n-S.card))
    (close : ∀ a ∈ F, ∀ x ∈ X, UBound.dist w a (insert x S) ≤ 1) :
    Select S.card F := by
  let P := cylinder w (univ \ S)
  refine ⟨S,F ∩ P,rfl,inter_subset_left,?_,?_⟩
  · intro a ha b hb h
    exact fill a b (univ \ S) ((mem_cylinder.mp (mem_inter.mp ha).2).trans
      (mem_cylinder.mp (mem_inter.mp hb).2).symm) (fun i hi => h i (mem_sdiff.mp hi).2)
  have d : 2 * (F \ P).card ≤ (P \ F).card := ulam_bloom_deficit w S X ht dis many gap F ha close
  have pc : P.card = n.descFactorial (n-S.card) := by
    rw [show P = cylinder w (univ \ S) from rfl,card_cylinder,
      card_sdiff_of_subset (subset_univ _), card_univ,Fintype.card_fin]
  have e := card_sdiff_add_card_inter F P
  have f := card_sdiff_add_card_inter P F
  rw [inter_comm] at f
  omega

end UBloom
open UBound Finset UBloom
open scoped Classical

namespace UBloom
variable {n : ℕ}

lemma insert_same {a b : Word n} {S : Pool n} (x : Fin n) (co : Same a b S)
    (sz : (profile a S x).card = (profile b S x).card) : Same a b (insert x S) := by
  have eq : profile a S x = profile b S x := by
    by_contra ne
    obtain ⟨i,hi,ni⟩ := not_subset.mp (show ¬ profile a S x ⊆ profile b S x from
      fun g => ne (eq_of_subset_of_card_le g sz.ge))
    obtain ⟨j,hj,nj⟩ := not_subset.mp (show ¬ profile b S x ⊆ profile a S x from
      fun g => ne (eq_of_subset_of_card_le g sz.le).symm)
    obtain ⟨is,ix⟩ := mem_filter.mp hi
    obtain ⟨js,jx⟩ := mem_filter.mp hj
    have l : pos a x ≤ pos a j := le_of_not_gt (fun z => nj (mem_filter.mpr ⟨js,z⟩))
    exact ni (mem_filter.mpr ⟨is,((co _ is _ js).mp (ix.trans_le l)).trans jx⟩)
  have side (i) (hi : i ∈ S) : pos a i < pos a x ↔ pos b i < pos b x := by
    simpa [profile,hi] using (show i ∈ profile a S x ↔ i ∈ profile b S x by rw [eq])
  intro i hi j hj
  rcases mem_insert.mp hi with rfl|is <;> rcases mem_insert.mp hj with rfl|js
  · simp
  · have := side j js
    by_cases e : j = i
    · simp [e]
    have n1 := mt (UBound.pos_inj a (x:=j) (y:=i)) e
    have n2 := mt (UBound.pos_inj b (x:=j) (y:=i)) e
    omega
  · exact side _ is
  · exact co _ is _ js

def threshold (t : ℕ) := (2^(t*t)*2^t)*(8*cost t)+1

lemma large_core (S X : Pool n) (ht : 5 ≤ S.card)
    (dis : Disjoint S X) (many : threshold S.card ≤ X.card)
    (F : Fam n) (ha : Anti F (n-S.card)) (rich : ∀ x ∈ X, Rich F (insert x S)) :
    Select S.card F := by
  choose! p hp using rich
  let code (x : Fin n) := (((S ×ˢ S).filter fun q => pos (p x) q.1 < pos (p x) q.2),
    profile (p x) S x)
  let E := (S ×ˢ S).powerset ×ˢ S.powerset
  have into (x) (_ : x ∈ X) : code x ∈ E :=
    mem_product.mpr ⟨mem_powerset.mpr (filter_subset _ _),mem_powerset.mpr (filter_subset _ _)⟩
  have enough : E.card * (8*cost S.card) < X.card := by
    simp only [E,card_product,card_powerset]
    exact many
  obtain ⟨q,_,large⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f:=code) into enough
  let Y := X.filter fun x => code x = q
  have yx : Y ⊆ X := filter_subset _ _
  have sy := dis.mono_right yx
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < Y.card from Nat.zero_lt_of_lt large)
  have key (x) (hx : x ∈ Y) : code z = code x :=
    (mem_filter.mp hz).2.trans (mem_filter.mp hx).2.symm
  have co (x) (hx : x ∈ Y) : Same (p z) (p x) S := by
    intro i hi j hj
    have e := congrArg Prod.fst (key x hx)
    simpa [code,hi,hj] using (show (i,j) ∈ (code z).1 ↔ (i,j) ∈ (code x).1 by rw [e])
  let K := profile (p z) S z
  have ky (x) (hx : x ∈ Y) : K = profile (p x) S x := congrArg Prod.snd (key x hx)
  obtain ⟨w,sw,_,slots⟩ := ulam_bloom_place (p z) (p z) S Y S sy (Subset.refl _)
    (fun _ => K.card) (fun _ _ => card_le_card (filter_subset _ _)) (fun _ _ _ _ _ => le_rfl)
  have agree (x) (hx : x ∈ Y) : Same w (p x) (insert x S) :=
    insert_same x (sw.trans (co x hx)) ((slots _ hx).trans (congrArg Finset.card (ky x hx)))
  have all (x) (hx : x ∈ Y) : profile w S x = K := by
    rw [ky x hx]
    apply filter_congr
    intro i hi
    exact agree x hx i (mem_insert_of_mem hi) x (mem_insert_self _ _)
  apply select_of_gap w S Y ht sy large.le (fun x hx y hy => (all x hx).trans (all y hy).symm) F ha
  intro a af x hx
  have zero := UBound.dist_le (a:=w) (b:=p x) (S:=insert x S) (U:=∅)
    (by simpa using agree x hx)
  have cl := hp x (yx hx) a af
  have tri := UBound.dist_triangle w (p x) a (insert x S)
  simp at zero
  omega

end UBloom

namespace UBloom
variable {n : ℕ}

lemma no_triple {w a : Word n} {Q : Pool n} (cl : UBound.dist w a Q ≤ 1)
    {x y z : Fin n} (xq : x ∈ Q) (yq : y ∈ Q) (zq : z ∈ Q)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ¬ (∀ i ∈ ({x,y,z} : Pool n), ∀ j ∈ ({x,y,z} : Pool n),
      pos a i < pos a j ↔ pos w j < pos w i) := by
  intro rev
  obtain ⟨U,_,uc,h⟩ := deletion w a Q
  have small : U.card ≤ 1 := uc.le.trans cl
  let V := ({x,y,z} : Pool n)
  have vq : V ⊆ Q := by
    intro i hi
    simp only [V,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> assumption
  have le : (V \ U).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have c := rev i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1
    have g := h i (sdiff_subset_sdiff vq (Subset.refl U) hi)
      j (sdiff_subset_sdiff vq (Subset.refl U) hj)
    exact UBound.pos_inj w (show pos w i = pos w j by omega)
  have size : V.card = 3 := by simp [V,xy,xz,yz]
  have := le_card_sdiff U V
  omega

lemma few_of_petals {b m : ℕ} (hb : 2 ≤ b) (large : b.factorial*b ≤ m)
    (A : Finset (Pool n)) (C : Pool n) (F : Fam n)
    (many : m*b ≤ A.card) (pet : ∀ Q ∈ A, 3 ≤ Q.card ∧ 2 ≤ (Q \ C).card)
    (pair : ∀ Q ∈ A, ∀ T ∈ A, Q ≠ T → Q ∩ T ⊆ C)
    (rich : ∀ Q ∈ A, Rich F Q) : (b+1)*F.card ≤ 3*n.factorial := by
  obtain ⟨S,x,y,r,Q,h,dis,out⟩ := ulam_petal_blocks hb A C many pet pair
  apply ulam_avoid_blocks S r (fun i => (h i).1) large dis out
  intro i
  obtain ⟨_,mem,hx,hy,xy,xq,yq,rq,rn⟩ := h i
  obtain ⟨w,hw⟩ := rich (Q i) mem
  obtain ⟨p,q,d,key⟩ := ulam_block_reversal w _ _ _ _ hx hy xy rn
  refine ⟨p,q,d,fun a af s => key a s ?_⟩
  exact no_triple (hw _ af) xq yq rq xy (fun e => rn (e ▸ hx)) (fun e => rn (e ▸ hy))

lemma full_core {t : ℕ} (ht : 5 ≤ t) (A : Finset (Pool n)) (C : Pool n)
    (F : Fam n) (ha : Anti F (n-t))
    (many : threshold t ≤ A.card) (size : ∀ Q ∈ A, Q.card = t+1)
    (inside : ∀ Q ∈ A, C ⊆ Q) (tc : t ≤ C.card)
    (cs : C.card ≤ t) (rich : ∀ Q ∈ A, Rich F Q) : Select t F := by
  have ct : C.card = t := le_antisymm cs tc
  have rep (Q) (hq : Q ∈ A) : ∃ x ∉ C, Q = insert x C := by
    have e : (Q \ C).card = 1 := by rw [card_sdiff_of_subset (inside _ hq),size _ hq,ct]; omega
    obtain ⟨x,hx⟩ := card_eq_one.mp e
    have xm : x ∈ Q \ C := hx.symm ▸ mem_singleton_self _
    exact ⟨x,(mem_sdiff.mp xm).2,by rw [← singleton_union,← hx,sdiff_union_of_subset (inside _ hq)]⟩
  have cn : C.card ≤ n := by simpa using card_le_univ C
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  choose! x out eq using rep
  let X := A.image x
  have dis : Disjoint C X := by
    apply disjoint_left.mpr
    intro i ci xi
    obtain ⟨Q,hq,rfl⟩ := mem_image.mp xi
    exact out _ hq ci
  have sz : X.card = A.card := card_image_of_injOn (by
    intro Q hq T hT e
    rw [eq Q hq,eq T hT,e])
  have good (i) (hi : i ∈ X) : Rich F (insert i C) := by
    obtain ⟨Q,hq,rfl⟩ := mem_image.mp hi
    rw [← eq Q hq]
    exact rich _ hq
  have r := large_core C X (by omega) dis (by rw [ct,sz]; exact many) F (by rwa [ct]) good
  rwa [ct] at r

end UBloom

theorem ulam_many_order_balls (t : ℕ) (ht : 5 ≤ t) :
    ∃ K : ℕ, ∀ (n : ℕ), t ≤ n → ∀ F : Fam n, Anti F (n-t) →
      ∀ A : Finset (Pool n), K ≤ A.card →
      (∀ Q ∈ A, Q.card = t+1 ∧ ∃ w : Word n, ∀ a ∈ F, UBound.dist w a Q ≤ 1) →
      ∃ (S : Pool n) (G : Fam n), S.card = t ∧ G ⊆ F ∧
        (∀ a ∈ G, ∀ b ∈ G, (∀ i ∉ S, pos a i = pos b i) → a = b) ∧
        2*F.card ≤ n.descFactorial (n-t) + G.card := by
  let b := 6*t.factorial
  let m := b.factorial*b
  let d := 2 + UBloom.threshold t + m*b
  refine ⟨(t+1).factorial * (d-1)^(t+1) + 1,?_⟩
  intro n tn F ha A high H
  have sz (Q) (hq : Q ∈ A) := (H Q hq).1
  obtain ⟨B,sub,bc,C,cc,pair⟩ := sunflower_bound (m:=d) (by unfold d; omega) A sz high
  have rich (Q) (hq : Q ∈ B) : Rich F Q := (H Q (sub hq)).2
  by_cases large : t ≤ C.card
  · have cs : C.card ≤ t := by
      obtain ⟨P,hp,Q,hq,ne⟩ := one_lt_card.mp (show 1 < B.card by rw [bc]; unfold d; omega)
      by_contra! big
      have pe : C = P := eq_of_subset_of_card_le (cc _ hp) ((sz _ (sub hp)).le.trans big)
      have qe : C = Q := eq_of_subset_of_card_le (cc _ hq) ((sz _ (sub hq)).le.trans big)
      exact ne (pe.symm.trans qe)
    exact full_core ht B C F ha (by rw [bc]; unfold d; omega) (fun _ h => sz _ (sub h))
      cc large cs rich
  have fact := Nat.factorial_pos t
  have bound := few_of_petals (b:=b) (m:=m) (by unfold b; omega) le_rfl B C F
    (by rw [bc]; unfold d; omega)
    (by
      intro Q hq
      rw [card_sdiff_of_subset (cc _ hq),sz _ (sub hq)]
      omega) (fun Q hq T hT ne => (pair _ hq _ hT ne).subset) rich
  have h : 2 * F.card ≤ n.descFactorial (n-t) := by
    have eq := Nat.factorial_mul_descFactorial (Nat.sub_le n t)
    rw [show n-(n-t) = t by omega] at eq
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*t.factorial by positivity)
    refine le_trans ?_ (bound.trans ?_)
    · unfold b; nlinarith
    · rw [mul_assoc,eq]
  obtain ⟨S,_,st⟩ := exists_subset_card_eq (show t ≤ (univ : Pool n).card by simpa using tn)
  exact ⟨S,∅,st,empty_subset _,by simp,by simpa using h⟩
