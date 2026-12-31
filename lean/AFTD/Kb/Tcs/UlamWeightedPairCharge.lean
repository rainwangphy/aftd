import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamRarePositionCharge

/-!
# ulam_weighted_pair_charge

Topic: combinatorics   Node: 6c0ad4b12f96

Provenance: helper lemma. IN-3659, OP-4544. Conjecture 1 of arXiv:2403.02276. Theorems 1.1 and 1.2 and §6 of arXiv:2612.40620 give an exponential sufficient threshold and ask to improve it. Helper for ulam_cubic_structure. The pair charge uses a shared light label just once in the forced union. The old charge from ulam_rare_position_charge recovers pairwise agreement when the deficit is zero.

Use valid rare-label decompositions Q,H for rows a,b,c with the same heavy pool P and diameter parameter d. Let s≥4, and take minimum deletion sets A,B for a,c and b,c required to contain both rare sets. Both pairs are compatible, have distance at most d and have priority at most that of a,b. Off the two anchor rare sets take a distance witness W of size at most twice the residual distance, disjoint from Hc. Let J be W together with those two rare sets, l the number of labels in A∪B outside J∪Hc plus the number in A∩B outside the rare set of c, and w the sum of the two counts of labels of J missing from the respective rare sets of a and b. Then |A|,|B| and |Qc|+2|Hc| are at most d. With k=d−|Qc|−2|Hc| one has s l≤s k+k and w+4s l≤4s k+12k+4|Hc|.
-/

namespace UBound
open Finset
variable {n : ℕ}

def coverSet (Q H : Word n → Pool n) (a b : Word n) : Pool n :=
  rareSet Q H a ∪ rareSet Q H b
noncomputable def jointCost (Q H : Word n → Pool n) (a b : Word n) : ℕ :=
  (coverSet Q H a b).card + dist a b (joint Q H a b)

end UBound

namespace UBound
open Finset
variable {n : ℕ}

def Tight (Q H : Word n → Pool n) (a c : Word n) (A : Pool n) : Prop :=
  coverSet Q H a c ⊆ A ∧ Same a c (univ \ A) ∧ A.card = jointCost Q H a c

lemma tight_exists (Q H : Word n → Pool n) (a c : Word n) :
    ∃ A : Pool n, Tight Q H a c A := by
  obtain ⟨D,ds,eq,good⟩ := deletion a c (joint Q H a c)
  have dis : Disjoint (coverSet Q H a c) D :=
    disjoint_left.mpr fun _ hx hd => (mem_sdiff.mp (ds hd)).2 hx
  refine ⟨coverSet Q H a c ∪ D,subset_union_left,good.mono ?_,?_⟩
  · intro x hx
    obtain ⟨xu,out⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨xu,fun e => out (mem_union_left _ e)⟩,
      fun e => out (mem_union_right _ e)⟩
  unfold jointCost
  rw [card_union_of_disjoint dis,eq]

lemma Tight.minimal {Q H : Word n → Pool n} {a c : Word n} {A : Pool n}
    (h : Tight Q H a c A) : ∀ D : Pool n, coverSet Q H a c ⊆ D →
      Same a c (univ \ D) → A.card ≤ D.card := by
  intro D inc same
  have sub : joint Q H a c \ (D \ coverSet Q H a c) ⊆ univ \ D := by
    intro x hx
    obtain ⟨xj,no⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _,fun xd =>
      no (mem_sdiff.mpr ⟨xd,(mem_sdiff.mp xj).2⟩)⟩
  have bound := dist_le (same.mono sub)
  rw [card_sdiff_of_subset inc] at bound
  have small := card_le_card inc
  rw [h.2.2]
  unfold jointCost
  omega

lemma hit_joint {Q H : Word n → Pool n} {a b : Word n} {W : Pool n}
    (sub : W ⊆ joint Q H a b) (eq : dist a b W = dist a b (joint Q H a b))
    {c : Word n} {A B : Pool n} (ha : Tight Q H a c A) (hb : Tight Q H b c B) :
    jointCost Q H a b ≤ ((A ∪ B) ∩ (coverSet Q H a b ∪ W)).card := by
  have same : Same a b (W \ (W ∩ (A ∪ B))) := by
    refine Same.trans (b := c) (ha.2.1.mono ?_) (hb.2.1.symm.mono ?_)
    · intro x hx
      simp at hx ⊢
      tauto
    intro x hx
    simp at hx ⊢
    tauto
  have dis : Disjoint (coverSet Q H a b) (W ∩ (A ∪ B)) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (sub (mem_inter.mp hy).1)).2 hx
  have lhs : coverSet Q H a b ⊆ A ∪ B :=
    union_subset_union (Subset.trans subset_union_left ha.1) (Subset.trans subset_union_left hb.1)
  have inc : coverSet Q H a b ∪ (W ∩ (A ∪ B)) ⊆ (A ∪ B) ∩ (coverSet Q H a b ∪ W) :=
    union_subset (subset_inter lhs subset_union_left)
      (subset_inter inter_subset_right (Subset.trans inter_subset_left subset_union_right))
  unfold jointCost
  rw [← eq]
  exact (Nat.add_le_add_left (dist_le same) _).trans
    ((card_union_of_disjoint dis).ge.trans (card_le_card inc))

end UBound

namespace UBound
open Finset

lemma cost_eq_jointCost {n d : ℕ} {i j : Word n} {Q H : Word n → Pool n}
    {P : Pool n} (vi : valid Q H P d i) (vj : valid Q H P d j)
    (dis : Disjoint (H i) (H j)) :
    cost Q H i j = jointCost Q H i j := by
  have sep : Disjoint (H i ∪ H j) (Q i ∪ Q j) :=
    (disjoint_union_left.mpr ⟨vi.2.1,vj.2.1⟩).mono_right (union_subset vi.1 vj.1)
  have e : coverSet Q H i j = (H i ∪ H j) ∪ (Q i ∪ Q j) := by
    unfold coverSet rareSet
    ac_rfl
  unfold cost jointCost
  rw [e,card_union_of_disjoint sep,card_union_of_disjoint dis]

private lemma bridge_miss {n d : ℕ} (F B : Fam n) (H : Word n → Pool n) (hd : 0 < d)
    (bn : B.Nonempty) (sub : B ⊆ F) (sz : F.card ≤ 8*B.card)
    (thin : ∀ x, 1024*d * (F.filter fun c => x ∈ H c).card ≤ F.card)
    (D : Pool n) (small : D.card ≤ 4*d) :
    ∃ c ∈ B, Disjoint (H c) D := by
  classical
  let X (x : Fin n) := F.filter fun c => x ∈ H c
  by_contra miss
  have cov : B ⊆ D.biUnion X := by
    intro c hc
    obtain ⟨x,hx,xd⟩ := not_disjoint_iff.mp (show ¬ Disjoint (H c) D from fun h => miss ⟨c,hc,h⟩)
    exact mem_biUnion.mpr ⟨x,xd,mem_filter.mpr ⟨sub hc,hx⟩⟩
  have no : 1024*d*B.card < 1024*d*B.card := by
    calc
      _ ≤ 1024*d * ∑ x ∈ D, (X x).card :=
        Nat.mul_le_mul_left _ ((card_le_card cov).trans card_biUnion_le)
      _ = ∑ x ∈ D, 1024*d*(X x).card := mul_sum _ _ _
      _ ≤ ∑ _x ∈ D, F.card := sum_le_sum (fun x _ => thin x)
      _ = D.card * F.card := by simp
      _ ≤ 4*d * (8*B.card) := Nat.mul_le_mul small sz
      _ = (4*d*8)*B.card := (mul_assoc _ _ _).symm
      _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) (card_pos.mpr bn)
  exact (lt_irrefl _) no

lemma bridge {n d : ℕ} (F B : Fam n) (Q H : Word n → Pool n) (P : Pool n)
    (hd : 0 < d) (bn : B.Nonempty) (sub : B ⊆ F) (sz : F.card ≤ 8*B.card)
    (v : ∀ i ∈ B, valid Q H P d i)
    (he : ∀ i ∈ B, (Q i).card + 2*(H i).card = d)
    (le : ∀ i ∈ B, ∀ j ∈ B, jointCost Q H i j ≤ d)
    (thin : ∀ x, 1024*d * (F.filter fun c => x ∈ H c).card ≤ F.card) :
    ∀ i ∈ B, ∀ j ∈ B, cost Q H i j ≤ d := by
  intro i hi j hj
  have bound : dist i j (joint Q H i j) ≤ d :=
    (Nat.le_add_left _ (coverSet Q H i j).card).trans (le i hi j hj)
  obtain ⟨W,ws,wc,we,wm⟩ := ulam_distance_witness bound
  have small : ((H i ∪ H j) ∪ W).card ≤ 4*d := by
    have si := he i hi
    have sj := he j hj
    have hj' := card_union_le (H i) (H j)
    have sw := card_union_le (H i ∪ H j) W
    omega
  obtain ⟨c,hc,dis⟩ := bridge_miss F B H hd bn sub sz thin _ small
  obtain ⟨both,dw⟩ := disjoint_union_right.mp dis
  obtain ⟨di,dj⟩ := disjoint_union_left.mp both.symm
  have ic : cost Q H i c ≤ d :=
    (cost_eq_jointCost (v i hi) (v c hc) di).le.trans (le i hi c hc)
  have jc : cost Q H j c ≤ d :=
    (cost_eq_jointCost (v j hj) (v c hc) dj).le.trans (le j hj c hc)
  have pay := ulam_rare_position_charge (c := c) ws we wm dw
  rw [he c hc] at pay
  omega

end UBound

namespace UBound
open Finset
variable {n : ℕ}

def deficit (Q H : Word n → Pool n) (d : ℕ) (i : Word n) :=
  d - ((Q i).card + 2*(H i).card)
noncomputable def priority3 (Q H : Word n → Pool n) (d s : ℕ) (a b : Word n) :=
  s*jointCost Q H a b + (d-deficit Q H d a) + (d-deficit Q H d b)

lemma weighted_budget {d s t u v q h l r z e f i j w : ℕ}
    (hs : 4 ≤ s) (ue : u ≤ d) (ve : v ≤ d) (ile : i ≤ d) (jle : j ≤ d)
    (max1 : s*u + (d-i) + (d-(d-(q+2*h))) ≤ s*t + (d-i) + (d-j))
    (max2 : s*v + (d-j) + (d-(d-(q+2*h))) ≤ s*t + (d-i) + (d-j))
    (hits : t+(q+2*h)+l ≤ u+v)
    (re : d ≤ r+i+e) (zf : d ≤ z+j+f)
    (el : e+(q+h) ≤ u) (fl : f+(q+h) ≤ v)
    (width : w+2*r+2*z ≤ 4*t) :
    q+2*h ≤ d ∧ s*l ≤ s*(d-(q+2*h))+(d-(q+2*h)) ∧
      w+4*(s*l) ≤ 4*(s*(d-(q+2*h)))+12*(d-(q+2*h))+4*h := by
  have tri := Nat.mul_le_mul_left s hits
  rw [Nat.mul_add s (t+(q+2*h)), Nat.mul_add s t, Nat.mul_add s u] at tri
  have ok : q+2*h ≤ d := by
    by_contra! bad
    have tlt : t < q+2*h := by omega
    have gt := Nat.mul_lt_mul_of_pos_left tlt (show 0 < s by omega)
    omega
  have id : s*(q+2*h) + s*(d-(q+2*h)) = s*d := by rw [← Nat.mul_add,Nat.add_sub_of_le ok]
  have su := Nat.mul_le_mul_left s ue
  have sv := Nat.mul_le_mul_left s ve
  exact ⟨ok,by omega,by omega⟩

lemma short_length {s k l p : ℕ} (hs : 4 ≤ s) (le : s*l ≤ s*k+k)
    (lo : 2*p ≤ l) : l ≤ 2*k ∧ k ≤ 3*(k-p) := by
  by_cases h : l ≤ k
  · omega
  have lt : 4*(l-k) ≤ s*(l-k) := Nat.mul_le_mul_right _ hs
  rw [Nat.mul_sub s] at lt
  omega

end UBound

namespace UBound
open Finset
variable {n d s : ℕ} {Q H : Word n → Pool n} {a b c : Word n} {W A B P : Pool n}

def outside (A W R : Pool n) := A \ (W ∪ R)
def smaller (A B W R : Pool n) :=
  if (outside A W R).card ≤ (outside B W R).card then outside A W R else outside B W R
def extras3 (A B W H : Pool n) := (A ∪ B) \ (W ∪ H)
def visible (A B R : Pool n) := (A ∩ B) \ R
def length3 (A B W H R : Pool n) := (extras3 A B W H).card + (visible A B R).card
def width3 (W X Y : Pool n) := (W \ X).card + (W \ Y).card

lemma smaller_spec (A B W R : Pool n) :
    smaller A B W R = outside A W R ∨ smaller A B W R = outside B W R := by
  unfold smaller
  split <;> simp

lemma smaller_sub {L R : Pool n} (h : L ⊆ R) :
    smaller A B W R ⊆ extras3 A B W L := by
  have one (U : Pool n) (hu : U ⊆ A ∪ B) : outside U W R ⊆ extras3 A B W L :=
    sdiff_subset_sdiff hu (union_subset_union Subset.rfl h)
  rcases smaller_spec A B W R with g|g
  · rw [g]; exact one A subset_union_left
  rw [g]; exact one B subset_union_right

lemma small_half (A B W L R : Pool n) (h : L ⊆ R) :
    2*(smaller A B W R).card ≤ length3 A B W L R := by
  have su : outside A W R ∪ outside B W R ⊆ extras3 A B W L :=
    union_subset (sdiff_subset_sdiff subset_union_left (union_subset_union Subset.rfl h))
      (sdiff_subset_sdiff subset_union_right (union_subset_union Subset.rfl h))
  have si : outside A W R ∩ outside B W R ⊆ visible A B R := by
    intro x hx
    simp [outside,visible] at hx ⊢
    tauto
  have := card_le_card su
  have := card_le_card si
  have := card_union_add_card_inter (outside A W R) (outside B W R)
  unfold smaller length3
  split <;> omega

lemma valid.size (h : valid Q H P d a) :
    (rareSet Q H a).card = (Q a).card + (H a).card :=
  card_union_of_disjoint (h.2.1.mono_right h.1).symm

lemma charge_one (ha : valid Q H P d a) (hc : valid Q H P d c)
    (good : Compatible Q H d a c) (tight : Tight Q H a c A)
    (near : dist a c univ ≤ d) :
    A.card ≤ d ∧ (H a).card + ((Q c).card+(H c).card) ≤ A.card ∧
      Disjoint (H c) (rareSet Q H a) := by
  have e : Disjoint (H a) (rareSet Q H c) :=
    disjoint_union_right.mpr ⟨ha.2.1.mono_right hc.1,good.1⟩
  have inc : H a ∪ rareSet Q H c ⊆ A :=
    Subset.trans (union_subset_union subset_union_right Subset.rfl) tight.1
  have sz := card_le_card inc
  rw [card_union_of_disjoint e,hc.size] at sz
  refine ⟨?_,sz,disjoint_union_right.mpr ⟨hc.2.1.mono_right ha.1,good.1.symm⟩⟩
  rw [tight.2.2,← cost_eq_jointCost ha hc good.1]
  exact cost_le ha hc near good

lemma size_hit {L R : Pool n} (dis : Disjoint L W) (hl : L ⊆ R)
    (inc : R ⊆ A ∩ B) :
    ((A ∪ B) ∩ W).card + (L.card + R.card) + length3 A B W L R = A.card+B.card := by
  have le : L ⊆ A ∪ B := hl.trans (inc.trans (Subset.trans inter_subset_left subset_union_left))
  have e : (A ∪ B) ∩ (W ∪ L) = ((A ∪ B) ∩ W) ∪ L := by
    ext x
    have s : x ∈ L → x ∈ A ∪ B := fun h => le h
    simp only [mem_inter,mem_union] at s ⊢; tauto
  have de : Disjoint ((A ∪ B) ∩ W) L := dis.symm.mono_left inter_subset_right
  have := card_sdiff_add_card_inter (A ∪ B) (W ∪ L)
  rw [e,card_union_of_disjoint de] at this
  have := card_union_add_card_inter A B
  have := card_le_card inc
  unfold length3 extras3 visible
  rw [card_sdiff_of_subset inc]
  omega

end UBound

namespace UBound
open Finset
variable {n d s : ℕ} {Q H : Word n → Pool n} {a b c : Word n} {W A B P : Pool n}

end UBound

open Finset UBound

theorem ulam_weighted_pair_charge {n d s : ℕ} {Q H : Word n → Pool n}
    {a b c : Word n} {W A B P : Pool n} (hs : 4 ≤ s)
    (va : valid Q H P d a) (vb : valid Q H P d b) (vc : valid Q H P d c)
    (ha : Tight Q H a c A) (hb : Tight Q H b c B)
    (na : UBound.dist a c univ ≤ d) (nb : UBound.dist b c univ ≤ d)
    (sub : W ⊆ joint Q H a b) (eq : UBound.dist a b W = UBound.dist a b (joint Q H a b))
    (lim : W.card ≤ 2*UBound.dist a b (joint Q H a b))
    (ca : Compatible Q H d a c) (cb : Compatible Q H d b c) (miss : Disjoint (H c) W)
    (ma : priority3 Q H d s a c ≤ priority3 Q H d s a b)
    (mb : priority3 Q H d s b c ≤ priority3 Q H d s a b) :
    let J := coverSet Q H a b ∪ W
    let l := length3 A B J (H c) (rareSet Q H c)
    let w := width3 J (rareSet Q H a) (rareSet Q H b)
    let k := deficit Q H d c
    A.card ≤ d ∧ B.card ≤ d ∧ (Q c).card + 2*(H c).card ≤ d ∧
      s*l ≤ s*k+k ∧ w+4*(s*l) ≤ 4*(s*k)+12*k+4*(H c).card := by
  intro J l w k
  obtain ⟨au,al,da⟩ := charge_one va vc ca ha na
  obtain ⟨bu,bl,db⟩ := charge_one vb vc cb hb nb
  have dis : Disjoint (H c) J :=
    disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨da,db⟩,miss⟩
  have inc : rareSet Q H c ⊆ A ∩ B :=
    subset_inter (Subset.trans subset_union_right ha.1) (Subset.trans subset_union_right hb.1)
  have sz := size_hit dis (show H c ⊆ rareSet Q H c from subset_union_right) inc
  rw [vc.size] at sz
  have hit : jointCost Q H a b ≤ ((A ∪ B) ∩ J).card := hit_joint sub eq ha hb
  have hits : jointCost Q H a b + ((Q c).card + 2*(H c).card) + l ≤ A.card+B.card := by
    unfold l
    omega
  have span : w + 2*(rareSet Q H a).card + 2*(rareSet Q H b).card ≤ 4*jointCost Q H a b := by
    have one : rareSet Q H a ⊆ coverSet Q H a b := subset_union_left
    have two : rareSet Q H b ⊆ coverSet Q H a b := subset_union_right
    have := card_le_card one
    have := card_le_card two
    have := card_union_le (coverSet Q H a b) W
    unfold w width3 jointCost J
    rw [card_sdiff_of_subset (one.trans subset_union_left),
      card_sdiff_of_subset (two.trans subset_union_left)]
    omega
  have first (i : Word n) (vi : valid Q H P d i) :
      d ≤ (rareSet Q H i).card + deficit Q H d i + (H i).card := by
    rw [vi.size]
    unfold UBound.deficit
    omega
  unfold priority3 at ma mb
  rw [← ha.2.2] at ma
  rw [← hb.2.2] at mb
  refine ⟨au,bu,?_⟩
  exact weighted_budget (i := deficit Q H d a) (j := deficit Q H d b)
    hs au bu (Nat.sub_le _ _) (Nat.sub_le _ _) ma mb hits (first a va) (first b vb) al bl span
