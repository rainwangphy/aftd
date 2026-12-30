import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound

/-!
# two_weakly_compatible_rank_incidence_bound

Topic: combinatorics   Node: 1a0904a0771b

Provenance: original. Related work: OP-3554. Uses the six-label exclusion in arXiv:2612.01710 §2 and the deletion and incidence methods of the AFTD technique note 2026-12-13-op-2807-3. Generalizes the balanced swap-grid method in the ten-label calculation to all internal ranks. The charging argument works without any assumption of extremality, a prescribed order, or peripheral completeness. See the local searches in experiments 79897, 79899 and 92382.

For natural n and r with 4 ≤ r and r + 4 ≤ n, let S be a finite family of subsets of Fin n that is closed under taking complements (for each U, U ∈ S if and only if its complement belongs to S) and satisfies split_sides_two_weakly_compatible S. Count both sides. Let a be the number of members of cardinality r, b the number of cardinality r+1, and e the sum over X in S of size r of the number of U in S with X contained in U and U.card = X.card + 1. Then 4e ≤ 6a + 4b.
-/

namespace SplitWeights
open Finset
open scoped Classical

variable {β : Type*} [DecidableEq β]

def heavy (L : Finset β) (d : β → ℕ) : Finset β :=
  L.filter fun i => d i = 3

def Rich (L : Finset β) (d : β → ℕ) : Prop :=
  L.card = 3 ∧ 2 ≤ (heavy L d).card ∧ ∀ i ∈ L, 2 ≤ d i

def Safe (L : Finset β) (d : β → ℕ) : Prop :=
  L.card ≤ 2 ∧ (heavy L d).card ≤ 1

noncomputable def weight (k : ℕ) (R P : Prop) : ℕ :=
  if k = 3 then (if P then 6 else if R then 3 else 4) else if k = 2 then 2 else 0

lemma estimate (L : Finset β) (d : β → ℕ) (R P : Prop) :
    (∑ i ∈ L, weight (d i) R P) + (heavy L d).card * 2 ≤
      L.card * 2 + (heavy L d).card * weight 3 R P := by
  have price (v : ℕ) : (∑ i ∈ L, if d i = 3 then v else 0) =
      (heavy L d).card * v := by
    simp only [← sum_filter, sum_const, smul_eq_mul, heavy]
  calc
    _ = ∑ i ∈ L, (weight (d i) R P + (if d i = 3 then 2 else 0)) := by
      rw [sum_add_distrib, price]
    _ ≤ ∑ i ∈ L, (2 + (if d i = 3 then weight 3 R P else 0)) := by
      refine sum_le_sum fun i _ => ?_
      by_cases h : d i = 3
      · simp [h, Nat.add_comm]
      · by_cases k : d i = 2 <;> simp [weight, h, k]
    _ = _ := by rw [sum_add_distrib, price, sum_const, smul_eq_mul]

theorem upper (L : Finset β) (d : β → ℕ)
    (hs : L.card ≤ 3) (hh : (heavy L d).card ≤ 2) :
    (∑ i ∈ L, weight (d i) (Rich L d) (Safe L d)) ≤ 8 := by
  have h := estimate L d (Rich L d) (Safe L d)
  by_cases hp : Safe L d
  · rw [show weight 3 (Rich L d) (Safe L d) = 6 by simp [weight, hp]] at h
    have a := hp.1
    have b := hp.2
    omega
  by_cases hr : Rich L d
  · rw [show weight 3 (Rich L d) (Safe L d) = 3 by simp [weight, hp, hr]] at h
    omega
  rw [show weight 3 (Rich L d) (Safe L d) = 4 by simp [weight, hp, hr]] at h
  by_cases sm : L.card ≤ 2
  · omega
  by_cases few : (heavy L d).card ≤ 1
  · omega
  have bad : ¬ ∀ i ∈ L, 2 ≤ d i :=
    fun good => hr ⟨by omega, by omega, good⟩
  push Not at bad
  obtain ⟨j, hj, dj⟩ := bad
  let f := fun i => weight (d i) (Rich L d) (Safe L d)
  have zero : f j = 0 := by
    simp [f, weight, show d j ≠ 3 by omega, show d j ≠ 2 by omega]
  have rest : (∑ i ∈ L.erase j, f i) ≤ (L.erase j).card * 4 := by
    calc
      _ ≤ ∑ _i ∈ L.erase j, (4 : ℕ) := by
        refine sum_le_sum fun i _ => ?_
        by_cases x : d i = 3
        · simp [f, weight, x, hp, hr]
        · by_cases y : d i = 2 <;> simp [f, weight, x, y]
      _ = _ := by rw [sum_const, smul_eq_mul]
  change (∑ i ∈ L, f i) ≤ 8
  rw [← sum_erase_add L f hj, zero, add_zero]
  rw [card_erase_of_mem hj] at rest
  omega

lemma floorSum (L : Finset β) (f : β → ℕ) (m : ℕ)
    (h : ∀ i ∈ L, m ≤ f i) : L.card * m ≤ ∑ i ∈ L, f i := by
  calc
    _ = ∑ _i ∈ L, m := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := sum_le_sum h

theorem lower (U : Finset β) (R P : β → Prop) (hs : U.card ≤ 3)
    (h : U.card = 3 → (∃ i ∈ U, R i) → ∃ j ∈ U, P j) :
    8 * U.card ≤ 12 + ∑ i ∈ U, weight U.card (R i) (P i) := by
  let f := fun i => weight U.card (R i) (P i)
  change 8 * U.card ≤ 12 + ∑ i ∈ U, f i
  by_cases big : U.card = 3
  · by_cases rich : ∃ i ∈ U, R i
    · obtain ⟨j, hj, pj⟩ := h big rich
      have six : f j = 6 := by simp [f, weight, big, pj]
      have rest : (U.erase j).card * 3 ≤ ∑ i ∈ U.erase j, f i := by
        refine floorSum _ _ _ fun i _ => ?_
        by_cases p : P i
        · simp [f, weight, big, p]
        · by_cases r : R i <;> simp [f, weight, big, p, r]
      rw [card_erase_of_mem hj] at rest
      rw [← sum_erase_add U f hj, six]
      omega
    · have all : U.card * 4 ≤ ∑ i ∈ U, f i := by
        refine floorSum _ _ _ fun i hi => ?_
        have r : ¬R i := fun ri => rich ⟨i, hi, ri⟩
        by_cases p : P i <;> simp [f, weight, big, p, r]
      omega
  by_cases two : U.card = 2
  · have all : U.card * 2 ≤ ∑ i ∈ U, f i := by
      refine floorSum _ _ _ fun i _ => ?_
      simp [f, weight, two]
    omega
  omega

end SplitWeights

namespace SplitRank
variable {n : ℕ}
open Finset OP2807.Bridge

variable {S : Finset (Finset (Fin n))} {U : Finset (Fin n)}
  {i j k l u v w z : Fin n}

def row (S : Finset (Finset (Fin n))) (U : Finset (Fin n)) (i : Fin n) :=
  (Uᶜ).filter fun k => insert k (U.erase i) ∈ S ∨ (insert k (U.erase i))ᶜ ∈ S

lemma mem_row : k ∈ row S U i ↔ k ∉ U ∧ Side S (insert k (U.erase i)) := by
  simp only [row,mem_filter,mem_compl,Side]

lemma symm_row (hi : i ∈ U) (hk : k ∈ row S U i) : i ∈ row S Uᶜ k := by
  obtain ⟨nk,s⟩ := mem_row.mp hk
  have e : insert i ((Uᶜ).erase k) = (insert k (U.erase i))ᶜ := by
    ext a
    simp only [mem_insert,mem_erase,mem_compl]
    grind
  refine mem_row.mpr ⟨fun h => mem_compl.mp h hi,?_⟩
  rw [e]
  exact s.flip

set_option maxHeartbeats 800000 in
/-- A missing swap between two vertices of degree at least two would give four
private labels, two on each side of the cut. -/
lemma cross (hs : split_sides_two_weakly_compatible S)
    (hi : i ∈ U) (hk : k ∈ Uᶜ)
    (di : 2 ≤ (row S U i).card) (dk : 2 ≤ (row S Uᶜ k).card) :
    k ∈ row S U i := by
  by_contra h
  have h' : i ∉ row S Uᶜ k := by
    intro g
    exact h (by simpa only [compl_compl] using symm_row hk g)
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp di
  obtain ⟨r,hr,s,ht,rs⟩ := one_lt_card.mp dk
  have ak := ne_of_mem_of_not_mem ha h
  have bk := ne_of_mem_of_not_mem hb h
  have ri := ne_of_mem_of_not_mem hr h'
  have si := ne_of_mem_of_not_mem ht h'
  obtain ⟨na,sa⟩ := mem_row.mp ha
  obtain ⟨nb,sb⟩ := mem_row.mp hb
  obtain ⟨nr,sr⟩ := mem_row.mp hr
  obtain ⟨ns,ss⟩ := mem_row.mp ht
  simp only [mem_compl,not_not] at hk nr ns
  apply four (a := a) (b := b) (c := r) (d := s) hs
    (ne_of_mem_of_not_mem hi hk) sb.flip sa.flip ss.flip sr.flip
  all_goals simp only [mem_compl,mem_insert,mem_erase] <;> grind

lemma full_row {A : Finset (Fin n)} (h : A.card ≤ 2) (hi : i ∈ A) (hj : j ∈ A)
    (ij : i ≠ j) (ui : u ≠ i) (uj : u ≠ j) : u ∉ A := by
  intro hu
  have sub : ({u,i,j} : Finset (Fin n)) ⊆ A := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hu,hi,hj⟩
  have le := (card_le_card sub).trans h
  simp [ui,uj,ij] at le

set_option maxHeartbeats 800000 in
/-- Four distinct columns cannot have all their witnesses in three rows. -/
lemma three_rows (hs : split_sides_two_weakly_compatible S) (sz : 5 ≤ U.card)
    (hk : k ∈ row S U i) (hl : l ∈ row S U i)
    (hv : v ∈ row S U u) (hz : z ∈ row S U w)
    (kl : k ≠ l) (vk : v ≠ k) (vl : v ≠ l)
    (zk : z ≠ k) (zl : z ≠ l) (vz : v ≠ z) : False := by
  have n : 1 < (U \ {i,u,w}).card := by
    have e := card_sdiff_add_card_inter U ({i,u,w} : Finset (Fin n))
    have h : (U ∩ {i,u,w}).card ≤ 3 :=
      (card_le_card inter_subset_right).trans card_le_three
    omega
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp n
  simp only [mem_sdiff,mem_insert,mem_singleton] at hp hq
  obtain ⟨nk,sk⟩ := mem_row.mp hk
  obtain ⟨nl,sl⟩ := mem_row.mp hl
  obtain ⟨nv,sv⟩ := mem_row.mp hv
  obtain ⟨nz,sw⟩ := mem_row.mp hz
  apply four (a := k) (b := l) (c := v) (d := z) hs pq sk sl sv sw
  all_goals simp only [mem_insert,mem_erase] <;> grind

def rank (S : Finset (Finset (Fin n))) (k : ℕ) :=
  S.filter fun U => U.card = k

def upper (S : Finset (Finset (Fin n))) (U : Finset (Fin n)) :=
  S.filter fun V => U ⊆ V ∧ V.card = U.card + 1

def e (S : Finset (Finset (Fin n))) (k : ℕ) :=
  ∑ U ∈ rank S k, (upper S U).card

variable {r : ℕ} {V : Finset (Fin n)}
lemma mem_rank : U ∈ rank S r ↔ U ∈ S ∧ U.card = r := mem_filter

lemma mem_upper : V ∈ upper S U ↔ V ∈ S ∧ U ⊆ V ∧ V.card = U.card + 1 := mem_filter


variable {X : Finset (Fin n)}
structure Good (S : Finset (Finset (Fin n))) : Prop where
  sym : ∀ B, B ∈ S ↔ Bᶜ ∈ S
  ok : split_sides_two_weakly_compatible S

lemma Good.ofSide (g : Good S) (h : Side S U) : U ∈ S :=
  h.elim id (g.sym U).mpr

def extn (S : Finset (Finset (Fin n))) (X : (Finset (Fin n))) := (Xᶜ).filter (fun i => insert i X ∈ S)
def child (S : Finset (Finset (Fin n))) (X : (Finset (Fin n))) := X.filter (fun i => X.erase i ∈ S)
lemma mem_extn : i ∈ extn S X ↔ i ∉ X ∧ insert i X ∈ S := by simp [extn]
lemma mem_child : i ∈ child S X ↔ i ∈ X ∧ X.erase i ∈ S := mem_filter
set_option maxHeartbeats 900000

lemma limit (g : Good S) (h : 2 ≤ X.card) : (extn S X).card ≤ 3 := by
  by_contra! many
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp h
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,ac,ad,bc,bd,cd⟩ := three_lt_card_iff.mp many
  obtain ⟨na,sa⟩ := mem_extn.mp ha
  obtain ⟨nb,sb⟩ := mem_extn.mp hb
  obtain ⟨nc,sc⟩ := mem_extn.mp hc
  obtain ⟨nd,sd⟩ := mem_extn.mp hd
  apply four (a := a) (b := b) (c := c) (d := d) g.ok pq
    (show Side S (insert a X) from Or.inl sa) (show Side S (insert b X) from Or.inl sb)
    (show Side S (insert c X) from Or.inl sc) (show Side S (insert d X) from Or.inl sd)
  all_goals simp [hp,hq,na,nb,nc,nd,ab,ac,ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,bd.symm,cd.symm]

lemma child_limit (g : Good S) (h : U.card + 2 ≤ n) : (child S U).card ≤ 3 := by
  have s : child S U ⊆ extn S Uᶜ := by
    intro i m
    obtain ⟨hi,he⟩ := mem_child.mp m
    have e : insert i Uᶜ = (U.erase i)ᶜ := Finset.compl_erase.symm
    exact mem_extn.mpr ⟨by simp [hi],by rw [e]; exact (g.sym _).mp he⟩
  exact (card_le_card s).trans (limit g (by rw [card_compl,Fintype.card_fin]; omega))

lemma one_more (h : X ⊆ V) (d : V.card = X.card+1) :
    ∃ i ∈ V, i ∉ X ∧ V = insert i X ∧ X = V.erase i := by
  obtain ⟨i,hi,ni⟩ := exists_mem_notMem_of_card_lt_card (show X.card < V.card by omega)
  have e := eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hi,h⟩ : insert i X ⊆ V)
    (by rw [card_insert_of_notMem ni,d])
  exact ⟨i,hi,ni,e.symm,by rw [← e,erase_insert ni]⟩

lemma mem_up : V ∈ upper S X ↔ V ∈ S ∧ X ⊆ V ∧ V.card = X.card+1 := mem_filter

lemma up_count (S : Finset (Finset (Fin n))) (X : (Finset (Fin n))) : (upper S X).card = (extn S X).card := by
  have z : upper S X = (extn S X).image (fun i => insert i X) := by
    ext V
    constructor
    · intro m
      obtain ⟨u,h,d⟩ := mem_up.mp m
      obtain ⟨i,_,n,rfl,_⟩ := one_more h d
      exact mem_image.mpr ⟨i,mem_extn.mpr ⟨n,u⟩,rfl⟩
    · intro m
      obtain ⟨i,t,rfl⟩ := mem_image.mp m
      obtain ⟨n,u⟩ := mem_extn.mp t
      exact mem_up.mpr ⟨u,subset_insert _ _,card_insert_of_notMem n⟩
  rw [z]
  apply card_image_of_injOn
  intro i hi j hj e
  change insert i X = insert j X at e
  have m : i ∈ insert j X := e ▸ mem_insert_self i X
  exact (mem_insert.mp m).resolve_right (mem_extn.mp hi).1

lemma row_eq (g : Good S) (s : U ∈ S) (h : i ∈ U) :
    extn S (U.erase i) = insert i (row S U i) := by
  ext k
  by_cases e : k = i
  · subst k
    simp [mem_extn,insert_erase h,s]
  rw [mem_extn,mem_insert,mem_row,mem_erase]
  exact ⟨fun m => Or.inr ⟨fun q => m.1 ⟨e,q⟩,Or.inl m.2⟩,
    fun m => ⟨fun q => (m.resolve_left e).1 q.2,g.ofSide (m.resolve_left e).2⟩⟩


end SplitRank

namespace SplitRank
open Finset OP2807.Bridge SplitWeights

variable {n : ℕ} {S : Finset (Finset (Fin n))} {U V X : Finset (Fin n)}
  {i j k l t u v : Fin n}

set_option maxHeartbeats 1000000

def deg (S : Finset (Finset (Fin n))) (U : Finset (Fin n)) (i : Fin n) :=
  (extn S (U.erase i)).card
abbrev big (S : Finset (Finset (Fin n))) (U : Finset (Fin n)) :=
  heavy (child S U) (deg S U)
abbrev rich (S : Finset (Finset (Fin n))) (U : Finset (Fin n)) :=
  Rich (child S U) (deg S U)
abbrev safe (S : Finset (Finset (Fin n))) (U : Finset (Fin n)) :=
  Safe (child S U) (deg S U)

lemma row_count (g : Good S) (s : U ∈ S) (hi : i ∈ U) :
    deg S U i = (row S U i).card + 1 := by
  rw [deg,row_eq g s hi,card_insert_of_notMem
    (show i ∉ row S U i from fun m => (mem_row.mp m).1 hi)]

lemma row_lim (g : Good S) (s : U ∈ S) (a : 3 ≤ U.card) (hi : i ∈ U) :
    (row S U i).card ≤ 2 := by
  have e := row_count g s hi
  have m : deg S U i ≤ 3 := limit g (by rw [card_erase_of_mem hi]; omega)
  omega

lemma col_lim (g : Good S) (s : U ∈ S) (b : U.card + 3 ≤ n) (hk : k ∈ Uᶜ) :
    (row S Uᶜ k).card ≤ 2 :=
  row_lim g ((g.sym _).mp s) (by rw [card_compl,Fintype.card_fin]; omega) hk

lemma big_spec (g : Good S) (s : U ∈ S) (h : i ∈ big S U) :
    i ∈ U ∧ U.erase i ∈ S ∧ (row S U i).card = 2 := by
  obtain ⟨hi,hd⟩ := mem_filter.mp h
  obtain ⟨a,b⟩ := mem_child.mp hi
  rw [row_count g s a] at hd
  exact ⟨a,b,by omega⟩

lemma meet (g : Good S) (hi : i ∈ U) (hj : j ∈ U) (ij : i ≠ j)
    (ki : k ∈ row S U i) (kj : k ∈ row S U j) (ht : t ∈ U)
    (h : 2 ≤ (row S U t).card) : k ∈ row S U t :=
  cross g.ok ht (mem_compl.mpr (mem_row.mp ki).1) h
    (one_lt_card.mpr ⟨_,symm_row hi ki,_,symm_row hj kj,ij⟩)

lemma avoid (g : Good S) (s : U ∈ S) (b : U.card + 3 ≤ n)
    (hi : i ∈ big S U) (hj : j ∈ big S U) (ij : i ≠ j)
    (ht : t ∈ U) (ti : t ≠ i) (tj : t ≠ j)
    (m : v ∈ row S U t) : v ∉ row S U i := by
  intro p
  obtain ⟨ui,_,_⟩ := big_spec g s hi
  obtain ⟨uj,_,dj⟩ := big_spec g s hj
  have q := meet g ht ui ti m p uj dj.ge
  exact full_row (col_lim g s b (mem_compl.mpr (mem_row.mp m).1))
    (symm_row ui p) (symm_row uj q) ij ti tj (symm_row ht m)

lemma common (g : Good S) (s : U ∈ S) (a : 5 ≤ U.card) (b : U.card + 3 ≤ n)
    (hi : i ∈ big S U) (hj : j ∈ big S U) (ij : i ≠ j)
    (ht : t ∈ U) (ti : t ≠ i) (tj : t ≠ j) (m : v ∈ row S U t) :
    row S U i ⊆ row S U j := by
  intro k hk
  by_contra miss
  obtain ⟨_,_,dj⟩ := big_spec g s hj
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp dj.ge
  have p := avoid g s b hi hj ij ht ti tj m
  have q := avoid g s b hj hi ij.symm ht tj ti m
  exact three_rows g.ok a hx hy hk m xy (ne_of_mem_of_not_mem hx miss).symm
    (ne_of_mem_of_not_mem hy miss).symm (ne_of_mem_of_not_mem hx q).symm
    (ne_of_mem_of_not_mem hy q).symm (ne_of_mem_of_not_mem hk p)

lemma big_lim (g : Good S) (s : U ∈ S) (a : 5 ≤ U.card) (b : U.card + 3 ≤ n) :
    (big S U).card ≤ 2 := by
  by_contra! h
  obtain ⟨i,j,t,hi,hj,ht,ij,it,jt⟩ := two_lt_card_iff.mp h
  obtain ⟨ui,_,di⟩ := big_spec g s hi
  obtain ⟨uj,_,dj⟩ := big_spec g s hj
  obtain ⟨ut,_,dt⟩ := big_spec g s ht
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < (row S U t).card)
  obtain ⟨k,hk⟩ := card_pos.mp (by omega : 0 < (row S U i).card)
  have q := common g s a b hi hj ij ut it.symm jt.symm hv hk
  exact avoid g s b hi hj ij ut it.symm jt.symm (meet g ui uj ij hk q ut dt.ge) hk

end SplitRank

namespace SplitRank
open Finset OP2807.Bridge SplitWeights

variable {n : ℕ} {S : Finset (Finset (Fin n))} {U V X : Finset (Fin n)}
  {i j k l t u v : Fin n}

set_option maxHeartbeats 1000000

/-- When three children occur, every nonempty swap row is a child. -/
lemma has_drop (g : Good S) (b : U.card + 3 ≤ n) (hi : i ∈ U)
    (m : k ∈ row S U i) (many : 2 < (child S U).card) : U.erase i ∈ S := by
  by_contra h
  have ni : i ∉ child S U := fun z => h (mem_child.mp z).2
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp many
  have xi := ne_of_mem_of_not_mem hx ni
  have yi := ne_of_mem_of_not_mem hy ni
  have zi := ne_of_mem_of_not_mem hz ni
  obtain ⟨ux,sx⟩ := mem_child.mp hx
  obtain ⟨uy,sy⟩ := mem_child.mp hy
  obtain ⟨uz,sz⟩ := mem_child.mp hz
  obtain ⟨nk,sk⟩ := mem_row.mp m
  have le : 1 < (Uᶜ.erase k).card := by
    rw [card_erase_of_mem (mem_compl.mpr nk),card_compl,Fintype.card_fin]
    omega
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp le
  simp only [mem_erase,mem_compl] at hp hq
  apply four (a := x) (b := y) (c := z) (d := i) g.ok pq
    (show Side S (U.erase x) from Or.inl sx).flip
    (show Side S (U.erase y) from Or.inl sy).flip
    (show Side S (U.erase z) from Or.inl sz).flip sk.flip
  all_goals simp only [mem_insert,mem_erase,mem_compl] <;> grind

lemma missing (g : Good S) (a : 5 ≤ U.card) (hi : i ∈ U) (hj : j ∈ U)
    (si : U.erase i ∈ S) (sj : U.erase j ∈ S) (ij : i ≠ j)
    (ki : k ∉ U) (li : l ∉ U) (kl : k ≠ l) :
    insert k ((U.erase i).erase j) ∉ S ∨ insert l ((U.erase i).erase j) ∉ S := by
  by_contra! h
  let A := (U.erase i).erase j
  have ji : j ∈ U.erase i := mem_erase.mpr ⟨ij.symm,hj⟩
  have ct : 2 ≤ A.card := by
    unfold A; rw [card_erase_of_mem ji,card_erase_of_mem hi]; omega
  have ij' : insert i A = U.erase j := by
    unfold A; rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨ij,hi⟩)]
  have ji' : insert j A = U.erase i := insert_erase ji
  have i0 : i ∈ extn S A := mem_extn.mpr ⟨by simp [A],by rw [ij']; exact sj⟩
  have j0 : j ∈ extn S A := mem_extn.mpr ⟨by simp [A],by rw [ji']; exact si⟩
  have k0 : k ∈ extn S A := mem_extn.mpr ⟨by simp [A,ki],h.1⟩
  have l0 : l ∈ extn S A := mem_extn.mpr ⟨by simp [A,li],h.2⟩
  exact (limit g ct).not_gt (three_lt_card_iff.mpr ⟨i,j,k,l,i0,j0,k0,l0,ij,
    ne_of_mem_of_not_mem hi ki,ne_of_mem_of_not_mem hi li,
    ne_of_mem_of_not_mem hj ki,ne_of_mem_of_not_mem hj li,kl⟩)

lemma receiver (g : Good S) (s : U ∈ S) (b : U.card + 3 ≤ n)
    (hi : i ∈ U) (hj : j ∈ U) (ij : i ≠ j)
    (ki : k ∈ row S U i) (kj : k ∈ row S U j)
    (h : insert k ((U.erase i).erase j) ∉ S) :
    ∃ V ∈ upper S (U.erase i), safe S V := by
  obtain ⟨nk,sk⟩ := mem_row.mp ki
  have jk := ne_of_mem_of_not_mem hj nk
  let V := insert k (U.erase i)
  have m : V ∈ S := g.ofSide sk
  have ni : i ∉ V := by simp [V,ne_of_mem_of_not_mem hi nk]
  have vj : j ∈ V := mem_insert_of_mem (mem_erase.mpr ⟨ij.symm,hj⟩)
  have vk : k ∈ V := mem_insert_self _ _
  have ek : V.erase k = U.erase i := erase_insert (by simp [nk])
  have ej : V.erase j = insert k ((U.erase i).erase j) := erase_insert_of_ne jk.symm
  have mis : V.erase j ∉ S := by rw [ej]; exact h
  have card : V.card = (U.erase i).card + 1 := card_insert_of_notMem (by simp [nk])
  have vb : V.card + 3 ≤ n := by have := card_pos.mpr ⟨i,hi⟩; rw [card,card_erase_of_mem hi]; omega
  have mk : i ∈ row S V k := by
    rw [mem_row,ek,insert_erase hi]
    exact ⟨ni,Or.inl s⟩
  have mj : i ∈ row S V j := by
    have eq : insert i (V.erase j) = insert k (U.erase j) := by
      ext x
      simp only [V,mem_insert,mem_erase]
      grind
    rw [mem_row,eq]
    exact ⟨ni,(mem_row.mp kj).2⟩
  refine ⟨V,mem_upper.mpr ⟨m,subset_insert _ _,card⟩,?_,?_⟩
  · by_contra! y
    exact mis (has_drop g vb vj mj y)
  have sub : big S V ⊆ {k} := by
    intro r hr
    obtain ⟨vr,z,dr⟩ := big_spec g m hr
    have rj : r ≠ j := by rintro rfl; contradiction
    have mr := meet g vj vk jk mj mk vr dr.ge
    rw [mem_singleton]
    by_contra rk
    exact full_row (col_lim g m vb (mem_compl.mpr ni)) (symm_row vj mj)
      (symm_row vk mk) jk rj rk (symm_row vr mr)
  exact (card_le_card sub).trans (card_singleton _).le

/-- Every high lower neighbour of a rich upper also has a safe upper neighbour. -/
lemma redistribute (g : Good S) (s : U ∈ S) (a : 5 ≤ U.card) (b : U.card + 3 ≤ n)
    (hi : i ∈ big S U) (h : rich S U) :
    ∃ V ∈ upper S (U.erase i), safe S V := by
  obtain ⟨num,h2,all⟩ := h
  obtain ⟨j,hj,o⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i} : Finset (Fin n)).card < (big S U).card by rw [card_singleton]; exact h2)
  have ij := (show j ≠ i by simpa using o).symm
  obtain ⟨t,ht,m⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset (Fin n)).card < (child S U).card by simp [num,ij])
  simp only [mem_insert,mem_singleton,not_or] at m
  have ut := (mem_child.mp ht).1
  have r := all t ht
  rw [row_count g s ut] at r
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < (row S U t).card)
  have sub := common g s a b hi hj ij ut m.1 m.2 hv
  obtain ⟨ui,si,di⟩ := big_spec g s hi
  obtain ⟨uj,sj,_⟩ := big_spec g s hj
  obtain ⟨k,hk,l,hl,kl⟩ := one_lt_card.mp di.ge
  rcases missing g a ui uj si sj ij (mem_row.mp hk).1 (mem_row.mp hl).1 kl with h|h
  · exact receiver g s b ui uj ij hk (sub hk) h
  exact receiver g s b ui uj ij hl (sub hl) h
end SplitRank

namespace SplitRank
open Finset OP2807.Bridge

variable {n : ℕ} {S : Finset (Finset (Fin n))} {U V X : Finset (Fin n)}
  {i j k l t u v : Fin n}

set_option maxHeartbeats 1000000

variable {r : ℕ}

noncomputable def pay (S : Finset (Finset (Fin n))) (X U : Finset (Fin n)) :=
  SplitWeights.weight (upper S X).card (rich S U) (safe S U)

lemma small_side (g : Good S) (s : X ∈ S) (a : 4 ≤ X.card) (b : X.card + 4 ≤ n) :
    8 * (upper S X).card ≤ 12 + ∑ U ∈ upper S X, pay S X U := by
  apply SplitWeights.lower (upper S X) (rich S) (safe S)
    ((up_count _ _).trans_le (limit g (by omega)))
  rintro d ⟨U,m,u⟩
  obtain ⟨su,sub,sz⟩ := mem_upper.mp m
  obtain ⟨i,hi,_,_,eq⟩ := one_more sub sz
  rw [up_count] at d
  rw [eq] at s d ⊢
  exact redistribute g su (by omega) (by omega) (mem_filter.mpr ⟨mem_child.mpr ⟨hi,s⟩,d⟩) u

lemma large_side (g : Good S) (s : U ∈ S) (a : 5 ≤ U.card) (b : U.card + 3 ≤ n)
    (sz : U.card = r+1) :
    (∑ X ∈ (rank S r).filter (fun X => X ⊆ U), pay S X U) ≤ 8 := by
  refine le_trans (le_of_eq ?_) (SplitWeights.upper (child S U) (deg S U)
    (child_limit g (by omega)) (big_lim g s a b))
  symm
  apply sum_bij (fun i _ => U.erase i)
  · intro i hi
    obtain ⟨p,q⟩ := mem_child.mp hi
    exact mem_filter.mpr ⟨mem_rank.mpr ⟨q,by rw [card_erase_of_mem p,sz]; omega⟩,erase_subset _ _⟩
  · intro i hi j _ e
    by_contra ne
    have m : i ∈ U.erase j := mem_erase.mpr ⟨ne,(mem_child.mp hi).1⟩
    rw [← e] at m
    exact notMem_erase i U m
  · intro X hX
    obtain ⟨hx,sub⟩ := mem_filter.mp hX
    obtain ⟨sx,cx⟩ := mem_rank.mp hx
    obtain ⟨i,hi,_,_,eq⟩ := one_more sub (by omega)
    exact ⟨i,mem_child.mpr ⟨hi,eq ▸ sx⟩,eq.symm⟩
  · intro i _
    rw [pay,up_count]
    rfl

lemma mass (g : Good S) (a : 4 ≤ r) (b : r + 4 ≤ n) :
    4 * e S r ≤ 6 * (rank S r).card + 4 * (rank S (r+1)).card := by
  let M := rank S r
  let N := rank S (r+1)
  have le : 8 * e S r ≤ M.card * 12 + ∑ X ∈ M, ∑ U ∈ upper S X, pay S X U := by
    have z := sum_le_sum (s := M) (fun X (hX : X ∈ M) =>
      small_side g (mem_rank.mp hX).1 (by rw [(mem_rank.mp hX).2]; omega)
        (by rw [(mem_rank.mp hX).2]; omega))
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at z
    exact z
  have eq : (∑ X ∈ M, ∑ U ∈ upper S X, pay S X U) =
      ∑ U ∈ N, ∑ X ∈ M.filter (fun X => X ⊆ U), pay S X U := by
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro X hx
    have t : upper S X = N.filter (fun U => X ⊆ U) := by
      ext U
      simp only [mem_upper,mem_filter,N,mem_rank,(mem_rank.mp hx).2]
      tauto
    rw [t,sum_filter]
  rw [eq] at le
  have ub : (∑ U ∈ N, ∑ X ∈ M.filter (fun X => X ⊆ U), pay S X U) ≤ N.card * 8 := by
    calc
      _ ≤ ∑ _ ∈ N, 8 := by
        apply sum_le_sum
        intro U hu
        obtain ⟨s,z⟩ := mem_rank.mp hu
        exact large_side g s (by omega) (by omega) z
      _ = _ := by rw [sum_const,smul_eq_mul]
  change 4 * e S r ≤ 6*M.card + 4*N.card
  omega
end SplitRank

theorem two_weakly_compatible_rank_incidence_bound {n r : ℕ}
    (S : Finset (Finset (Fin n))) (sym : ∀ U, U ∈ S ↔ Uᶜ ∈ S)
    (ok : split_sides_two_weakly_compatible S) (a : 4 ≤ r) (b : r+4 ≤ n) :
    4 * (∑ X ∈ S.filter (fun X => X.card = r),
      (S.filter (fun U => X ⊆ U ∧ U.card = X.card+1)).card) ≤
       6 * (S.filter (fun X => X.card = r)).card +
       4 * (S.filter (fun U => U.card = r+1)).card := by
  exact SplitRank.mass ⟨sym,ok⟩ a b
