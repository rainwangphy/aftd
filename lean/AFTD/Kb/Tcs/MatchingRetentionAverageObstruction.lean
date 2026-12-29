import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges

/-!
# matching_retention_average_obstruction

Topic: combinatorics   Node: 9bcb1f2abd11

Provenance: helper lemma. IN-3269. OP-4566, arXiv:1801.05471 Conjecture 3. Experiments 88943 and 89045. Refutes uniform averaging in the proposed block budget, even if the second charge for tops meeting neither block is omitted.

There exists a hypergraph of minimum edge size at least two on seven vertices with no three disjoint edges and with two disjoint edges in the complement of each edge-free subset. Consider all ordered bipartitions into blocks each containing an edge. A pure edge lies inside one block. For each partition count the subsets Y such that neither Y nor its complement contains a pure edge. The sum of those counts is strictly less than twice the sum, over the same partitions, of the numbers of subsets X containing two disjoint edges but admitting no pair of disjoint edges at least one of which is pure.
-/

namespace Retain.Avg
open Finset

set_option maxRecDepth 6000
set_option maxHeartbeats 3200000
abbrev Pt := Fin 7

def data : List ℕ :=
  [3,5,6,9,10,17,18,33,34,65,66,120,116,108,92,60]

def decode (x : ℕ) : Finset Pt := univ.filter fun i => x.testBit i.val
def F := data.toFinset.image decode
def shortMask (x : ℕ) := x < 2^7
def opp (x : ℕ) := (2^7-1) ^^^ x

lemma mem_d {v : Pt} {x : ℕ} : v ∈ decode x ↔ x.testBit v.val = true := by simp [decode]

lemma hi {x i : ℕ} (h : shortMask x) (hi : 7 ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi))

lemma lim {x : ℕ} (h : ∀ i, 7 ≤ i → x.testBit i = false) : shortMask x := by
  by_contra! hh
  unfold shortMask at hh
  obtain ⟨i,hi,hb⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (le_of_not_gt hh)
  simp [h i hi] at hb

lemma opp_small {x : ℕ} (h : shortMask x) : shortMask (opp x) := by
  apply lim
  intro i hi'
  rw [opp,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,hi h hi']
  simp [not_lt.mpr hi']

lemma opp_d (x : ℕ) : decode (opp x) = (decode x)ᶜ := by
  ext i
  rw [mem_d,mem_compl,mem_d,opp,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
  simp [i.isLt]

lemma decode_inj {x y : ℕ} (hx : shortMask x) (hy : shortMask y) (he : decode x = decode y) :
    x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < 7
  · change x.testBit (⟨i,h⟩ : Pt).val = y.testBit (⟨i,h⟩ : Pt).val
    exact Bool.eq_iff_iff.mpr (by rw [← mem_d,← mem_d,he])
  · rw [hi hx (by omega),hi hy (by omega)]

noncomputable def masks : Fin 128 ≃ Finset Pt :=
  Equiv.ofBijective (fun x : Fin 128 => decode x.val) (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
    · intro i j h
      exact Fin.ext (decode_inj (x := i.val) (y := j.val) i.isLt j.isLt h)
    simp [Fintype.card_finset,Pt])

lemma decode_surj (X : Finset Pt) : ∃ x, shortMask x ∧ decode x = X :=
  ⟨(masks.symm X).val, (masks.symm X).isLt, masks.apply_symm_apply X⟩

lemma sub_d {a : ℕ} (ha : shortMask a) (x : ℕ) :
    a &&& x = a ↔ decode a ⊆ decode x := by
  constructor
  · intro he i hi'
    have h := congrArg (fun t : ℕ => t.testBit i.val) he
    simp [mem_d.mp hi'] at h
    exact mem_d.mpr h
  · intro hs
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases h : a.testBit i with
    | false => rfl
    | true =>
      have hl : i < 7 := by
        by_contra! hn
        rw [hi ha hn] at h
        contradiction
      have hx : (⟨i,hl⟩ : Pt) ∈ decode a := mem_d.mpr h
      exact mem_d.mp (hs hx)

lemma rem_d {a x : ℕ} (h : decode a ⊆ decode x) :
    decode (x ^^^ a) = decode x \ decode a := by
  ext i
  by_cases ha : i ∈ decode a
  · simp [mem_d,Nat.testBit_xor,mem_d.mp ha,mem_d.mp (h ha)]
  · have hh : a.testBit i.val = false := by simpa [mem_d] using ha
    simp [mem_d,Nat.testBit_xor,hh]

lemma all_small (a : ℕ) (ha : a ∈ data) : shortMask a := by
  exact (show ∀ a ∈ data, a < 128 by decide +kernel) a ha

lemma card_min (e : Finset Pt) (he : e ∈ F) : 2 ≤ e.card := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  exact (show ∀ a ∈ data, 2 ≤ (decode a).card by decide +kernel) a (List.mem_toFinset.mp ha)

lemma pos (e : Finset Pt) (he : e ∈ F) : e.Nonempty :=
  card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (card_min e he))

def single (x : ℕ) : Bool :=
  (0xfffefeeefeeeeeeefeeeeeeeeeeeeee8:ℕ).testBit x

lemma single_iff {x : ℕ} (h : shortMask x) : single x = true ↔ Pack F (decode x) 1 := by
  have table : ∀ i : Fin 128, single i.val = data.any fun a => a &&& i.val == a := by
    decide +kernel
  rw [show single x = data.any fun a => a &&& x == a from table ⟨x,h⟩, List.any_eq_true]
  simp only [beq_iff_eq]
  constructor
  · rintro ⟨a,ha,hs⟩
    have he : decode a ∈ F := mem_image.mpr ⟨a,List.mem_toFinset.mpr ha,rfl⟩
    exact extend he (pos _ he) ((sub_d (all_small a ha) x).mp hs) pack_zero
  · intro h1
    obtain ⟨e,he,hs,_⟩ := pick h1
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    have h' := List.mem_toFinset.mp ha
    exact ⟨a,h',(sub_d (all_small a h') x).mpr hs⟩


def witness (x a : ℕ) : Bool :=
  (a &&& (opp x) == a) && single (opp x ^^^ a)

lemma witness_iff {x a : ℕ} (hx : shortMask x) (ha : a ∈ data) :
    witness x a = true ↔
      decode a ⊆ (decode x)ᶜ ∧ Pack F ((decode x)ᶜ \ decode a) 1 := by
  have hm : shortMask (opp x ^^^ a) := by
    apply lim
    intro i hi'
    simp [Nat.testBit_xor,hi (opp_small hx) hi',hi (all_small a ha) hi']
  rw [witness,Bool.and_eq_true,beq_iff_eq,sub_d (all_small a ha),single_iff hm,← opp_d]
  by_cases hs : decode a ⊆ decode (opp x)
  · rw [rem_d hs]
  · simp [hs]

lemma neg_flag (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide

lemma saturate (X : Finset Pt) : ¬Pack F X 1 ↔ Pack F Xᶜ 2 := by
  have tab : ∀ i : Fin 128, (!single i.val) = data.any (witness i.val) := by
    decide +kernel
  obtain ⟨x,hx,rfl⟩ := decode_surj X
  rw [← single_iff hx,← neg_flag,show (!single x) = data.any (witness x)
    from tab ⟨x,hx⟩,List.any_eq_true]
  constructor
  · rintro ⟨a,ha,hw⟩
    have he : decode a ∈ F := mem_image.mpr ⟨a,List.mem_toFinset.mpr ha,rfl⟩
    obtain ⟨hs,hp⟩ := (witness_iff hx ha).mp hw
    exact extend he (pos _ he) hs hp
  · intro hp
    obtain ⟨e,he,hs,hr⟩ := pick hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    have h' := List.mem_toFinset.mp ha
    exact ⟨a,h',(witness_iff hx h').mpr ⟨hs,hr⟩⟩

lemma cap : ¬ Pack F univ 3 := by
  intro hp
  obtain ⟨e,he,hs,hr⟩ := pick hp
  rw [← Finset.compl_eq_univ_sdiff] at hr
  exact (saturate e).mpr hr (extend he (pos _ he) (Subset.refl _) pack_zero)


def noPure (H : Finset (Finset Pt)) (B Y : Finset Pt) : Prop :=
  ¬ Pack H (Y ∩ B) 1 ∧ ¬ Pack H (Y ∩ Bᶜ) 1

def allMixed (H : Finset (Finset Pt)) (B X : Finset Pt) : Prop :=
  Pack H X 2 ∧ ¬ ∃ e ∈ H, e ⊆ X ∧ (e ⊆ B ∨ e ⊆ Bᶜ) ∧ Pack H (X \ e) 1

def blank (b y : ℕ) : Bool := !single (y &&& b) && !single (y &&& opp b)

def mixed (b x : ℕ) : Bool :=
  !single (opp x) && !(data.any fun a =>
    ((a &&& b == a) || (a &&& opp b == a)) && witness (opp x) a)

lemma blank_spec {b : ℕ} (hb : shortMask b) (y : ℕ) :
    blank b y = true ↔ noPure F (decode b) (decode y) := by
  have helper (x : ℕ) (hx : shortMask x) :
      single (y &&& x) = true ↔ Pack F (decode y ∩ decode x) 1 := by
    have hs : shortMask (y &&& x) := by
      apply lim
      intro i hi'
      simp [Nat.testBit_and,hi hx hi']
    rw [single_iff hs,show decode (y &&& x) = decode y ∩ decode x by
      ext v; simp [mem_d,Nat.testBit_and]]
  rw [blank,Bool.and_eq_true,neg_flag,neg_flag,helper b hb,helper (opp b) (opp_small hb),opp_d]
  rfl

lemma mixed_spec {b x : ℕ} (hx : shortMask x) :
    mixed b x = true ↔ allMixed F (decode b) (decode x) := by
  have htop := saturate (decode (opp x))
  rw [← single_iff (opp_small hx),opp_d,compl_compl] at htop
  rw [mixed,Bool.and_eq_true,neg_flag,neg_flag,htop,allMixed,List.any_eq_true]
  refine and_congr_right fun _ => not_congr ?_
  have helper (a) (ha : a ∈ data) :
      (((a &&& b == a) || (a &&& opp b == a)) && witness (opp x) a) = true ↔
        decode a ⊆ decode x ∧ (decode a ⊆ decode b ∨ decode a ⊆ (decode b)ᶜ) ∧
          Pack F (decode x \ decode a) 1 := by
    rw [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,beq_iff_eq,sub_d (all_small a ha),
      sub_d (all_small a ha),witness_iff (opp_small hx) ha,opp_d,opp_d,compl_compl]
    tauto
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨_,mem_image.mpr ⟨a,List.mem_toFinset.mpr ha,rfl⟩,(helper a ha).mp h⟩
  · rintro ⟨e,he,h⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact ⟨a,List.mem_toFinset.mp ha,(helper a (List.mem_toFinset.mp ha)).mpr h⟩

def tally (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally g n + g n

lemma tally_sum (g : ℕ → ℕ) (G : Finset Pt → ℕ)
    (h : ∀ i, shortMask i → g i = G (decode i)) :
    tally g 128 = ∑ Y, G Y := by
  have aux (n : ℕ) : tally g n = ∑ i ∈ range n, g i := by
    induction n with
    | zero => simp [tally]
    | succ n ih => rw [tally,ih,sum_range_succ]
  rw [aux,← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv masks _ _ fun i => h i.val i.isLt

def pay (b : ℕ) : ℕ :=
  if single b && single (opp b) then
    tally (fun x => if blank b x && blank b (opp x) then 1 else 0) 128
  else 0

def need (b : ℕ) : ℕ :=
  if single b && single (opp b) then
    tally (fun x => if mixed b x then 1 else 0) 128
  else 0

lemma budget : tally pay 128 = 240 := by decide +kernel
lemma charge : tally need 128 = 140 := by decide +kernel

open scoped Classical in
noncomputable def ordered (H : Finset (Finset Pt)) (B : Finset Pt) : ℕ :=
  if Pack H B 1 ∧ Pack H Bᶜ 1 then
    ∑ Y : Finset Pt, if noPure H B Y ∧ noPure H B Yᶜ then 1 else 0
  else 0

open scoped Classical in
noncomputable def requests (H : Finset (Finset Pt)) (B : Finset Pt) : ℕ :=
  if Pack H B 1 ∧ Pack H Bᶜ 1 then
    ∑ X : Finset Pt, if allMixed H B X then 1 else 0
  else 0

lemma ordered_eq : (∑ B, ordered F B) = 240 := by
  classical
  rw [← budget]
  symm
  refine tally_sum _ _ ?_
  intro b hb
  simp only [pay,ordered,Bool.and_eq_true,single_iff hb,single_iff (opp_small hb),opp_d]
  split_ifs
  · refine tally_sum _ _ ?_
    intro y hy
    simp only [blank_spec hb,opp_d]
  rfl

lemma requests_eq : (∑ B, requests F B) = 140 := by
  classical
  rw [← charge]
  symm
  refine tally_sum _ _ ?_
  intro b hb
  simp only [need,requests,Bool.and_eq_true,single_iff hb,single_iff (opp_small hb),opp_d]
  split_ifs
  · refine tally_sum _ _ ?_
    intro x hx
    simp only [mixed_spec hx]
  rfl

end Retain.Avg

open Finset Retain Retain.Avg

theorem matching_retention_average_obstruction :
    ∃ H : Finset (Finset (Fin 7)), (∀ e ∈ H, 2 ≤ e.card) ∧ ¬ Pack H univ 3 ∧
      (∀ X, ¬ Pack H X 1 → Pack H Xᶜ 2) ∧
      (∑ B, ordered H B) < 2 * ∑ B, requests H B := by
  exact ⟨F,card_min,cap,fun X => (saturate X).mp,by rw [ordered_eq,requests_eq]; decide⟩
