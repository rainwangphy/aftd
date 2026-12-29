import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionAverageObstruction

/-!
# matching_retention_prescribed_obstruction

Topic: combinatorics   Node: dab5825f2856

Provenance: helper lemma. IN-3305, OP-4566. Tests the block budget for a prescribed packing of maximum union size. Experiments 90056 and 90058. Uses the seven-point encoding from matching_retention_average_obstruction.

There is a hypergraph on seven vertices with edges of size at least two, no proper containments between edges, no three disjoint edges and two disjoint edges in the complement of each edge-free subset. Every pair of disjoint edges covers at most six vertices. Some such pair covers six and has the following property for every bipartition with the two edges in different parts. Some subset contains two disjoint edges but no pair of disjoint edges with at least one inside a single part. No subset and its complement both avoid containing an edge inside a single part.
-/

namespace Retain.Prescribed
open Finset Retain.Avg

set_option maxRecDepth 6000
set_option maxHeartbeats 3400000

def pr_data : List ℕ :=
  [3,5,9,14,17,18,33,34,60,65,66,92,108,112]

def pr_F := pr_data.toFinset.image decode

lemma pr_all_small (a : ℕ) (ha : a ∈ pr_data) : shortMask a := by
  exact (show ∀ a ∈ pr_data, a < 128 by decide +kernel) a ha

lemma pr_card_min (e : Finset Pt) (he : e ∈ pr_F) : 2 ≤ e.card := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  exact (show ∀ a ∈ pr_data, 2 ≤ (decode a).card by decide +kernel) a (List.mem_toFinset.mp ha)

lemma pr_pos (e : Finset Pt) (he : e ∈ pr_F) : e.Nonempty :=
  card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (pr_card_min e he))

def pr_single (x : ℕ) : Bool :=
  (0xfffffeeefeeeeeeefeeeeeeeeeeeeaa8:ℕ).testBit x

lemma pr_single_iff {x : ℕ} (h : shortMask x) : pr_single x = true ↔ Pack pr_F (decode x) 1 := by
  have table : ∀ i : Fin 128, pr_single i.val = pr_data.any fun a => a &&& i.val == a := by
    decide +kernel
  rw [show pr_single x = pr_data.any fun a => a &&& x == a from table ⟨x,h⟩, List.any_eq_true]
  simp only [beq_iff_eq]
  constructor
  · rintro ⟨a,ha,hs⟩
    have he : decode a ∈ pr_F := mem_image.mpr ⟨a,List.mem_toFinset.mpr ha,rfl⟩
    exact extend he (pr_pos _ he) ((sub_d (pr_all_small a ha) x).mp hs) pack_zero
  · intro h1
    obtain ⟨e,he,hs,_⟩ := pick h1
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    have h' := List.mem_toFinset.mp ha
    exact ⟨a,h',(sub_d (pr_all_small a h') x).mpr hs⟩


def pr_witness (x a : ℕ) : Bool :=
  (a &&& (opp x) == a) && pr_single (opp x ^^^ a)

lemma pr_witness_iff {x a : ℕ} (hx : shortMask x) (ha : a ∈ pr_data) :
    pr_witness x a = true ↔
      decode a ⊆ (decode x)ᶜ ∧ Pack pr_F ((decode x)ᶜ \ decode a) 1 := by
  have hm : shortMask (opp x ^^^ a) := by
    apply lim
    intro i hi'
    simp [Nat.testBit_xor,hi (opp_small hx) hi',hi (pr_all_small a ha) hi']
  rw [pr_witness,Bool.and_eq_true,beq_iff_eq,sub_d (pr_all_small a ha),pr_single_iff hm,← opp_d]
  by_cases hs : decode a ⊆ decode (opp x)
  · rw [rem_d hs]
  · simp [hs]

lemma pr_neg_flag (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide

lemma pr_saturate (X : Finset Pt) : ¬Pack pr_F X 1 ↔ Pack pr_F Xᶜ 2 := by
  have tab : ∀ i : Fin 128, (!pr_single i.val) = pr_data.any (pr_witness i.val) := by
    decide +kernel
  obtain ⟨x,hx,rfl⟩ := decode_surj X
  rw [← pr_single_iff hx,← pr_neg_flag,show (!pr_single x) = pr_data.any (pr_witness x)
    from tab ⟨x,hx⟩,List.any_eq_true]
  constructor
  · rintro ⟨a,ha,hw⟩
    have he : decode a ∈ pr_F := mem_image.mpr ⟨a,List.mem_toFinset.mpr ha,rfl⟩
    obtain ⟨hs,hp⟩ := (pr_witness_iff hx ha).mp hw
    exact extend he (pr_pos _ he) hs hp
  · intro hp
    obtain ⟨e,he,hs,hr⟩ := pick hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    have h' := List.mem_toFinset.mp ha
    exact ⟨a,h',(pr_witness_iff hx h').mpr ⟨hs,hr⟩⟩

lemma pr_cap : ¬ Pack pr_F univ 3 := by
  intro hp
  obtain ⟨e,he,hs,hr⟩ := pick hp
  rw [← Finset.compl_eq_univ_sdiff] at hr
  exact (pr_saturate e).mpr hr (extend he (pr_pos _ he) (Subset.refl _) pack_zero)



def pr_blank (b y : ℕ) : Bool := !pr_single (y &&& b) && !pr_single (y &&& opp b)

def pr_mixed (b x : ℕ) : Bool :=
  !pr_single (opp x) && !(pr_data.any fun a =>
    ((a &&& b == a) || (a &&& opp b == a)) && pr_witness (opp x) a)

lemma pr_blank_spec {b : ℕ} (hb : shortMask b) (y : ℕ) :
    pr_blank b y = true ↔ noPure pr_F (decode b) (decode y) := by
  have helper (x : ℕ) (hx : shortMask x) :
      pr_single (y &&& x) = true ↔ Pack pr_F (decode y ∩ decode x) 1 := by
    have hs : shortMask (y &&& x) := by
      apply lim
      intro i hi'
      simp [Nat.testBit_and,hi hx hi']
    rw [pr_single_iff hs,show decode (y &&& x) = decode y ∩ decode x by
      ext v; simp [mem_d,Nat.testBit_and]]
  rw [pr_blank,Bool.and_eq_true,pr_neg_flag,pr_neg_flag,helper b hb,helper (opp b) (opp_small hb),opp_d]
  rfl

lemma pr_mixed_spec {b x : ℕ} (hx : shortMask x) :
    pr_mixed b x = true ↔ allMixed pr_F (decode b) (decode x) := by
  have htop := pr_saturate (decode (opp x))
  rw [← pr_single_iff (opp_small hx),opp_d,compl_compl] at htop
  rw [pr_mixed,Bool.and_eq_true,pr_neg_flag,pr_neg_flag,htop,allMixed,List.any_eq_true]
  refine and_congr_right fun _ => not_congr ?_
  have helper (a) (ha : a ∈ pr_data) :
      (((a &&& b == a) || (a &&& opp b == a)) && pr_witness (opp x) a) = true ↔
        decode a ⊆ decode x ∧ (decode a ⊆ decode b ∨ decode a ⊆ (decode b)ᶜ) ∧
          Pack pr_F (decode x \ decode a) 1 := by
    rw [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,beq_iff_eq,sub_d (pr_all_small a ha),
      sub_d (pr_all_small a ha),pr_witness_iff (opp_small hx) ha,opp_d,opp_d,compl_compl]
    tauto
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨_,mem_image.mpr ⟨a,List.mem_toFinset.mpr ha,rfl⟩,(helper a ha).mp h⟩
  · rintro ⟨e,he,h⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact ⟨a,List.mem_toFinset.mp ha,(helper a (List.mem_toFinset.mp ha)).mpr h⟩


lemma incomparable (e : Finset Pt) (he : e ∈ pr_F) (f : Finset Pt) (hf : f ∈ pr_F)
    (s : f ⊆ e) : f = e := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hf
  have b' := List.mem_toFinset.mp hb
  have check : ∀ x ∈ pr_data, ∀ y ∈ pr_data, y &&& x = y → y = x := by decide +kernel
  exact congrArg decode (check a (List.mem_toFinset.mp ha) b b'
    ((sub_d (pr_all_small b b') a).mpr s))

lemma short_union (e : Finset Pt) (he : e ∈ pr_F) (f : Finset Pt) (hf : f ∈ pr_F)
    (d : Disjoint e f) : (e ∪ f).card ≤ 6 := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hf
  have check : ∀ x ∈ pr_data, ∀ y ∈ pr_data, Disjoint (decode x) (decode y) →
      ((decode x) ∪ (decode y)).card ≤ 6 := by decide +kernel
  exact check a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) d

lemma two_options (B : Finset Pt) (s : decode 14 ⊆ B) (t : decode 112 ⊆ Bᶜ) :
    (∃ X, allMixed pr_F B X) ∧
    ¬ ∃ Y, noPure pr_F B Y ∧ noPure pr_F B Yᶜ := by
  obtain ⟨b,hb,rfl⟩ := decode_surj B
  have check : ∀ i : Fin 128, 14 &&& i.val = 14 → 112 &&& opp i.val = 112 →
      i.val = 14 ∨ i.val = 15 := by decide +kernel
  rw [← opp_d] at t
  have g : b = 14 ∨ b = 15 := check ⟨b,hb⟩
    ((sub_d (a := 14) (by unfold shortMask; decide) _).mpr s) ((sub_d (a := 112) (by unfold shortMask; decide) _).mpr t)
  constructor
  · rcases g with rfl|rfl
    · exact ⟨decode 23,(pr_mixed_spec (x := 23) (by unfold shortMask; decide)).mp (by decide +kernel)⟩
    · exact ⟨decode 51,(pr_mixed_spec (x := 51) (by unfold shortMask; decide)).mp (by decide +kernel)⟩
  rintro ⟨Y,h1,h2⟩
  obtain ⟨y,hy,rfl⟩ := decode_surj Y
  rw [← opp_d] at h2
  have u := (pr_blank_spec hb y).mpr h1
  have v := (pr_blank_spec hb (opp y)).mpr h2
  rcases g with rfl|rfl
  · exact (show ∀ i : Fin 128, pr_blank 14 i.val = true →
        pr_blank 14 (opp i.val) = true → False by decide +kernel) ⟨y,hy⟩ u v
  · exact (show ∀ i : Fin 128, pr_blank 15 i.val = true →
        pr_blank 15 (opp i.val) = true → False by decide +kernel) ⟨y,hy⟩ u v

end Retain.Prescribed

open Finset Retain Retain.Avg in
theorem matching_retention_prescribed_obstruction :
    ∃ H : Finset (Finset (Fin 7)),
      (∀ e ∈ H, 2 ≤ e.card) ∧
      (∀ e ∈ H, ∀ f ∈ H, f ⊆ e → f = e) ∧
      ¬ Pack H univ 3 ∧ (∀ X, ¬ Pack H X 1 → Pack H Xᶜ 2) ∧
      (∀ e ∈ H, ∀ f ∈ H, Disjoint e f → (e ∪ f).card ≤ 6) ∧
      ∃ e ∈ H, ∃ f ∈ H, Disjoint e f ∧ (e ∪ f).card = 6 ∧
        ∀ B, e ⊆ B → f ⊆ Bᶜ →
          (∃ X, allMixed H B X) ∧ ¬ ∃ Y, noPure H B Y ∧ noPure H B Yᶜ := by
  refine ⟨Retain.Prescribed.pr_F, Retain.Prescribed.pr_card_min, Retain.Prescribed.incomparable,
    Retain.Prescribed.pr_cap, fun X => (Retain.Prescribed.pr_saturate X).mp,
    Retain.Prescribed.short_union, decode 14, ?_, decode 112, ?_, ?_, ?_, Retain.Prescribed.two_options⟩
  · exact mem_image.mpr ⟨14,List.mem_toFinset.mpr (by decide),rfl⟩
  · exact mem_image.mpr ⟨112,List.mem_toFinset.mpr (by decide),rfl⟩
  · decide +kernel
  · decide +kernel
