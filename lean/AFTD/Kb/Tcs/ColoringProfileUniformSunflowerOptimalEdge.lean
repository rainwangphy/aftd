import AFTD.Prelude
import AFTD.Kb.Tcs.IsSunflower
import AFTD.Kb.Tcs.ColoringProfileAllCommonOrPrivate
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.ColoringProfileIndepRecurrence
import AFTD.Kb.Tcs.ColoringProfileIntegerRadius
import AFTD.Kb.Tcs.ColoringProfileLargeZero
import AFTD.Kb.Tcs.GraphIndepPoly

/-!
# coloring_profile_uniform_sunflower_optimal_edge

Topic: information   Node: 460d18cd213c

Provenance: helper lemma. Base case of OP-3937, arXiv:2612.27023, Theorem VII.13.

For all natural t ≥ 2 and c = 2 there exists a real ρ > 0 with cρ < 1 such that every natural x < c satisfies xρ ≤ (1 − (c−x)ρ)^t and at least one gives equality. For that same ρ, for every natural q and family F of t distinct c-element subsets covering Fin q, the independence polynomial P of the graph joining distinct symbols in a common row satisfies P(−z)>0 for every real 0 ≤ z < ρ. Also P(−ρ)=0 if and only if F is a sunflower with a common core of size x < c satisfying xρ = (1 − (c−x)ρ)^t. All numerical factors in the inequalities are real.
-/

set_option maxHeartbeats 2200000
namespace ColoringTwo
open Finset

def edges {q : ℕ} (F : Finset (Finset (Fin q))) (A : Finset (Fin q)) : ℕ :=
  (F.filter (fun I => I ⊆ A)).card

lemma other {q : ℕ} {I : Finset (Fin q)} (hi : I.card = 2) {x : Fin q} (hx : x ∈ I) :
    ∃ y : Fin q, x ≠ y ∧ I = {x,y} := by
  obtain ⟨y,hy⟩ := card_eq_one.mp
    (show (I.erase x).card=1 by rw [card_erase_of_mem hx,hi])
  have h : x ∉ ({y} : Finset (Fin q)) := by rw [← hy]; exact notMem_erase _ _
  exact ⟨y,by simpa using h, by rw [← hy,insert_erase hx]⟩

lemma count {q : ℕ} {F : Finset (Finset (Fin q))} (hs : ∀ I ∈ F, I.card=2)
    (B : Finset (Fin q)) (x : Fin q) (hx : x ∉ B) :
    let N := (F.filter (fun I => x ∈ I)).biUnion id
    edges F (insert x B) = edges F B + (B ∩ N).card := by
  intro N
  let E := F.filter (fun I => I ⊆ insert x B)
  have hnon : E.filter (fun I => x ∉ I) = F.filter (fun I => I ⊆ B) := by
    ext I
    simp only [E,mem_filter]
    constructor
    · rintro ⟨⟨hI,hB⟩,h⟩
      refine ⟨hI,fun y hy => (mem_insert.mp (hB hy)).resolve_left ?_⟩
      rintro rfl; exact h hy
    rintro ⟨hI,hB⟩
    exact ⟨⟨hI,hB.trans (subset_insert _ _)⟩,fun h => hx (hB h)⟩
  have hcard : (B ∩ N).card = (E.filter (fun I => x ∈ I)).card := by
    apply card_bij (fun y _ => ({x,y} : Finset (Fin q)))
    · intro y hy
      obtain ⟨hyB,hyN⟩ := mem_inter.mp hy
      obtain ⟨I,hI,hyI⟩ := mem_biUnion.mp hyN
      obtain ⟨hF,hxI⟩ := mem_filter.mp hI
      obtain ⟨z,_,rfl⟩ := other (hs I hF) hxI
      have hyz : y=z := by
        change y ∈ ({x,z} : Finset (Fin q)) at hyI
        exact mem_singleton.mp ((mem_insert.mp hyI).resolve_left (by rintro rfl; contradiction))
      subst z
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hF,?_⟩,by simp⟩
      exact insert_subset_insert x (singleton_subset_iff.mpr hyB)
    · intro y hy z hz h
      have h1 : y ∈ ({x,z} : Finset (Fin q)) := by rw [← h]; simp
      exact mem_singleton.mp ((mem_insert.mp h1).resolve_left (by
        rintro rfl; exact hx (mem_inter.mp hy).1))
    intro I hI
    obtain ⟨hE,hxI⟩ := mem_filter.mp hI
    obtain ⟨hF,hB⟩ := mem_filter.mp hE
    obtain ⟨y,hxy,he⟩ := other (hs I hF) hxI
    have hyI : y ∈ I := by rw [he]; simp
    exact ⟨y,mem_inter.mpr ⟨(mem_insert.mp (hB hyI)).resolve_left (Ne.symm hxy),
      mem_biUnion.mpr ⟨I,mem_filter.mpr ⟨hF,hxI⟩,hyI⟩⟩,he.symm⟩
  have h := card_filter_add_card_filter_not (s:=E) (fun I => x ∈ I)
  rw [hnon,← hcard,add_comm] at h
  exact h.symm

end ColoringTwo

set_option maxHeartbeats 2200000
namespace ColoringTwo

lemma boost {n d : ℕ} {z u X : ℝ} (hz : 0 < z) (hu : 0 < u) (he : u=1-z)
    (hd : 1 ≤ d) (h : 1-z/u^n ≤ u*X) :
    1-z/u^(n+d) ≤ X-z/u^d ∧ (2 ≤ d → 0 < n → 1-z/u^(n+d) < X-z/u^d) := by
  have h1 : u < 1 := by linarith
  have h2 : u^d ≤ u := by simpa using pow_le_pow_of_le_one hu.le h1.le hd
  have h3 : u^n ≤ 1 := pow_le_one₀ hu.le h1.le
  have hv : 0 ≤ 1/u^n-1 := sub_nonneg.mpr ((one_le_div (by positivity)).mpr h3)
  have hw : 0 ≤ u/u^d-1 := sub_nonneg.mpr ((one_le_div (by positivity)).mpr h2)
  have H : z*(1/u^n-1)*(u/u^d-1) ≤ u*(X-z/u^d)-u*(1-z/u^(n+d)) := by
    have heq : z*(1/u^n-1)*(u/u^d-1) =
        (1-z/u^n)-u*(z/u^d)-u*(1-z/u^(n+d)) := by
      rw [pow_add]
      field_simp
      linear_combination u^n*u^d*he
    rw [heq]; linarith
  constructor
  · exact le_of_mul_le_mul_left (sub_nonneg.mp
      ((mul_nonneg (mul_nonneg hz.le hv) hw).trans H)) hu
  intro hd' hn
  have hv' : 0 < 1/u^n-1 := sub_pos.mpr ((one_lt_div (by positivity)).mpr
    (pow_lt_one₀ hu.le h1 (by omega)))
  have hw' : 0 < u/u^d-1 := sub_pos.mpr ((one_lt_div (by positivity)).mpr
    ((pow_le_pow_of_le_one hu.le h1.le hd').trans_lt
      (by rw [sq]; exact mul_lt_of_lt_one_right hu h1)))
  exact lt_of_mul_lt_mul_left (sub_pos.mp
    ((mul_pos (mul_pos hz hv') hw').trans_le H)) hu.le

open Finset
def Good {q : ℕ} (F : Finset (Finset (Fin q))) (z u : ℝ) (W : Finset (Fin q) → ℝ)
    (A : Finset (Fin q)) : Prop :=
  1-z/u^(edges F A) ≤ u*(W A/u^A.card) ∧
  W A ≤ u^A.card ∧ 0 ≤ W A ∧ ∀ D ⊆ A, W A ≤ W D

lemma step {q : ℕ} {F : Finset (Finset (Fin q))} (hs : ∀ I ∈ F, I.card=2)
    {z u : ℝ} (hz : 0 < z) (hu : 0 < u) (he : u=1-z)
    {W : Finset (Fin q) → ℝ}
    (recW : ∀ (A : Finset (Fin q)) (x : Fin q), x ∉ A →
        W (insert x A) = W A - z * W (A \ (F.filter (fun I => x ∈ I)).biUnion id))
    {B : Finset (Fin q)} {x : Fin q} (hx : x ∉ B) (hb : Good F z u W B)
    (hy : Good F z u W (B \ (F.filter (fun I => x ∈ I)).biUnion id)) :
    let A := insert x B
    let n := edges F B
    1-z/u^(edges F A) ≤ u*(W A/u^A.card) ∧ W A ≤ u^A.card ∧
      (n+2 ≤ edges F A → 0 < n → 1-z/u^(edges F A) < u*(W A/u^A.card)) := by
  intro A n
  let N := (F.filter (fun I => x ∈ I)).biUnion id
  let Y := B \ N
  let d := (B ∩ N).card
  have hcnt : edges F A=n+d := count hs B x hx
  have hY : Y.card+d=B.card := card_sdiff_add_card_inter B N
  have hrec : W A = W B-z*W Y := recW B x hx
  have hc : A.card=B.card+1 := card_insert_of_notMem hx
  have hn : u*(W A/u^A.card)=W B/u^B.card-z*(W Y/u^B.card) := by
    rw [hrec,hc,pow_succ]; field_simp
  have hi : W A ≤ u^A.card := by
    rw [hc,pow_succ,hrec]
    have h' : W B ≤ W Y := hb.2.2.2 Y sdiff_subset
    refine le_trans (b:=W B*u) ?_ (mul_le_mul_of_nonneg_right hb.2.1 hu.le)
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left h' hz.le]
  rw [hn,hcnt]
  rcases Nat.eq_zero_or_pos d with hd|hd
  · have hyB : Y=B := eq_of_subset_of_card_le sdiff_subset (by omega)
    rw [hd,hyB,Nat.add_zero]
    have he' : W B/u^B.card-z*(W B/u^B.card)=u*(W B/u^B.card) := by rw [he]; ring
    rw [he']
    exact ⟨hb.1,hi,by omega⟩
  have hlow : W B/u^B.card-z/u^d ≤ W B/u^B.card-z*(W Y/u^B.card) := by
    apply sub_le_sub_left
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),← hY,pow_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy.2.1 (by positivity)) hz.le
  have hh := boost hz hu he hd hb.1
  exact ⟨hh.1.trans hlow,hi,fun h h' => (hh.2 (by omega) h').trans_le hlow⟩
end ColoringTwo

set_option maxHeartbeats 2600000
namespace ColoringTwo
open Finset

lemma all_good {q : ℕ} {F : Finset (Finset (Fin q))} (hs : ∀ I ∈ F, I.card=2)
    {z u : ℝ} (hz : 0 < z) (hu : 0 < u) (he : u=1-z) (hz' : z ≤ u^F.card)
    {W : Finset (Fin q) → ℝ} (hem : W ∅=1)
    (recW : ∀ (A : Finset (Fin q)) (x : Fin q), x ∉ A →
        W (insert x A) = W A - z * W (A \ (F.filter (fun I => x ∈ I)).biUnion id))
    (A : Finset (Fin q)) : Good F z u W A := by
  have hu1 : u ≤ 1 := by linarith
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have hmono : ∀ D ⊆ A, W A ≤ W D := by
      intro D hd
      rcases hd.eq_or_ssubset with h|h
      · exact le_of_eq (congrArg W h.symm)
      obtain ⟨x,hx,hxD⟩ := exists_of_ssubset h
      have hb := erase_ssubset hx
      have h1 := ih _ hb
      have hy := ih ((A.erase x) \ (F.filter (fun I => x ∈ I)).biUnion id)
        (Finset.ssubset_of_subset_of_ssubset sdiff_subset hb)
      have hrec := recW (A.erase x) x (notMem_erase x A)
      rw [insert_erase hx] at hrec
      exact le_trans (by rw [hrec]; exact sub_le_self _ (mul_nonneg hz.le hy.2.2.1))
        (h1.2.2.2 D (subset_erase.mpr ⟨hd,hxD⟩))
    by_cases h : A=∅
    · subst A
      have hm : edges F ∅=0 := by
        unfold edges
        rw [card_eq_zero,filter_eq_empty_iff]
        intro I hi he'
        have := hs I hi
        have hle := card_le_card he'
        simp only [card_empty] at hle
        omega
      unfold Good
      rw [hm,hem,card_empty,pow_zero,div_one,div_one,mul_one]
      exact ⟨he.ge,le_rfl,zero_le_one,by simpa only [hem] using hmono⟩
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr h
    have hb := erase_ssubset hx
    have h1 := ih _ hb
    have hy := ih ((A.erase x) \ (F.filter (fun I => x ∈ I)).biUnion id)
      (Finset.ssubset_of_subset_of_ssubset sdiff_subset hb)
    have ha := step hs hz hu he recW (notMem_erase x A) h1 hy
    dsimp only at ha
    rw [insert_erase hx] at ha
    refine ⟨ha.1,ha.2.1,?_,hmono⟩
    have hlt : z ≤ u^(edges F A) :=
      hz'.trans (pow_le_pow_of_le_one hu.le hu1 (card_filter_le _ _))
    have hh := (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hlt)).trans ha.1
    exact nonneg_of_mul_nonneg_left (by
      rw [div_eq_mul_inv] at hh
      exact nonneg_of_mul_nonneg_right hh hu) (by positivity)

end ColoringTwo

open Finset

theorem coloring_profile_edge_positive {q : ℕ} {F : Finset (Finset (Fin q))}
    (hs : ∀ I ∈ F, I.card=2) {z : ℝ} (hz : 0 < z) (hz1 : z < 1)
    (hz' : z ≤ (1-z)^F.card)
    {W : Finset (Fin q) → ℝ} (hem : W ∅=1)
    (recW : ∀ (A : Finset (Fin q)) (x : Fin q), x ∉ A →
        W (insert x A) = W A - z * W (A \ (F.filter (fun I => x ∈ I)).biUnion id))
    (h : ∃ x : Fin q, 2 ≤ (F.filter (fun I => x ∈ I)).card ∧
        (F.filter (fun I => x ∈ I)).card < F.card) :
    0 < W univ := by
  obtain ⟨x,hx,hx'⟩ := h
  have hu := sub_pos.mpr hz1
  have hall := ColoringTwo.all_good hs hz hu rfl hz' hem recW
  let B := univ.erase x
  have hb : x ∉ B := notMem_erase _ _
  have hc : insert x B=univ := insert_erase (mem_univ x)
  have ha := (ColoringTwo.step hs hz hu rfl recW hb (hall B) (hall _)).2.2
  have h1 : ColoringTwo.edges F univ=F.card := by simp [ColoringTwo.edges]
  have h2 : ColoringTwo.edges F B+(F.filter (fun I => x ∈ I)).card=F.card := by
    have hfil : F.filter (fun I => I ⊆ B) = F.filter (fun I => x ∉ I) := by
      ext I
      simp [B,subset_erase]
    unfold ColoringTwo.edges
    rw [hfil,add_comm]
    exact card_filter_add_card_filter_not (fun I => x ∈ I)
  rw [hc,h1] at ha
  have hpos := (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hz')).trans_lt
    (ha (by omega) (by omega))
  have hv := pos_of_mul_pos_right hpos hu.le
  rw [div_eq_mul_inv] at hv
  exact pos_of_mul_pos_left hv (by positivity)

set_option maxHeartbeats 3000000

theorem coloring_profile_uniform_sunflower_optimal_edge
    (t c : ℕ) (ht : 2 ≤ t) (hc : 2 ≤ c)
    (h2 : c = 2) :
    ∃ ρ : ℝ, 0 < ρ ∧ (c : ℝ) * ρ < 1 ∧
      (∀ x : ℕ, x < c → (x : ℝ) * ρ ≤ (1 - ((c : ℝ) - x) * ρ) ^ t) ∧
      (∃ x : ℕ, x < c ∧ (x : ℝ) * ρ = (1 - ((c : ℝ) - x) * ρ) ^ t) ∧
      ∀ (q : ℕ) (F : Finset (Finset (Fin q))), F.card = t →
        (∀ I ∈ F, I.card = c) → F.biUnion id = Finset.univ →
        let G := coloring_profile_covered_graph F
        letI : DecidableRel G.Adj := Classical.decRel _
        let P := graph_indep_poly G
        (∀ z : ℝ, 0 ≤ z → z < ρ → 0 < P.eval (-z)) ∧
        (P.eval (-ρ) = 0 ↔ ∃ K : Finset (Fin q), IsSunflower F K ∧ K.card < c ∧
          (K.card : ℝ) * ρ = (1 - ((c : ℝ) - K.card) * ρ) ^ t) := by
  obtain ⟨ρ,hρ,hcρ,hcore,heq⟩ := coloring_profile_integer_radius t c (by omega) hc
  refine ⟨ρ,hρ,hcρ,hcore,heq,?_⟩
  intro q F hcard hs hcov G P
  classical
  have hzero (z : ℝ) (hz : 0 < z) (hcz : (c : ℝ)*z < 1)
      (h : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1 - ((c : ℝ)-x)*z)^t)
      {W : Finset (Fin q) → ℝ} (hem : W ∅ = 1)
      (recW : ∀ (A : Finset (Fin q)) (x : Fin q), x ∉ A →
        W (insert x A) = W A - z * W (A \ (F.filter (fun I => x ∈ I)).biUnion id))
      (hbad : W Finset.univ ≤ 0) :
      ∃ K : Finset (Fin q), IsSunflower F K ∧ K.card < c ∧
          (K.card : ℝ) * z = (1 - ((c : ℝ) - K.card) * z) ^ t := by
    have hn : ¬∃ x : Fin q, 2 ≤ (F.filter (fun I => x ∈ I)).card ∧
        (F.filter (fun I => x ∈ I)).card < t := by
      intro hx
      subst c
      apply hbad.not_gt
      have h1 := h 1 (by decide)
      norm_num at hcz h1
      exact coloring_profile_edge_positive hs hz (by linarith) (by rw [hcard]; exact h1) hem recW
        (by rw [hcard]; exact hx)
    obtain ⟨K,hK,hle⟩ := coloring_profile_all_common_or_private ht hs hcard hn
    rw [ColoringLong.of_sun hs hcard hcov hem recW K hK] at hbad
    exact ⟨K,hK,hle,le_antisymm (h _ hle) (sub_nonpos.mp hbad)⟩
  constructor
  · intro z hz hlt
    rcases hz.eq_or_lt with he|hz
    · subst z
      obtain ⟨W,hw,hem,recW⟩ := coloring_profile_indep_recurrence F 0
      have hall (A : Finset (Fin q)) : W A = 1 := by
        induction A using Finset.induction_on with
        | empty => exact hem
        | @insert x T hx ih => rw [recW T x hx,ih,zero_mul,sub_zero]
      change 0 < (graph_indep_poly (coloring_profile_covered_graph F)).eval (-0)
      rw [← hw,hall]
      norm_num
    have hsmall (x : ℕ) (hx : x < c) :
        (x : ℝ)*z < (1 - ((c : ℝ)-x)*z)^t := by
      have hx' : (x : ℝ) < c := by exact_mod_cast hx
      have hpos : 0 ≤ 1-((c : ℝ)-x)*ρ := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) x) hρ.le]
      exact ((mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg (α := ℝ) x)).trans
        (hcore x hx)).trans_lt (pow_lt_pow_left₀
          (sub_lt_sub_left (mul_lt_mul_of_pos_left hlt (sub_pos.mpr hx')) _) hpos (by omega))
    have hcz := (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg (α := ℝ) c)).trans_lt hcρ
    obtain ⟨W,hw,hem,recW⟩ := coloring_profile_indep_recurrence F z
    change 0 < (graph_indep_poly (coloring_profile_covered_graph F)).eval (-z)
    rw [← hw]
    by_contra! hbad
    obtain ⟨K,_,hK,he⟩ := hzero z hz hcz (fun x hx => (hsmall x hx).le) hem recW hbad
    exact (hsmall _ hK).ne he
  · obtain ⟨W,hw,hem,recW⟩ := coloring_profile_indep_recurrence F ρ
    change (graph_indep_poly (coloring_profile_covered_graph F)).eval (-ρ) = 0 ↔ _
    rw [← hw]
    refine ⟨fun h => hzero ρ hρ hcρ hcore hem recW h.le,?_⟩
    rintro ⟨K,hK,_,he⟩
    rw [ColoringLong.of_sun hs hcard hcov hem recW K hK, ← he, sub_self]
