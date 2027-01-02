import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamExtremalReplacement
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamPeelColors
import AFTD.Kb.Tcs.UlamPolynomialAnticode
import AFTD.Kb.Tcs.UlamFoldPair
import AFTD.Kb.Tcs.UlamSupportProjection

/-!
# ulam_translated_replacement

Topic: combinatorics   Node: 08bc0c5c8fcd

Provenance: helper lemma. IN-4082, OP-4544. arXiv:2403.02276 Conjecture 1, arXiv:2612.40620 Section 6. Extremal-generator approach using ulam_uniform_order_gap and ulam_extremal_replacement. See state/campaigns/ulam_anticode_conjecture/slices-4082.md. Experiment 104719.

Let J be an anticode of greatest size on n labels with Ulam diameter at most n−t, using truncated subtraction. Let P be another anticode with this bound and G disjoint from P. Suppose every pair across P and G shares a subsequence of length at least n−(n−t). Then |P| n! + |J| |G| ≤ |J| n!.
-/

open Finset UBound UChoice UGapSpin
set_option maxHeartbeats 1400000
namespace UShadow
variable {n t m : ℕ}

def ClosedOn (C : Pool n) (P : Fam n) : Prop :=
  ∀ a ∈ P, ∀ b, Same b a C → b ∈ P

def Largest (t : ℕ) (J : Fam n) : Prop :=
  Anti J (n-t) ∧ ∀ I : Fam n, Anti I (n-t) → I.card ≤ J.card

def Flat (m : ℕ) (F J : Fam n) : Prop :=
  ∀ C : Pool n, C.card ≤ m → ∀ P : Fam n, ClosedOn C P →
    (F ∩ P).card * n.factorial ≤ J.card * P.card

lemma all_count (n) : (univ : Fam n).card = n.factorial := by
  simp only [card_univ, Word, Fintype.card_perm, Fintype.card_fin]

lemma cap_all (P : Fam n) : P.card ≤ n.factorial :=
  (card_le_card (subset_univ _)).trans_eq (all_count _)

lemma has_largest (t n : ℕ) : ∃ J : Fam n, Largest t J := by
  classical
  let U := (univ : Fam n).powerset.filter fun J => Anti J (n-t)
  have inside (I : Fam n) (a : Anti I (n-t)) : I ∈ U :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),a⟩
  obtain ⟨J,hJ,high⟩ := U.exists_max_image card ⟨∅,inside ∅ (by simp [Anti])⟩
  exact ⟨J,(mem_filter.mp hJ).2,fun I hi => high _ (inside I hi)⟩

lemma meet_iff {a b : Word n} :
    UPeel.meet a b univ t ↔ t ≤ ulam_lcs n a b := by
  constructor
  · rintro ⟨S,_,sz,h⟩
    exact sz.trans (Finset.le_sup (f:=card) (mem_filter.mpr ⟨mem_univ _,h⟩))
  intro h
  obtain ⟨D,_,sz,co⟩ := deletion a b univ
  have cap : ulam_lcs n a b ≤ n := by
    unfold ulam_lcs
    exact Finset.sup_le fun S _ => by simpa using card_le_univ S
  rw [dist_univ] at sz
  refine ⟨_,sdiff_subset,?_,co⟩
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega

lemma reverse_small (a : Word n) (ht : 2 ≤ t) :
    ulam_lcs n a (Fin.revPerm.trans a) < t := by
  by_contra! high
  obtain ⟨S,_,sc,co⟩ := meet_iff.mpr high
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < S.card by omega)
  have bad (x) (hx : x ∈ S) (y) (hy : y ∈ S) (lt : pos a x < pos a y) : False := by
    have e := (co x hx y hy).mp lt
    change (a.symm x).rev < (a.symm y).rev at e
    exact lt_asymm lt (Fin.rev_lt_rev.mp e)
  rcases lt_trichotomy (pos a i) (pos a j) with l|e|l
  · exact bad _ hi _ hj l
  · exact ne (a.symm.injective (Fin.ext e))
  exact bad _ hj _ hi l

lemma relabel {J : Fam n} (a : Anti J (n-t)) (σ : Word n) :
    Anti (J.image fun b => b.trans σ) (n-t) := by
  intro u hu v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  obtain ⟨S,_,sz,co⟩ := meet_iff.mpr (a x hx y hy)
  refine meet_iff.mp ⟨S.image σ,subset_univ _,by rwa [card_image_of_injective _ σ.injective],?_⟩
  intro i hi j hj
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hi
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
  simpa only [pos,Equiv.symm_trans_apply,Equiv.symm_apply_apply] using co c hc d hd

lemma half (ht : 2 ≤ t) (tn : t ≤ n) {J : Fam n} (ha : Anti J (n-t)) :
    2 * J.card ≤ n.factorial := by
  classical
  let r : Word n → Word n := fun a => Fin.revPerm.trans a
  have inj : Function.Injective r := by
    intro a b e
    apply Equiv.ext
    intro x
    obtain ⟨i,rfl⟩ := Fin.revPerm.surjective x
    exact DFunLike.congr_fun e i
  have d : Disjoint J (J.image r) := by
    refine disjoint_left.mpr ?_
    intro w hw h
    obtain ⟨a,ha',rfl⟩ := mem_image.mp h
    have := ha _ ha' _ hw
    have l := reverse_small a ht
    unfold r at *
    omega
  have b := cap_all (J ∪ J.image r)
  rw [card_union_of_disjoint d,card_image_of_injective _ inj,← two_mul] at b
  exact b

lemma lower (tn : t ≤ n) {J : Fam n} (hj : Largest t J) :
    n.factorial ≤ t.factorial * J.card := by
  obtain ⟨D,_,sz⟩ := exists_subset_card_eq (show n-t ≤ (univ : Pool n).card by simp)
  have h := hj.2 _ (anti_cylinder 1 D sz)
  rw [card_cylinder,sz] at h
  exact (UFold.factor tn).symm.le.trans (Nat.mul_le_mul_left _ h)

lemma average (J G : Fam n) :
    ∑ σ : Word n, (J.filter fun w => w.trans σ ∈ G).card = J.card * G.card := by
  classical
  simp_rw [card_filter]
  rw [sum_comm]
  have one (w : Word n) : (∑ σ : Word n, if w.trans σ ∈ G then 1 else 0) = G.card := by
    calc
      _ = ∑ b : Word n, if b ∈ G then 1 else 0 := by
        exact Fintype.sum_equiv (Equiv.mulRight w) _ _ fun x => rfl
      _ = _ := by simp
  rw [sum_congr rfl (fun w _ => one w),sum_const,smul_eq_mul]

end UShadow
open UShadow

theorem ulam_translated_replacement {n t : ℕ} (J P G : Fam n)
    (mx : Largest t J) (d : Disjoint P G) (good : Anti P (n-t))
    (cross : ∀ p ∈ P, ∀ g ∈ G, n - (n-t) ≤ ulam_lcs n p g) :
    P.card * n.factorial + J.card * G.card ≤ J.card * n.factorial := by
  classical
  have bound (σ : Word n) :
      P.card + (J.filter fun w => w.trans σ ∈ G).card ≤ J.card := by
    let I := J.filter fun w => w.trans σ ∈ G
    let K := I.image fun w => w.trans σ
    have kg : K ⊆ G := by
      intro x hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hb).2
    have ak : Anti K (n-t) := UShadow.relabel
      (fun a ha b hb => mx.1 _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1) σ
    have union : Anti (P ∪ K) (n-t) := by
      intro a ha b hb
      rcases mem_union.mp ha with ap|ak'
      · rcases mem_union.mp hb with bp|bk
        · exact good _ ap _ bp
        exact cross _ ap _ (kg bk)
      rcases mem_union.mp hb with bp|bk
      · obtain ⟨S,hS,sz,co⟩ := meet_iff.mpr (cross _ bp _ (kg ak'))
        exact meet_iff.mp ⟨S,hS,sz,co.symm⟩
      exact ak _ ak' _ bk
    have inj : Function.Injective (fun w : Word n => w.trans σ) := by
      intro a b h
      apply Equiv.ext
      intro i
      exact σ.injective (DFunLike.congr_fun h i)
    have h := mx.2 _ union
    rw [card_union_of_disjoint (Disjoint.mono_right kg d)] at h
    unfold K at h
    rw [card_image_of_injective _ inj] at h
    exact h
  have res := sum_le_sum (s:=univ) fun σ _ => bound σ
  rw [sum_add_distrib,average,sum_const,sum_const,all_count,smul_eq_mul,smul_eq_mul,
    mul_comm n.factorial P.card,mul_comm n.factorial J.card] at res
  exact res
