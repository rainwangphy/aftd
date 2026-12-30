import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NecklaceOneContinuousScore
import AFTD.Kb.GameTheoryEconomics.FairEf1NecklaceOfConvexScore
import AFTD.Kb.GameTheoryEconomics.FairEf1NecklaceQuestionSix
import AFTD.Kb.GameTheoryEconomics.OpenNecklaceCuts
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsFairNecklaceSplitting
import AFTD.Kb.GameTheoryEconomics.IsEf1NecklaceSplitting

/-!
# fair_ef1_necklace_color_spread

Topic: fair_division   Node: bef791a46b23

Provenance: original. Related work: OP-3243, arXiv:2612.09956 Conjecture 1.2 under a bound on the combined within-color spreads. Uses the arbitrary-recipient scalar theorem and the matching argument for a single color.

On an open necklace with n ordered beads in k colors let t be at least two, with all color counts divisible by t. Give the beads a common nonnegative real valuation. Suppose each color c has a nonnegative bound D(c) on every ordered difference of values between two beads of that color. Assume there is a bead a such that every bead of its color has value at least the sum of D(c) over all other colors. Then there is an assignment to t recipients with at most (t−1)(k+1) adjacent transitions, with equal counts of every color across the recipients and with EF1. For every ordered pair i,j the value in row i is at least that in row j after removing at most one bead from row j.
-/

set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace NeckSpread
open Finset
variable {n t m : ℕ}

def own (A : Finset (Fin n)) (σ : Fin n → Fin t) (i : Fin t) :=
  A.filter (fun b => σ b = i)

lemma local_score (ht : 0 < t) (A : Finset (Fin n)) (ha : A.card = t*m) (v : Fin n → ℝ)
    (D : ℝ) (hd : 0 ≤ D) (hw : ∀ a ∈ A, ∀ b ∈ A, v a - v b ≤ D) :
    ∃ f : (Fin n → ℝ) → ℝ, Continuous f ∧
    ∀ x : Fin t → Fin n → ℝ, (∀ i j, 0 ≤ x i j) →
      (∀ i, ∑ b ∈ A, x i b = m) → (∀ b, ∑ i, x i b = 1) →
      ∃ σ : Fin n → Fin t, (∀ b ∈ A, 0 < x (σ b) b) ∧
        ∀ i, (own A σ i).card = m ∧
          f (x i) ≤ ∑ b ∈ own A σ i, v b ∧
          (∑ b ∈ own A σ i, v b) ≤ f (x i) + D ∧
          (A.Nonempty → ∃ a ∈ own A σ i, ∀ L : ℝ, (∀ z ∈ A, L ≤ v z) →
            (∑ b ∈ own A σ i, v b) - v a ≤ f (x i) - L) := by
  classical
  by_cases e : A.Nonempty
  · obtain ⟨z,hz,low⟩ := exists_min_image A v e
    have hm : 0 < m := Nat.pos_of_mul_pos_left (ha ▸ card_pos.mpr e : 0 < t*m)
    let N := Fintype.card ↥A
    let p : Fin N ≃ ↥A := (Fintype.equivFin ↥A).symm
    let g : Fin N → Fin n := fun r => (p r).val
    have inj : Function.Injective g := fun _ _ e => p.injective (Subtype.ext e)
    have cover : univ.image g = A := by
      ext b
      constructor
      · intro hb
        obtain ⟨r, _, rfl⟩ := mem_image.mp hb
        exact (p r).property
      · intro hb
        exact mem_image.mpr ⟨p.symm ⟨b, hb⟩, mem_univ _, by simp [g]⟩
    let w := fun i => v (g i) - v z
    obtain ⟨ε,he,F,cF,hF⟩ := necklace_continuous_rounding
      (show N = t*m by simpa [N] using ha) hm w
      (fun r => sub_nonneg.mpr (low _ (p r).property))
    let f : (Fin n → ℝ) → ℝ := fun y => F (fun j => y (g j)) + m * v z
    refine ⟨f,by unfold f; fun_prop,?_⟩
    intro x hx hr hc
    have mass (i : Fin t) : ∑ r, x i (g r) = m := by
      have h := hr i
      rwa [← cover,sum_image inj.injOn] at h
    obtain ⟨τ,s,u⟩ := hF (fun i r => x i (g r)) (fun i r => hx i _) mass (fun r => hc _)
    let σ (b : Fin n) := if h : b ∈ A then τ (p.symm ⟨b,h⟩) else ⟨0,ht⟩
    have onG (r : Fin N) : σ (g r) = τ r := by simp [σ, g, (p r).property]
    have eq (i : Fin t) : own A σ i = (bundle_of τ i).image g := by
      unfold own
      rw [← cover, filter_image]
      simp only [onG,bundle_of]
    refine ⟨σ,?_,?_⟩
    · intro b hb
      obtain ⟨r,_,rfl⟩ := mem_image.mp (show b ∈ univ.image g by rwa [cover])
      rw [onG]
      exact he.trans (s r)
    intro i
    obtain ⟨cnt,lb,a,hb,ub⟩ := u i
    rw [sum_erase_eq_sub hb] at ub
    have cost : ∑ b ∈ own A σ i, v b = (∑ b ∈ bundle_of τ i, w b) + m * v z := by
      rw [eq,sum_image inj.injOn]
      simp [w,sum_sub_distrib,cnt]
    have big := hw (g a) (p a).property z hz
    unfold w at ub lb cost
    unfold f
    refine ⟨by rw [eq,card_image_of_injective _ inj,cnt],?_,?_,?_⟩
    · rw [cost]; linarith
    · linarith
    · intro _
      refine ⟨g a,by rw [eq]; exact mem_image_of_mem _ hb,?_⟩
      intro L hL
      linarith [hL z hz]
  · have ae := not_nonempty_iff_eq_empty.mp e
    have mz : m = 0 := (Nat.mul_eq_zero.mp (ha.symm.trans (by simp [ae]))).resolve_left ht.ne'
    exact ⟨fun _ => 0,continuous_const,fun _ _ _ _ => ⟨fun _ => ⟨0,ht⟩, by simp [ae],
      fun i => by simp [own,ae,mz,hd]⟩⟩

end NeckSpread

open NeckSpread Finset in
theorem fair_ef1_necklace_color_spread {n t k : ℕ} (ht : 2 ≤ t)
    (color : Fin n → Fin k) (v : Fin n → ℝ) (hv : ∀ b, 0 ≤ v b)
    (hc : ∀ c, t ∣ (univ.filter (fun b => color b = c)).card)
    (D : Fin k → ℝ) (hd : ∀ c, 0 ≤ D c)
    (width : ∀ a b, color a = color b → v a - v b ≤ D (color a))
    (a : Fin n) (base : ∀ b, color b = color a → ∑ c ∈ univ.erase (color a), D c ≤ v b) :
    ∃ σ : Fin n → Fin t, open_necklace_cuts σ ≤ (t-1)*(k+1) ∧
      is_fair_necklace_splitting color σ ∧ is_ef1_necklace_splitting v σ := by
  let A (c : Fin k) := univ.filter fun b => color b = c
  choose q hq using hc
  have hw (c) (b) (hb : b ∈ A c) (d) (he : d ∈ A c) : v b - v d ≤ D c := by
    have e := (mem_filter.mp hb).2
    simpa [e] using width b d (e.trans (mem_filter.mp he).2.symm)
  have pt : 0 < t := by omega
  choose f cf round using fun c => local_score pt (A c) (hq c) v (D c) (hd c) (hw c)
  let w := fun c b => if color b = c then (1:ℝ) else 0
  let F := fun y => ∑ c, f c y
  have cont : Continuous F := continuous_finsetSum _ fun i _ => cf i
  obtain ⟨x,hx,col,eq,score,cuts⟩ := necklace_one_continuous_score pt w F cont
  have masses := NeckAnswers.quotas pt A q hq x col (by simpa [w,ite_mul,A,sum_filter] using eq)
  choose τ hs val using fun c => round c x hx (fun i => masses i c) col
  let σ b := τ (color b) b
  have own_eq (c i) : (bundle_of σ i).filter (fun b => color b = c) = own (A c) (τ c) i := by
    ext b
    by_cases h : color b = c <;> simp [bundle_of,own,A,σ,h]
  refine ⟨σ,cuts σ (fun b => hs (color b) b (by simp [A])),?_,?_⟩
  · intro i j c
    rw [own_eq,own_eq,(val c i).1,(val c j).1]
  let V (i : Fin t) (c : Fin k) := ∑ b ∈ own (A c) (τ c) i, v b
  have cost (i) : (∑ b ∈ bundle_of σ i, v b) = ∑ c, V i c := by
    rw [← sum_fiberwise (bundle_of σ i) color v]
    simp_rw [own_eq]
    rfl
  intro i j
  have low : F (x j) ≤ ∑ c, V i c := by
    rw [score j i]; exact sum_le_sum fun c _ => (val c i).2.1
  let r := color a
  obtain ⟨b,hb,high⟩ := (val r j).2.2.2 ⟨a,by simp [A,r]⟩
  have hj : b ∈ bundle_of σ j :=
    (mem_filter.mp (show b ∈ (bundle_of σ j).filter (fun b => color b = r) by rwa [own_eq])).1
  refine Or.inr ⟨b,hj,?_⟩
  rw [sum_erase_eq_sub hj,cost,cost]
  apply le_trans _ low
  have bnd : V j r - v b ≤ f r (x j) - ∑ c ∈ univ.erase r, D c :=
    high _ fun l h => base l (mem_filter.mp h).2
  have rest : ∑ c ∈ univ.erase r, V j c ≤
      (∑ c ∈ univ.erase r, f c (x j)) + ∑ c ∈ univ.erase r, D c := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun c _ => (val c j).2.2.1
  unfold F
  rw [← add_sum_erase _ (V j) (mem_univ r),
    ← add_sum_erase _ (fun c => f c (x j)) (mem_univ r)]
  linarith
