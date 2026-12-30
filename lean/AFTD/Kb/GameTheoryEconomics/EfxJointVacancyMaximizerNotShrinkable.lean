import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxThreeWitnessCompletionFailure
import AFTD.Kb.GameTheoryEconomics.EfxJointVacancyComm
import AFTD.Kb.GameTheoryEconomics.EfxJointVacancy
import AFTD.Kb.GameTheoryEconomics.EfxSeated
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_joint_vacancy_maximizer_not_shrinkable

Topic: fair_division   Node: 6426515ead7c

Provenance: original. Related work: OP-7, conditions stage. Compare arXiv:2612.45371 Theorem 9(i) for three agents and Proposition 6(i) for two seated helpers. The construction adapts arXiv:2002.05119, Table 3, and the two additional goods of the earlier AFTD four-agent campaign. Only the lower-dimensional assertions are in the former paper.

There is an instance on five agents and ten goods with positive additive values and distinct subset sums in each row, two bundles A and B of two goods each, and a good g in A. Three of the four helpers other than agent 4 can be seated in a complete partition leaving A and B free. Seat eligibility means that each seated agent weakly prefers her bundle to each other bundle after any single deletion. Agent 4 strictly prefers A to A without g and A without g to B. Every jointly vacant pair P,Q with the smaller value to agent 4 at least the value of B is A,B in one order or the other. A without g and B are not jointly vacant, even allowing a different choice of three helpers.
-/

set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
namespace EfxPeak
open Finset
abbrev Bag := Finset (Fin 10)
def A : Bag := {6,9}
def B : Bag := {7,8}
def seed : Fin 10 → Fin 5 := ![1,0,0,0,1,2,4,3,3,4]
def base (i : Fin 5) (g : Fin 10) : ℕ :=
  if hi : i.val < 4 then
    if hg : g.val < 9 then EfxGate.v ⟨i.val,hi⟩ ⟨g.val,hg⟩ else 0
  else ![1,1,1,1,1,1,1,8,8,20] g
def amt (i : Fin 5) (S : Bag) : ℕ := ∑ g ∈ S, base i g
def w (i : Fin 5) (g : Fin 10) : ℕ := 1024 * base i g + 2^g.val
def t (i : Fin 5) (S : Bag) : ℕ := ∑ g ∈ S, w i g
noncomputable def u (i : Fin 5) (g : Fin 10) : ℝ := w i g
lemma val (i : Fin 5) (S : Bag) : additive_valuation (u i) S = (t i S : ℝ) := by
  simp [additive_valuation,u,t]

def code (S : Bag) : ℕ := ∑ g ∈ S, (2:ℕ)^g.val
lemma form (i : Fin 5) (S : Bag) : t i S = 1024 * amt i S + code S := by
  simp only [t,w,amt,code,sum_add_distrib,mul_sum]
lemma bound (S : Bag) : code S < 1024 :=
  lt_of_le_of_lt (show code S ≤ code univ from sum_le_sum_of_subset (subset_univ S)) (by decide)
lemma lower (i : Fin 5) {S T : Bag}
    (h : additive_valuation (u i) S ≤ additive_valuation (u i) T) : amt i S ≤ amt i T := by
  rw [val, val] at h
  have h' : t i S ≤ t i T := by exact_mod_cast h
  rw [form, form] at h'
  have := bound T
  omega
lemma inj (i : Fin 5) : Function.Injective (additive_valuation (u i)) := by
  intro S T h
  rw [val, val] at h
  have h' : t i S = t i T := by exact_mod_cast h
  rw [form, form] at h'
  have he : code S = code T := by have := bound S; have := bound T; omega
  apply Finset.image_injective (show Function.Injective (fun x : Fin 10 => x.val) from Fin.val_injective)
  apply Finset.geomSum_injective (n := 2) (by norm_num)
  change (∑ g ∈ S.image Fin.val, (2:ℕ)^g) = ∑ g ∈ T.image Fin.val, (2:ℕ)^g
  rw [sum_image (fun _ _ _ _ h => Fin.ext h),sum_image (fun _ _ _ _ h => Fin.ext h)]
  exact he

def small (S : Bag) : Finset (Fin 9) := univ.filter fun g => g.castSucc ∈ S
lemma smem (g : Fin 9) (S : Bag) : g ∈ small S ↔ g.castSucc ∈ S := by simp [small]
lemma erase (S : Bag) (g : Fin 9) : small (S.erase g.castSucc) = (small S).erase g := by
  ext k
  simp [smem]
lemma restrict (i : Fin 4) (S : Bag) : amt i.castSucc S = EfxGate.a i (small S) := by
  have hv : ∀ j : Fin 4, ∀ g : Fin 9, base j.castSucc g.castSucc = EfxGate.v j g := by decide
  have h0 : ∀ j : Fin 4, base j.castSucc (Fin.last 9) = 0 := by decide
  unfold amt
  have he : S = univ.filter (fun g => g ∈ S) := by ext; simp
  conv_lhs => rw [he,sum_filter,Fin.sum_univ_castSucc]
  simp only [EfxGate.a,small,sum_filter,hv,h0,ite_self,add_zero]
lemma lock (S : Bag) (h9 : 9 ∉ S)
    (hs : additive_valuation (u 4) B ≤ additive_valuation (u 4) S) : 7 ∈ S ∧ 8 ∈ S := by
  have ha : amt 4 S = amt 3 S := by
    have he : ∀ g : Fin 10, g ≠ 9 → base 4 g = base 3 g := by decide
    exact sum_congr rfl fun g hg => he g (by rintro rfl;exact h9 hg)
  have h := lower 4 hs
  rw [ha,show (3 : Fin 5) = (3 : Fin 4).castSucc from rfl,restrict] at h
  obtain ⟨h7,h8⟩ := EfxGate.force h
  exact ⟨(smem 7 S).mp h7,(smem 8 S).mp h8⟩

lemma initial : efx_joint_vacancy u 4 A B := by
  refine ⟨seed,3,by decide,by decide,by decide,?_⟩
  have hx : ∀ i : Fin 5, i ≠ 4 → i ≠ 3 → ∀ j, i ≠ j → ∀ g ∈ bundle_of seed j,
      t i ((bundle_of seed j).erase g) ≤ t i (bundle_of seed i) := by decide
  intro i hi hi' j hij g hg
  rw [val,val]
  exact_mod_cast hx i hi hi' j hij g hg

lemma own (σ : Fin 10 → Fin 5) (i : Fin 5) (g : Fin 10) :
    g ∈ bundle_of σ i ↔ σ g = i := by simp [bundle_of]

lemma ordered (P Q : Bag) (h : efx_joint_vacancy u 4 P Q) (h9 : 9 ∉ Q)
    (hp : additive_valuation (u 4) B ≤ additive_valuation (u 4) P)
    (hq : additive_valuation (u 4) B ≤ additive_valuation (u 4) Q) : P = A ∧ Q = B := by
  obtain ⟨σ,b,hb,rfl,rfl,seats⟩ := h
  obtain ⟨h7,h8⟩ := lock _ h9 hq
  have hz : 9 ∈ bundle_of σ 4 := by
    by_contra hn
    exact hb (((own σ b 7).mp h7).symm.trans ((own σ 4 7).mp (lock _ hn hp).1))
  have hb3 : b = 3 := by
    by_contra hn
    have low := lower 3 (seats 3 (by decide) (Ne.symm hn) b (Ne.symm hn) 8 h8)
    have l : 8 ≤ amt 3 ((bundle_of σ b).erase 8) := by
      apply le_trans (show 8 ≤ amt 3 {7} from by decide)
      apply sum_le_sum_of_subset
      simp [h7]
    have up : amt 3 (bundle_of σ 3) ≤ 7 := by
      apply le_trans _ (show amt 3 (univ \ {7,8}) ≤ 7 from by decide)
      apply sum_le_sum_of_subset
      intro g hg
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl)
      · exact hn (((own σ b 7).mp h7).symm.trans ((own σ 3 7).mp hg))
      · exact hn (((own σ b 8).mp h8).symm.trans ((own σ 3 8).mp hg))
    exact (by decide : ¬ 8 ≤ 7) (l.trans (low.trans up))
  subst b
  let Y : EfxGate.Slots := fun i => small (bundle_of σ i.castSucc)
  have out : EfxGate.Out Y := by
    intro i j hij g hi hj
    have f := (own _ _ _).mp ((smem _ _).mp hi)
    have f' := (own _ _ _).mp ((smem _ _).mp hj)
    exact hij (Fin.castSucc_injective _ (f.symm.trans f'))
  have sat (i : Fin 4) (hi : i.castSucc ≠ (4 : Fin 5)) (hi' : i.castSucc ≠ (3 : Fin 5)) :
      EfxGate.Sat Y i := by
    intro j hij g hg
    have q := lower i.castSucc (seats i.castSucc hi hi' j.castSucc
      (fun h => hij (Fin.castSucc_injective _ h)) g.castSucc ((smem _ _).mp hg))
    rw [restrict,restrict,erase] at q
    exact q
  have eq := EfxGate.rigid Y out ((smem 7 _).mpr h7) ((smem 8 _).mpr h8)
    (sat 0 (by decide) (by decide)) (sat 1 (by decide) (by decide))
    (sat 2 (by decide) (by decide))
  have core (g : Fin 9) : σ g.castSucc = 4 ↔ g = 6 := by
    have tst : ∀ k : Fin 9, (∀ i, k ∉ EfxGate.Y0 i) ↔ k = 6 := by decide
    rw [← tst g,← eq]
    have char : ∀ j : Fin 5, j = 4 ↔ ∀ i : Fin 4, j ≠ i.castSucc := by decide
    rw [char]
    exact forall_congr' (fun i => not_congr ((smem g (bundle_of σ i.castSucc)).trans (own _ _ _)).symm)
  have core3 (g : Fin 9) : σ g.castSucc = 3 ↔ g = 7 ∨ g = 8 := by
    have f : g ∈ Y 3 ↔ g = 7 ∨ g = 8 := by
      rw [eq]
      exact (by decide : ∀ k, k ∈ EfxGate.Y0 3 ↔ k = 7 ∨ k = 8) g
    rw [show Y 3 = small (bundle_of σ 3) from rfl,smem,own] at f
    exact f
  constructor
  · ext g
    refine Fin.lastCases ?_ (fun k => ?_) g
    · exact iff_of_true hz (by decide)
    rw [own,core]
    exact (by decide : ∀ k : Fin 9, k = 6 ↔ k.castSucc ∈ A) k
  · ext g
    refine Fin.lastCases ?_ (fun k => ?_) g
    · exact iff_of_false h9 (by decide)
    rw [own,core3]
    exact (by decide : ∀ k : Fin 9, k = 7 ∨ k = 8 ↔ k.castSucc ∈ B) k
end EfxPeak

theorem efx_joint_vacancy_maximizer_not_shrinkable :
    ∃ (u : Fin 5 → Fin 10 → ℝ) (A B : Finset (Fin 10)) (g : Fin 10),
      (∀ i x, 0 < u i x) ∧ (∀ i, Function.Injective (additive_valuation (u i))) ∧
      A.card = 2 ∧ B.card = 2 ∧ g ∈ A ∧ efx_joint_vacancy u 4 A B ∧
      additive_valuation (u 4) B < additive_valuation (u 4) (A.erase g) ∧
      additive_valuation (u 4) (A.erase g) < additive_valuation (u 4) A ∧
      (∀ P Q, efx_joint_vacancy u 4 P Q →
        additive_valuation (u 4) B ≤ min (additive_valuation (u 4) P) (additive_valuation (u 4) Q) →
          (P = A ∧ Q = B) ∨ (P = B ∧ Q = A)) ∧
      ¬ efx_joint_vacancy u 4 (A.erase g) B := by
  refine ⟨EfxPeak.u,EfxPeak.A,EfxPeak.B,6,?_,EfxPeak.inj,by decide,by decide,by decide,
    EfxPeak.initial,?_,?_,?_,?_⟩
  · intro i g
    unfold EfxPeak.u
    exact_mod_cast (by decide : ∀ i g, 0 < EfxPeak.w i g) i g
  · rw [EfxPeak.val,EfxPeak.val,Nat.cast_lt]
    decide
  · rw [EfxPeak.val,EfxPeak.val,Nat.cast_lt]
    decide
  · intro P Q h hk
    obtain ⟨hp,hq⟩ := le_min_iff.mp hk
    by_cases e : 9 ∈ Q
    · have hn : 9 ∉ P := by
        obtain ⟨σ,b,hb,rfl,rfl,_⟩ := h
        exact fun hh => hb (((EfxPeak.own _ _ _).mp e).symm.trans ((EfxPeak.own _ _ _).mp hh))
      exact Or.inr (EfxPeak.ordered Q P (efx_joint_vacancy_comm _ _ h) hn hq hp).symm
    exact Or.inl (EfxPeak.ordered P Q h e hp hq)
  · intro h
    have eq := EfxPeak.ordered _ _ h (by decide) (by
      rw [EfxPeak.val,EfxPeak.val,Nat.cast_le]; decide) le_rfl
    exact (by decide : EfxPeak.A.erase 6 ≠ EfxPeak.A) eq.1
