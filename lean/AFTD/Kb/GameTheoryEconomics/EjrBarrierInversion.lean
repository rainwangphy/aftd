import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrClaimsInversion
import AFTD.Kb.GameTheoryEconomics.EjrRankingBarrierIff
import AFTD.Kb.GameTheoryEconomics.EjrBarrierAlternative
import AFTD.Kb.GameTheoryEconomics.EjrClaimsCompletion

/-!
# ejr_barrier_inversion

Topic: social_choice   Node: 01bec9f115d5

Provenance: helper lemma. IN-3681, OP-22. All-prefix EJR, arXiv:2007.01795 §7.1 Q2. The status and the impossibility with weak Pareto optimality are in arXiv:2612.35194 pp. 2, 13 and 19. The adjacent-size guarantee of arXiv:2302.01989 Proposition 8 leaves compatibility across all deadlines open. Cut and counting arguments for ejr_committee_monotone_chain_exists and ejr_camp_pair_funding.

Suppose a labelled barrier W,T as in ejr_ranking_barrier_iff has no natural multiplicities giving the strict inequality on every jointly compatible subfamily. There is a chain of at least two steps along pairwise compatible neighbours with strictly increasing ratio |W|/|T|. Label size increases on the first step and committee size decreases on the last.
-/

namespace EJRBarrier
open Finset
variable {J : Type} [Fintype J] {m : ℕ}

def cert (W T : J → Ballot m) : Prop :=
  ∃ w : J → ℕ, ∀ F : Finset J, compatible W T F →
    (∑ i ∈ F, w i * (W i).card) < ∑ i, w i * (T i).card

def cost (W T : J → Ballot m) (i : J) : ℚ := (W i).card / ((T i).card : ℚ)

open EJRSchedule
lemma clearCert {W T : J → Ballot m} (cut : blocks W T) {k : ℕ} (x : J → ℕ)
    (excess : k < ∑ i, x i)
    (valid : ∀ F : Finset J, compatible W T F → load (cost W T) F x ≤ k) : cert W T := by
  classical
  obtain ⟨D,hd,w,eq⟩ := clearWeights (fun j => (x j : ℚ) / (T j).card) (fun j => by positivity)
  have tot (i : J) : (w i : ℚ) * (T i).card = (D:ℚ) * x i := by
    have h : 0 < ((T i).card:ℚ) := by exact_mod_cast card_pos.mpr (cut.1 i).1
    rw [eq,mul_assoc,div_mul_cancel₀ _ h.ne']
  have one (i : J) : (w i : ℚ) * (W i).card = (D:ℚ) * (x i * cost W T i) := by
    rw [eq]
    unfold cost
    ring
  refine ⟨w,fun F ok => ?_⟩
  have a := (valid F ok).trans_lt (show (k:ℚ) < ∑ i, (x i : ℚ) by exact_mod_cast excess)
  have b := mul_lt_mul_of_pos_left a (show (0:ℚ) < D by exact_mod_cast hd)
  unfold load at b
  have r : (∑ i ∈ F, (w i : ℚ) * (W i).card) < ∑ i, (w i : ℚ) * (T i).card := by
    simp only [tot,one,← mul_sum]
    exact b
  exact_mod_cast r

lemma noAvoid {W T : J → Ballot m} (cut : blocks W T)
    (U : ℕ → Ballot m) (mono : Monotone U) (avoid : ∀ j, ¬U (W j).card ⊆ W j) :
    ∃ k ≤ m, k < (U k).card := by
  classical
  by_contra! bound
  have later (c : Fin m) : ∃ t, c ∈ U t ∨ m < t := ⟨m+1,Or.inr (Nat.lt_succ_self m)⟩
  let due c := Nat.find (later c)
  let π := Tuple.sort due
  obtain ⟨i,h⟩ := cut.2 π.symm
  let k := (W i).card
  have km : k ≤ m := by simpa [k] using card_le_univ (W i)
  have count : (univ.filter fun j => (due ∘ π) j ≤ k).card ≤ k := by
    apply le_trans _ (bound k km)
    apply le_of_eq
    refine card_equiv π ?_
    intro j
    rw [mem_filter,and_iff_right (mem_univ _)]
    constructor
    · intro ha
      rcases Nat.find_spec (later (π j)) with u|u
      · exact mono ha u
      exact False.elim (u.not_ge (ha.trans km))
    exact fun u => Nat.find_min' (later _) (Or.inl u)
  apply avoid i
  change U k ⊆ W i
  rw [h]
  intro c hc
  have e : (due ∘ π) (π.symm c) ≤ k := by
    rw [Function.comp_apply,Equiv.apply_symm_apply]
    exact Nat.find_min' (later _) (Or.inl hc)
  have p := (Tuple.lt_card_le_iff_apply_le_of_monotone
    (j:=π.symm c) (a:=k) (Tuple.monotone_sort due)).mpr e
  exact mem_filter.mpr ⟨mem_univ _,p.trans_le count⟩

variable [DecidableEq J]
def link (W T : J → Ballot m) (i j : J) : Prop :=
  compatible W T {i,j} ∧ cost W T i < cost W T j

lemma restrict {W T : J → Ballot m} {F : Finset J} (hf : compatible W T F)
    {i j : J} (fi : i ∈ F) (fj : j ∈ F) : compatible W T {i,j} := by
  have s : ({i,j}:Finset J) ⊆ F := insert_subset fi (singleton_subset_iff.mpr fj)
  have a : ({i,j}:Finset J).biUnion T ⊆ F.biUnion T := by
    intro c hc
    obtain ⟨u,hu,t⟩ := mem_biUnion.mp hc
    exact mem_biUnion.mpr ⟨_,s hu,t⟩
  exact fun u hu => (card_le_card (inter_subset_inter a Subset.rfl)).trans_lt (hf u (s hu))

lemma alone {W T : J → Ballot m} (cut : blocks W T) (i : J) : compatible W T {i,i} := by
  intro j hj
  have eq : j = i := by simpa using hj
  subst j
  simp only [insert_eq_of_mem (mem_singleton_self i),singleton_biUnion]
  exact card_lt_card ⟨inter_subset_left,fun s => (cut.1 i).2.2 (s.trans inter_subset_right)⟩


def game (W T : J → Ballot m) (cut : blocks W T) : Claims J m where
  W := W
  T := T
  due j := (W j).card
  rate := cost W T
  limit k := k
  test := compatible W T
  allowed _ hf := hf
  real j := ⟨{j,j},alone cut j,mem_insert_self _ _⟩
  pos j := by
    have p := card_pos.mpr (cut.1 j).1
    have q := p.trans_le (cut.1 j).2.1
    unfold cost
    positivity
  nonneg _ := Nat.cast_nonneg _
  mono _ _ h := Nat.cast_le.mpr h
  fits j := by
    have p := card_pos.mpr (cut.1 j).1
    rw [cost,mul_div_cancel₀ _ (by positivity)]
  time j := by simpa using card_le_univ (W j)
end EJRBarrier

open Finset EJRBarrier

theorem ejr_barrier_inversion {J : Type} [Fintype J] [DecidableEq J] {m : ℕ} (W T : J → Ballot m)
    (cut : blocks W T) (bad : ¬cert W T) :
    ∃ a b i j : J, EJRBarrier.link W T a b ∧ (T a).card < (T b).card ∧
      Relation.ReflTransGen (EJRBarrier.link W T) b i ∧ EJRBarrier.link W T i j ∧
      (W j).card < (W i).card := by
  classical
  let P := EJRBarrier.game W T cut
  have fail : ¬ EJRSchedule.realizes P := by
    rintro ⟨U,x,mu,skip,bill,ok⟩
    obtain ⟨k,_,h⟩ := EJRBarrier.noAvoid cut U mu skip
    have b : (U k).card ≤ ∑ i, x k i := by
      have c := bill k ∅
      rw [sdiff_empty] at c
      apply c.trans
      apply sum_le_sum
      intro i _
      split <;> simp
    exact bad (EJRBarrier.clearCert cut (x k) (h.trans_le b) (fun F hf => ok F hf k))
  have rel {i j : J} (u : EJRSchedule.link P i j) : EJRBarrier.link W T i j := by
    obtain ⟨⟨F,hf,fi,fj⟩,lt⟩ := u
    exact ⟨EJRBarrier.restrict (W:=W) (T:=T) hf fi fj,lt⟩
  obtain ⟨a,b,i,j,l,t,path,r,k⟩ := ejr_claims_inversion P fail
  refine ⟨a,b,i,j,rel l,t,?_,rel r,k⟩
  clear r k
  induction path with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih => exact ih.tail (rel e)
