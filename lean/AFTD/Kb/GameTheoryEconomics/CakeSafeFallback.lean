import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeSecretiveQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeSecretiveFieldPartition
import AFTD.Kb.GameTheoryEconomics.CakeFiniteQueryGameCriterion
import AFTD.Kb.GameTheoryEconomics.BoundedEnvyFreeTwoIntervalsThree
import AFTD.Kb.GameTheoryEconomics.CakeBudgetGuarantee
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.CakePieceValue
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cake_safe_fallback

Topic: fair_division   Node: fba3b3c1479d

Provenance: helper lemma. Helper for cake_protocol_of_common_certificate, OP-4381. Reuses the real partition and quantile estimates from cake_secretive_query_bound, OP-4191.

For n ≥ 2 agents and positive real tolerance ε there is one deterministic cake protocol on all atomless probability profiles. All its reached cuts are feasible and start at nonnegative positions. Every legal run allocates the whole cake in finitely many consecutive intervals and has additive envy at most ε. There is no query or piece budget.
-/

noncomputable section
namespace CakeRun

open Finset MeasureTheory CakeGrid
open scoped Classical

abbrev Rows (n : ℕ) := Fin n → Measure ℝ
variable {n m : ℕ} {ε : ℝ} {P Q : Rows n → Prop} {C D : Rows n → ℕ → Prop}

def Win (ε : ℝ) (P : Rows n → Prop) (C : Rows n → ℕ → Prop) :=
  ∃ p : RwCakeProtocol n, ∀ μ, is_cake_profile μ → P μ →
    cake_budget_guarantee ε ⊤ true μ p (fun q _ => C μ q)

lemma remap {μ : Rows n} (p : RwCakeProtocol n) {A B : ℕ → ℕ → Prop}
    (h : cake_budget_guarantee ε ⊤ true μ p A) (imp : ∀ q b, A q b → B q b) :
    cake_budget_guarantee ε ⊤ true μ p B := by
  induction p generalizing A B with
  | leaf k t o =>
    rw [cake_budget_guarantee] at h ⊢
    exact ⟨imp _ _ h.1,h.2⟩
  | eval i x y next ih =>
    rw [cake_budget_guarantee] at h ⊢
    exact ih _ h (fun _ _ => imp _ _)
  | cut i x a next ih =>
    rw [cake_budget_guarantee] at h ⊢
    exact ⟨h.1,fun y lo hi eq => ih _ (h.2.1 y lo hi eq) (fun _ _ => imp _ _),
      fun bad => ih _ (h.2.2 bad) (fun _ _ => imp _ _)⟩

lemma Win.relax (h : Win ε Q D) (inc : ∀ μ, is_cake_profile μ → P μ → Q μ)
    (cost : ∀ μ, is_cake_profile μ → P μ → ∀ q, D μ q → C μ q) :
    Win ε P C := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun μ hm him => remap p (hp μ hm (inc μ hm him)) (fun q _ => cost μ hm him q)⟩

lemma Win.sub (h : Win ε Q C) (inc : ∀ μ, is_cake_profile μ → P μ → Q μ) :
    Win ε P C := h.relax inc (fun _ _ _ _ => id)

lemma ask (i : Fin n) (x y : ℝ)
    (step : ∀ r : ℝ, Win ε (fun μ => P μ ∧ (μ i).real (Set.Icc x y) = r)
      (fun μ q => C μ (q+1))) : Win ε P C := by
  unfold Win at step
  choose next h using step
  refine ⟨.eval i x y next,fun μ hm hμ => ?_⟩
  rw [cake_budget_guarantee]
  exact h _ μ hm ⟨hμ,rfl⟩

lemma mark (i : Fin n) (x a : ℝ) (lo : 0 ≤ x) (hi : x ≤ 1)
    (ok : ∀ μ, is_cake_profile μ → P μ → 0 ≤ a ∧ a ≤ (μ i).real (Set.Icc x 1))
    (step : ∀ y, Win ε (fun μ => P μ ∧ x ≤ y ∧ y ≤ 1 ∧ (μ i).real (Set.Icc x y) = a)
      (fun μ q => C μ (q+1))) : Win ε P C := by
  unfold Win at step
  choose next h using step
  refine ⟨.cut i x a (fun o => next (o.getD x)),fun μ hm hμ => ?_⟩
  obtain ⟨pr,atms,_⟩ := hm i
  have good := TwoIntervals.point (μ i) hi (ok μ hm hμ).1 (ok μ hm hμ).2
  rw [cake_budget_guarantee]
  refine ⟨fun _ => ⟨lo,good⟩,fun y l r e => h y μ hm ⟨hμ,l,r,e⟩,fun bad => ?_⟩
  obtain ⟨y,l,r,e⟩ := good
  exact (bad y l r e).elim

lemma collect (hm : 0 < m) (S : Finset (Fin n × ℕ)) (hb : ∀ j ∈ S, j.2 ≤ m)
    (step : ∀ p : Fin n × ℕ → ℝ, Win ε
      (fun μ => P μ ∧ ∀ j ∈ S, data μ j.1 (p j) = (j.2:ℝ)/m)
      (fun _ _ => True)) : Win ε P (fun _ _ => True) := by
  induction S using Finset.induction_on generalizing P with
  | empty => exact (step (fun _ => 0)).sub (by simp)
  | @insert j S hj ih =>
    apply mark j.1 0 ((j.2:ℝ)/m) le_rfl zero_le_one
    · intro μ hμ _
      have b := hb j (mem_insert_self _ _)
      have bm : (0:ℝ) < m := by exact_mod_cast hm
      refine ⟨by positivity,?_⟩
      change _ ≤ data μ j.1 1
      rw [(bounded hμ j.1).2.2.2.1]
      exact (div_le_one bm).mpr (by exact_mod_cast b)
    intro x
    apply ih (fun k h => hb k (mem_insert_of_mem h))
    intro p
    apply (step (Function.update p j x)).sub
    rintro μ _ ⟨⟨hμ,_,_,hx⟩,h⟩
    refine ⟨hμ,fun k hk => ?_⟩
    rcases mem_insert.mp hk with rfl|hS
    · rw [Function.update_self]
      exact hx
    rw [Function.update_of_ne (show k ≠ j by rintro rfl; contradiction)]
    exact h _ hS

lemma partition (hn : 0 < n) (ν : Rows (n+1)) (hν : is_cake_profile ν) :
    ∃ (t : ℕ → ℝ) (σ : Equiv.Perm (Fin (n+1))), t 0 = 0 ∧ t (n+1) = 1 ∧
      (∀ j < n+1, t j ≤ t (j+1)) ∧ ∀ (i j : Fin (n+1)),
        data ν i (t (j.val+1)) - data ν i (t j) ≤
        data ν i (t ((σ i).val+1)) - data ν i (t (σ i)) := by
  obtain ⟨t,z,o,mon,h⟩ := CakeGuest.real_guest (fun i : Fin n => data ν i.succ) hn
    (fun i => CakeGuestTree.cont hν i.succ)
    (fun i => ⟨(bounded hν i.succ).2.2.1,(bounded hν i.succ).2.2.2.1⟩)
  obtain ⟨s,_,hs⟩ := exists_max_image univ (fun j : Fin (n+1) =>
    data ν 0 (t (j.val+1)) - data ν 0 (t j)) univ_nonempty
  obtain ⟨f,hf,he,hbest⟩ := h s
  let g : Fin (n+1) → Fin (n+1) := Fin.cons s f
  have hgi : Function.Injective g := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun _ => rfl
    · intro eq
      simp [g] at eq
      exact (he _ eq.symm).elim
    · intro eq
      simp [g] at eq
      exact (he _ eq).elim
    · intro eq
      simp [g] at eq
      exact congrArg Fin.succ (hf eq)
  refine ⟨t,Equiv.ofBijective g (Finite.injective_iff_bijective.mp hgi),z,o,mon,?_⟩
  intro i j
  change _ ≤ data ν i (t ((g i).val+1)) - data ν i (t (g i))
  cases i using Fin.cases with
  | zero => simpa [g] using hs j (mem_univ j)
  | succ i => simpa [g] using hbest i j

lemma partValue {μ : Rows (n+1)} (hμ : is_cake_profile μ) {t : ℕ → ℝ}
    (mon : ∀ j < n+1, t j ≤ t (j+1)) (σ : Equiv.Perm (Fin (n+1))) (i j : Fin (n+1)) :
    cake_piece_value μ (n+1) t σ.symm i j =
    data μ i (t ((σ j).val+1)) - data μ i (t (σ j)) := by
  unfold cake_piece_value
  rw [sum_eq_single (σ j)]
  · rw [if_pos (σ.symm_apply_apply _)]
    change TwoIntervals.val μ i (t (σ j),t ((σ j).val+1)) = _
    rw [real_val hμ,see,max_eq_right (sub_nonneg.mpr ((bounded hμ i).2.2.2.2.1 (mon _ (σ j).isLt)))]
  · intro k _ hk
    exact if_neg (fun e => hk (σ.symm_apply_eq.mp e))
  · simp

lemma fallback (hn : 0 < n) (hm : 0 < m) (he : 4/(m:ℝ) ≤ ε) :
    Win ε (fun _ : Rows (n+1) => True) (fun _ _ => True) := by
  let S : Finset (Fin (n+1) × ℕ) := univ ×ˢ Finset.Icc 1 m
  apply collect hm S (fun j hj => (mem_Icc.mp (mem_product.mp hj).2).2)
  intro p
  let P (μ : Rows (n+1)) := True ∧ ∀ j ∈ S, data μ j.1 (p j) = (j.2:ℝ)/m
  change Win ε P _
  by_cases live : ∃ ν, is_cake_profile ν ∧ P ν
  case neg =>
    exact ⟨.leaf 0 (fun _ => 0) (fun _ => 0),fun μ h q => (live ⟨μ,h,q⟩).elim⟩
  obtain ⟨ν,hν,aν⟩ := live
  obtain ⟨t,σ,tz,te,mon,best⟩ := partition hn ν hν
  refine ⟨.leaf (n+1) t σ.symm,fun μ hμ aμ => ?_⟩
  rw [cake_budget_guarantee]
  refine ⟨trivial,tz,te,mon,fun _ => le_top,fun i j => ?_⟩
  rw [partValue hμ mon,partValue hμ mon]
  let y (k : ℕ) := if k = 0 then 0 else p (i,k)
  have grid (k : ℕ) (hk : k ≤ m) :
      y k ∈ ((Finset.Icc 0 m).image y) ∧ data μ i (y k) = (k:ℝ)/m ∧
        data ν i (y k) = (k:ℝ)/m := by
    by_cases h : k = 0
    · subst k
      exact ⟨mem_image_of_mem _ (mem_Icc.mpr ⟨le_rfl,hk⟩),by simp [y,(bounded hμ i).2.2.1],by simp [y,(bounded hν i).2.2.1]⟩
    have b : (i,k) ∈ S := mem_product.mpr ⟨mem_univ _,mem_Icc.mpr ⟨by omega,hk⟩⟩
    exact ⟨mem_image_of_mem _ (mem_Icc.mpr ⟨Nat.zero_le _,hk⟩),by simpa [y,h] using aμ.2 _ b,by simpa [y,h] using aν.2 _ b⟩
  have bin (k) (hk : k ≤ n+1) : CakeGuest.Bin m (data μ i (t k)) (data ν i (t k)) :=
    CakeGuestTree.bracket_error hm (fun _ _ => ⟨id,id⟩) (bounded hμ i).2.2.2.2.1
      (bounded hν i).2.2.2.2.1 (tz.symm.trans_le (CakeGuestTree.seqmono mon (Nat.zero_le _) hk))
      ((bounded hν i).2.2.2.2.2 _).2 ((bounded hμ i).2.2.2.2.2 _).2 y (by simp [y]) grid
  have c := CakeGuest.error hm (bin _ (σ j).isLt) (bin _ (σ j).isLt.le)
    (bin _ (σ i).isLt) (bin _ (σ i).isLt.le) (best i (σ j))
  exact c.trans (add_le_add le_rfl he)

end CakeRun
end

theorem cake_safe_fallback (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (he : 0 < ε) :
    ∃ p : RwCakeProtocol n, ∀ μ, is_cake_profile μ →
      cake_budget_guarantee ε ⊤ true μ p (fun _ _ => True) := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨m,hm⟩ := exists_nat_gt (4/ε)
    have hm' : (0:ℝ) < m := lt_trans (by positivity) hm
    have b : 4/(m:ℝ) ≤ ε := (div_le_iff₀ hm').mpr (by
      rw [mul_comm]; exact (div_lt_iff₀ he).mp hm |>.le)
    obtain ⟨p,hp⟩ := CakeRun.fallback (show 0 < n by omega) (by exact_mod_cast hm') b
    exact ⟨p,fun μ h => hp μ h trivial⟩
