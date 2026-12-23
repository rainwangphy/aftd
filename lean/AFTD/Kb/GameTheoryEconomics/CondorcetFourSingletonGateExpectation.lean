import AFTD.Prelude

/-!
# condorcet_four_singleton_gate_expectation

Topic: social_choice   Node: d9a7076c2809

Provenance: helper lemma. OP-4157, IN-2582. Four-child fold obstruction test, using the shared-branch pruning argument from IN-2563 with new single-input prices and the integer recurrence of condorcet_pruned_prices. The election question is related to https://hexagonmath.org/pdf/2611.00898v1 .

Consider up to four vertices with fixed scores and independent uniform marks from N choices. If the number of passing marks at each vertex is the clock value of its score, a list inequality for successive gate decisions bounds the expected price at the largest passing score by a constant plus a quarter of the sum of the input charges.
-/

open Finset
set_option maxHeartbeats 3700000
namespace FoldQuery

lemma reset {X : Type} [Fintype X] [DecidableEq X] {N : ℕ} (x : X) (f : (X → Fin N) → ℝ) :
    (∑ u, ∑ i, f (Function.update u x i)) = (N:ℝ) * ∑ u, f u := by
  let g (p : (X → Fin N) × Fin N) := (Function.update p.1 x p.2, p.1 x)
  have invol : Function.Involutive g := by
    rintro ⟨u,i⟩
    simp [g]
  let perm : Equiv.Perm ((X → Fin N) × Fin N) := ⟨g,g,invol,invol⟩
  have h := Equiv.sum_comp perm (fun p => f p.1)
  change (∑ p : (X → Fin N) × Fin N, f (Function.update p.1 x p.2)) =
    (∑ p : (X → Fin N) × Fin N, f p.1) at h
  simpa [Fintype.sum_prod_type,← Finset.mul_sum] using h

lemma two {N : ℕ} (S : Finset (Fin N)) (a b : ℝ) :
    (∑ i : Fin N, if i ∈ S then a else b) = (S.card:ℝ)*a + ((N:ℝ)-S.card)*b := by
  rw [← sum_filter_add_sum_filter_not univ (fun i => i ∈ S)]
  have eq : univ.filter (fun i => i ∈ S) = S := by ext; simp
  have other : univ.filter (fun i => i ∉ S) = univ \ S := by ext; simp
  rw [eq,other]
  rw [sum_congr (s₂:=S) (g:=fun _ => a) rfl (fun i hi => if_pos hi)]
  rw [sum_congr (s₂:=univ \ S) (g:=fun _ => b) rfl (fun i hi => if_neg (mem_sdiff.mp hi).2)]
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_sdiff_of_subset (subset_univ S),
    card_univ,Nat.cast_sub (card_le_univ S),Fintype.card_fin]

lemma expose {X : Type} [Fintype X] [DecidableEq X] {N : ℕ} (hn : 0 < N)
    (Q : Finset X) (S : X → Finset (Fin N)) (m : X → ℕ) (T : ℕ → ℕ)
    (T0 : T 0 = N) (pass : ∀ x ∈ Q, (S x).card = T (m x))
    (p q : ℕ → ℝ) (p0 : p N = 0) :
    ∃ x : List ℕ, x.length = Q.card ∧ (∀ k ∈ x, k ≤ N) ∧
      (x.map q).sum = ∑ y ∈ Q, q (T (m y)) ∧
      (∑ u : X → Fin N, p (T (Q.sup fun y => if u y ∈ S y then m y else 0))) =
       (Fintype.card (X → Fin N):ℝ) *
         x.foldr (fun (k : ℕ) (v : ℝ) => (k:ℝ)/N*p k+(1-(k:ℝ)/N)*v) 0 := by
  induction Q using Finset.strongInductionOn with
  | _ Q ih =>
    rcases Q.eq_empty_or_nonempty with e|ne
    · subst Q
      exact ⟨[],by simp [T0,p0]⟩
    obtain ⟨z,hz,top⟩ := Q.exists_mem_eq_sup ne m
    let R := Q.erase z
    have pass' (y) (hy : y ∈ R) := pass y (mem_erase.mp hy).2
    obtain ⟨xs,len,bds,sq,hrec⟩ := ih R (erase_ssubset hz) pass'
    have sz : (S z).card = T (m z) := pass z hz
    have hcard : T (m z) ≤ N := by rw [←sz]; exact card_finset_fin_le _
    refine ⟨T (m z)::xs, ?_,?_,?_,?_⟩
    · rw [List.length_cons,len]
      exact card_erase_add_one hz
    · intro k hk
      rcases List.mem_cons.mp hk with rfl|h
      · exact hcard
      exact bds k h
    · rw [List.map_cons,List.sum_cons,sq]
      exact add_sum_erase Q (fun y => q (T (m y))) hz
    let F (U : Finset X) (u : X → Fin N) := U.sup fun y => if u y ∈ S y then m y else 0
    have single (u : X → Fin N) (i : Fin N) :
        F Q (Function.update u z i) = if i ∈ S z then m z else F R u := by
      have small : F R u ≤ m z := by
        rw [←top]
        refine Finset.sup_le fun y hy => ?_
        have h : m y ≤ Q.sup m := Finset.le_sup (mem_erase.mp hy).2
        split <;> omega
      have eq : F R (Function.update u z i) = F R u := by
        unfold F
        apply Finset.sup_congr rfl
        intro y hy
        rw [Function.update_of_ne (mem_erase.mp hy).1]
      have ins : Q = insert z R := (insert_erase hz).symm
      rw [ins]
      unfold F at eq ⊢
      rw [Finset.sup_insert,eq,Function.update_self]
      split
      · exact sup_eq_left.mpr small
      · exact bot_sup_eq _
    have avg := reset z (fun u : X → Fin N => p (T (F Q u)))
    have cond (u : X → Fin N) :
        (∑ i : Fin N, p (T (F Q (Function.update u z i)))) =
          (T (m z):ℝ)*p (T (m z)) + ((N:ℝ)-T (m z))*p (T (F R u)) := by
      simp_rw [single,apply_ite T,apply_ite p]
      rw [two,sz]
    simp_rw [cond] at avg
    change (∑ u : X → Fin N, p (T (F R u))) = _ at hrec
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum,hrec] at avg
    change (∑ u : X → Fin N, p (T (F Q u))) = _
    rw [List.foldr_cons]
    apply mul_left_cancel₀ (show (N:ℝ) ≠ 0 by positivity)
    rw [←avg]
    field_simp
end FoldQuery
open FoldQuery

theorem condorcet_four_singleton_gate_expectation {X : Type} [Fintype X] [DecidableEq X]
    {N : ℕ} (hn : 0 < N) (Q : Finset X) (size : Q.card ≤ 4)
    (S : X → Finset (Fin N)) (m : X → ℕ) (T : ℕ → ℕ) (T0 : T 0 = N)
    (pass : ∀ x ∈ Q, (S x).card = T (m x))
    (p q : ℕ → ℝ) (p0 : p N = 0) (c : ℝ)
    (rule : ∀ x : List ℕ, x.length ≤ 4 → (∀ k ∈ x, k ≤ N) →
        x.foldr (fun (k : ℕ) (v : ℝ) => (k:ℝ)/N * p k + (1-(k:ℝ)/N)*v) 0 ≤ c + (x.map q).sum / 4) :
    (∑ u : X → Fin N, p (T (Q.sup fun y => if u y ∈ S y then m y else 0))) ≤
      (Fintype.card (X → Fin N):ℝ) * (c + (∑ y ∈ Q, q (T (m y)))/4) := by
  obtain ⟨xs,len,bds,sq,eq⟩ := expose hn Q S m T T0 pass p q p0
  rw [eq,←sq]
  exact mul_le_mul_of_nonneg_left (rule xs (len.trans_le size) bds) (by positivity)
