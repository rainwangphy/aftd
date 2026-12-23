import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsIntersectingExtension
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_two_disjoint_sample_obstruction

Topic: fair_division   Node: 907e79bdd324

Provenance: helper lemma. Obstruction to a proposed proof of OP-4106 by a binomial bound on disjoint occurrence under uniform half sampling, experiments 74296 and 74741. This concerns a stronger intermediate assertion only.

For each integer d at least 17 put d items in each cell of a two-by-two grid. There exist monotone self-dual rules on the two rows and on the two columns such that the following family S forms less than one quarter of all subsets of the grid. A set is in S exactly when it contains disjoint sets winning some row and some column, respectively. Moreover the fraction of all subsets in S is at most four times (27/32) to the power d.
-/

namespace MmsCross
open Finset
variable {α : Type} [DecidableEq α] {d : ℕ}

lemma majority (C : Finset α) (h : C.card = 2*d) (hd : 0 < d) :
    ∃ W, mms_self_dual C W ∧ ∀ S, W S → d ≤ (S ∩ C).card := by
  have hc : C.Nonempty := card_pos.mp (by omega)
  obtain ⟨W,hw,w⟩ := mms_intersecting_extension hc (fun S => S ⊆ C ∧ d < S.card)
    (fun _ h => h.1) (by
      intro S T p q dis
      have hh := card_le_card (union_subset p.1 q.1)
      rw [card_union_of_disjoint dis] at hh
      omega)
  refine ⟨W,hw,fun S ws => ?_⟩
  by_contra! hS
  have hc := card_sdiff_add_card_inter C S
  rw [inter_comm C S] at hc
  exact ((hw.2 S).mp ws) (w _ ⟨sdiff_subset,by omega⟩)

lemma moment (M C : Finset α) (h : C ⊆ M) :
    ∑ X ∈ M.powerset, 2 ^ (X ∩ C).card = 3 ^ C.card * 2 ^ (M \ C).card := by
  let f (z : α) : ℕ := if z ∈ C then 2 else 1
  calc
    _ = ∑ X ∈ M.powerset, ∏ z ∈ X, f z := by
      apply sum_congr rfl
      intro X _
      have eq : X.filter (· ∈ C) = X ∩ C := by ext z; simp
      exact (by simpa only [eq,prod_const] using
        (prod_filter (s := X) (· ∈ C) (fun _ => (2 : ℕ))))
    _ = ∏ z ∈ M, (f z + 1) := (prod_add_one M).symm
    _ = (∏ _z ∈ C, (3 : ℕ)) * ∏ _z ∈ M \ C, (2 : ℕ) := by
      conv_lhs => rw [← union_sdiff_of_subset h, prod_union disjoint_sdiff]
      congr 1
      · exact prod_congr rfl (by intro x hx; simp [f,hx])
      · exact prod_congr rfl (by intro x hx; simp [f,(mem_sdiff.mp hx).2])
    _ = _ := by rw [prod_const,prod_const]

lemma tail (hd : 17 ≤ d) : 16 * 27 ^ d < 32 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    rw [pow_succ,pow_succ,← mul_assoc]
    omega

end MmsCross

theorem mms_two_disjoint_sample_obstruction (d : ℕ) (hd : 17 ≤ d) :
    let α := (Fin 2 × Fin 2) × Fin d
    let M : Finset α := Finset.univ
    let R (i : Fin 2) := M.filter fun z => z.1.1 = i
    let C (j : Fin 2) := M.filter fun z => z.1.2 = j
    ∃ (W V : Fin 2 → Finset α → Prop) (S : Finset (Finset α)),
      (∀ i, mms_self_dual (R i) (W i)) ∧ (∀ j, mms_self_dual (C j) (V j)) ∧
      (∀ X, X ∈ S ↔ ∃ i j A B, W i A ∧ V j B ∧ Disjoint A B ∧ A ∪ B ⊆ X) ∧
      S.card * 32 ^ d ≤ 4 * 27 ^ d * M.powerset.card ∧ 4 * S.card < M.powerset.card := by
  classical
  intro α M R C
  let U (p : Fin 2 × Fin 2) := R p.1 ∪ C p.2
  have block (f : Fin 2 × Fin 2 → Prop) [DecidablePred f] :
      (M.filter (fun z => f z.1)).card =
        (Finset.univ.filter f).card * d := by
    have eq : M.filter (fun z => f z.1) =
        (Finset.univ.filter f) ×ˢ (Finset.univ : Finset (Fin d)) := by
      ext ⟨z,t⟩
      constructor
      · intro h
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩, Finset.mem_univ _⟩
      · intro h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2⟩
    rw [eq,Finset.card_product,Finset.card_univ,Fintype.card_fin]
  have hr (i) : (R i).card = 2*d := by
    rw [show R i = M.filter (fun z => z.1.1 = i) from rfl,block (fun z => z.1 = i)]
    congr 1
    fin_cases i <;> decide
  have hc (j) : (C j).card = 2*d := by
    rw [show C j = M.filter (fun z => z.1.2 = j) from rfl,block (fun z => z.2 = j)]
    congr 1
    fin_cases j <;> decide
  have hu (p) : (U p).card = 3*d := by
    have eq : U p = M.filter (fun z => z.1.1 = p.1 ∨ z.1.2 = p.2) := by
      ext z
      simp [U,R,C,M]
    rw [eq, block (fun z => z.1 = p.1 ∨ z.2 = p.2)]
    congr 1
    obtain ⟨i,j⟩ := p
    fin_cases i <;> fin_cases j <;> decide
  have hm : M.card = 4*d := by simp [M,α]
  have pos : 0 < d := by omega
  choose W hw wa using fun i => MmsCross.majority (R i) (hr i) pos
  choose V hv vb using fun j => MmsCross.majority (C j) (hc j) pos
  let S := M.powerset.filter (fun X =>
    ∃ i j A B, W i A ∧ V j B ∧ Disjoint A B ∧ A ∪ B ⊆ X)
  refine ⟨W,V,S,hw,hv,fun X => ?_,?_⟩
  · simp [S,M]
  have sub : S ⊆ M.powerset := Finset.filter_subset _ _
  let F := fun (X : Finset α) (p : Fin 2 × Fin 2) => 2 ^ (X ∩ U p).card
  have bound : S.card * 2 ^ (2*d) ≤ 4 * (3 ^ (3*d) * 2 ^ d) := by
    calc
      _ = ∑ _X ∈ S, 2 ^ (2*d) := by simp
      _ ≤ ∑ X ∈ S, ∑ p, F X p := by
        apply Finset.sum_le_sum
        intro X hx
        obtain ⟨i,j,A,B,a,b,ab,t⟩ := (Finset.mem_filter.mp hx).2
        have e : (A ∩ R i) ∪ (B ∩ C j) ⊆ X ∩ U (i,j) :=
          by
            intro z hz
            simp only [U, Finset.mem_inter, Finset.mem_union] at hz ⊢
            exact ⟨t (by simp only [Finset.mem_union]; tauto), by tauto⟩
        have le := Finset.card_le_card e
        rw [Finset.card_union_of_disjoint (Disjoint.mono
            Finset.inter_subset_left Finset.inter_subset_left ab)] at le
        have ha := wa i A a
        have hb := vb j B b
        exact le_trans (show 2 ^ (2*d) ≤ F X (i,j) from
          Nat.pow_le_pow_right (by decide) (by omega))
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i,j)))
      _ ≤ ∑ X ∈ M.powerset, ∑ p, F X p :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
      _ = ∑ _p : Fin 2 × Fin 2, 3 ^ (3*d) * 2 ^ d := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p _
        have su : U p ⊆ M := Finset.subset_univ _
        have hs : (M \ U p).card = d := by
          rw [Finset.card_sdiff_of_subset su,hm,hu]
          omega
        exact (MmsCross.moment M (U p) su).trans (by rw [hs,hu])
      _ = _ := by simp
  have scale : S.card * 32 ^ d ≤ 4 * 27 ^ d * M.powerset.card := by
    rw [Finset.card_powerset,hm]
    calc
      _ = (S.card * 2 ^ (2*d)) * 2 ^ (3*d) := by
        rw [mul_assoc,← pow_add,show 2*d+3*d = 5*d by omega,pow_mul]
        norm_num
      _ ≤ _ := Nat.mul_le_mul_right _ bound
      _ = _ := by
        rw [pow_mul 3 3 d, pow_mul 2 3 d, pow_mul 2 4 d]
        rw [show (3:ℕ)^3 = 27 by decide,show (2:ℕ)^3 = 8 by decide,
          show (2:ℕ)^4 = 2*8 by decide,mul_pow]
        ring
  refine ⟨scale,?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a := 32 ^ d)
  calc
    _ = 4 * (S.card * 32 ^ d) := Nat.mul_assoc _ _ _
    _ ≤ 4 * (4 * 27 ^ d * M.powerset.card) := Nat.mul_le_mul_left _ scale
    _ = M.powerset.card * (16 * 27 ^ d) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (MmsCross.tail hd) (by rw [Finset.card_powerset]; positivity)
