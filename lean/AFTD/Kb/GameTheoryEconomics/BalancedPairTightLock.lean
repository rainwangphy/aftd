import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedPairTightObstruction

/-!
# balanced_pair_tight_lock

Topic: fair_division   Node: 7bb10c03259b

Provenance: helper lemma. IN-3145, OP-3985, arXiv:2612.29275 §7 and Appendix B. Limitation of the sum of triangle minima in balanced_pair_tight_obstruction. The binary assignment from balanced_pair_binary_single_bad can still avoid this obstruction. See packets.md.

With m at least 3n and any three distinct observers a,b,c, there is a set of four marked items with the following property. Observers a and b assign score two to sets contained in the marks and zero otherwise. Observer c assigns one to sets meeting the marks and zero otherwise. All remaining scores are zero. For every family of triples maximizing the sum of their minimum own pair scores subject to covering twice as many items as rows in each row subset, and any disjoint assignment of two items inside each triple, the assigned pairs of a and b together contain exactly the four marks. Extending either pair with any item gives only pairs strictly preferred by c to its own pair.
-/

set_option maxHeartbeats 1200000
open Finset Cover3145
namespace Locked3145
variable {n m : ℕ}

def score (a b c : Fin n) (M : Finset (Fin m)) : Values n m := fun i Y =>
  if i = a ∨ i = b then if Y ⊆ M then 2 else 0
  else if i = c then if Disjoint Y M then 0 else 1 else 0

def bid (a b i : Fin n) : ℝ := if i = a ∨ i = b then 2 else 0

lemma start (sz : 3*n ≤ m) (a b c : Fin n) (ab : a ≠ b) :
    ∃ (M : Finset (Fin m)) (U : Bundles n m), M.card = 4 ∧
      feasible 2 (score a b c M) U (bid a b) := by
  classical
  obtain ⟨T,ht⟩ := enough sz
  obtain ⟨C,hc⟩ := pack_exists ht
  let M := C a ∪ C b
  have four : M.card = 4 := by
    unfold M
    rw [card_union_of_disjoint (hc.2 a b ab),(hc.1 a).1,(hc.1 b).1]
  have make (i) : ∃ Z, C i ⊆ Z ∧ floorBound 2 (score a b c M i) Z (bid a b i) := by
    by_cases h : i = a ∨ i = b
    · have sub : C i ⊆ M := by
        rcases h with rfl|rfl
        · exact subset_union_left
        exact subset_union_right
      obtain ⟨g,hg,ng⟩ := exists_mem_notMem_of_card_lt_card (show (C i).card < M.card by
        rw [four,(hc.1 i).1]; decide)
      refine ⟨insert g (C i),subset_insert _ _,⟨?_,fun Y sy _ => ?_⟩⟩
      · rw [card_insert_of_notMem ng,(hc.1 i).1]
      have ym := sy.trans (insert_subset hg sub)
      simp [bid,score,h,ym]
    refine ⟨T i,(hc.1 i).2,ht.1 i,fun Y _ _ => ?_⟩
    simp only [bid,score,if_neg h]
    split_ifs <;> norm_num
  choose U hu using make
  have p : packed 2 C U :=
    ⟨fun i => ⟨(hc.1 i).1,(hu i).1⟩,hc.2⟩
  refine ⟨M,U,four,fun i => (hu i).2,fun S => ?_⟩
  rw [← Cover3145.count p S]
  exact card_le_card (Cover3145.subset p S)

lemma forced {a b c : Fin n} {M : Finset (Fin m)} {U T C : Bundles n m} {t : Fin n → ℝ}
    (init : feasible 2 (score a b c M) U (bid a b))
    (opt : optimalCover 2 (score a b c M) T t) (p : packed 2 C T)
    (x : Fin n) (hx : x = a ∨ x = b) (xc : x ≠ c) : C x ⊆ M := by
  classical
  by_contra miss
  let delta := fun i => if i = c then (1 : ℝ) else 0
  let loss := fun i => if i = x then (2 : ℝ) else 0
  have stay (i : Fin n) : t i + loss i ≤ bid a b i + delta i := by
    have h := (opt.1.1 i).2 _ (p.1 i).2 (p.1 i).1
    by_cases ix : i = x
    · subst i
      simp [score,hx,miss] at h
      simp [loss,bid,hx,delta,xc]
      linarith
    simp only [loss,if_neg ix,add_zero]
    refine h.trans ?_
    unfold bid delta score
    split_ifs <;> norm_num
  have sum := sum_le_sum (s := univ) (fun i _ => stay i)
  rw [sum_add_distrib,sum_add_distrib] at sum
  have bound := opt.2 _ _ init
  simp only [loss,delta,sum_ite_eq',mem_univ,if_true] at sum
  linarith

lemma strict {a b c j : Fin n} {M : Finset (Fin m)} {C : Bundles n m}
    (ca : c ≠ a) (cb : c ≠ b) (low : Disjoint (C c) M) (high : C j ⊆ M)
    (d : Fin m) : attack 2 (score a b c M) C c j d := by
  intro Y sy two
  have yes : ¬Disjoint Y M := by
    intro dis
    have one : Y ⊆ ({d} : Finset (Fin m)) := by
      intro g hg
      obtain eq|mem := mem_insert.mp (sy hg)
      · exact mem_singleton.mpr eq
      exact False.elim (disjoint_left.mp dis hg (high mem))
    have impossible := card_le_card one
    rw [two,card_singleton] at impossible
    omega
  simp [score,ca,cb,low,yes]
end Locked3145
open Locked3145

theorem balanced_pair_tight_lock {n m : ℕ} (sz : 3*n ≤ m)
    (a b c : Fin n) (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b) :
    ∃ M : Finset (Fin m), M.card = 4 ∧
      ∀ (C T : Bundles n m) (t : Fin n → ℝ),
      optimalCover 2 (score a b c M) T t → packed 2 C T →
      C a ∪ C b = M ∧ ∀ d : Fin m,
        attack 2 (score a b c M) C c a d ∧ attack 2 (score a b c M) C c b d := by
  obtain ⟨M,U,four,init⟩ := Locked3145.start sz a b c ab
  refine ⟨M,four,fun C T t opt p => ?_⟩
  have am := forced init opt p a (.inl rfl) ca.symm
  have bm := forced init opt p b (.inr rfl) cb.symm
  have cov : C a ∪ C b = M := eq_of_subset_of_card_le (union_subset am bm) (by
    rw [four,card_union_of_disjoint (p.2 a b ab),(p.1 a).1,(p.1 b).1])
  have low : Disjoint (C c) M := by
    rw [← cov]
    exact disjoint_union_right.mpr ⟨p.2 c a ca,p.2 c b cb⟩
  exact ⟨cov,fun d => ⟨strict ca cb low am d,strict ca cb low bm d⟩⟩
