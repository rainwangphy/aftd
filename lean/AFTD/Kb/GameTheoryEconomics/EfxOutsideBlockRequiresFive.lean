import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_outside_block_requires_five

Topic: fair_division   Node: e2a20437748c

Provenance: helper lemma. OP-7, IN-3824. Size bound for an outside objection to a half-price recut in the campaign on arXiv:2208.08782 §4.1 Open Problem 2. Applied to the ordinary parts when each seat contains one equally valued dominant good. Experiment 98911 shows the five-good pool is attainable.

Split the same goods first as P,Q and then C,D. The winner a values goods positively and each original part covers every one-good deletion from the other in that row. Row e prefers C strictly to either original part and a values C at most as much as D. An outside row b at nonnegative payment t covers every deletion from either original part but objects to a deletion from one new part. For nonnegative additive values in e and b, the pool must contain at least five goods.
-/

set_option maxHeartbeats 500000

namespace EfxRecutSize
open Finset
variable {m : ℕ} {P Q C D : Finset (Fin m)}

lemma mono {a : Fin m → ℝ} (ha : ∀ x, 0 ≤ a x) (h : C ⊆ D) :
    additive_valuation a C ≤ additive_valuation a D :=
  sum_le_sum_of_subset_of_nonneg h (fun x _ _ => ha x)

lemma cross (eq : P ∪ Q = C ∪ D) (h : ¬ C ⊆ P) : ∃ x ∈ C, x ∈ Q ∧ x ∉ P := by
  obtain ⟨x,hx,hp⟩ := not_subset.mp h
  have m : x ∈ P ∪ Q := by rw [eq]; exact mem_union_left _ hx
  exact ⟨x,hx,(mem_union.mp m).resolve_left hp,hp⟩

lemma meets {a : Fin m → ℝ} (ha : ∀ x, 0 < a x)
    (eq : P ∪ Q = C ∪ D) (dis : Disjoint P Q) (sep : Disjoint C D)
    (h : ¬ C ⊆ Q) (ok : ∀ x ∈ P, additive_valuation a (P.erase x) ≤ additive_valuation a Q)
    (cost : additive_valuation a C ≤ additive_valuation a D) : ¬ D ⊆ P := by
  intro dp
  obtain ⟨x,hx,xp,xq⟩ := cross (P := Q) (Q := P) (show Q ∪ P = C ∪ D by rw [union_comm Q P,eq]) h
  have t : insert x Q ⊆ C := by
    apply insert_subset hx
    intro y hy
    have u : y ∈ C ∪ D := by rw [← eq]; exact mem_union_right _ hy
    exact (mem_union.mp u).resolve_right fun yd => disjoint_left.mp dis (dp yd) hy
  have l : additive_valuation a Q < additive_valuation a (insert x Q) := by
    unfold additive_valuation
    rw [sum_insert xq]
    exact lt_add_of_pos_left _ (ha _)
  have d : D ⊆ P.erase x := fun y yd => mem_erase.mpr
    ⟨fun h => disjoint_left.mp sep hx (h ▸ yd),dp yd⟩
  have nn (x) := (ha x).le
  exact l.not_ge ((mono nn t).trans (cost.trans ((mono nn d).trans (ok x xp))))

lemma two (eq : P ∪ Q = C ∪ D) (hp : ¬ C ⊆ P) (hq : ¬ C ⊆ Q) : 2 ≤ C.card := by
  obtain ⟨x,hx,_,xp⟩ := cross eq hp
  obtain ⟨y,hy,yp,_⟩ := cross (P := Q) (Q := P) (show Q ∪ P = C ∪ D by rw [union_comm Q P,eq]) hq
  exact Nat.lt_of_not_ge fun hn => xp ((card_le_one_iff.mp hn hx hy).symm ▸ yp)

lemma singleton_safe {b : Fin m → ℝ} {t : ℝ} (hb : ∀ x, 0 ≤ b x)
    (ok : ∀ x ∈ P, additive_valuation b (P.erase x) ≤ t)
    (n : 2 ≤ P.card) {y} (hy : y ∈ P) : b y ≤ t := by
  obtain ⟨x,hx,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({y} : Finset (Fin m)).card < P.card by rw [card_singleton]; exact n)
  have u : {y} ⊆ P.erase x := singleton_subset_iff.mpr (mem_erase.mpr
    ⟨Ne.symm (by simpa using ne),hy⟩)
  simpa [additive_valuation] using (mono hb u).trans (ok x hx)

lemma three {b : Fin m → ℝ} {t : ℝ} (nn : 0 ≤ t) (safe : ∀ x ∈ C, b x ≤ t)
    (bad : ∃ x ∈ C, t < additive_valuation b (C.erase x)) : 3 ≤ C.card := by
  obtain ⟨x,hx,gt⟩ := bad
  by_contra! small
  have one : (C.erase x).card ≤ 1 := by rw [card_erase_of_mem hx]; omega
  apply gt.not_ge
  by_cases e : (C.erase x).Nonempty
  · obtain ⟨y,hy⟩ := e
    have eq : C.erase x = {y} := eq_singleton_iff_unique_mem.mpr
      ⟨hy,fun _ h => card_le_one_iff.mp one h hy⟩
    rw [eq]
    simpa [additive_valuation] using safe y (mem_erase.mp hy).2
  simp [not_nonempty_iff_eq_empty.mp e,additive_valuation,nn]

end EfxRecutSize

open EfxRecutSize Finset

theorem efx_outside_block_requires_five {m : ℕ} (e a b : Fin m → ℝ) (t : ℝ)
    (he : ∀ x, 0 ≤ e x) (ha : ∀ x, 0 < a x) (hb : ∀ x, 0 ≤ b x) (ht : 0 ≤ t)
    (P Q C D : Finset (Fin m)) (dis : Disjoint P Q) (sep : Disjoint C D)
    (eq : P ∪ Q = C ∪ D)
    (ap : ∀ x ∈ P, additive_valuation a (P.erase x) ≤ additive_valuation a Q)
    (aq : ∀ x ∈ Q, additive_valuation a (Q.erase x) ≤ additive_valuation a P)
    (bp : ∀ x ∈ P, additive_valuation b (P.erase x) ≤ t)
    (bq : ∀ x ∈ Q, additive_valuation b (Q.erase x) ≤ t)
    (ep : additive_valuation e P < additive_valuation e C)
    (eq' : additive_valuation e Q < additive_valuation e C)
    (cost : additive_valuation a C ≤ additive_valuation a D)
    (bad : (∃ x ∈ C, t < additive_valuation b (C.erase x)) ∨
      (∃ x ∈ D, t < additive_valuation b (D.erase x))) : 5 ≤ (P ∪ Q).card := by
  have cp : ¬ C ⊆ P := fun h => ep.not_ge (mono he h)
  have cq : ¬ C ⊆ Q := fun h => eq'.not_ge (mono he h)
  have dp := meets ha eq dis sep cq ap cost
  have dq := meets ha (show Q ∪ P = C ∪ D by rw [union_comm Q,eq]) dis.symm sep cp aq cost
  have c2 := two eq cp cq
  have d2 := two (show P ∪ Q = D ∪ C by rw [union_comm D,eq]) dp dq
  have p2 : 2 ≤ P.card := by
    obtain ⟨x,hx,xp,_⟩ := cross (P:=Q) (Q:=P) (show Q ∪ P = C ∪ D by rw [union_comm Q,eq]) cq
    obtain ⟨y,hy,yp,_⟩ := cross (P:=Q) (Q:=P) (C:=D) (D:=C)
      (by rw [union_comm Q,eq,union_comm C]) dq
    exact Nat.lt_of_not_ge fun l => disjoint_left.mp sep hx
      ((card_le_one_iff.mp l xp yp).symm ▸ hy)
  have q2 : 2 ≤ Q.card := by
    obtain ⟨x,hx,xq,_⟩ := cross eq cp
    obtain ⟨y,hy,yq,_⟩ := cross (show P ∪ Q = D ∪ C by rw [union_comm D,eq]) dp
    exact Nat.lt_of_not_ge fun l => disjoint_left.mp sep hx
      ((card_le_one_iff.mp l xq yq).symm ▸ hy)
  have safe (x) (h : x ∈ C ∪ D) : b x ≤ t := by
    rw [← eq] at h
    exact (mem_union.mp h).elim (singleton_safe hb bp p2) (singleton_safe hb bq q2)
  rw [eq,card_union_of_disjoint sep]
  rcases bad with f | f
  · have := three ht (fun x hx => safe x (mem_union_left D hx)) f
    omega
  · have := three ht (fun x hx => safe x (mem_union_right C hx)) f
    omega
