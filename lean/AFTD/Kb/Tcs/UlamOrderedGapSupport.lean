import AFTD.Prelude
import AFTD.Kb.Tcs.UlamAnchorGapCoupling
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_ordered_gap_support

Topic: combinatorics   Node: 916bc6e31262

Provenance: helper lemma. IN-3959, toward ulam_three_regular_slices for OP-4544, arXiv:2403.02276. See state/campaigns/ulam_anticode_conjecture/deterministic-3959.md and cells-3959.md.

For two permutations with common subsequence length at most d, d≥2, color the anchors in d opposite orders. In each block with complementary counts of one color, retain just the first row and first column of gap pairs in the two original orders. This gives a matching covering the gaps, a common neighbor for every two consecutive first gaps, and at most 2n+1 selected pairs of each color. Within one color no two selected pairs are strictly increasing in both indices.
-/

set_option maxHeartbeats 1700000
namespace UGapBlock
open UBound UGap Finset
open scoped Classical
noncomputable section

variable {n d : ℕ} {a b : Word n} {r : Fin n → ℕ}
def start (a : Word n) (r : Fin n → ℕ) (i : Gap n) (c : ℕ) : Prop :=
  i = 0 ∨ ∃ x, r x = c ∧ pos a x + 1 = i.val
def legal (a b : Word n) (r : Fin n → ℕ) (i j : Gap n) (c : ℕ) : Prop :=
  ∀ x, r x = c → (pos a x < i.val ↔ ¬ pos b x < j.val)
def support (a b : Word n) (r : Fin n → ℕ) (d : ℕ) (i j : Gap n) (c : ℕ) : Prop :=
  c < d ∧ legal a b r i j c ∧ (start a r i c ∨ start b r j c)

lemma pos_inj {x y : Fin n} (h : pos a x = pos a y) : x = y :=
  a.symm.injective (Fin.ext h)

lemma ordered {i j i' j' : Gap n} {c : ℕ} (h : support a b r d i j c)
    (h' : support a b r d i' j' c) (hi : i < i') : j' ≤ j := by
  by_contra! hj
  have il : i.val < i'.val := hi
  have jl : j.val < j'.val := hj
  rcases h'.2.2 with (e | ⟨x,hx,hp⟩) | (e | ⟨x,hx,hp⟩)
  · subst i'
    simp at il
  · have f := h.2.1 x hx
    have g := h'.2.1 x hx
    omega
  · subst j'
    simp at jl
  have f := h.2.1 x hx
  have g := h'.2.1 x hx
  omega
lemma matched (hd : 2 ≤ d) (hr : Ranked a b d r) :
    ∃ p : Equiv.Perm (Gap n), ∀ i, ∃ c, support a b r d i (p i) c := by
  let t : Fin n → Gap n := fun k => (b.symm (a k)).castSucc
  let f : Gap n → Gap n := Fin.cons (Fin.last n) t
  have hf : Function.Injective f := by
    refine Fin.cons_injective_of_injective (x₀ := Fin.last n) (x := t) ?_ ?_
    · rintro ⟨k, hk⟩
      exact Fin.castSucc_ne_last (b.symm (a k)) hk
    intro i j e
    exact a.injective (b.symm.injective (Fin.castSucc_injective n e))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_⟩
  intro i
  change ∃ c, support a b r d i (f i) c
  cases i using Fin.cases with
  | zero =>
    rw [show f 0 = Fin.last n by simp [f]]
    refine ⟨0, by omega, ?_, Or.inl (Or.inl rfl)⟩
    intro x _
    have hb : pos b x < (Fin.last n).val := (b.symm x).isLt
    exact iff_of_false (Nat.not_lt_zero _) (not_not.mpr hb)
  | succ k =>
    rw [show f k.succ = (b.symm (a k)).castSucc by simp [f, t]]
    have hk : pos a (a k) = k.val := by simp [pos]
    refine ⟨r (a k), hr.1 _, ?_, Or.inl (Or.inr ⟨a k, rfl, congrArg (· + 1) hk⟩)⟩
    intro x hx
    change pos a x < k.val + 1 ↔ ¬ pos b x < pos b (a k)
    rw [← hk, Nat.lt_succ_iff]
    constructor
    · intro le
      by_cases e : pos a x = pos a (a k)
      · rw [pos_inj e]
        exact lt_irrefl _
      exact (hr.2 x (a k) hx (lt_of_le_of_ne le e)).asymm
    exact fun hn => le_of_not_gt fun gt => hn (hr.2 (a k) x hx.symm gt)


lemma column (hr : Ranked a b d r) (i : Gap n) (c : ℕ) :
    ∃ j : Gap n, start b r j c ∧ legal a b r i j c := by
  let T : Pool n := univ.filter (fun x => r x = c ∧ i.val ≤ pos a x)
  by_cases h : T.Nonempty
  · obtain ⟨x, hx, hmax⟩ := exists_max_image T (pos b) h
    obtain ⟨_, hxc, hix⟩ := mem_filter.mp hx
    have xn : pos b x < n := (b.symm x).isLt
    let j : Gap n := ⟨pos b x + 1, Nat.succ_lt_succ xn⟩
    refine ⟨j, Or.inr ⟨x, hxc, rfl⟩, ?_⟩
    intro y hy
    change pos a y < i.val ↔ ¬ pos b y < pos b x + 1
    constructor
    · intro hay hby
      have hb := hr.2 y x (hy.trans hxc.symm) (hay.trans_le hix)
      exact hb.not_ge (Nat.le_of_lt_succ hby)
    intro hby
    by_contra hay
    have hyT : y ∈ T := mem_filter.mpr ⟨mem_univ _, hy, le_of_not_gt hay⟩
    exact hby (Nat.lt_succ_of_le (hmax y hyT))
  refine ⟨0, Or.inl rfl, ?_⟩
  intro y hy
  have hay : pos a y < i.val := by
    by_contra hn
    exact h ⟨y, mem_filter.mpr ⟨mem_univ _, hy, le_of_not_gt hn⟩⟩
  exact iff_of_true hay (Nat.not_lt_zero _)


lemma counts {i j : Gap n} {c : ℕ} (h : legal a b r i j c) :
    UGap.edge a b r i j c := by
  let T := UGap.fiber r c
  let A := seg a i ∩ T
  let B := seg b j ∩ T
  change A.card + B.card = T.card
  have dis : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro x ha hb
    obtain ⟨hi, ht⟩ := mem_inter.mp ha
    have hj := (mem_inter.mp hb).1
    exact (h x (mem_filter.mp ht).2).mp (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have full : A ∪ B = T := by
    refine Subset.antisymm (union_subset inter_subset_right inter_subset_right) ?_
    intro x hx
    by_cases hj : pos b x < j.val
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hj⟩, hx⟩)
    · have hi := (h x (mem_filter.mp hx).2).mpr hj
      exact mem_union_left _ (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hi⟩, hx⟩)
  rw [← card_union_of_disjoint dis, full]

lemma thin (a b : Word n) (r : Fin n → ℕ) (d : ℕ) (c : ℕ) :
    ((univ : Finset (Gap n × Gap n)).filter
      (fun p => support a b r d p.1 p.2 c)).card ≤ 2*n+1 := by
  rw [← card_range (2*n+1)]
  refine card_le_card_of_injOn (fun p : Gap n × Gap n => p.1.val + (n - p.2.val)) ?_ ?_
  · rintro ⟨i, j⟩ _
    apply mem_range.mpr
    change i.val + (n - j.val) < 2*n+1
    have hi : i.val < n+1 := i.isLt
    omega
  · rintro ⟨i, j⟩ hp ⟨i', j'⟩ hp' eq
    have h : support a b r d i j c := (mem_filter.mp hp).2
    have h' : support a b r d i' j' c := (mem_filter.mp hp').2
    change i.val + (n - j.val) = i'.val + (n - j'.val) at eq
    have hj : j.val < n+1 := j.isLt
    have hj' : j'.val < n+1 := j'.isLt
    rcases lt_trichotomy i i' with hi | hi | hi
    · have hle : j'.val ≤ j.val := ordered h h' hi
      change i.val < i'.val at hi
      omega
    · have hjj : j = j' := by
        have hii : i.val = i'.val := congrArg Fin.val hi
        exact Fin.ext (by omega)
      exact Prod.ext hi hjj
    · have hle : j.val ≤ j'.val := ordered h' h hi
      change i'.val < i.val at hi
      omega


lemma connected (hd : 2 ≤ d) (hr : Ranked a b d r) (k : Fin n) :
    ∃ j c, support a b r d k.castSucc j c ∧ support a b r d k.succ j c := by
  let c : ℕ := if r (a k) = 0 then 1 else 0
  have small : c < d := by unfold c; split <;> omega
  have ne : r (a k) ≠ c := by unfold c; split <;> omega
  obtain ⟨j,s,h⟩ := column hr k.castSucc c
  refine ⟨j,c,⟨small,h,Or.inr s⟩,small,?_,Or.inr s⟩
  intro x hx
  have nk : pos a x ≠ k.val := by
    intro eq
    have o : x = a k := a.symm.injective (by rw [Equiv.symm_apply_apply]; exact Fin.ext eq)
    exact ne (o ▸ hx)
  have e := h x hx
  simp only [Fin.val_castSucc,Fin.val_succ] at e ⊢
  omega

end
end UGapBlock

open UBound UGap Finset
open scoped Classical

theorem ulam_ordered_gap_support {n d : ℕ} (hd : 2 ≤ d) (a b : UBound.Word n)
    (short : ulam_lcs n a b ≤ d) :
    ∃ (r : Fin n → ℕ) (p : Equiv.Perm (UGap.Gap n)),
      let E := UGapBlock.support a b r d
      UGap.Ranked a b d r ∧
      (∀ i, ∃ c, E i (p i) c) ∧
      (∀ k : Fin n, ∃ j c, E k.castSucc j c ∧ E k.succ j c) ∧
      (∀ i j c, E i j c → c < d ∧ UGap.edge a b r i j c ∧
        ∀ x, r x = c → (UBound.pos a x < i.val ↔ ¬ UBound.pos b x < j.val)) ∧
      (∀ i j i' j' c, E i j c → E i' j' c → i < i' → j' ≤ j) ∧
      ∀ c, ((univ : Finset (UGap.Gap n × UGap.Gap n)).filter
        (fun z => E z.1 z.2 c)).card ≤ 2*n+1 := by
  obtain ⟨r,hr⟩ := UGap.ranks a b short
  obtain ⟨p,hp⟩ := UGapBlock.matched hd hr
  exact ⟨r,p,hr,hp,UGapBlock.connected hd hr,
    fun _ _ _ h => ⟨h.1,UGapBlock.counts h.2.1,h.2.1⟩,
    fun _ _ _ _ _ h h' => UGapBlock.ordered h h',UGapBlock.thin a b r d⟩
