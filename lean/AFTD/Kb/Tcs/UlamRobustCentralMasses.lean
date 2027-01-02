import AFTD.Prelude
import AFTD.Kb.Tcs.UlamAnchorGapCoupling
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamOrderedGapSupport
import AFTD.Kb.Tcs.UlamCentralSlotLayout
import AFTD.Kb.Tcs.UlamBufferedAnchorTable
import AFTD.Kb.Tcs.UlamAnchorMarginCorrection

/-!
# ulam_robust_central_masses

Topic: combinatorics   Node: fa8d0d5f2005

Provenance: helper lemma. IN-3959, toward ulam_three_regular_slices for OP-4544, arXiv:2403.02276. See state/campaigns/ulam_anticode_conjecture/deterministic-3959.md and cells-3959.md.

Given two anchor orders sharing no triple, a buffer size h and a rational tolerance E, fix a two-shift cell layout and an offset B. For positive K and M≥K B n, one can pair at least the fraction (K−1)/K of all weak compositions of M+B among the n+1 gaps on either side, without repetitions on either side. For every paired composition and all rational perturbations of its two lists of counts by at most E in each entry with equal final totals, the same layout has rational masses at least one on every slot giving those two perturbed lists exactly.
-/

set_option maxHeartbeats 2000000
namespace UCentral
open UBound UGap Finset
open scoped Classical
noncomputable section
variable {n m : ℕ} {a b : Word n} {r : Fin n → ℕ}

def base {X : Type} [Fintype X] (A : X → Gap n) (i : Gap n) : ℚ :=
  ∑ z, if A z = i then 1 else 0

lemma base_sum {X : Type} [Fintype X] (A : X → Gap n) :
    ∑ i, base A i = (Fintype.card X : ℚ) := by
  unfold base
  rw [sum_comm]
  simp

lemma base_bound {X : Type} [Fintype X] (A : X → Gap n) (i : Gap n) :
    |base A i| ≤ (Fintype.card X : ℚ) := by
  have hp : 0 ≤ base A i := by
    unfold base
    refine sum_nonneg fun z _ => ?_
    split <;> norm_num
  rw [abs_of_nonneg hp]
  calc
    base A i ≤ ∑ _z : X, (1 : ℚ) := by
      unfold base
      refine sum_le_sum fun z _ => ?_
      split <;> norm_num
    _ = (Fintype.card X : ℚ) := by simp

lemma base_add {X : Type} [Fintype X] (A : X → Gap n) (i : Gap n) (W : X → ℚ) :
    (∑ z, if A z = i then 1 + W z else 0) =
      base A i + ∑ z, if A z = i then W z else 0 := by
  unfold base
  rw [← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : A z = i <;> simp [h]

lemma scatter {X : Type} [Fintype X] [Nonempty X] (P : X → Gap n × Gap n)
    (V : Gap n → Gap n → ℚ) (pos : ∀ i j, 0 ≤ V i j)
    (hit : ∀ i j, V i j ≠ 0 → ∃ z, P z = (i,j)) :
    ∃ W : X → ℚ, (∀ z, 0 ≤ W z) ∧
      (∀ i, (∑ z, if (P z).1 = i then W z else 0) = ∑ j, V i j) ∧
      ∀ j, (∑ z, if (P z).2 = j then W z else 0) = ∑ i, V i j := by
  have slots (i j : Gap n) : ∃ z, V i j ≠ 0 → P z = (i,j) := by
    by_cases h : V i j = 0
    · exact ⟨Classical.arbitrary X, fun hn => (hn h).elim⟩
    obtain ⟨z, hz⟩ := hit i j h
    exact ⟨z, fun _ => hz⟩
  choose slot hslot using slots
  let W : X → ℚ := fun z => ∑ i, ∑ j, if z = slot i j then V i j else 0
  have hpush (F : Gap n × Gap n → ℚ) :
      (∑ z, F (P z) * W z) = ∑ i, ∑ j, F (i,j) * V i j := by
    simp only [W, Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases hv : V i j = 0
    · simp [hv]
    · simp [mul_ite, hslot i j hv]
  refine ⟨W, ?_, ?_, ?_⟩
  · intro z
    unfold W
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    split
    · exact pos i j
    · exact le_rfl
  · intro i
    simpa [ite_mul] using hpush (fun q => if q.1 = i then 1 else 0)
  · intro j
    simpa [ite_mul] using hpush (fun q => if q.2 = j then 1 else 0)


lemma adjust (hr : Ranked a b 2 r) (T : Gap n → Gap n → Fin 2 → ℕ) {E : ℚ}
    (safe : ∀ i j (c : Fin 2), UGapBlock.support a b r 2 i j c.val →
      (1+2*(n+1:ℚ)*n)*E ≤ T i j c)
    (off : ∀ i j (c : Fin 2), ¬UGapBlock.support a b r 2 i j c.val → T i j c = 0)
    (F G : Gap n → ℚ) (eq : ∑ i, F i = ∑ j, G j)
    (lf : ∀ i, |F i - ↑(∑ j, ∑ c, T i j c)| ≤ E)
    (rg : ∀ j, |G j - ↑(∑ i, ∑ c, T i j c)| ≤ E) :
    ∃ V : Gap n → Gap n → ℚ, (∀ i j, 0 ≤ V i j) ∧
      (∀ i j, V i j ≠ 0 → ∃ c, UGapBlock.support a b r 2 i j c) ∧
      (∀ i, ∑ j, V i j = F i) ∧ ∀ j, ∑ i, V i j = G j := by
  let f (i : Gap n) : ℚ := F i - ↑(∑ j, ∑ c, T i j c)
  let g (j : Gap n) : ℚ := G j - ↑(∑ i, ∑ c, T i j c)
  have total : ∑ i, f i = ∑ j, g j := by
    simp only [f, g, sum_sub_distrib, eq, Nat.cast_sum]
    exact congrArg (fun z : ℚ => (∑ j, G j) - z) (Finset.sum_comm
      (s := univ) (t := univ) (f := fun i j => ∑ c, (T i j c : ℚ)))
  obtain ⟨W, row, col, cost, zero⟩ :=
    ulam_anchor_margin_correction (le_refl 2) hr f g total lf rg
  refine ⟨fun i j => ∑ c, ((T i j c : ℚ) + W i j c), ?_, ?_, ?_, ?_⟩
  · intro i j
    refine sum_nonneg fun c _ => ?_
    by_cases h : UGapBlock.support a b r 2 i j c.val
    · have hle : -W i j c ≤ (T i j c : ℚ) :=
        (neg_le_abs _).trans ((cost i j c).trans (safe i j c h))
      linarith only [hle]
    · simp [off i j c h, zero i j c h]
  · intro i j ne
    by_contra bad
    apply ne
    refine sum_eq_zero fun c _ => ?_
    have h : ¬UGapBlock.support a b r 2 i j c.val := fun hc => bad ⟨c.val, hc⟩
    simp [off i j c h, zero i j c h]
  · intro i
    simp only [sum_add_distrib, row, f, Nat.cast_sum]
    ring
  · intro j
    simp only [sum_add_distrib, col, g, Nat.cast_sum]
    ring


lemma robust {X : Type} [Fintype X] [Nonempty X] (P : X → Gap n × Gap n)
    (hr : Ranked a b 2 r) (hp : ∀ i j c, UGapBlock.support a b r 2 i j c → ∃ z, P z = (i,j))
    (T : Gap n → Gap n → Fin 2 → ℕ) {E : ℚ}
    (safe : ∀ i j (c : Fin 2), UGapBlock.support a b r 2 i j c.val →
      (1+2*(n+1:ℚ)*n)*(E+Fintype.card X) ≤ T i j c)
    (off : ∀ i j (c : Fin 2), ¬UGapBlock.support a b r 2 i j c.val → T i j c = 0)
    (F G : Gap n → ℚ) (eq : ∑ i, F i = ∑ j, G j)
    (lf : ∀ i, |F i - ↑(∑ j, ∑ c, T i j c)| ≤ E)
    (rg : ∀ j, |G j - ↑(∑ i, ∑ c, T i j c)| ≤ E) :
    ∃ W : X → ℚ, (∀ z, 1 ≤ W z) ∧
      (∀ i, (∑ z, if (P z).1 = i then W z else 0) = F i) ∧
      ∀ j, (∑ z, if (P z).2 = j then W z else 0) = G j := by
  let A (z) := (P z).1
  let B (z) := (P z).2
  have bal : (∑ i, (F i - base A i)) = ∑ j, (G j - base B j) := by
    simp only [sum_sub_distrib,eq,base_sum]
  have est (w e f l : ℚ) (hw : |w-f| ≤ E) (he : |e| ≤ l) : |w-e-f| ≤ E+l := by
    rw [sub_right_comm]
    exact (abs_sub _ _).trans (add_le_add hw he)
  obtain ⟨V,pos,hit,row,col⟩ := adjust hr T safe off
    (fun i => F i - base A i) (fun j => G j - base B j) bal
    (fun i => est _ _ _ _ (lf i) (base_bound A i))
    (fun j => est _ _ _ _ (rg j) (base_bound B j))
  obtain ⟨W,nn,hl,hr'⟩ := scatter P V pos (by
    intro i j ne
    obtain ⟨c,hc⟩ := hit i j ne
    exact hp i j c hc)
  refine ⟨fun z => 1 + W z, fun z => le_add_of_nonneg_right (nn z),?_,?_⟩
  · intro i
    refine (base_add A i W).trans ?_
    exact (congrArg (base A i + ·) ((hl i).trans (row i))).trans (by ring)
  intro j
  refine (base_add B j W).trans ?_
  exact (congrArg (base B j + ·) ((hr' j).trans (col j))).trans (by ring)

end
end UCentral
open Finset
open scoped Classical

theorem ulam_robust_central_masses {n : ℕ} (a b : UBound.Word n)
    (short : ulam_lcs n a b ≤ 2) (h : ℕ) (E : ℚ) :
    ∃ (r : Fin n → ℕ) (m : ℕ) (s e : Fin n → ℕ) (u : Fin n → ℚ)
      (P : UCentral.Slot n m → UGap.Gap n × UGap.Gap n) (B : ℕ),
      UGap.Ranked a b 2 r ∧ UCentral.Layout a b r h s e u P ∧
      ∀ K M : ℕ, K*B*n ≤ M →
      (K-1) * Fintype.card (Sym (UGap.Gap n) (M+B)) ≤ K * Fintype.card (Sym (UGap.Gap n) M) ∧
      ∃ X Y : Sym (UGap.Gap n) M → UGap.Gap n → ℕ,
        Function.Injective X ∧ Function.Injective Y ∧
        (∀ v, ∑ i, X v i = M+B) ∧ (∀ v, ∑ j, Y v j = M+B) ∧
        ∀ v (F G : UGap.Gap n → ℚ), (∑ i, F i) = (∑ j, G j) →
        (∀ i, |F i - X v i| ≤ E) → (∀ j, |G j - Y v j| ≤ E) →
        ∃ W : UCentral.Slot n m → ℚ, (∀ z, 1 ≤ W z) ∧
          (∀ i, (∑ z, if (P z).1 = i then W z else 0) = F i) ∧
          ∀ j, (∑ z, if (P z).2 = j then W z else 0) = G j := by
  obtain ⟨r,hr⟩ := UGap.ranks a b short
  obtain ⟨m,s,e,u,P,hp⟩ := ulam_central_slot_layout hr h
  have big : 2*h+2 ≤ m := hp.1
  have : Nonempty (UCentral.Slot n m) :=
    ⟨⟨(⟨0,by omega⟩,0,0), show 0+0 < m by omega⟩⟩
  obtain ⟨L,hL⟩ := exists_nat_gt ((1+2*(n+1:ℚ)*n)*(E+Fintype.card (UCentral.Slot n m)))
  obtain ⟨B,H⟩ := ulam_buffered_anchor_table (by decide) hr L
  refine ⟨r,m,s,e,u,P,B,hr,hp,?_⟩
  intro K M le
  obtain ⟨frac,T,hx,hy,tot,safe,off⟩ := H K M le
  refine ⟨frac,_,_,hx,hy,tot,?_,?_⟩
  · intro v
    rw [sum_comm]
    exact tot v
  intro v F G bal lf rg
  apply UCentral.robust P hr hp.2.2.2.2.2.2.2 (T v) _ (off v) F G bal lf rg
  intro i j c hc
  exact hL.le.trans (by exact_mod_cast safe v i j c hc)
