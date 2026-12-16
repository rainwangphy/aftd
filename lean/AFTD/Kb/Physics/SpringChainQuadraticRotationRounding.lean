import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainLocalPhaseIncrement
import AFTD.Kb.Physics.CradleAdaptiveRotationRepairs
import AFTD.Kb.Physics.CradleNearRotationDiscrepancy
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt

/-!
# spring_chain_quadratic_rotation_rounding

Topic: classical_mechanics   Node: 8d15a04fdb49

Provenance: helper lemma. OP-3551 campaign on uniform contrast for the inverse method of arXiv:2008.01685, Sections III–V. Use the phase increment from the first point of the window. On a single parity the centered phase advances by A−1 per index. Apply adaptive sparse repair once for the full list, with counts on every admissible window.

In the same quadratic chain as spring_chain_local_phase_increment, take N modes F(k)=2k+r, choose a positive slope A=q+√2 with integer q, and tune sπ to A times the sum of reciprocal odd entries. Write dₖ for the centered fractional part of (s u_{F(k)}−F(k))/2. For any incoming carry |z|≤1/2, choose |vₖ|≤3/2 simultaneously so s u_{F(k)}−2vₖ is an integer of parity F(k) and |z+∑vₖ|≤1/2. Every nonempty interval [i,j) of L indices has absolute sum of v at most 11000√L. Whenever u_{F(j−1)}≤tnB, 0≤t≤10⁻¹¹ and A(10⁹(1/n+t)+8t²L)≤1/√L, at most 4004√L of these v differ from d, and counts of d in every half-open subinterval of [−1/2,1/2) differ from its length times L by at most 1000√L.
-/

open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 3200
namespace CradleLocal
open Finset Real
noncomputable section

theorem cells {a b : ℕ} {d : ℕ → ℝ}
    (hab : a < b) (ran : ∀ k ∈ Ico a b, -1/2 ≤ d k ∧ d k < 1/2)
    (h : CradleRepair.Good d a b)
    (x y : ℝ) (hx : -1/2 ≤ x) (hy : x ≤ y) (hy' : y ≤ 1/2) :
    |(((Ico a b).filter (fun k => x ≤ d k ∧ d k < y)).card:ℝ) -
      (y-x)*((b-a:ℕ):ℝ)| ≤ 1000*Real.sqrt ((b-a:ℕ):ℝ) := by
  obtain ⟨w,hw⟩ := h
  let t := fun k : Fin (b-a) => d (a+k.val)
  have rot (k : Fin (b-a)) : ∃ l : ℤ,
      |t k-(w+a*(Real.sqrt 2-1))-(k.val:ℝ)*(Real.sqrt 2-1)-(l:ℝ)| ≤ 1/Real.sqrt ((b-a:ℕ):ℝ) := by
    obtain ⟨l,hl⟩ := hw (a+k.val) (mem_Ico.mpr (by omega))
    refine ⟨l,?_⟩
    push_cast at hl
    convert hl using 2
    unfold t
    ring
  have hr := (cradle_near_rotation_discrepancy (by omega : 1 ≤ b-a) t _
    (fun k => ran _ (mem_Ico.mpr (by omega))) rot).2 x y hx hy hy'
  have he : ((univ : Finset (Fin (b-a))).filter (fun k => x ≤ t k ∧ t k < y)).card =
      ((Ico a b).filter (fun k => x ≤ d k ∧ d k < y)).card := by
    apply card_bij (fun k _ => a+k.val)
    · intro k hk
      exact mem_filter.mpr ⟨mem_Ico.mpr (by omega),(mem_filter.mp hk).2⟩
    · intro k _ l _ h; exact Fin.ext (Nat.add_left_cancel h)
    · intro k hk
      obtain ⟨hk,hk'⟩ := mem_filter.mp hk
      rw [mem_Ico] at hk
      refine ⟨⟨k-a,by omega⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,Nat.add_sub_of_le hk.1⟩
      simpa [t,Nat.add_sub_of_le hk.1] using hk'
  rwa [he] at hr

theorem align {n N : ℕ} {u : Fin (n+1) → ℝ}
    {F : ℕ → Fin (n+1)} {d : ℕ → ℝ} {q : ℤ} {r : ℕ} {s R A : ℝ}
    (pA : 0 < A) (tune : A = q+Real.sqrt 2) (mult : s*Real.pi = A*R)
    (index : ∀ k < N, (F k).val = 2*k+r)
    (grid : ∀ k < N, ∃ l : ℤ, d k = (s*u (F k)-(F k).val)/2-l)
    {i j : ℕ} (hij : i < j) (hj : j ≤ N)
    (err : ∀ k ∈ Ico i j, A*|R*(u (F k)-u (F i)) -
      Real.pi*(((F k).val:ℝ)-(F i).val)| ≤ 1/Real.sqrt ((j-i:ℕ):ℝ)) :
    CradleRepair.Good d i j := by
  refine ⟨(s*u (F i)-(F i).val)/2 - (i:ℝ)*(A-1),?_⟩
  intro k hk
  have hk' := mem_Ico.mp hk
  obtain ⟨l,hl⟩ := grid k (by omega)
  refine ⟨q*(k:ℤ)-l,?_⟩
  let δ := R*(u (F k)-u (F i))-Real.pi*(((F k).val:ℝ)-(F i).val)
  have he : d k-((s*u (F i)-(F i).val)/2-i*(A-1))-(k:ℝ)*(Real.sqrt 2-1)-
      ((q*(k:ℤ)-l:ℤ):ℝ) = A*δ/(2*Real.pi) := by
    rw [hl,eq_div_iff (by positivity)]
    unfold δ
    rw [index k (by omega),index i (by omega)]
    push_cast
    have hh : Real.sqrt 2 = A-q := by linarith
    rw [hh]
    linear_combination (u (F k)-u (F i))*mult
  rw [he,abs_div,abs_mul,abs_of_pos pA,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  exact (div_le_self (by positivity) (by linarith [Real.pi_gt_three])).trans (err k hk)

end
end CradleLocal

theorem spring_chain_quadratic_rotation_rounding {n N : ℕ} {B : ℝ}
    {b m : ℕ → ℝ} (pn : 10^11 ≤ n) (pb : 16 ≤ B)
    (c : CradleSegment.Chain (2*n) b) (g : CradleSegment.Flat n B b)
    (f : CradleSegment.Profile n b m)
    {u : Fin (n+1) → ℝ} (mono : StrictMono u) (u0 : u 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => m i.val^2)
      (fun i => (CradleSegment.edge b m i.val)^2))
    (F : ℕ → Fin (n+1)) (r : ℕ) (index : ∀ k < N, (F k).val = 2*k+r)
    (A s : ℝ) (q : ℤ) (pA : 0 < A) (tune : A = q+Real.sqrt 2)
    (mult : s*Real.pi = A*(∑ l ∈ range n, 1/b (2*l+1)))
    (d : ℕ → ℝ) (ran : ∀ k < N, -1/2 ≤ d k ∧ d k < 1/2)
    (grid : ∀ k < N, ∃ l : ℤ, d k = (s*u (F k)-(F k).val)/2-l)
    (z : ℝ) (hz : |z| ≤ 1/2) :
    ∃ v : ℕ → ℝ,
      (∀ k < N, |v k| ≤ 3/2 ∧ ∃ l : ℤ, s*u (F k)-2*v k = (F k).val+2*(l:ℝ)) ∧
      |z+∑ k ∈ range N, v k| ≤ 1/2 ∧
      ∀ i j : ℕ, i < j → j ≤ N →
        let L := ((j-i:ℕ):ℝ)
        |∑ k ∈ Ico i j, v k| ≤ 11000*Real.sqrt L ∧
        ∀ t : ℝ, 0 ≤ t → t ≤ 1/10^11 → u (F (j-1)) ≤ t*(n*B) →
          A*(10^9*(1/(n:ℝ)+t)+8*t^2*L) ≤ 1/Real.sqrt L →
          (((Ico i j).filter (fun k => v k ≠ d k)).card:ℝ) ≤ 4004*Real.sqrt L ∧
          ∀ x y : ℝ, -1/2 ≤ x → x ≤ y → y ≤ 1/2 →
            |(((Ico i j).filter (fun k => x ≤ d k ∧ d k < y)).card:ℝ) -
              (y-x)*L| ≤ 1000*Real.sqrt L := by
  obtain ⟨v,hv,hs,hc⟩ := cradle_adaptive_rotation_repairs N d ran z hz
  refine ⟨v,?_,hs,?_⟩
  · intro k hk
    obtain ⟨l,hl⟩ := grid k hk
    obtain ⟨h1,h2⟩ := ran k hk
    rcases hv k hk with h|h|h
    · exact ⟨abs_le.mpr (by constructor <;> linarith),l,by linarith⟩
    · exact ⟨abs_le.mpr (by constructor <;> linarith),l-1,by push_cast; linarith⟩
    · exact ⟨abs_le.mpr (by constructor <;> linarith),l+1,by push_cast; linarith⟩
  intro i j hij hj L
  refine ⟨(hc i j hij hj).1,?_⟩
  intro t pt ht low small
  have good : CradleRepair.Good d i j := by
    apply CradleLocal.align pA tune mult index grid hij hj
    intro k hk
    rw [mem_Ico] at hk
    have ik := index k (by omega)
    have ii := index i (by omega)
    have il := index (j-1) (by omega)
    have h₁ : F i ≤ F k := by omega
    have h₂ : F k ≤ F (j-1) := by omega
    have e := spring_chain_local_phase_increment pn pb c g f mono u0 V (F i) (F k) h₁
      t pt ht ((mono.monotone h₂).trans low)
    refine le_trans (mul_le_mul_of_nonneg_left e pA.le) (le_trans ?_ small)
    have diff : ((F k).val:ℝ) ≤ (F i).val + 2*L := by
      unfold L
      exact_mod_cast (show (F k).val ≤ (F i).val + 2*(j-i) by omega)
    apply mul_le_mul_of_nonneg_left _ pA.le
    linarith [mul_le_mul_of_nonneg_left diff (sq_nonneg t)]
  exact ⟨(hc i j hij hj).2 good,
    CradleLocal.cells hij (fun k hk => ran k ((mem_Ico.mp hk).2.trans_le hj)) good⟩
