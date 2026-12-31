import AFTD.Prelude
import AFTD.Kb.Tcs.RadioCycleDistLower
import AFTD.Kb.Tcs.RadioCycleSweepSeparation
import AFTD.Kb.Tcs.SimpleGraphMultiRadioNumber
import AFTD.Kb.Tcs.SimpleGraphIsMultiRadioLabeling
import AFTD.Kb.Tcs.MultiLabelSpan
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# radio_cycle_sweep_upper

Topic: graphs   Node: d6962b13397e

Provenance: helper lemma. IN-3653, OP-385. Helper for multi_radio_cycle_eventual_upper, arXiv:2610.25863 Conjecture 2. The construction extends the periodic path labels in Proposition 4.4 using the spare-label sweep of experiments 95288 and 95423, replayed in 95540.

Suppose k≥1 and Q≥k+1. For every h from 1 to k suppose the residue of dh modulo Q lies between k+1−h and Q−(k+1−h). Put T equal to the residue of −dn modulo Q. If n≥T(Qm+1)k+2k then the cycle of order n has multi-label radio number at most Qm for m labels and parameter k.
-/

namespace RadioSweep

def turns (Q d n : ℕ) : ℕ := (Q - d*n%Q)%Q

def stage (k M T i : ℕ) : ℕ := min (T*(M+1)) (i/k-1)

def base (Q d i p a : ℕ) : ℕ := Q*a+(d*i+p)%Q

def label (k M Q d T i a : ℕ) : ℕ :=
  let e := stage k M T i
  lift M e (base Q d i (e/(M+1)) a)

lemma base_lt {Q m a : ℕ} (hq : 0 < Q) (ha : a < m) (d i p : ℕ) :
    base Q d i p a < Q*m := by
  have h := Nat.mul_le_mul_left Q (show a+1 ≤ m from ha)
  rw [Nat.mul_succ] at h
  unfold base
  have := Nat.mod_lt (d*i+p) hq
  omega

lemma base_mod (Q d i p a : ℕ) :
    base Q d i p a ≡ d*i+p [MOD Q] :=
  Nat.ModEq.modulus_mul_add.trans (Nat.mod_modEq _ _)

lemma turns_mod {Q : ℕ} (hq : 0 < Q) (d n : ℕ) :
    d*n + turns Q d n ≡ 0 [MOD Q] := by
  have h := (Nat.mod_modEq (d*n) Q).symm.add (Nat.mod_modEq (Q-d*n%Q) Q)
  unfold turns
  apply h.trans
  rw [Nat.add_sub_of_le (Nat.mod_lt (d*n) hq).le]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)

lemma stage_step {k M T i j : ℕ} (hk : 0 < k) (le : i ≤ j) (up : j ≤ i+k) :
    stage k M T i ≤ stage k M T j ∧ stage k M T j ≤ stage k M T i + 1 := by
  have p : i/k ≤ j/k := Nat.div_le_div_right le
  have q : j/k ≤ (i+k)/k := Nat.div_le_div_right up
  rw [Nat.add_div_right _ hk] at q
  unfold stage
  omega

lemma stable {k M Q d T i : ℕ} (he : stage k M T i = T*(M+1))
    {a m : ℕ} (hq : 0 < Q) (hm : M = Q*m) (ha : a < m) :
    label k M Q d T i a = base Q d i T a := by
  have lt := base_lt hq ha d i T
  rw [← hm] at lt
  unfold label
  simp only [he,Nat.mul_div_cancel _ (Nat.succ_pos M),lift,Nat.mul_mod_left,Nat.add_zero,if_pos lt]

lemma initial {k Q d T i m a : ℕ} (hi : i < k) (hq : 0 < Q) (ha : a < m) :
    label k (Q*m) Q d T i a = base Q d i 0 a := by
  have lt := base_lt hq ha d i 0
  simp [label,stage,Nat.div_eq_of_lt hi,lift,lt]

lemma separated {k M Q d T i : ℕ} (big : k+1 ≤ Q) (a b : ℕ) (ab : a < b) :
    label k M Q d T i a + (k+1) ≤ label k M Q d T i b := by
  have h := Nat.mul_le_mul_left Q (show a+1 ≤ b from ab)
  rw [Nat.mul_succ] at h
  have monotone (e x y : ℕ) (l : x + (k+1) ≤ y) : lift M e x + (k+1) ≤ lift M e y := by
    unfold lift
    split_ifs <;> omega
  unfold label
  apply monotone
  unfold base
  omega

lemma bound {k m Q d T i a : ℕ} (hq : 0 < Q) (ha : a < m) :
    label k (Q*m) Q d T i a ≤ Q*m := by
  have lt := base_lt hq ha d i (stage k (Q*m) T i / (Q*m+1))
  dsimp only [label,lift]
  split <;> omega

end RadioSweep

namespace RadioSweep

def Spacing (k Q d : ℕ) : Prop :=
  ∀ h : ℕ, 1 ≤ h → h ≤ k →
    k + 1 ≤ d * h % Q + h ∧ d * h % Q + (k+1) ≤ Q + h

lemma along {k m Q d T i j : ℕ} (hk : 1 ≤ k) (hq : 0 < Q) (gap : Spacing k Q d)
    (ij : i < j) (up : j ≤ i + k) (a b : ℕ) (hb : b < m) :
    (k : ℤ) + 1 - ((j-i : ℕ) : ℤ) ≤
      |(label k (Q*m) Q d T i a : ℤ) - label k (Q*m) Q d T j b| := by
  let M := Q*m
  let e := stage k M T i
  let f := stage k M T j
  let p := e/(M+1)
  let q := f/(M+1)
  let h := j-i
  have hpos : 1 ≤ h := by unfold h; omega
  have hk' : h ≤ k := by unfold h; omega
  have ij' : i+h = j := by unfold h; omega
  obtain ⟨low,high⟩ := gap h hpos hk'
  obtain ⟨le,one⟩ := stage_step (M := M) (T := T) hk ij.le up
  have al : base Q d j q b + p ≡ base Q d i p a + (d*h%Q) + q [MOD Q] := by
    refine ((base_mod Q d j q b).add_right p).trans ?_
    apply Nat.ModEq.trans _ (((base_mod Q d i p a).add (Nat.mod_modEq (d*h) Q)).add_right q).symm
    rw [← ij',Nat.mul_add,show d*i+d*h+q+p = d*i+p+d*h+q by omega]
  have key := radio_cycle_sweep_separation (L := k+1-h) (base_lt hq hb d j q)
      le one (by omega) (by omega) al
  rw [show ((k+1-h : ℕ) : ℤ) = (k : ℤ)+1-((j-i : ℕ) : ℤ) by unfold h;omega] at key
  exact key

lemma wrap {k m Q d n i j : ℕ} (hk : 1 ≤ k) (hq : 0 < Q) (gap : Spacing k Q d)
    (hn : turns Q d n * (Q*m+1)*k + 2*k ≤ n)
    (jn : j < n) (near : n+i ≤ j+k) {a b : ℕ} (ha : a < m) (hb : b < m) :
    (k : ℤ)+1 - ((n+i-j : ℕ) : ℤ) ≤
      |(label k (Q*m) Q d (turns Q d n) i a : ℤ) -
        label k (Q*m) Q d (turns Q d n) j b| := by
  let T := turns Q d n
  have late : stage k (Q*m) (turns Q d n) j = turns Q d n * (Q*m+1) := by
    refine min_eq_left ?_
    have top : turns Q d n * (Q*m+1) + 1 ≤ j / k := by
      rw [Nat.le_div_iff_mul_le hk,Nat.add_mul,Nat.one_mul]
      omega
    omega
  rw [initial (by omega) hq ha, stable late hq rfl hb, abs_sub_comm]
  let h := n+i-j
  have hpos : 1 ≤ h := by unfold h; omega
  have hk' : h ≤ k := by unfold h; omega
  have sum : j+h = n+i := by unfold h; omega
  obtain ⟨low,high⟩ := gap h hpos hk'
  have al : base Q d i 0 a ≡ base Q d j T b + (d*h%Q) [MOD Q] := by
    apply (base_mod Q d i 0 a).trans
    apply Nat.ModEq.trans _ ((base_mod Q d j T b).add (Nat.mod_modEq (d*h) Q)).symm
    have eq : d*j + T + d*h = d*i + (d*n + T) := by
      have s := congrArg (d * ·) sum
      rw [Nat.mul_add, Nat.mul_add] at s
      omega
    rw [eq]
    exact (turns_mod hq d n).symm.add_left _
  have key := residue (L := k+1-h) al (by omega) (by omega)
  rw [show ((k+1-h : ℕ) : ℤ) = (k : ℤ)+1-((n+i-j : ℕ) : ℤ) by unfold h;omega] at key
  exact key

end RadioSweep
open RadioSweep

theorem radio_cycle_sweep_upper {k m Q d n : ℕ} (hk : 1 ≤ k) (big : k + 1 ≤ Q)
    (gap : ∀ h : ℕ, 1 ≤ h → h ≤ k →
      k + 1 ≤ d * h % Q + h ∧ d * h % Q + (k + 1) ≤ Q + h)
    (hn : ((Q - d*n%Q)%Q) * (Q*m+1) * k + 2*k ≤ n) :
    simple_graph_multi_radio_number (SimpleGraph.cycleGraph n) m k ≤ Q*m := by
  have hq : 0 < Q := by omega
  let G := SimpleGraph.cycleGraph n
  let T := RadioSweep.turns Q d n
  let l := RadioSweep.label k (Q*m) Q d T
  let f := fun i : Fin n => (Finset.range m).image (l i.val)
  have same (i : ℕ) (a b : ℕ) (ab : a < b) : l i a + (k+1) ≤ l i b :=
    RadioSweep.separated big a b ab
  have injection (i : ℕ) : Function.Injective (l i) := by
    intro a b eq
    rcases lt_trichotomy a b with lt|eq'|gt
    · have := same i a b lt
      omega
    · exact eq'
    · have := same i b a gt
      omega
  have near (x y : Fin n) (xy : x.val < y.val) (a b : ℕ) (ha : a < m) (hb : b < m) :
      (k : ℤ)+1 - G.dist x y ≤ |(l x.val a : ℤ) - l y.val b| := by
    by_cases far : k < G.dist x y
    · exact le_trans (by omega) (abs_nonneg _)
    have h : y.val ≤ x.val + G.dist x y ∨ n+x.val ≤ y.val + G.dist x y :=
      radio_cycle_dist_lower x y
    rcases h with c|c
    · apply le_trans _ (RadioSweep.along (T := T) hk hq gap xy (by omega) a b hb)
      omega
    · apply le_trans _ (RadioSweep.wrap (i := x.val) hk hq gap hn y.isLt (by omega) ha hb)
      omega
  have hf : simple_graph_is_multi_radio_labeling G m k f := by
    constructor
    · intro x
      unfold f
      rw [Finset.card_image_of_injective _ (injection _), Finset.card_range]
    · intro x y a ha b hb ne
      simp only [f,Finset.mem_image,Finset.mem_range] at ha hb
      obtain ⟨a,ha,rfl⟩ := ha
      obtain ⟨b,hb,rfl⟩ := hb
      rcases lt_trichotomy x.val y.val with xy|xy|xy
      · exact near x y xy a b ha hb
      · obtain rfl := Fin.ext xy
        have nab : a ≠ b := by intro e; subst b; exact ne rfl
        rw [le_abs]
        rcases lt_or_gt_of_ne nab with ab|ab
        · have := same x.val a b ab
          omega
        · have := same x.val b a ab
          omega
      · rw [SimpleGraph.dist_comm, abs_sub_comm]
        exact near y x xy b a hb ha
  have hs : multi_label_span f ≤ Q*m := by
    apply Finset.sup_le; intro x _; apply Finset.sup_le; intro y _
    apply Finset.sup_le; intro a _; apply Finset.sup_le; intro b hb
    simp only [f,Finset.mem_image,Finset.mem_range] at hb
    obtain ⟨b,hb,rfl⟩ := hb
    exact le_trans (Nat.sub_le _ _) (RadioSweep.bound hq hb)
  exact le_trans (Nat.sInf_le ⟨f,hf,rfl⟩) hs
