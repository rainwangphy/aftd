import AFTD.Prelude
import AFTD.Kb.Tcs.CarouselExchangeFaultsBound
import AFTD.Kb.Tcs.CarouselSampleDensitySum
import AFTD.Kb.Tcs.CanonicalCarouselFourDensityTendsto
import AFTD.Kb.Tcs.OddCarouselBinomialRatioTendsto
import AFTD.Kb.Tcs.CarouselStandardCount
import AFTD.Kb.Tcs.DigraphHasInducedCopy
import AFTD.Kb.Tcs.CarouselExchangeErrorSum
import AFTD.Kb.Tcs.Op3412SkewSupportPartition
import AFTD.Kb.Tcs.CarouselCanonicalEvenStep
import AFTD.Kb.Tcs.DigraphIsTournament
import AFTD.Kb.Tcs.CarouselSupportEquality
import AFTD.Kb.Tcs.DigraphInducedCopyCount
import AFTD.Kb.Tcs.CarouselCanonicalOddCount
import AFTD.Kb.Tcs.CarouselClosedPoolClean
import AFTD.Kb.Tcs.CarouselShadowRatio
import AFTD.Kb.Tcs.CarouselPoolStandard
import AFTD.Kb.Tcs.CanonicalCarouselTournament

/-!
# carousel_forcing_closed_reduction

Topic: combinatorics   Node: 3774e20d9012

Provenance: helper lemma. Step toward odd_carousel_limit_forcing, OP-4575, arXiv:1503.04124 Conjecture 5.5. Uses the equilibrium support and carousel exchange methods of OP-3410 and OP-4571.

For k greater than two, arbitrarily large tournaments with odd carousel density arbitrarily close to the extremal value from below and four-density at most one half minus a fixed positive error at most one yield such tournaments with one quarter of the error and all local exchange invariance conditions.
-/

namespace CrRate
open Filter
variable {n : ℕ → ℕ} {m : ℕ} {L E F W : ℕ → ℝ}

private theorem small_sq {a b : ℕ → ℝ} (hb : Tendsto b atTop (nhds 0))
    (hab : ∀ᶠ i in atTop, (a i)^2 ≤ b i) : Tendsto a atTop (nhds 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hab,hb.eventually (gt_mem_nhds (show 0 < ε^2 by positivity))] with i h t
  rw [Real.dist_eq,sub_zero]
  apply (sq_lt_sq₀ (abs_nonneg _) hε.le).mp
  rw [sq_abs]
  exact h.trans_lt t

theorem loss (hn : Tendsto n atTop atTop) (hm : 5 ≤ m)
    (hL : Tendsto (fun i => L i / (n i : ℝ)^m) atTop (nhds 0))
    (hE : ∀ i, (E i)^2 ≤ (n i : ℝ)^(m+2) * ((n i : ℝ)^(m-2) + 8 * L i)) :
    Tendsto (fun i => E i / (n i : ℝ)^(m+1)) atTop (nhds 0) := by
  have big : Tendsto (fun i => (n i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have inv : Tendsto (fun i => (n i : ℝ)⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero.comp big
  have lim : Tendsto (fun i => ((n i : ℝ)⁻¹)^2 + 8 * (L i / (n i : ℝ)^m))
      atTop (nhds 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] using
      (inv.pow 2).add (hL.const_mul (8:ℝ))
  refine small_sq lim ?_
  filter_upwards [big.eventually (eventually_gt_atTop 0)] with i hi
  change 0 < (n i : ℝ) at hi
  change (E i / (n i : ℝ)^(m+1)) ^ 2 ≤ ((n i : ℝ)⁻¹)^2 + 8 * (L i / (n i : ℝ)^m)
  rw [div_pow]
  refine (div_le_div_of_nonneg_right (hE i) (sq_nonneg _)).trans_eq ?_
  have eq : (n i : ℝ)^m = (n i : ℝ)^(m-2) * (n i : ℝ)^2 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ m)]
  rw [pow_add _ m 2,pow_succ _ m,eq]
  field_simp <;> ring

theorem faults (hn : Tendsto n atTop atTop)
    (e : Tendsto (fun i => E i / (n i : ℝ)^(m+1)) atTop (nhds 0))
    (hf : ∀ i, 0 ≤ F i) (hf' : ∀ i, F i ≤ 20 * ((n i : ℝ) * E i)) :
    Tendsto (fun i => F i / (n i : ℝ)^(m+2)) atTop (nhds 0) := by
  have lim := e.const_mul (20:ℝ)
  rw [mul_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_
  · exact Eventually.of_forall fun i => div_nonneg (hf i) (by positivity)
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  have p : (0:ℝ) < n i := Nat.cast_pos.mpr hi
  change F i / (n i : ℝ)^(m+2) ≤ 20 * (E i / (n i : ℝ)^(m+1))
  refine (div_le_div_of_nonneg_right (hf' i) (by positivity : 0 ≤ (n i : ℝ)^(m+2))).trans_eq ?_
  rw [pow_succ _ (m+1)]
  field_simp <;> ring

theorem load (hn : Tendsto n atTop atTop)
    (e : Tendsto (fun i => E i / (n i : ℝ)^(m+1)) atTop (nhds 0))
    (hw : ∀ i, (W i - E i)^2 ≤ (n i : ℝ)^m * (20 * ((n i : ℝ) * E i))) :
    Tendsto (fun i => W i / (n i : ℝ)^(m+1)) atTop (nhds 0) := by
  have lim := e.const_mul (20:ℝ)
  rw [mul_zero] at lim
  have diff : Tendsto (fun i => (W i - E i) / (n i : ℝ)^(m+1)) atTop (nhds 0) := by
    refine small_sq lim ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    have p : (0:ℝ) < n i := Nat.cast_pos.mpr hi
    change ((W i - E i) / (n i : ℝ)^(m+1)) ^ 2 ≤ 20 * (E i / (n i : ℝ)^(m+1))
    rw [div_pow]
    refine (div_le_div_of_nonneg_right (hw i) (sq_nonneg _)).trans_eq ?_
    rw [pow_succ _ m]
    field_simp <;> ring
  simpa only [← add_div,sub_add_cancel,add_zero] using diff.add e

end CrRate

namespace CrScale
open Filter

noncomputable def base (j : ℕ) : ℝ := 2 * (1/2 : ℝ)^j / j.factorial

theorem base_pos (j : ℕ) : 0 < base j := by
  have hf : (0 : ℝ) < j.factorial := Nat.cast_pos.mpr (Nat.factorial_pos j)
  unfold base
  positivity

variable {n u : ℕ → ℕ} {b : ℝ}

theorem choose_limit (j : ℕ) (hn : Tendsto n atTop atTop) (hu : Tendsto u atTop atTop)
    (hub : Tendsto (fun i => (u i : ℝ) / n i) atTop (nhds b)) :
    Tendsto (fun i => ((u i).choose j : ℝ) / (n i : ℝ)^j) atTop (nhds (b^j / j.factorial)) := by
  have heq := ((isEquivalent_choose j).comp_tendsto hu).div
    (Asymptotics.IsEquivalent.refl (u := fun i => (n i : ℝ)^j))
  refine heq.symm.tendsto_nhds ?_
  change Tendsto (fun i => ((u i : ℝ)^j / j.factorial) / (n i : ℝ)^j)
    atTop (nhds (b^j / j.factorial))
  have eq (i : ℕ) : ((u i : ℝ)^j / j.factorial) / (n i : ℝ)^j =
      ((u i : ℝ) / n i)^j / j.factorial := by rw [div_right_comm,div_pow]
  simp_rw [eq]
  exact (hub.pow j).div_const _

theorem half_ratio (hn : Tendsto n atTop atTop)
    (hub : Tendsto (fun i => (u i : ℝ) / n i) atTop (nhds b))
    (v : ℕ → ℕ) (c : ℕ) (h : ∀ i, u i ≤ 2 * v i + 2 ∧ 2 * v i ≤ u i + c) :
    Tendsto (fun i => (v i : ℝ) / n i) atTop (nhds (b/2)) := by
  have hz (x : ℝ) : Tendsto (fun i => x / (n i : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have lo := ((hub.sub (hz 2)).div_const 2)
  have hi := ((hub.add (hz c)).div_const 2)
  rw [sub_zero] at lo
  rw [add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi ?_ ?_
  · intro i
    have h₁ : (u i : ℝ) ≤ 2 * (v i : ℝ) + 2 := by exact_mod_cast (h i).1
    change ((u i : ℝ) / n i - 2 / n i) / 2 ≤ (v i : ℝ) / n i
    rw [← sub_div,div_right_comm]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · intro i
    have h₂ : 2 * (v i : ℝ) ≤ (u i : ℝ) + c := by exact_mod_cast (h i).2
    change (v i : ℝ) / n i ≤ ((u i : ℝ) / n i + (c : ℝ) / n i) / 2
    rw [← add_div,div_right_comm]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

theorem bin_limit (j : ℕ) (hn : Tendsto n atTop atTop) (hu : Tendsto u atTop atTop)
    (hub : Tendsto (fun i => (u i : ℝ) / n i) atTop (nhds b)) :
    Tendsto (fun i => (Cr.B j (u i) : ℝ) / (n i : ℝ)^j) atTop (nhds (base j * b^j)) := by
  have half (v : ℕ → ℕ) (hv : ∀ i, u i ≤ 2 * v i + 2 ∧ 2 * v i ≤ u i + j) :
      Tendsto (fun i => ((v i).choose j : ℝ) / (n i : ℝ)^j)
        atTop (nhds ((b/2)^j / j.factorial)) := by
    have ht : Tendsto v atTop atTop := by
      refine tendsto_atTop.2 fun k => ?_
      filter_upwards [hu.eventually (eventually_ge_atTop (2*k+2))] with i hi
      have := (hv i).1
      omega
    exact choose_limit j hn ht (half_ratio hn hub v j hv)
  have l := half (fun i => (u i+j)/2) (by intro i; omega)
  have r := half (fun i => (u i+j-1)/2) (by intro i; omega)
  have val : (b/2)^j / j.factorial + (b/2)^j / j.factorial = base j * b^j := by
    unfold base
    rw [show b/2 = (1/2 : ℝ)*b by ring,mul_pow]
    ring
  simpa only [Cr.B,Nat.cast_add,add_div,val] using l.add r

theorem bin_self (j : ℕ) (hn : Tendsto n atTop atTop) :
    Tendsto (fun i => (Cr.B j (n i) : ℝ) / (n i : ℝ)^j) atTop (nhds (base j)) := by
  have one : Tendsto (fun i => (n i : ℝ) / n i) atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn.eventually (eventually_ge_atTop 1)] with i hi
    have pos : (0 : ℝ) < n i := Nat.cast_pos.mpr hi
    exact (div_self pos.ne').symm
  simpa only [one_pow,mul_one] using bin_limit j hn hn one

theorem spaced_limit (j : ℕ) (hn : Tendsto n atTop atTop) (hu : Tendsto u atTop atTop)
    (hub : Tendsto (fun i => (u i : ℝ) / n i) atTop (nhds b)) (hb : 0 < b)
    {D : ℕ → ℕ} (hd : Tendsto (fun i => (D i : ℝ) / n i) atTop (nhds 0)) :
    Tendsto (fun i => 2 * (((u i / 2 - (j+1)*(2*D i+3)).choose j : ℕ) : ℝ) / (n i : ℝ)^j)
      atTop (nhds (base j * b^j)) := by
  let d (i : ℕ) := (j+1)*(2*D i+3)
  let v (i : ℕ) := u i / 2 - d i
  have hn' : Tendsto (fun i => (n i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have h3 : Tendsto (fun i => 3 / (n i : ℝ)) atTop (nhds 0) := tendsto_const_nhds.div_atTop hn'
  have hsmall : Tendsto (fun i => (d i : ℝ) / n i) atTop (nhds 0) := by
    simpa only [d,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
      mul_div_assoc,add_div,mul_zero,zero_add] using
      (((hd.const_mul 2).add h3).const_mul ((j : ℝ)+1))
  have hh := half_ratio hn hub (fun i => u i / 2) 0 (by intro i; dsimp; omega)
  have hdiff := hh.sub hsmall
  rw [sub_zero] at hdiff
  have pos : 0 < b/2 := by positivity
  have hv : Tendsto (fun i => (v i : ℝ) / n i) atTop (nhds (b/2)) := by
    refine hdiff.congr' ?_
    filter_upwards [hdiff.eventually (lt_mem_nhds pos)] with i hi
    change 0 < ((u i / 2 : ℕ) : ℝ) / n i - (d i : ℝ) / n i at hi
    have le : d i ≤ u i / 2 := by
      by_contra! lt
      have e : ((u i / 2 : ℕ) : ℝ) ≤ (d i : ℝ) := by exact_mod_cast lt.le
      exact hi.not_ge (sub_nonpos.mpr (div_le_div_of_nonneg_right e (Nat.cast_nonneg _)))
    change ((u i / 2 : ℕ) : ℝ) / n i - (d i : ℝ) / n i = ((u i / 2 - d i : ℕ) : ℝ) / n i
    rw [Nat.cast_sub le,sub_div]
  have htop : Tendsto v atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    refine (hv.pos_mul_atTop pos hn').congr' ?_
    filter_upwards [hn.eventually (eventually_ge_atTop 1)] with i hi
    have hni : (0 : ℝ) < n i := Nat.cast_pos.mpr hi
    exact div_mul_cancel₀ _ hni.ne'
  have val : 2 * ((b/2)^j / j.factorial) = base j * b^j := by
    unfold base
    rw [show b/2 = (1/2 : ℝ)*b by ring,mul_pow]
    ring
  simpa only [v,d,mul_div_assoc,val] using (choose_limit j hn htop hv).const_mul 2

end CrScale

namespace CrSeries
open Cr CrScale CrSample Filter Finset
open scoped Topology

structure Host where
  V : Type
  ft : Fintype V
  de : DecidableEq V
  S : V → V → ℤ
  hs : Skew S

attribute [instance] Host.ft Host.de

abbrev Host.n (T : Host) := Fintype.card T.V
noncomputable abbrev Host.C (T : Host) (j : ℕ) := (copies T.S j univ).card
noncomputable def Host.den (T : Host) (j : ℕ) := (T.C j : ℝ) / (T.n.choose j : ℝ)
def Host.cut (T : Host) (U : Finset T.V) : Host :=
  ⟨↥U,inferInstance,inferInstance,sub T.S U,skew_sub T.hs U⟩

theorem Host.cut_n (T : Host) (U : Finset T.V) : (T.cut U).n = U.card := by
  change Fintype.card ↥U = _
  simp

theorem Host.cut_C (T : Host) (U : Finset T.V) (j : ℕ) :
    (T.cut U).C j = (copies T.S j U).card := copies_sub T.S U j

theorem Host.upper (T : Host) {j : ℕ} (ho : Odd j) (hb : 3 ≤ j) :
    T.C j ≤ B j T.n := by
  simpa using copies_le T.hs j ho hb univ

theorem Host.four_upper (T : Host) :
    T.C 4 ≤ digraph_induced_copy_count (canonical_carousel_tournament 4)
      (canonical_carousel_tournament T.n) := by
  have ho : Odd 3 := ⟨1,rfl⟩
  have q := even_le T.S T.hs ho le_rfl univ
  rw [card_univ] at q
  have ht := Cr.tourn T.n
  have hs := Cr.signT_skew ht
  have st := (Cr.std_whole ht).mpr ⟨Function.Embedding.refl _,fun _ _ => Iff.rfl⟩
  have e := st.even_eq hs ho le_rfl
  rw [st.exact_count hs ho le_rfl,card_univ,Fintype.card_fin] at e
  rw [carousel_standard_count ht]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  exact (q.trans (Nat.mul_le_mul_left _ (T.upper ho le_rfl))).trans_eq e.symm

theorem Host.cut_den (T : Host) (U : Finset T.V) (j : ℕ) :
    (T.cut U).den j = density (copies T.S j univ) j U := by
  have h : (copies T.S j univ).filter (· ⊆ U) = copies T.S j U := by
    ext X
    simp only [mem_filter,mem_copies,subset_univ,true_and]
    tauto
  rw [Host.den,density,T.cut_n,T.cut_C,h]

theorem Host.den_eq (T : Host) (j : ℕ) :
    density (copies T.S j univ) j univ = T.den j := by
  simp [density,Host.den,Host.C,Host.n]

variable {k : ℕ} {ε : ℝ}
def model (k : ℕ) (ε : ℝ) (P : Host → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ T : Host,
    N ≤ T.n ∧ P T ∧ ((4:ℝ)^k)⁻¹ - δ ≤ T.den (2*k+1) ∧ T.den 4 ≤ 1/2 - ε

theorem model.seq {P : Host → Prop} (h : model k ε P) (hk : 2 < k) :
    ∃ T : ℕ → Host, Tendsto (fun i => (T i).n) atTop atTop ∧
      (∀ i, P (T i)) ∧ (∀ i, (T i).den 4 ≤ 1/2 - ε) ∧
      Tendsto (fun i => (T i).den (2*k+1)) atTop (𝓝 (((4:ℝ)^k)⁻¹)) := by
  have ex (i : ℕ) := h ((i:ℝ)+1)⁻¹ (by positivity) i
  choose T ht p low four using ex
  have hn : Tendsto (fun i => (T i).n) atTop atTop := tendsto_atTop_mono ht tendsto_id
  refine ⟨T,hn,p,four,?_⟩
  have z : Tendsto (fun i : ℕ => ((i:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have l := (tendsto_const_nhds (x := ((4:ℝ)^k)⁻¹)).sub z
  rw [sub_zero] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le l
    ((odd_carousel_binomial_ratio_tendsto k (by omega)).comp hn) low ?_
  intro i
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((T i).upper
    (show Odd (2*k+1) from ⟨k,by omega⟩) (by omega))) (Nat.cast_nonneg _)


variable {T : ℕ → Host}

theorem choose_self (j : ℕ) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun i => ((n i).choose j : ℝ) / (n i : ℝ)^j)
      atTop (𝓝 (1 / (j.factorial:ℝ))) := by
  have one : Tendsto (fun i => (n i:ℝ) / n i) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    exact (div_self (by exact_mod_cast hi.ne' : (n i:ℝ) ≠ 0)).symm
  simpa only [one_pow] using choose_limit j hn hn one

theorem norm_copies (hn : Tendsto (fun i => (T i).n) atTop atTop)
    (hc : Tendsto (fun i => (T i).den (2*k+1)) atTop (𝓝 (((4:ℝ)^k)⁻¹))) :
    Tendsto (fun i => ((T i).C (2*k+1):ℝ) / ((T i).n:ℝ)^(2*k+1)) atTop
      (𝓝 (base (2*k+1))) := by
  have a := hc.mul (choose_self (2*k+1) hn)
  have eq : ((4:ℝ)^k)⁻¹ * (1/((2*k+1).factorial:ℝ)) = base (2*k+1) := by
    rw [base,pow_succ,pow_mul,show (1/2:ℝ)^2 = 4⁻¹ by norm_num,inv_pow]
    ring
  rw [eq] at a
  refine a.congr' ?_
  filter_upwards [hn.eventually (eventually_ge_atTop (2*k+1))] with i hi
  dsimp only [Host.den]
  rw [div_mul_div_cancel₀ (by exact_mod_cast (Nat.choose_pos hi).ne')]

theorem norm_loss (hk : 2 < k) (hn : Tendsto (fun i => (T i).n) atTop atTop)
    (hc : Tendsto (fun i => (T i).den (2*k+1)) atTop (𝓝 (((4:ℝ)^k)⁻¹))) :
    Tendsto (fun i => (loss (T i).S (2*k+1):ℝ) / ((T i).n:ℝ)^(2*k+1+1)) atTop
      (𝓝 0) := by
  let j := 2*k+1
  have a := (bin_self (2*k+1) hn).sub (norm_copies hn hc)
  rw [sub_self] at a
  simp only [← sub_div] at a
  refine CrRate.loss hn (by omega) a ?_
  intro i
  have hh := loss_bound (T i).hs (show Odd (2*k+1) from ⟨k,by omega⟩) (by omega)
  have q := Int.cast_le (R := ℝ) |>.mpr hh
  push_cast at q
  exact q

theorem norm_faults (hk : 2 < k) (hn : Tendsto (fun i => (T i).n) atTop atTop)
    (hp : ∀ i, Pure (T i).S (2*k+1))
    (hc : Tendsto (fun i => (T i).den (2*k+1)) atTop (𝓝 (((4:ℝ)^k)⁻¹))) :
    Tendsto (fun i => ((faults (T i).S (2*k+1)).card:ℝ) / ((T i).n:ℝ)^(2*k+1+2))
      atTop (𝓝 0) := by
  refine CrRate.faults hn (norm_loss hk hn hc) (fun i => Nat.cast_nonneg _) ?_
  intro i
  have q := Int.cast_le (R := ℝ) |>.mpr (hp i).almost.faults_bound
  push_cast at q
  exact q

noncomputable def Host.load (T : Host) (m : ℕ) : ℤ := ∑ X ∈ deck T.S m, weight T.S X

theorem norm_load (hk : 2 < k) (hn : Tendsto (fun i => (T i).n) atTop atTop)
    (hp : ∀ i, Pure (T i).S (2*k+1))
    (hc : Tendsto (fun i => (T i).den (2*k+1)) atTop (𝓝 (((4:ℝ)^k)⁻¹))) :
    Tendsto (fun i => ((T i).load (2*k+1):ℝ) / ((T i).n:ℝ)^(2*k+1+1))
      atTop (𝓝 0) := by
  refine CrRate.load hn (norm_loss hk hn hc) ?_
  intro i
  have q := Int.cast_le (R := ℝ) |>.mpr (hp i).almost.load_bound
  rw [Int.cast_pow,Int.cast_sub] at q
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat] at q
  exact q


theorem thin (hk : 2 < k) (he : 0 < ε) (he' : ε ≤ 1)
    {P : Host → Prop} (hn : Tendsto (fun i => (T i).n) atTop atTop)
    (hq : ∀ i, (T i).den 4 ≤ 1/2 - ε)
    (hc : Tendsto (fun i => (T i).den (2*k+1)) atTop (𝓝 (((4:ℝ)^k)⁻¹)))
    {b : ℕ} (G : ∀ i, Finset (Finset (T i).V)) (hg : ∀ i, ∀ X ∈ G i, X.card = b)
    (sparse : Tendsto (fun i => ((G i).card:ℝ) / ((T i).n:ℝ)^b) atTop (𝓝 0))
    (cut : ∀ i, ∀ U : Finset (T i).V, (∀ X ∈ G i, ¬ X ⊆ U) → P ((T i).cut U)) :
    model k (ε/2) P := by
  intro δ hd N
  let j := 2*k+1
  let L := ((4:ℝ)^k)⁻¹
  have lhi : ∀ᶠ t : ℕ in atTop, (B j t:ℝ) / (t.choose j:ℝ) < L + ε*δ/16 :=
    (odd_carousel_binomial_ratio_tendsto k (by omega)).eventually
      (gt_mem_nhds (lt_add_of_pos_right _ (by positivity : 0 < ε*δ/16)))
  obtain ⟨t,hi,nt,jt,bt,ft⟩ := (lhi.and ((eventually_ge_atTop N).and
    ((eventually_ge_atTop j).and ((eventually_ge_atTop b).and
      (eventually_ge_atTop 4))))).exists
  have p : (1:ℝ) / b.factorial ≠ 0 := by positivity
  have gsum : Tendsto (fun i => (t.choose b:ℝ) * density (G i) b univ)
      atTop (𝓝 0) := by
    have a := (sparse.div (choose_self b hn) p).const_mul (t.choose b:ℝ)
    rw [zero_div,mul_zero] at a
    refine a.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i li
    have x : (0:ℝ) < (T i).n := Nat.cast_pos.mpr li
    simp only [Pi.div_apply,div_div_div_cancel_right₀ (pow_ne_zero b x.ne'),density,subset_univ,
      filter_true,card_univ]
  have llo : ∀ᶠ i in atTop, L - ε*δ/16 < (T i).den j :=
    hc.eventually (lt_mem_nhds (sub_lt_self _ (by positivity : 0 < ε*δ/16)))
  obtain ⟨i,g,lo,tn⟩ := ((gsum.eventually (gt_mem_nhds
    (show (0:ℝ) < ε/8 by positivity))).and (llo.and (hn.eventually
      (eventually_ge_atTop t)))).exists
  have upper (W : Finset (T i).V) (_ : W ⊆ univ) (wt : W.card = t) :
      density (copies (T i).S j univ) j W ≤ L + ε*δ/16 := by
    rw [← Host.cut_den,Host.den]
    have u := ((T i).cut W).upper (show Odd j from ⟨k,by unfold j;omega⟩)
      (by unfold j;omega)
    rw [Host.cut_n,wt] at u ⊢
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr u) (Nat.cast_nonneg _)).trans hi.le
  have e := exclude_sparse (copies (T i).S j univ) (G i) (copies (T i).S 4 univ)
    (fun _ hx => (mem_copies.mp hx).2.1) (hg i) (fun _ hx => (mem_copies.mp hx).2.1)
    jt bt ft (show t ≤ (univ : Finset (T i).V).card by rw [card_univ]; exact tn) he he' hd
    (by rw [Host.den_eq];exact lo.le) g.le (by rw [Host.den_eq];exact hq i) upper
  obtain ⟨W,_,c,no,low,q⟩ := e
  exact ⟨(T i).cut W,by rw [Host.cut_n,c];exact nt,cut i W no,by rw [Host.cut_den];exact low,
    by rw [Host.cut_den];exact q⟩

theorem model.pure (hk : 2 < k) (he : 0 < ε) (he' : ε ≤ 1)
    (h : model k ε (fun _ => True)) :
    model k (ε/2) (fun T => Pure T.S (2*k+1)) := by
  classical
  obtain ⟨T,hn,_,hq,hc⟩ := h.seq hk
  let m := 2*k+1
  have ho : Odd m := ⟨k,by unfold m;omega⟩
  have hb : 5 ≤ m := by unfold m;omega
  refine thin hk he he' hn hq hc (b := m) (fun i => wrong (T i).S m)
    (fun _ _ hx => (mem_filter.mp hx).2.1) ?_ (fun i _ hw => pure_of_sub (T i).hs ho hb hw)
  have a := (bin_self m hn).sub (norm_copies hn hc)
  rw [sub_self] at a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a
    (fun _ => by positivity) (fun i => ?_)
  have x := wrong_le (T i).hs ho hb
  change _ ≤ (B m (T i).n:ℝ) / ((T i).n:ℝ)^m - ((T i).C m:ℝ) / ((T i).n:ℝ)^m
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (le_sub_iff_add_le.mpr (by exact_mod_cast x)) (by positivity)

theorem model.closed (hk : 2 < k) (he : 0 < ε) (he' : ε ≤ 1)
    (h : model k ε (fun T => Pure T.S (2*k+1))) :
    model k (ε/2) (fun T => Cr.Closed T.S (2*k+1)) := by
  obtain ⟨T,hn,hp,hq,hc⟩ := h.seq hk
  exact thin hk he he' hn hq hc (b := 2*k+1+2) (fun i => faults (T i).S (2*k+1))
    (fun i _ hx => faults_card (T i).hs hx) (norm_faults hk hn hp hc)
    (fun i _ hf => (hp i).closed_sub hf)

end CrSeries

theorem carousel_forcing_closed_reduction {k : ℕ} (hk : 2 < k) {ε : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1) (h : CrSeries.model k ε (fun _ => True)) :
    CrSeries.model k (ε/2/2) (fun T => Cr.Closed T.S (2*k+1)) := by
  exact CrSeries.model.closed hk (by positivity : 0 < ε/2) (by linarith)
    (CrSeries.model.pure hk he he' h)
