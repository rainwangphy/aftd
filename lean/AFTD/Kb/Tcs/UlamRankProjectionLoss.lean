import AFTD.Prelude
import AFTD.Kb.Tcs.UlamRankProjection
import AFTD.Kb.Tcs.UlamCrossExtensionDeficit
import AFTD.Kb.Tcs.UlamPeakPolicy
import AFTD.Kb.Tcs.UlamAdaptiveExtension
import AFTD.Kb.Tcs.UlamGapMarkSum
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_rank_projection_loss

Topic: combinatorics   Node: 954be7bad38a

Provenance: original. Related work: OP-4544, IN-4064. Conjecture 1 of arXiv:2403.02276 for common length three and Section 6 of arXiv:2612.40620. Auxiliary step toward ulam_three_anticode. See state/campaigns/ulam_three_anticode/projection-loss.md. The auxiliary statement is not asserted by those papers.

For any n let Q be a set of m≥3 of the n labels and x,y in Q, not required distinct. Let F be a permutation family satisfying Anti F (n−3). Assume that for every A⊆F and B⊆F for which dist(a,b,Q)+3≤m for all a∈A and b∈B, URankProjection.bill Q x y A plus URankProjection.bill Q x y B is at most 4(m+1) times m descending m−3. The bill counts each distinct order on Q once with weight 3(m+1)+2r(x)−2r(y) using zero-based ranks within Q. Write R(t) for the sum of pos w t over F. Then 10(3(n+1)|F|+2R(x))+(n+1) times UProjectLoss.savings Q F is at most 10(2(n+1)T+2R(y)), where T is n descending n−3. Savings sums the minimum of 2^(n−m)−1 and twice the number of missing extensions over the different orders on Q occurring in F.
-/

open UBound UGapMark URankProjection Finset
namespace UProjectLoss
noncomputable section
variable {n : ℕ}

def credit (Q : Pool n) (H : Fam n) : ℕ :=
  min (2^(n-Q.card)-1) (2*(n.descFactorial (n-Q.card)-H.card))

def savings (Q : Pool n) (F : Fam n) : ℕ :=
  ∑ k ∈ F.image (code Q), credit Q (chunk Q F k)

def score (Q : Pool n) (H : Fam n) : ℕ :=
  8*(Q.card+1)*peak H Q + (n+1)*(2*H.card+credit Q H)

def bound (Q : Pool n) := 10*(n+1)*n.descFactorial (n-Q.card)

lemma scale (Q : Pool n) :
    (Q.card+1) * (n+1).descFactorial (n-Q.card) =
      (n+1) * n.descFactorial (n-Q.card) := by
  have hn : Q.card ≤ n := by simpa using card_le_univ Q
  have h := Nat.descFactorial_succ (n+1) (n-Q.card)
  rw [show n+1-(n-Q.card)=Q.card+1 by omega,Nat.succ_descFactorial_succ] at h
  exact h.symm

lemma upper {Q : Pool n} {w : Word n} {H : Fam n}
    (hf : ∀ a ∈ H, Same a w Q) : score Q H ≤ bound Q := by
  have incl : Q.card ≤ n := by simpa using card_le_univ Q
  have mx := UGapMark.cap (ulam_peak_policy n) (n-Q.card) Q (by omega) w H hf
  have sub : H ⊆ cylinder w (univ \ Q) := by
    intro a ha
    exact mem_cylinder.mpr (by rw [show (univ : Pool n) \ (univ \ Q) = Q by ext; simp]; exact hf a ha)
  have cnt := card_le_card sub
  rw [card_cylinder,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at cnt
  have p : 2*H.card+credit Q H ≤ 2*n.descFactorial (n-Q.card) := by unfold credit; omega
  have e := (Nat.mul_le_mul_left (Q.card+1) mx).trans_eq (scale Q)
  unfold score bound
  nlinarith only [e,Nat.mul_le_mul_left (n+1) p]

lemma pair {Q : Pool n} (hq : 3 ≤ Q.card) {w v : Word n} {H K : Fam n}
    (hh : H.Nonempty) (kk : K.Nonempty) (hf : ∀ a ∈ H, Same a w Q)
    (kg : ∀ b ∈ K, Same b v Q) (bad : Q.card < UBound.dist w v Q + 3)
    (co : ∀ a ∈ H, ∀ b ∈ K, 3 ≤ ulam_lcs n a b) :
    score Q H + score Q K ≤ bound Q := by
  have mx := ulam_adaptive_extension (p:=1) (t:=3) (by decide) peak (ulam_peak_policy n)
    Q w v bad H K hf kg co
  have cnt := ulam_cross_extension_deficit Q (by decide : 3 ≤ 3) hq w v bad H K hh kk hf kg co
  change H.card + K.card + 2^(n-Q.card) ≤ _ at cnt
  have p : 2*H.card+credit Q H + (2*K.card+credit Q K) ≤
      2*n.descFactorial (n-Q.card) := by
    have : 0 < 2^(n-Q.card) := by positivity
    unfold credit
    omega
  have e := (Nat.mul_le_mul_left (Q.card+1) mx).trans_eq (scale Q)
  unfold score bound
  nlinarith only [e,Nat.mul_le_mul_left (n+1) p]

end
end UProjectLoss
namespace UProjectLoss
noncomputable section
variable {n : ℕ}

lemma rate_num {c m U A W T : ℕ} (hc : m ≤ c ∧ c ≤ 5*m)
    (h : U + m*A ≤ c*A + W) (w : W ≤ m*A) :
    10*m*U + m*T ≤ c*(8*m*A+2*W+T) := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le w
  have u : U + d ≤ c*A := by omega
  nlinarith only [Nat.mul_le_mul_left (10*m) u, Nat.mul_le_mul_right d hc.2,
    Nat.mul_le_mul_right T hc.1, congrArg (fun t => c*t) hd]

lemma rates {Q : Pool n} {x y : Fin n} (hx : x ∈ Q) (hy : y ∈ Q)
    (F : Fam n) (k : Key n) (hk : k ∈ F.image (code Q)) :
    10*(Q.card+1) * expense x y (chunk Q F k) +
      (Q.card+1)*(n+1)*credit Q (chunk Q F k) ≤
        charge Q.card (k x) (k y)*score Q (chunk Q F k) := by
  let H := chunk Q F k
  let c := charge Q.card (k x) (k y)
  let I := range (Q.card+1)
  let r := URankProjection.rate (k x) (k y)
  have b (t) (ht : t ∈ Q) : k t ≤ Q.card := by
    obtain ⟨v,_,rfl⟩ := mem_image.mp hk
    simpa only [code,if_pos ht] using (show rk v Q t ≤ Q.card from UPacket.rk_bound v Q t)
  have cb : Q.card+1 ≤ c ∧ c ≤ 5*(Q.card+1) := by
    have := b x hx
    have := b y hy
    unfold c charge
    omega
  have rc : ∑ i ∈ I, r i = c := unit_rate _ _ _ (b x hx) (b y hy)
  have er : expense x y H = ∑ i ∈ I, r i * UGapMark.mass H Q i := by
    unfold expense
    simp_rw [price_eq hx hy]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [UGapMark.mass,mul_sum]
    exact sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2]
  have ar : ∑ i ∈ I, UGapMark.mass H Q i = (n+1)*H.card := by
    unfold UGapMark.mass I
    rw [sum_comm]
    simp [ulam_gap_mark_sum,mul_comm]
  have h (i) (hi : i ∈ I) :
      r i * UGapMark.mass H Q i + peak H Q ≤ r i * peak H Q + UGapMark.mass H Q i := by
    have rl : 1 ≤ r i := by unfold r URankProjection.rate; omega
    have iu : i ≤ Q.card := Nat.le_of_lt_succ (mem_range.mp hi)
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le rl
    rw [hd]
    nlinarith only [Nat.mul_le_mul_left d (le_peak H Q iu)]
  have u := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,rc,sum_const,show I.card = Q.card+1 by simp [I],
    smul_eq_mul,← er,ar] at u
  have w : (n+1)*H.card ≤ (Q.card+1)*peak H Q := by
    rw [← ar]
    exact (sum_le_sum (s:=I) fun i hi => le_peak H Q (i:=i)
      (Nat.le_of_lt_succ (mem_range.mp hi))).trans_eq (by simp [I])
  change 10*(Q.card+1)*expense x y H + (Q.card+1)*(n+1)*credit Q H ≤ c * score Q H
  unfold score
  convert rate_num (T:=(n+1)*credit Q H) cb u w using 1 <;> ring

end
end UProjectLoss
namespace UProjectLoss
noncomputable section
variable {n : ℕ}

def layer (Q : Pool n) (F : Fam n) (i : ℕ) :=
  F.filter fun w => i < score Q (chunk Q F (code Q w))

lemma layers {Q : Pool n} {x y : Fin n} (hx : x ∈ Q) (hy : y ∈ Q)
    (F : Fam n) :
    10*(Q.card+1)*expense x y F + (Q.card+1)*(n+1)*savings Q F ≤
      ∑ i ∈ range (bound Q), URankProjection.bill Q x y (layer Q F i) := by
  classical
  let V (k : Key n) := score Q (chunk Q F k)
  have cap (k) (hk : k ∈ F.image (code Q)) : V k ≤ bound Q := by
    obtain ⟨w,_,rfl⟩ := mem_image.mp hk
    exact upper (w:=w) belongs
  have id (i) : (layer Q F i).image (code Q) =
      (F.image (code Q)).filter fun k => i < V k := by
    ext k
    simp only [layer,mem_image,mem_filter]
    constructor
    · rintro ⟨w,⟨hw,h⟩,rfl⟩
      exact ⟨⟨w,hw,rfl⟩,h⟩
    rintro ⟨⟨w,hw,rfl⟩,h⟩
    exact ⟨w,⟨hw,h⟩,rfl⟩
  have maps : Set.MapsTo (code Q) ↑F ↑(F.image (code Q)) :=
    fun w hw => mem_image_of_mem _ hw
  unfold expense savings
  rw [← sum_fiberwise_of_maps_to maps,mul_sum,mul_sum,← sum_add_distrib]
  simp only [URankProjection.bill,id,sum_filter]
  rw [sum_comm (s:=range (bound Q))]
  refine sum_le_sum fun k hk => ?_
  rw [← sum_filter]
  refine (rates hx hy F k hk).trans ?_
  have eq : (range (bound Q)).filter (fun i => i < V k) = range (V k) := by
    ext i
    simp only [mem_range,mem_filter]
    exact and_iff_right_of_imp fun h => h.trans_le (cap k hk)
  rw [← sum_filter,eq,sum_const,card_range,smul_eq_mul,mul_comm]

lemma together {Q : Pool n} (hq : 3 ≤ Q.card) (F : Fam n) (ha : Anti F (n-3))
    (i : ℕ) :
    ∀ a ∈ layer Q F i, ∀ b ∈ layer Q F (bound Q-1-i),
      UBound.dist a b Q + 3 ≤ Q.card := by
  intro a af b bg
  have a1 := mem_filter.mp af
  have b1 := mem_filter.mp bg
  by_contra! bad
  have sub (w) (hw : w ∈ F) : (chunk Q F (code Q w)).Nonempty :=
    ⟨w,mem_filter.mpr ⟨hw,rfl⟩⟩
  have size : Q.card ≤ n := by simpa using card_le_univ Q
  have lim := pair hq (sub a a1.1) (sub b b1.1) belongs belongs bad
    (fun f hf g hg => by
      have := ha f (mem_filter.mp hf).1 g (mem_filter.mp hg).1
      omega)
  omega

lemma estimate {Q : Pool n} (hq : 3 ≤ Q.card) {x y : Fin n} (hx : x ∈ Q) (hy : y ∈ Q)
    (F : Fam n) (ha : Anti F (n-3)) (D : ℕ)
    (test : ∀ A ⊆ F, ∀ B ⊆ F, (∀ a ∈ A, ∀ b ∈ B, UBound.dist a b Q + 3 ≤ Q.card) →
        URankProjection.bill Q x y A + URankProjection.bill Q x y B ≤ D) :
    2*(10*(Q.card+1)*expense x y F + (Q.card+1)*(n+1)*savings Q F) ≤ bound Q * D := by
  let L := bound Q
  rw [two_mul]
  refine (Nat.add_le_add (layers hx hy F) (layers hx hy F)).trans ?_
  have eq : (∑ j ∈ range L, URankProjection.bill Q x y (layer Q F j)) =
      ∑ i ∈ range L, URankProjection.bill Q x y (layer Q F (L-1-i)) := by
    symm
    refine sum_nbij (fun i => L-1-i) ?_ ?_ ?_ fun _ _ => rfl
    · intro i hi
      simp only [mem_range] at hi ⊢
      omega
    · intro i hi j hj e
      simp only [mem_coe,mem_range] at hi hj
      change L-1-i = L-1-j at e
      omega
    intro i hi
    simp only [mem_coe,mem_range] at hi
    exact ⟨L-1-i,mem_range.mpr (by omega),by change L-1-(L-1-i) = i; omega⟩
  conv_lhs => rhs; rw [eq]
  rw [← sum_add_distrib]
  have sz : L * D = ∑ _i ∈ range L, D := by simp
  rw [sz]
  exact sum_le_sum fun i _ => test _ (filter_subset _ _) _ (filter_subset _ _) (together hq F ha i)

end
end UProjectLoss

open UProjectLoss
set_option maxHeartbeats 1200000

theorem ulam_rank_projection_loss {n : ℕ} (Q : Pool n) (hq : 3 ≤ Q.card)
    (x y : Fin n) (hx : x ∈ Q) (hy : y ∈ Q) (F : Fam n) (ha : Anti F (n-3))
    (test : ∀ A ⊆ F, ∀ B ⊆ F, (∀ a ∈ A, ∀ b ∈ B, UBound.dist a b Q + 3 ≤ Q.card) →
      URankProjection.bill Q x y A + URankProjection.bill Q x y B ≤ 4*(Q.card+1)*Q.card.descFactorial (Q.card-3)) :
    10*(3*(n+1)*F.card + 2*(∑ w ∈ F, pos w x)) + (n+1)*savings Q F ≤
      10*(2*(n+1)*n.descFactorial (n-3) + 2*(∑ w ∈ F, pos w y)) := by
  have sn : Q.card ≤ n := by simpa using card_le_univ Q
  have u := estimate hq hx hy F ha _ test
  unfold bound at u
  have fact : Q.card.descFactorial (Q.card-3) * n.descFactorial (n-Q.card) =
      n.descFactorial (n-3) := by
    have h := Nat.descFactorial_mul_descFactorial (n:=n) (m:=n-3) (k:=n-Q.card) (by omega)
    rw [show n-(n-Q.card) = Q.card by omega,show n-3-(n-Q.card) = Q.card-3 by omega] at h
    nlinarith only [h]
  have total : expense x y F + 2*(∑ w ∈ F, pos w y) =
      3*(n+1)*F.card + 2*(∑ w ∈ F, pos w x) := by
    have eq : 3*(n+1)*F.card = ∑ _w ∈ F, 3*(n+1) := by simp [mul_comm]
    rw [eq,mul_sum,mul_sum,expense,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    have h : pos w y < n := (w.symm y).isLt
    unfold charge
    omega
  rw [← total,← fact]
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos Q.card)
  nlinarith only [u]
