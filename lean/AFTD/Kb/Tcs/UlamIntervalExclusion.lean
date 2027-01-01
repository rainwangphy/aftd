import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFixedRatioAnticode
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamSpreadOrdersLoss
import AFTD.Kb.Tcs.UlamSpreadOrdersMeet
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamTransitiveChartCount
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.UlamPacketPair

/-!
# ulam_interval_exclusion

Topic: combinatorics   Node: 0731a77211ce

Provenance: helper lemma. IN-3823, OP-4544. arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. See state/campaigns/ulam_anticode_conjecture/powers.md. Local exclusion in the growing-ratio argument. Refines URepair.exclusion when the target already agrees on most of the fixed set.

Let n=d+t and let v,z be permutations. The reference order v is fixed on t labels V. The order z differs there but agrees on T contained in V with |T|+q≥t. Suppose w>0, 3d≤wq, 2520w≤t, 4q≤t, 168d≤ts and 4s+q<t. Among all n falling d completions of the order on V, the fraction with longest common subsequence shorter than t against z is at least 1 divided by 2^(s+2q+2)(n+1)^(2(s+2q)).
-/

set_option maxHeartbeats 1200000
section

/-! IN-3823, OP-4544. Removing overloaded intervals of target ranks. -/

namespace UIntervals
open Finset
open scoped Classical

variable {α : Type*}

/-- Exterior labels with target ranks in the closed interval from a to b. -/
def targets (X : Finset α) (ρ : α → ℕ) (a b : ℕ) : Finset α :=
  X.filter fun y => a ≤ ρ y ∧ ρ y ≤ b

noncomputable def marked (X : Finset α) (ρ : α → ℕ) (t w : ℕ) : Finset ℕ :=
  (range (t+1)).filter fun x => ∃ a b : ℕ, a ≤ x ∧ x ≤ b ∧ b ≤ t ∧
    w * (b+1-a) < (targets X ρ a b).card

noncomputable def survivors (X : Finset α) (ρ : α → ℕ) (t w : ℕ) : Finset ℕ :=
  range (t+1) \ marked X ρ t w

/-- Pick a longest witness and remove its neighborhood of three times its length.
Every remaining witness uses only labels outside the selected witness. -/
lemma cover_bound (X : Finset α) (ρ : α → ℕ) (w : ℕ) (S : Finset ℕ)
    (cover : ∀ x ∈ S, ∃ a b : ℕ, a ≤ x ∧ x ≤ b ∧
      w * (b+1-a) < (targets X ρ a b).card) :
    w * S.card ≤ 3 * X.card := by
  classical
  induction S using Finset.strongInductionOn generalizing X with
  | _ S ih =>
    by_cases hs : S.Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.mp hs]
    choose! a b lo hi heavy using cover
    obtain ⟨x,hx,longest⟩ := S.exists_max_image (fun i => b i + 1 - a i) hs
    let L := b x + 1 - a x
    let D := Icc (a x - L) (b x + L)
    let T := targets X ρ (a x) (b x)
    have xd : x ∈ D := mem_Icc.mpr
      ⟨(Nat.sub_le _ _).trans (lo x hx), (hi x hx).trans (Nat.le_add_right _ _)⟩
    have dec : S \ D ⊂ S := (ssubset_iff_of_subset sdiff_subset).mpr
      ⟨x,hx,fun h => (mem_sdiff.mp h).2 xd⟩
    have remnant : ∀ y ∈ S \ D, ∃ i j : ℕ, i ≤ y ∧ y ≤ j ∧
        w * (j+1-i) < (targets (X \ T) ρ i j).card := by
      intro y hy
      obtain ⟨ys,yd⟩ := mem_sdiff.mp hy
      refine ⟨a y,b y,lo y ys,hi y ys,(heavy y ys).trans_le (card_le_card ?_)⟩
      intro z hz
      obtain ⟨zx,zlo,zhi⟩ := mem_filter.mp hz
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨zx,?_⟩,zlo,zhi⟩
      intro zt
      obtain ⟨_,low,high⟩ := mem_filter.mp zt
      have yl := lo y ys
      have yh := hi y ys
      have len : b y + 1 - a y ≤ L := longest y ys
      exact yd (mem_Icc.mpr ⟨by omega,by omega⟩)
    have rest := ih _ dec (X \ T) remnant
    have size : (S ∩ D).card ≤ 3 * L := by
      refine (card_le_card (show S ∩ D ⊆ D from inter_subset_right)).trans ?_
      unfold D
      rw [Nat.card_Icc]
      have ax := lo x hx
      have bx := hi x hx
      unfold L
      omega
    have cost : w * (S ∩ D).card ≤ 3 * T.card := by
      calc
        _ ≤ w * (3 * L) := Nat.mul_le_mul_left _ size
        _ = 3 * (w * L) := by ring
        _ ≤ 3 * T.card := Nat.mul_le_mul_left 3 (heavy x hx).le
    have tx : T ⊆ X := filter_subset _ _
    have total : (X \ T).card + T.card = X.card := by
      rw [card_sdiff_of_subset tx, Nat.sub_add_cancel (card_le_card tx)]
    rw [← card_sdiff_add_card_inter S D, Nat.mul_add]
    exact (Nat.add_le_add rest cost).trans_eq (by rw [← Nat.mul_add, total])

lemma marked_bound (X : Finset α) (ρ : α → ℕ) (t w : ℕ) :
    w * (marked X ρ t w).card ≤ 3 * X.card := by
  apply cover_bound X ρ w
  intro x hx
  obtain ⟨a,b,ax,xb,_,high⟩ := (mem_filter.mp hx).2
  exact ⟨a,b,ax,xb,high⟩

lemma marked_card {X : Finset α} (ρ : α → ℕ) (t : ℕ) {w d : ℕ}
    (hw : 0 < w) (hd : X.card ≤ d) :
    (marked X ρ t w).card ≤ 4*d/w := by
  apply (Nat.le_div_iff_mul_le hw).mpr
  rw [Nat.mul_comm]
  exact (marked_bound X ρ t w).trans (by omega)

lemma survivors_budget {X : Finset α} {ρ : α → ℕ} {t w x a b : ℕ}
    (hx : x ∈ survivors X ρ t w) (ax : a ≤ x) (xb : x ≤ b) (bt : b ≤ t) :
    (targets X ρ a b).card ≤ w * (b+1-a) := by
  obtain ⟨xr,xm⟩ := mem_sdiff.mp hx
  exact le_of_not_gt fun h => xm (mem_filter.mpr ⟨xr,a,b,ax,xb,bt,h⟩)

end UIntervals

end

section
namespace UWide
open Finset UBound USlice UIntervals
open scoped Classical

lemma gaps {n t d q w : ℕ} (V T : Pool n) (z : Word n)
    (vt : V.card = t) (xd : (univ \ V).card = d)
    (tv : T ⊆ V) (big : t ≤ T.card + q) (few : 2*q ≤ t)
    (wp : 0 < w) (bill : 3*d ≤ w*q) :
    ∃ S ⊆ V, t ≤ S.card + 2*q ∧ ∃ f : ℕ → ℕ,
      (∀ i j, i < j → j ≤ S.card → f i < f j) ∧
      ∀ i, i ≤ S.card → f i ∈ survivors (univ \ V) (rk z T) T.card w := by
  let I := survivors (univ \ V) (rk z T) T.card w
  have small := marked_bound (univ \ V) (rk z T) T.card w
  rw [xd] at small
  have mc := Nat.le_of_mul_le_mul_left (small.trans bill) wp
  have ie : I.card = T.card + 1 - (marked (univ \ V) (rk z T) T.card w).card := by
    unfold I survivors marked
    rw [card_sdiff_of_subset (filter_subset _ _), card_range]
  have tvc := card_le_card tv
  obtain ⟨S,sv,sc⟩ := exists_subset_card_eq (show I.card-1 ≤ V.card by omega)
  let f (i : ℕ) : ℕ := if h : i < I.card then I.orderEmbOfFin rfl ⟨i,h⟩ else 0
  refine ⟨S,sv,by omega,f,?_,?_⟩
  · intro i j ij js
    have ji : j < I.card := by omega
    simp only [f,dif_pos (ij.trans ji), dif_pos ji]
    exact (I.orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr ij)
  intro i hi
  have ii : i < I.card := by omega
  simp only [f,dif_pos ii]
  exact I.orderEmbOfFin_mem rfl ⟨i,ii⟩

def slots (l : ℕ) (f : ℕ → ℕ) (i j : ℕ) :=
  (range (l+1)).filter fun a => i ≤ f a ∧ f a ≤ j

lemma cap {n w : ℕ} (V T S : Pool n) (z : Word n) (f : ℕ → ℕ)
    (inc : ∀ i j, i < j → j ≤ S.card → f i < f j)
    (surv : ∀ i, i ≤ S.card → f i ∈ survivors (univ \ V) (rk z T) T.card w)
    (fit : 1260*w ≤ S.card) (k : ℕ) (kp : 0 < k) (i j : ℕ) (short : j-i ≤ 4*k)
    (hit : (slots S.card f i j).Nonempty) :
    (slots S.card f i j).card ≤ 6*k ∧
      252*(targets (univ \ V) (rk z T) i (min j T.card)).card ≤ S.card*k := by
  have wide : (slots S.card f i j).card ≤ (Icc i j).card := by
    refine card_le_card_of_injOn f (fun a ha => mem_Icc.mpr (mem_filter.mp ha).2) ?_
    intro a ha b hb e
    have al := mem_range.mp (mem_filter.mp ha).1
    have bl := mem_range.mp (mem_filter.mp hb).1
    rcases lt_trichotomy a b with h|h|h
    · exact ((inc a b h (by omega)).ne e).elim
    · exact h
    exact ((inc b a h (by omega)).ne e.symm).elim
  rw [Nat.card_Icc] at wide
  refine ⟨by omega,?_⟩
  obtain ⟨a,ha⟩ := hit
  obtain ⟨ar,ia,aj⟩ := mem_filter.mp ha
  have ar' := mem_range.mp ar
  have ok := surv a (by omega)
  have fa := mem_range.mp (mem_sdiff.mp ok).1
  have b := survivors_budget ok ia (show f a ≤ min j T.card by omega) (min_le_right _ _)
  calc
    _ ≤ 252*(w*(min j T.card+1-i)) := Nat.mul_le_mul_left _ b
    _ ≤ 252*(w*(5*k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = 1260*w*k := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ fit

end UWide

end

section
namespace UWide
open Finset UBound USlice UThick
open scoped Classical

lemma piece_price {l w N : ℕ} (cap : 252*N ≤ w*(l+1)) :
    2^(l+1)*N.choose l*(2*(3*(l+1))+(l+1)).choose (l+1) ≤ 42*w^l := by
  have second : (2*(3*(l+1))+(l+1)).choose (l+1) ≤ 21^(l+1) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (l+1)^(l+1) from Nat.pow_pos (Nat.succ_pos l))
    rw [← mul_pow]
    exact (quota_choose _ _).trans_eq (by rw [show 3*(2*(3*(l+1))+(l+1)) = 21*(l+1) by ring])
  have first : 42^l*N.choose l ≤ w^l := by
    by_cases pos : l = 0
    · simp [pos]
    have charge : 126*N ≤ w*l := by
      have h := cap.trans (Nat.mul_le_mul_left w (show l+1 ≤ l+l by omega))
      rw [mul_add] at h
      omega
    apply Nat.le_of_mul_le_mul_right _ (show 0 < l^l from Nat.pow_pos (show 0 < l by omega))
    calc
      _ = 42^l*(N.choose l*l^l) := by rw [mul_assoc]
      _ ≤ 42^l*(3*N)^l := Nat.mul_le_mul_left _ (quota_choose _ _)
      _ = (126*N)^l := by rw [← mul_pow, show 42*(3*N) = 126*N by ring]
      _ ≤ (w*l)^l := Nat.pow_le_pow_left charge _
      _ = _ := by rw [mul_pow]
  calc
    _ ≤ 2^(l+1)*N.choose l*21^(l+1) := Nat.mul_le_mul_left _ second
    _ = 42*(42^l*N.choose l) := by
      rw [mul_right_comm, ← mul_pow,show (2:ℕ)*21 = 42 by decide,pow_succ]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ first

def Piece {n : ℕ} (S : Pool n) (J : ℕ → Pool n) (O : ℕ → Finset ℕ) (z : Word n)
    (x : Fin n) (a : Word n) : Prop :=
  ∃ L : Pool n, x ∉ L ∧ L ⊆ J (L.card+1) ∧ Disjoint S (insert x L) ∧
    Same a z (insert x L) ∧ ∀ y ∈ insert x L, rk a S y ∈ O (L.card+1)

lemma piece {n : ℕ} (G : Fam n) (S : Pool n) (J : ℕ → Pool n) (O : ℕ → Finset ℕ)
    (z : Word n) (x : Fin n)
    (fit : ∀ k, 0 < k → (O k).Nonempty → (O k).card ≤ 6*k ∧ 252*(J k).card ≤ S.card*k)
    (fix : Uniform G S) (sp : Spread G S S.card) :
    S.card * (G.filter (Piece S J O z x)).card ≤ 42*G.card := by
  let Y := G.filter (Piece S J O z x)
  change S.card * Y.card ≤ 42*G.card
  by_cases yn : Y.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp yn]
  have one (a : Word n) : ∃ L : Pool n, a ∈ Y → x ∉ L ∧ L ⊆ J (L.card+1) ∧
      Disjoint S (insert x L) ∧ Same a z (insert x L) ∧
      ∀ y ∈ insert x L, rk a S y ∈ O (L.card+1) := by
    by_cases h : a ∈ Y
    · obtain ⟨L,good⟩ := (mem_filter.mp h).2
      exact ⟨L,fun _ => good⟩
    exact ⟨∅,fun i => (h i).elim⟩
  choose tag good using one
  obtain ⟨l,K,ky,kn,b₁,sz⟩ := pinNat Y yn (fun a => (tag a).card)
  have into (a) (ha : a ∈ K) : tag a ∈ (J (l+1)).powersetCard l := by
    refine mem_powersetCard.mpr ⟨?_,sz a ha⟩
    rw [← sz a ha]
    exact (good a (ky ha)).2.1
  obtain ⟨L,lm,F,fk,fn,b₂,eq⟩ := pin K kn tag _ into
    (show ((J (l+1)).powersetCard l).card ≤ (J (l+1)).card.choose l by rw [card_powersetCard])
  have lc := (mem_powersetCard.mp lm).2
  have cond (a) (ha : a ∈ F) : x ∉ L ∧ Disjoint S (insert x L) ∧
      Same a z (insert x L) ∧ ∀ y ∈ insert x L, rk a S y ∈ O (l+1) := by
    obtain ⟨out,_,dis,co,all⟩ := good a (ky (fk ha))
    rw [eq a ha] at out dis co all
    rw [lc] at all
    exact ⟨out,dis,co,all⟩
  obtain ⟨a,ha⟩ := id fn
  obtain ⟨out,dis,_,all⟩ := cond a ha
  have count : (insert x L).card = l+1 := by rw [card_insert_of_notMem out,lc]
  obtain ⟨os,bill⟩ := fit (l+1) (Nat.succ_pos _) ⟨_,all x (mem_insert_self _ _)⟩
  have fg : F ⊆ G := fk.trans (ky.trans (filter_subset _ _))
  obtain ⟨H,hf,_,b₃,uni⟩ := marked_order (h := 3*(l+1)) F S (insert x L) (O (l+1))
    fn dis (by omega) (fun c hc e he => fix c (fg hc) e (fg he))
    (fun c hc e he => (cond c hc).2.2.1.trans (cond e he).2.2.1.symm)
    (fun c hc => (cond c hc).2.2.2)
  have bound := sp H (hf.trans fg) _ dis uni
  rw [count] at b₃ bound
  calc
    _ ≤ S.card * (2^(l+1)*((J (l+1)).card.choose l*
        ((2*(3*(l+1))+(l+1)).choose (l+1)*H.card))) := Nat.mul_le_mul_left _
      (b₁.trans (Nat.mul_le_mul_left _ (b₂.trans (Nat.mul_le_mul_left _ b₃))))
    _ = S.card * (2^(l+1)*(J (l+1)).card.choose l*
        (2*(3*(l+1))+(l+1)).choose (l+1))*H.card := by ring
    _ ≤ S.card * (42*S.card^l)*H.card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (piece_price bill))
    _ = 42*(S.card^(l+1)*H.card) := by rw [pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ bound

noncomputable def bands {n : ℕ} (V T : Pool n) (z : Word n) (x : Fin n) (k : ℕ) :=
  UIntervals.targets (univ \ V) (rk z T) (rk z T x - 2*k) (min (rk z T x + 2*k) T.card)

noncomputable def windows {n : ℕ} (T S : Pool n) (z : Word n) (f : ℕ → ℕ) (x : Fin n) (k : ℕ) :=
  slots S.card f (rk z T x - 2*k) (rk z T x + 2*k)

noncomputable def danger {n : ℕ} (V T S : Pool n) (z : Word n) (f : ℕ → ℕ)
    (a : Word n) : Pool n :=
  (univ \ V).filter fun x => Piece S (bands V T z x) (windows T S z f x) z x a

lemma sparse {n w s : ℕ} (G : Fam n) (V T S : Pool n) (z : Word n) (f : ℕ → ℕ)
    (inc : ∀ i j, i < j → j ≤ S.card → f i < f j)
    (surv : ∀ i, i ≤ S.card → f i ∈ UIntervals.survivors (univ \ V) (rk z T) T.card w)
    (fit : 1260*w ≤ S.card) (pay : 84*(univ \ V).card ≤ S.card*s)
    (fix : Uniform G S) (sp : Spread G S S.card) :
    2*(G.filter fun a => s < (danger V T S z f a).card).card ≤ G.card := by
  let X := univ \ V
  let F (x : Fin n) := G.filter (Piece S (bands V T z x) (windows T S z f x) z x)
  have each (x : Fin n) (_ : x ∈ X) : S.card*(F x).card ≤ 42*G.card := by
    refine piece _ _ _ _ _ _ ?_ fix sp
    intro k kp hit
    exact UWide.cap V T S z f inc surv fit k kp (rk z T x - 2*k) (rk z T x + 2*k) (by omega) hit
  have inc' : ∑ a ∈ G, (danger V T S z f a).card = ∑ x ∈ X, (F x).card := by
    simp only [danger, X, F, card_filter]
    exact sum_comm
  let Y := G.filter fun a => s < (danger V T S z f a).card
  change 2*Y.card ≤ G.card
  by_cases yn : Y.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp yn]
  have xp : 0 < X.card := by
    obtain ⟨a, ha⟩ := id yn
    have sub : danger V T S z f a ⊆ X := filter_subset _ _
    have big : s < (danger V T S z f a).card := (mem_filter.mp ha).2
    exact (Nat.zero_le s).trans_lt (big.trans_le (card_le_card sub))
  have tp : 0 < S.card := Nat.pos_of_mul_pos_right
    ((Nat.mul_pos (by decide : 0 < 84) xp).trans_le pay)
  have low (a : Word n) (ha : a ∈ Y) : 84*X.card < S.card*(danger V T S z f a).card :=
    pay.trans_lt (Nat.mul_lt_mul_of_pos_left (mem_filter.mp ha).2 tp)
  have strict : (2*Y.card)*(42*X.card) < G.card*(42*X.card) := by
    calc
      _ = ∑ _a ∈ Y, 84*X.card := by rw [sum_const, smul_eq_mul]; ring
      _ < ∑ a ∈ Y, S.card*(danger V T S z f a).card := sum_lt_sum_of_nonempty yn low
      _ ≤ ∑ a ∈ G, S.card*(danger V T S z f a).card := sum_le_sum_of_subset (filter_subset _ _)
      _ = ∑ x ∈ X, S.card*(F x).card := by rw [← mul_sum, inc', mul_sum]
      _ ≤ ∑ _x ∈ X, 42*G.card := sum_le_sum each
      _ = X.card * (42*G.card) := by simp
      _ = _ := by ring
  exact (Nat.lt_of_mul_lt_mul_right strict).le

end UWide

end

section

namespace URepair
open UBound Finset USlice

lemma segments {n t : ℕ} (c z : Word n) (V S K : Pool n)
    (vt : V.card = t) (vs : Same c z V) (ss : Same c z S)
    (sub : K ⊆ S) (kn : K.Nonempty) (miss : (V \ S).card ≤ 2*K.card) :
    ∃ k : ℕ, 0 < k ∧ ∃ a b : ℕ, a ≤ b ∧ b ≤ t ∧ b-a ≤ 2*k ∧
      ∃ U ⊆ K, U.card = k ∧ ∀ x ∈ U,
        a ≤ rk c V x ∧ rk c V x ≤ b ∧ a ≤ rk z V x ∧ rk z V x ≤ b := by
  classical
  let W := V ∩ S
  let D := V \ S
  let f := rk c W
  -- Count omitted labels and matched exterior labels in the same gaps of W.
  have pick : ∃ j ∈ K.image f, (D.filter fun x => f x = j).card ≤
      2 * (K.filter fun x => f x = j).card := by
    by_contra! bad
    have excess : 2*K.card < D.card := by
      calc
        _ = 2 * ∑ j ∈ K.image f, (K.filter fun x => f x = j).card :=
          congrArg (fun m : ℕ => 2*m) (card_eq_sum_card_image f K)
        _ = ∑ j ∈ K.image f, 2 * (K.filter fun x => f x = j).card := mul_sum _ _ _
        _ < ∑ j ∈ K.image f, (D.filter fun x => f x = j).card :=
          sum_lt_sum_of_nonempty (kn.image f) bad
        _ = (D.filter fun x => f x ∈ K.image f).card :=
          sum_card_fiberwise_eq_card_filter D (K.image f) f
        _ ≤ _ := card_le_card (filter_subset _ _)
    exact excess.not_ge miss
  obtain ⟨j, hj, charge⟩ := pick
  let U := K.filter fun x => f x = j
  let P := V.filter fun x => f x < j
  let Q := D.filter fun x => f x = j
  have uk : U ⊆ K := filter_subset _ _
  have pv : P ⊆ V := filter_subset _ _
  have qv : Q ⊆ V := (filter_subset _ D).trans sdiff_subset
  have ab : P.card ≤ (P ∪ Q).card := card_le_card subset_union_left
  have bt : (P ∪ Q).card ≤ t := (card_le_card (union_subset pv qv)).trans_eq vt
  have width : (P ∪ Q).card - P.card ≤ 2*U.card := by
    have small : Q.card ≤ 2*U.card := charge
    have bound := card_union_le P Q
    omega
  -- Every V-prefix ending at a member of U contains P and is contained in P ∪ Q.
  have window (a : Word n) (av : Same c a V) (as' : Same c a S)
      (x : Fin n) (hx : x ∈ U) : P.card ≤ rk a V x ∧ rk a V x ≤ (P ∪ Q).card := by
    have eq (y : Fin n) (hy : y ∈ V ∨ y ∈ S) : f y = rk a W y := by
      change rk c W y = rk a W y
      unfold rk
      apply congrArg Finset.card
      apply filter_congr
      intro w hw
      rcases hy with yv | ys
      · exact av w (mem_inter.mp hw).1 y yv
      exact as' w (mem_inter.mp hw).2 y ys
    have xj : rk a W x = j :=
      (eq x (Or.inr (sub (uk hx)))).symm.trans (mem_filter.mp hx).2
    unfold rk
    constructor
    · apply card_le_card
      intro y hy
      obtain ⟨yv, yj⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨yv, UPacket.pos_of_rk (S := W) ?_⟩
      rw [xj, ← eq y (Or.inl yv)]
      exact yj
    apply card_le_card
    intro y hy
    obtain ⟨yv, lt⟩ := mem_filter.mp hy
    by_cases yj : f y < j
    · exact mem_union_left _ (mem_filter.mpr ⟨yv, yj⟩)
    have le : f y ≤ j := by
      rw [eq y (Or.inl yv), ← xj]
      exact UPacket.rk_mono lt.le
    have out : y ∉ S := by
      intro ys
      apply yj
      rw [eq y (Or.inl yv), ← xj]
      exact UPacket.rk_strict (mem_inter.mpr ⟨yv,ys⟩) lt
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨yv,out⟩,
      le_antisymm le (le_of_not_gt yj)⟩)
  have both (x : Fin n) (hx : x ∈ U) :
      P.card ≤ rk c V x ∧ rk c V x ≤ (P ∪ Q).card ∧
      P.card ≤ rk z V x ∧ rk z V x ≤ (P ∪ Q).card := by
    obtain ⟨lo, hi⟩ := window c (Same.refl _ _) (Same.refl _ _) x hx
    exact ⟨lo, hi, window z vs ss x hx⟩
  refine ⟨U.card, ?_, P.card, (P ∪ Q).card, ab, bt, width, U, uk, rfl, both⟩
  obtain ⟨x, hx, fx⟩ := mem_image.mp hj
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,fx⟩⟩
end URepair

end

section

namespace UWide
open UBound Finset

-- The initial k ranks of T account for exactly k predecessors, as in UPacket.arrange.
private lemma count_before {n : ℕ} (v c : Word n) (T : Pool n) (x : Fin n) (k : ℕ)
    (hk : k ≤ T.card)
    (cut : ∀ y ∈ T, pos c y < pos c x ↔ rk v T y < k) :
    rk c T x = k := by
  have inj : Set.InjOn (rk v T) (T : Set (Fin n)) := by
    intro y hy z hz e
    rcases lt_trichotomy (pos v y) (pos v z) with lt|eq|gt
    · exact (((rk_lt (a := v) hy hz).mpr lt).ne e).elim
    · exact pos_inj v eq
    exact (((rk_lt (a := v) hz hy).mpr gt).ne e.symm).elim
  have all : T.image (rk v T) = range T.card := by
    apply eq_of_subset_of_card_le
    · refine image_subset_iff.mpr fun y hy => mem_range.mpr ?_
      have sub := filter_subset (fun z => pos v z < pos v y) T
      exact card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨y,hy,by simp⟩)
    rw [card_range, card_image_of_injOn inj]
  have count : (T.filter fun y => pos c y < pos c x).card = (range k).card := by
    refine Finset.card_bij (fun y _ => rk v T y) ?_ ?_ ?_
    · intro y hy
      obtain ⟨yt,h⟩ := mem_filter.mp hy
      exact mem_range.mpr ((cut y yt).mp h)
    · intro y hy z hz e
      exact inj (mem_filter.mp hy).1 (mem_filter.mp hz).1 e
    intro i hi
    have lt := mem_range.mp hi
    have mem : i ∈ T.image (rk v T) := by
      rw [all]
      exact mem_range.mpr (lt.trans_le hk)
    obtain ⟨y,yt,e⟩ := mem_image.mp mem
    exact ⟨y,mem_filter.mpr ⟨yt,(cut y yt).mpr (e.trans_lt lt)⟩,e⟩
  rw [card_range] at count
  exact count

lemma arrange {n : ℕ} (a v : Word n) (V S T : Pool n)
    (_sv : S ⊆ V) (tv : T ⊆ V) (f : ℕ → ℕ)
    (inc : ∀ i j, i < j → j ≤ S.card → f i < f j)
    (cap : ∀ i, i ≤ S.card → f i ≤ T.card) :
    ∃ c : Word n, Same c v V ∧ Same c a (univ \ V) ∧
      ∀ x ∉ V, rk c T x = f (rk a S x) := by
  classical
  let band (x : Fin n) :=
    if x ∈ V then 2 * rk v T x + 1 else 2 * f (rk a S x)
  let tie (x : Fin n) := if x ∈ V then pos v x else pos a x
  let key (x : Fin n) := band x * (n+1) + tie x
  obtain ⟨c, ord⟩ := UChart.realizing key
  have earlier (x y : Fin n) (lt : band x < band y) : pos c x < pos c y := by
    have low : tie x < n := by
      unfold tie
      split
      · exact (v.symm x).isLt
      exact (a.symm x).isLt
    have step := Nat.mul_le_mul_right (n+1) (show Nat.succ (band x) ≤ band y from lt)
    rw [Nat.succ_mul] at step
    apply ord x y
    unfold key
    omega
  have keep (b : Word n) (D : Pool n) (val : ∀ x ∈ D, tie x = pos b x)
      (mono : ∀ x ∈ D, ∀ y ∈ D, pos b x < pos b y → band x ≤ band y) : Same c b D := by
    have forward (x : Fin n) (hx : x ∈ D) (y : Fin n) (hy : y ∈ D)
        (lt : pos b x < pos b y) : pos c x < pos c y := by
      apply ord x y
      unfold key
      rw [val x hx, val y hy]
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (mono x hx y hy lt)) lt
    intro x hx y hy
    refine ⟨?_, forward x hx y hy⟩
    intro lt
    by_contra! ge
    have ne : pos b y ≠ pos b x :=
      fun e => lt.ne (congrArg (pos c) (pos_inj b e).symm)
    exact lt.asymm (forward y hy x hx (lt_of_le_of_ne ge ne))
  refine ⟨c, keep v V ?_ ?_, keep a (univ \ V) ?_ ?_, ?_⟩
  · intro x hx
    simp only [tie, if_pos hx]
  · intro x hx y hy lt
    simp only [band, if_pos hx, if_pos hy]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (UPacket.rk_mono (S := T) lt.le)) le_rfl
  · intro x hx
    simp only [tie, if_neg (mem_sdiff.mp hx).2]
  · intro x hx y hy lt
    simp only [band, if_neg (mem_sdiff.mp hx).2, if_neg (mem_sdiff.mp hy).2]
    apply Nat.mul_le_mul_left
    rcases (UPacket.rk_mono (S := S) lt.le).eq_or_lt with eq|less
    · exact (congrArg f eq).le
    exact (inc _ _ less (UPacket.rk_bound a S y)).le
  intro x hx
  refine count_before v c T x _ (cap _ (UPacket.rk_bound a S x)) ?_
  intro y hy
  have bx : band x = 2 * f (rk a S x) := by simp only [band, if_neg hx]
  have by' : band y = 2 * rk v T y + 1 := by simp only [band, if_pos (tv hy)]
  constructor
  · intro lt
    by_contra! ge
    exact lt.asymm (earlier x y (by omega))
  intro lt
  exact earlier y x (by omega)

lemma recover {n : ℕ} (a b : Word n) (S E : Pool n)
    (hs : Same a b S) (he : Same a b E) (eq : ∀ x ∈ E, rk a S x = rk b S x) :
    Same a b (S ∪ E) := by
  have one (x : Fin n) (hx : x ∈ E) : Same a b (insert x S) := by
    refine fillRank a b (insert x S) {x} (hs.mono ?_) ?_
    · intro y hy
      obtain ⟨yi,yn⟩ := mem_sdiff.mp hy
      exact (mem_insert.mp yi).resolve_left fun e => yn (mem_singleton.mpr e)
    intro y hy
    have yx := mem_singleton.mp (mem_inter.mp hy).2
    subst y
    simpa [rk,filter_insert] using eq x hx
  intro x hx y hy
  rcases mem_union.mp hx with xs|xe <;> rcases mem_union.mp hy with ys|ye
  · exact hs x xs y ys
  · exact one y ye x (mem_insert_of_mem xs) y (mem_insert_self _ _)
  · exact one x xe x (mem_insert_self _ _) y (mem_insert_of_mem ys)
  exact he x xe y ye

end UWide

end

section
namespace UWide
open UBound Finset USlice
lemma cylinder_spread {n : ℕ} (v : Word n) (V : Pool n) :
    Spread (cylinder v (univ \ V)) V V.card := by
  intro H _ T dis same
  by_cases ne : H.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨c,hc⟩ := ne
  have sub : H ⊆ cylinder c (univ \ (V ∪ T)) := by
    intro e he
    apply mem_cylinder.mpr
    simpa using same e he c hc
  have bound := (card_le_card sub).trans_eq (card_cylinder c (univ \ (V ∪ T)))
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at bound
  have size := card_union_of_disjoint dis
  have room : (V ∪ T).card ≤ n := by simpa using card_le_univ (V ∪ T)
  have low : V.card^T.card ≤ (V ∪ T).card.descFactorial T.card := by
    refine le_trans (Nat.pow_le_pow_left ?_ _) (Nat.pow_sub_le_descFactorial _ _)
    omega
  have eq := Nat.descFactorial_mul_descFactorial (n := n)
    (show n-(V ∪ T).card ≤ n-V.card by omega)
  rw [show n-(n-(V ∪ T).card) = (V ∪ T).card by omega,
    show n-V.card-(n-(V ∪ T).card) = T.card by omega] at eq
  rw [card_cylinder,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  exact (Nat.mul_le_mul low bound).trans_eq eq

end UWide

end

section
namespace UWide
open Finset UBound USlice UIntervals
open scoped Classical

lemma breaks {n t d s : ℕ} (dn : n = d+t) (a c z : Word n) (V T S D : Pool n)
    (f : ℕ → ℕ) (vt : V.card = t) (tv : T ⊆ V) (sv : S ⊆ V)
    (bad : ¬Same c z V) (matchT : Same c z T)
    (small : D.card ≤ s) (far : ∀ x ∈ D, ¬ Close (rk c T x) (rk z T x) (2*s))
    (ord : Same a c (univ \ (V ∪ D)))
    (rank : ∀ x ∈ (univ \ (V ∪ D)), rk c T x = f (rk a S x))
    (safe : D = danger V T S z f a) :
    ulam_lcs n c z < t := by
  by_contra! high
  obtain ⟨J,sub,dc,agree⟩ := deletion c z univ
  let M := univ \ J
  have mc : t ≤ M.card := by
    have lim := dist_of_lcs (d := d) (a := c) (b := z) (by omega)
    unfold M
    rw [card_sdiff_of_subset sub,card_univ,Fintype.card_fin]
    omega
  have vmiss : ¬V ⊆ M := fun h => bad (agree.mono h)
  let Y := M \ V
  have lose : (V \ M).card ≤ Y.card := by
    have a1 := card_sdiff_add_card_inter M V
    have a2 := card_sdiff_add_card_inter V M
    rw [inter_comm V M] at a2
    unfold Y
    omega
  have lost : (T \ M).card ≤ Y.card :=
    (card_le_card (sdiff_subset_sdiff tv (Subset.refl M))).trans lose
  have pos : 0 < Y.card := by
    obtain ⟨x,hx,xm⟩ := not_subset.mp vmiss
    exact (card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,xm⟩⟩).trans_le lose
  let K := Y \ D
  have enough : 0 < K.card ∧ (T \ M).card ≤ 2*K.card := by
    by_cases hit : ∃ x ∈ Y, x ∈ D
    · obtain ⟨x,hx,xd⟩ := hit
      have left := UPacket.match_rank (S := T) agree (mem_sdiff.mp hx).1
      have right := UPacket.match_rank (S := T) agree.symm (mem_sdiff.mp hx).1
      have ct := card_sdiff_add_card_inter T M
      rw [inter_comm T M] at ct
      change _ + (M ∩ T).card ≤ _ at left right
      have fail := far x xd
      unfold Close at fail
      have split := card_sdiff_add_card_inter Y D
      have few := (card_le_card (show Y ∩ D ⊆ D from inter_subset_right)).trans small
      unfold K
      omega
    have eq : K = Y := Subset.antisymm sdiff_subset fun x hx =>
      mem_sdiff.mpr ⟨hx,fun h => hit ⟨x,hx,h⟩⟩
    rw [eq]
    omega
  have km : K ⊆ M := sdiff_subset.trans sdiff_subset
  have free : K ⊆ univ \ (V ∪ D) := by
    intro x hx
    obtain ⟨xy,xd⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_univ x, fun h =>
      xd ((mem_union.mp h).resolve_left (mem_sdiff.mp xy).2)⟩
  obtain ⟨k,hk,i,j,ij,jt,short,U,uk,uc,win⟩ :=
    URepair.segments c z T M K rfl matchT agree km (card_pos.mp enough.1)
      enough.2
  obtain ⟨x,hx⟩ := card_pos.mp (hk.trans_eq uc.symm)
  have uf := uk.trans free
  have outside (y) (hy : y ∈ U) : y ∉ V := fun h =>
    (mem_sdiff.mp (uf hy)).2 (mem_union_left _ h)
  have no := (mem_sdiff.mp (uf hx)).2
  apply no
  apply mem_union_right
  rw [safe]
  apply mem_filter.mpr
  refine ⟨mem_sdiff.mpr ⟨mem_univ _,outside x hx⟩,U.erase x,notMem_erase _ _,?_⟩
  obtain ⟨_,_,lo,hi⟩ := win x hx
  have count : (U.erase x).card+1 = k := by rw [card_erase_add_one hx,uc]
  rw [count,insert_erase hx]
  refine ⟨?_,?_, (ord.mono uf).trans (agree.mono (uk.trans km)),?_⟩
  · intro y hy
    have yu := mem_of_mem_erase hy
    obtain ⟨_,_,yl,yh⟩ := win y yu
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,outside y yu⟩,by omega,by omega⟩
  · exact disjoint_left.mpr fun y ys yu => outside y yu (sv ys)
  intro y hy
  obtain ⟨yl,yh,_⟩ := win y hy
  rw [rank y (uf hy)] at yl yh
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (UPacket.rk_bound a S y)),by omega,by omega⟩

end UWide

end

open UBound Finset USlice UIntervals UWide

theorem ulam_interval_exclusion {n t d q s w : ℕ} (dn : n=d+t)
    (V T : Pool n) (v z : Word n) (vt : V.card = t) (outside : ¬Same z v V)
    (tv : T ⊆ V) (big : t ≤ T.card + q) (co : Same v z T)
    (wp : 0 < w) (bill : 3*d ≤ w*q) (fit : 2520*w ≤ t)
    (few : 4*q ≤ t) (cost : 168*d ≤ t*s)
    (room : 4*s+q < t) :
    n.descFactorial d ≤ 2^(s+2*q+2)*(n+1)^(2*(s+2*q)) *
      ((cylinder v (univ \ V)).filter fun c => ulam_lcs n c z < t).card := by
  classical
  have xd : (univ \ V).card = d := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨S,sv,sc,f,inc,surv⟩ := gaps V T z vt xd tv big (by omega) wp bill
  let G := cylinder v (univ \ S)
  let Y := cylinder v (univ \ V)
  have fixed (a) (ha : a ∈ G) : Same a v S := by simpa using mem_cylinder.mp ha
  have same : Uniform G S := fun a ha b hb => (fixed a ha).trans (fixed b hb).symm
  have sp : Spread G S S.card := cylinder_spread v S
  have size : n.descFactorial d ≤ G.card := by
    have ys : Y.card = n.descFactorial d := by unfold Y; rw [card_cylinder,xd]
    rw [← ys]
    apply card_le_card
    intro a ha
    have av : Same a v V := by simpa using mem_cylinder.mp ha
    exact mem_cylinder.mpr (by simpa using av.mono sv)
  let D := danger V T S z f
  let A := G.filter fun a => s < (D a).card
  have budget : 84*(univ \ V).card ≤ S.card*s := by
    have up := cost.trans (Nat.mul_le_mul_right s (show t ≤ 2*S.card by omega))
    rw [mul_assoc 2] at up
    rw [xd]
    omega
  have ac : 2*A.card ≤ G.card := sparse G V T S z f inc surv (by omega) budget same sp
  let F := G \ A
  have len : G.card ≤ 2*F.card := by
    have sub := card_le_card (show G ∩ A ⊆ A from inter_subset_right)
    have := card_sdiff_add_card_inter G A
    unfold F
    omega
  have fn : F.Nonempty := by
    have pos : 0 < n.descFactorial d := Nat.descFactorial_pos.mpr (by omega)
    exact card_pos.mp (by omega)
  have fg : F ⊆ G := sdiff_subset
  have small (a) (ha : a ∈ F) : (D a).card ≤ s := le_of_not_gt fun h =>
    (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨fg ha,h⟩)
  let P (a) := D a ∪ (V \ S)
  have psmall (a) (ha : a ∈ F) : (P a).card ≤ s+2*q := by
    apply (card_union_le _ _).trans
    rw [card_sdiff_of_subset sv]
    have := small a ha
    omega
  obtain ⟨R,L,lf,bd,pins,inj⟩ := URepair.pind F fn P psmall
  let E := univ \ (V ∪ R)
  let Z := Y.filter fun c => ulam_lcs n c z < t
  have move (a : Word n) : ∃ c : Word n, a ∈ L →
      c ∈ Z ∧ Same a c E ∧ ∀ x ∈ E, rk c T x = f (rk a S x) := by
    by_cases al : a ∈ L
    swap
    · exact ⟨a,fun h => (al h).elim⟩
    have af := lf al
    have ag := fg af
    have vd : Disjoint V (D a) := disjoint_left.mpr fun _ h hx =>
      (mem_sdiff.mp (mem_filter.mp hx).1).2 h
    have vmax (i) (hi : i ≤ S.card) : f i ≤ T.card :=
      Nat.le_of_lt_succ (mem_range.mp (mem_sdiff.mp (surv i hi)).1)
    obtain ⟨b,bv,ba,slot⟩ := arrange a v V S T sv tv f inc vmax
    obtain ⟨c,still,far⟩ := URepair.sendfar (k := 2*s) b z T (D a)
      (vd.mono_left tv) (by omega)
    have sub : V ⊆ univ \ D a := fun _ hx => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp vd hx⟩
    have cv := (still.symm.mono sub).trans bv
    have cy : c ∈ Y := mem_cylinder.mpr (by simpa using cv)
    have bad : ¬ Same c z V := fun h => outside (h.symm.trans cv)
    let X := univ \ (V ∪ D a)
    have xv : X ⊆ univ \ V := sdiff_subset_sdiff (Subset.refl _) subset_union_left
    have xd' : X ⊆ univ \ D a := sdiff_subset_sdiff (Subset.refl _) subset_union_right
    have ex : E ⊆ X := sdiff_subset_sdiff (Subset.refl _) (union_subset_union
      (Subset.refl V) (show D a ⊆ R by rw [← pins a al]; exact subset_union_left))
    have ord : Same a c X := (ba.symm.mono xv).trans (still.mono xd')
    have rank (x) (hx : x ∈ X) : rk c T x = f (rk a S x) :=
      (rank_same still.symm (tv.trans sub) (xd' hx)).trans (slot x (mem_sdiff.mp (xv hx)).2)
    have miss := UWide.breaks dn a c z V T S (D a) f vt tv sv bad ((cv.mono tv).trans co)
      (small a af) far ord rank rfl
    exact ⟨c,fun _ => ⟨mem_filter.mpr ⟨cy,miss⟩,ord.mono ex,fun x hx => rank x (ex hx)⟩⟩
  choose g ok using move
  have into : L.card ≤ Z.card := by
    refine card_le_card_of_injOn g (fun a ha => (ok a ha).1) ?_
    intro a ha b hb eq
    obtain ⟨_,oa,ra⟩ := ok a ha
    obtain ⟨_,ob,rb⟩ := ok b hb
    rw [eq] at oa ra
    have se : univ \ R ⊆ S ∪ E := by
      intro x hx
      obtain ⟨xu,xr⟩ := mem_sdiff.mp hx
      by_cases xv : x ∈ V
      · apply mem_union_left
        by_contra xs
        apply xr
        rw [← pins a ha]
        exact mem_union_right _ (mem_sdiff.mpr ⟨xv,xs⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨xu,fun h => xr ((mem_union.mp h).resolve_left xv)⟩)
    apply inj a ha b hb
    refine Same.mono (recover a b S E (same a (fg (lf ha)) b (fg (lf hb)))
      (oa.trans ob.symm) ?_) se
    intro x hx
    have e := (ra x hx).symm.trans (rb x hx)
    rcases lt_trichotomy (rk a S x) (rk b S x) with h|h|h
    · exact ((inc _ _ h (UPacket.rk_bound b S x)).ne e).elim
    · exact h
    exact ((inc _ _ h (UPacket.rk_bound a S x)).ne e.symm).elim
  calc
    _ ≤ G.card := size
    _ ≤ 2*F.card := len
    _ ≤ 2*(2^(s+2*q+1)*(n+1)^(2*(s+2*q))*L.card) := Nat.mul_le_mul_left _ bd
    _ = 2^(s+2*q+2)*(n+1)^(2*(s+2*q))*L.card := by rw [pow_succ 2 (s+2*q+1)]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ into
