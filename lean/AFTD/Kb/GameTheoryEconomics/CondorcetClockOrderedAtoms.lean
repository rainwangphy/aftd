import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockLateRulesOfSigns
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateDriftOfPrices
import AFTD.Kb.GameTheoryEconomics.CondorcetClockResidueSign
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFiveBudget
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFivePrice
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.CondorcetClockQuinticFloor
import AFTD.Kb.GameTheoryEconomics.CondorcetClockTangentChord
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementFive
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementContinuous

/-!
# condorcet_clock_ordered_atoms

Topic: social_choice   Node: d8c086af0f95

Provenance: helper lemma. OP-4157, IN-2762. Private comparison with one shared clock. See state/campaigns/condorcet_four_tools/twenty.md and tangent/layout.md. Exact comparison experiments 78866, 78936, 79121, 79173, 79188 and 79270.

Two certified endpoint tables dominate the continuous retirement cost for every ordered triple of private atoms, every common time and every interpolated position. The cost includes the allowance of 77 trillionths.
-/

section
namespace Packed
open LateSign

/-- The high bit in each of the lowest D digits in radix 2^K. -/
def mask (K D : ℕ) : ℕ :=
  Nat.mul (Nat.pow 2 (Nat.sub K 1))
    (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul K D)) 1) (Nat.sub (Nat.pow 2 K) 1))

def good (K D a : ℕ) : Bool :=
  (Nat.blt 0 K).and (Nat.beq (Nat.land a (mask K D)) 0)

lemma mask_sum {K : ℕ} (h : 0 < K) (D : ℕ) :
    mask K D = 2^(K-1) * ∑ i ∈ Finset.range D, (2^K)^i := by
  have b : 1 < 2^K := Nat.one_lt_pow h.ne' (by decide)
  change 2^(K-1) * ((2^(K*D)-1)/(2^K-1)) = _
  rw [pow_mul,← geom_sum_mul_of_one_le b.le D,Nat.mul_div_cancel _ (by omega)]

lemma mask_succ {K : ℕ} (h : 0 < K) (D : ℕ) :
    mask K (D+1) = 2^K * mask K D + 2^(K-1) := by
  rw [mask_sum h, mask_sum h D, geom_sum_succ]
  ring

lemma low_bits {K : ℕ} (h : 0 < K) (D a : ℕ)
    (m : a &&& mask K D = 0) : dig (2^K) D a = true := by
  induction D generalizing a with
  | zero => rfl
  | succ D ih =>
    rw [mask_succ h] at m
    have e := Nat.two_pow_pred_lt_two_pow h
    have mh := congrArg (fun z => z / 2^K) m
    rw [Nat.and_div_two_pow,Nat.mul_add_div (Nat.two_pow_pos K),
      Nat.div_eq_of_lt e,add_zero,Nat.zero_div] at mh
    have ml := congrArg (fun z => z % 2^K) m
    rw [Nat.and_mod_two_pow,Nat.mul_add_mod,Nat.mod_eq_of_lt e,Nat.zero_mod] at ml
    have sm : a % 2^K < 2^(K-1) := by
      by_contra! h₁
      have h₂ : a % 2^K < 2^(K-1+1) := by
        rw [Nat.sub_add_cancel h]
        exact Nat.mod_lt _ (Nat.two_pow_pos K)
      have t := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h₁ h₂
      have eq := congrArg (fun z => z.testBit (K-1)) ml
      rw [Nat.testBit_and,t,Nat.testBit_two_pow_self,Nat.zero_testBit] at eq
      contradiction
    have below : 2*(a % 2^K) < 2^K := by
      have hh := Nat.mul_lt_mul_of_pos_left sm (by decide : 0 < 2)
      rwa [← pow_succ',Nat.sub_add_cancel h] at hh
    change (Nat.blt (2*(a % 2^K)) (2^K) && dig (2^K) D (a/2^K)) = true
    rw [Bool.and_eq_true]; exact ⟨Nat.blt_eq.mpr below,ih _ mh⟩

lemma dig_of_good {K D a : ℕ} (h : good K D a = true) : dig (2^K) D a = true := by
  unfold good at h
  simp only [Bool.and_eq_true,Nat.blt_eq] at h
  exact low_bits h.1 D a (Nat.eq_of_beq_eq_true h.2)

noncomputable def one (K D : ℕ) : LateSign.Ring ℕ :=
  { pack K D with
    nn := good K D
    rel_nn := fun x a r n d hx hk h hp =>
      (pack K D).rel_nn x a r n d hx hk (dig_of_good h) hp }

lemma vars_one (K D : ℕ) : vars 1 _ (one K D) := vars_pack K D
lemma one_mono (K D : ℕ) : Mono (one K D) := pack_mono K D

end Packed
namespace Packed
open LateSign
set_option maxHeartbeats 3000000

/-- Decode a block of f coefficients. The residual congruence retains every
higher block, including the carry a negative coefficient could have caused. -/
lemma block (B : ℕ) (hB : 0 < B) (x : ℝ) (hx : 0 ≤ x) (f s : ℕ) (l : List ℤ) (n : ℕ) (z : ℤ)
    (h : ev B l + (B:ℤ)^f*z ≡ n [ZMOD (B:ℤ)^(f+s)])
    (hn : 2*nrm l < B) (hl : l.length ≤ f) (d : dig B (f+s) n = true) :
    0 ≤ rv x l ∧ ∃ m : ℕ, z ≡ m [ZMOD (B:ℤ)^s] ∧ dig B s m = true := by
  induction f generalizing l n with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    simp only [Nat.zero_add,ev,pow_zero,one_mul,zero_add] at h d
    exact ⟨le_refl _,n,h,d⟩
  | succ f ih =>
    rw [Nat.succ_add] at h d
    obtain ⟨c,t,he,hs,hr,ht⟩ : ∃ (c : ℤ) (t : List ℤ),
        ev B l = c + B * ev B t ∧ nrm l = c.natAbs + nrm t ∧ rv x l = c + x * rv x t ∧
        t.length ≤ f := by
      cases l with
      | nil => exact ⟨0, [], by simp [ev], by simp [nrm], by simp [rv], by simp⟩
      | cons a p => exact ⟨a,p,rfl,rfl,rfl,by simpa using hl⟩
    rw [he,pow_succ' (B:ℤ) f] at h
    rw [hr]
    rw [hs] at hn
    have d' : (Nat.blt (2*(n%B)) B && dig B (f+s) (n/B)) = true := d
    simp only [Bool.and_eq_true,Nat.blt_eq] at d'
    have bp : (0:ℤ) < B := by exact_mod_cast hB
    have e : (n:ℤ) = (n%B:ℕ) + B*(n/B:ℕ) := by exact_mod_cast (Nat.mod_add_div n B).symm
    obtain ⟨k,hk⟩ := h.dvd
    rw [pow_succ'] at hk
    have ca : 2*|c| < B := by
      rw [← Int.natCast_natAbs c]
      exact_mod_cast (by omega : 2*c.natAbs < B)
    have d0 : 2*((n%B:ℕ):ℤ) < B := by exact_mod_cast d'.1
    have dp : (0:ℤ) ≤ ((n%B:ℕ):ℤ) := Int.natCast_nonneg _
    have c4 := neg_abs_le c
    have c5 := le_abs_self c
    have g : ((n%B:ℕ):ℤ)-c = B*((B:ℤ)^(f+s)*k+ev B t+(B:ℤ)^f*z-(n/B:ℕ)) := by
      linear_combination hk-e
    have r : (B:ℤ)^(f+s)*k+ev B t+(B:ℤ)^f*z-(n/B:ℕ) = 0 := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with g'|g'
      · have : (B:ℤ)*((B:ℤ)^(f+s)*k+ev B t+(B:ℤ)^f*z-(n/B:ℕ)) ≤ B*(-1) :=
          mul_le_mul_of_nonneg_left (by omega) bp.le
        linarith
      · have : (B:ℤ)*1 ≤ B*((B:ℤ)^(f+s)*k+ev B t+(B:ℤ)^f*z-(n/B:ℕ)) :=
          mul_le_mul_of_nonneg_left (by omega) bp.le
        linarith
    have cz : 0 ≤ c := by rw [r,mul_zero] at g; linarith
    have a := ih t (n/B) (Int.modEq_iff_dvd.mpr ⟨k,by linear_combination -r⟩) (by omega) ht d'.2
    exact ⟨add_nonneg (Int.cast_nonneg cz) (mul_nonneg hx a.1),a.2⟩

/-- The inner polynomial is evaluated on integers here. At this intermediate
stage the sign check is only used for constant polynomials. -/
noncomputable def raw (B : ℤ) : LateSign.Ring ℤ where
  add := (· + ·)
  mul := (· * ·)
  int := id
  var := fun _ => B
  vd := fun _ => 1
  nn := fun a => decide (0 ≤ a)
  ok := fun _ d => Nat.beq d 0
  rel := fun x a r n d => ∃ l, ev B l = a ∧ nrm l ≤ n ∧ l.length ≤ d+1 ∧ rv (x 0) l = r
  rel_mono := by
    rintro x a r n d n' d' ⟨l,h1,h2,h3,h4⟩ hn hd
    exact ⟨l,h1,h2.trans hn,by omega,h4⟩
  rel_add := by
    rintro x a b r s n k d ⟨l,h1,h2,h3,h4⟩ ⟨m,g1,g2,g3,g4⟩
    obtain ⟨t1,t2,t3⟩ := adl_ok B (x 0) l m
    exact ⟨adl l m,by rw [t1,h1,g1],t3.trans (Nat.add_le_add h2 g2),
      (adl_len l m).trans (max_le h3 g3),by rw [t2,h4,g4]⟩
  rel_mul := by
    rintro x a b r s n k d e ⟨l,h1,h2,h3,h4⟩ ⟨m,g1,g2,g3,g4⟩
    obtain ⟨t1,t2,t3⟩ := mll_ok B (x 0) l m
    exact ⟨mll l m,by rw [t1,h1,g1],t3.trans (Nat.mul_le_mul h2 g2),
      mll_len l m d e h3 g3,by rw [t2,h4,g4]⟩
  rel_int := fun x z => ⟨[z],by simp [ev],by simp [nrm],by simp,by simp [rv]⟩
  rel_nn := by
    rintro x a r n d _ hk h ⟨l,h1,_,h3,h4⟩
    have hd := Nat.eq_of_beq_eq_true hk
    have ha := of_decide_eq_true h
    rw [← h4]
    cases l with
    | nil => simp [rv]
    | cons c t =>
      have : t = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h3; omega)
      subst t
      simp only [ev,mul_zero,add_zero] at h1
      simp only [rv,mul_zero,add_zero]
      rw [h1]
      exact Int.cast_nonneg ha

lemma adl_eq (B : ℤ) (p q : List ℤ) : addL (raw B) p q = adl p q := by
  induction p generalizing q with
  | nil => rfl
  | cons a p ih =>
    cases q with
    | nil => rfl
    | cons b q =>
      change (a+b) :: addL (raw B) p q = (a+b) :: adl p q
      rw [ih]

lemma scl_eq (B a : ℤ) (q : List ℤ) : smulL (raw B) a q = scl a q := by
  induction q with
  | nil => rfl
  | cons b q ih =>
    change (a*b) :: smulL (raw B) a q = (a*b) :: scl a q
    rw [ih]

lemma eval_mulL (B X : ℤ) (p q : List ℤ) :
    ev X (mulL (raw B) p q) = ev X p * ev X q := by
  induction p with
  | nil => simp [mulL,ev]
  | cons a p ih =>
    cases p with
    | nil =>
      change ev X (smulL (raw B) a q) = _
      rw [scl_eq,(scl_ok X 0 a q).1]
      simp [ev]
    | cons b t =>
      change ev X (addL (raw B) (smulL (raw B) a q) (0 :: mulL (raw B) (b :: t) q)) = _
      rw [adl_eq,scl_eq,(adl_ok X 0 _ _).1,(scl_ok X 0 _ _).1]
      simp only [ev,ih]
      ring

lemma len_mulL (B : ℤ) (p q : List ℤ) (d e : ℕ) (hp : p.length ≤ d+1) (hq : q.length ≤ e+1) :
    (mulL (raw B) p q).length ≤ d+e+1 := by
  induction p generalizing d with
  | nil => exact Nat.zero_le _
  | cons a p ih =>
    cases p with
    | nil =>
      change (smulL (raw B) a q).length ≤ _
      rw [scl_eq,scl_len]
      omega
    | cons b t =>
      change (addL (raw B) (smulL (raw B) a q) (0 :: mulL (raw B) (b :: t) q)).length ≤ _
      rw [adl_eq,scl_eq]
      apply (adl_len _ _).trans
      rw [scl_len,List.length_cons]
      simp only [List.length_cons] at hp
      have m := ih (d-1) (by simp only [List.length_cons]; omega)
      exact max_le (by omega) (by omega)

lemma nonneg_rows (B : ℕ) (bp : 0 < B) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (D E : ℕ) (p : List ℤ) (a n d : ℕ) (r : ℝ)
    (h : ev ((B:ℤ)^D) p ≡ a [ZMOD (B:ℤ)^(D*E)])
    (hn : 2*n < B) (hd : d < D) (hl : p.length ≤ E)
    (hr : hrel (raw B) x p r n d) (ok : dig B (D*E) a = true) : 0 ≤ r := by
  induction p generalizing E a n r with
  | nil => simp only [hrel] at hr; rw [hr]
  | cons c p ih =>
    obtain ⟨s,t,u,v,h1,h2,rfl,h3⟩ := hr
    obtain ⟨l,h₀,h₁,h₂,h₃⟩ := h1
    cases E with
    | zero => simp at hl
    | succ E =>
      rw [Nat.mul_succ,Nat.add_comm (D*E) D] at h ok
      rw [ev,← h₀] at h
      have m := block B bp (x 1) (hx 1) D (D*E) l a (ev ((B:ℤ)^D) p) h (by omega) (by omega) ok
      obtain ⟨b,hb,db⟩ := m.2
      have z : 0 ≤ s := by rw [← h₃]; exact m.1
      have t0 := ih E b v t hb (by omega) (by simpa using hl) h2 db
      exact add_nonneg z (mul_nonneg (hx 0) t0)

def yx (x : ℕ → ℝ) : ℕ → ℝ := fun i => if i = 0 then x 1 else x 0

noncomputable def posBits (K F : ℕ) : ℤ → Bool :=
  Int.rec (good K F) (fun _ => false)

lemma posBits_sound (K F : ℕ) (v : ℤ) (ok : posBits K F v = true) :
    ∃ n : ℕ, v = (n:ℤ) ∧ dig (2^K) F n = true := by
  cases v with
  | ofNat n => exact ⟨n,rfl,dig_of_good ok⟩
  | negSucc n => cases ok

/-- Two variables in one integer. Variable 0 occupies consecutive slots and
variable 1 occupies slots spaced D apart. The first degree is recorded by
Po.d and the second degree by the second component of this ring. -/
noncomputable def two (K D E : ℕ) : LateSign.Ring (ℤ × ℕ) where
  add := fun a b => (Int.add a.1 b.1,nmax a.2 b.2)
  mul := fun a b => (Int.mul a.1 b.1,Nat.add a.2 b.2)
  int := fun z => (z,0)
  var := fun i => cond (Nat.beq i 0) (Int.ofNat (Nat.pow 2 K),0) (Int.ofNat (Nat.pow 2 (Nat.mul K D)),1)
  vd := fun i => cond (Nat.beq i 0) 1 0
  nn := fun a => (Nat.blt a.2 E).and (posBits K (Nat.mul D E) a.1)
  ok := fun n d => (Nat.blt (Nat.mul 2 n) (Nat.pow 2 K)).and (Nat.blt d D)
  rel := fun x a r n d => ∃ p, ev (((2^K:ℕ):ℤ)^D) p = a.1 ∧
    p.length ≤ a.2+1 ∧ hrel (raw (2^K:ℕ)) (yx x) p r n d
  rel_mono := by
    rintro x a r n d n' d' ⟨p,h1,h2,h3⟩ hn hd
    exact ⟨p,h1,h2,hrel_mono _ _ _ _ _ _ _ _ h3 hn hd⟩
  rel_add := by
    rintro x a b r s n m d ⟨p,h1,h2,h3⟩ ⟨q,g1,g2,g3⟩
    refine ⟨addL (raw (2^K:ℕ)) p q,?_,?_,hrel_add _ _ _ _ _ _ _ _ _ h3 g3⟩
    · rw [adl_eq,(adl_ok _ 0 p q).1,h1,g1]; rfl
    · change _ ≤ nmax a.2 b.2 + 1
      rw [adl_eq]
      have m := le_nmax a.2 b.2
      exact (adl_len _ _).trans (max_le (by omega) (by omega))
  rel_mul := by
    rintro x a b r s n m d e ⟨p,h1,h2,h3⟩ ⟨q,g1,g2,g3⟩
    refine ⟨mulL (raw (2^K:ℕ)) p q,?_,len_mulL _ _ _ _ _ h2 g2,hrel_mul _ _ _ _ _ _ _ _ _ _ h3 g3⟩
    rw [eval_mulL,h1,g1]; rfl
  rel_int := by
    intro x z
    refine ⟨[z],?_,le_refl _,?_⟩
    · simp only [ev,mul_zero,add_zero]
    · exact ⟨_,0,_,0,(raw (2^K:ℕ)).rel_int _ z,rfl,by simp,le_rfl⟩
  rel_nn := by
    rintro x a r n d hx hk h ⟨p,h1,h2,h3⟩
    have hk : (Nat.blt (2*n) (2^K) && Nat.blt d D) = true := hk
    have h : (Nat.blt a.2 E && posBits K (D*E) a.1) = true := h
    simp only [Bool.and_eq_true,Nat.blt_eq] at hk h
    obtain ⟨m,eq,sg⟩ := posBits_sound _ _ _ h.2
    refine nonneg_rows (2^K) (Nat.two_pow_pos K) (yx x) ?_ D E p m n d r ?_ hk.1 hk.2
      (h2.trans h.1) h3 sg
    · intro i
      unfold yx
      split <;> exact hx _
    · rw [h1,eq]

lemma vars_two (K D E : ℕ) : vars 2 _ (two K D E) := by
  intro x i hi
  interval_cases i
  · refine ⟨[(2^K:ℕ)],?_,le_refl _,?_⟩
    · simp only [ev,mul_zero,add_zero]; rfl
    · refine ⟨x 0,0,1,0,?_,rfl,by simp,le_rfl⟩
      exact ⟨[0,1],by simp [ev],by simp [nrm],le_refl _,by simp [rv,yx]⟩
  · refine ⟨[0,1],?_,le_refl _,?_⟩
    · simp only [ev,mul_zero,add_zero,mul_one,zero_add]
      change _ = ((2^(K*D):ℕ):ℤ)
      have hh : ((2^(K*D):ℕ):ℤ) = ((2^K:ℕ):ℤ)^D := by rw [pow_mul (2:ℕ),Nat.cast_pow]
      rw [hh]
    · refine ⟨0,1,0,1,?_,⟨1,0,1,0,?_,rfl,by simp,le_rfl⟩,by simp [yx],le_refl _⟩
      · exact ⟨[0],by simp [ev],by simp [nrm],le_refl _,by simp [rv]⟩
      · exact ⟨[1],by simp [ev],by simp [nrm],le_refl _,by simp [rv]⟩

lemma two_mono (K D E : ℕ) : Mono (two K D E) := by
  intro n n' d h k
  have k : (Nat.blt (2*n) (2^K) && Nat.blt d D) = true := k
  change (Nat.blt (2*n') (2^K) && Nat.blt d D) = true
  simp only [Bool.and_eq_true,Nat.blt_eq] at k ⊢
  exact ⟨by omega,k.2⟩
end Packed
end

section
namespace Dense
open LateSign Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

/-- The encoded exponent can be shared by several terms provided that
they have the same real monomial value. Decode one coefficient at a time. -/
lemma slot_sign {ι : Type} (B : ℕ) (bp : 0 < B) (F : ℕ) (s : Finset ι) (k : ι → ℕ)
    (c : ι → ℤ) (w : ι → ℝ) (n : ℕ)
    (h : (∑ i ∈ s, c i*(B:ℤ)^(k i)) ≡ n [ZMOD (B:ℤ)^F])
    (norm : 2*(∑ i ∈ s, (c i).natAbs) < B)
    (small : ∀ i ∈ s, k i < F)
    (nn : ∀ i ∈ s, 0 ≤ w i)
    (same : ∀ i ∈ s, ∀ j ∈ s, k i = k j → w i = w j)
    (good : dig B F n = true) : 0 ≤ ∑ i ∈ s, (c i:ℝ)*w i := by
  induction F generalizing s k n with
  | zero =>
    have hs : s = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => Nat.not_lt_zero _ (small i hi)
    rw [hs,sum_empty]
  | succ F ih =>
    let t := s.filter fun i => k i = 0
    let u := s.filter fun i => ¬ k i = 0
    let a := ∑ i ∈ t, c i
    let b := ∑ i ∈ u, c i * (B:ℤ)^(k i - 1)
    have tu {α : Type} [AddCommMonoid α] (f : ι → α) :
        ∑ i ∈ s, f i = ∑ i ∈ t, f i + ∑ i ∈ u, f i :=
      (sum_filter_add_sum_filter_not s (fun i => k i = 0) f).symm
    have eq : ∑ i ∈ s, c i*(B:ℤ)^(k i) = a + B*b := by
      rw [tu]
      congr 1
      · exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2,pow_zero,mul_one]
      · unfold b
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        have e : (B:ℤ)^(k i) = B*(B:ℤ)^(k i-1) := by
          rw [← pow_succ',Nat.sub_add_cancel (Nat.pos_of_ne_zero (mem_filter.mp hi).2)]
        rw [e]; ring
    rw [tu] at norm
    have smallA : 2*a.natAbs < B := by
      have h1 : (a.natAbs:ℤ) ≤ ((∑ i ∈ t, (c i).natAbs):ℕ) := by
        rw [Int.natCast_natAbs,Nat.cast_sum]
        simp only [Int.natCast_natAbs]
        exact abs_sum_le_sum_abs c t
      have : a.natAbs ≤ ∑ i ∈ t, (c i).natAbs := by exact_mod_cast h1
      omega
    rw [eq,Nat.add_comm F 1] at h
    rw [Nat.add_comm F 1] at good
    have read := Packed.block B bp 0 le_rfl 1 F [a] n b
      (by simpa only [ev,mul_zero,add_zero,pow_one] using h)
      (by simpa only [nrm,add_zero] using smallA) le_rfl good
    have ha : 0 ≤ (a:ℝ) := by simpa [rv] using read.1
    rw [tu]
    apply add_nonneg
    · rcases t.eq_empty_or_nonempty with ht|⟨j,hj⟩
      · rw [ht,sum_empty]
      have js := mem_filter.mp hj
      refine le_trans (mul_nonneg ha (nn j js.1)) ?_
      unfold a
      rw [Int.cast_sum,sum_mul]
      exact le_of_eq (sum_congr rfl fun i hi => by
        rw [same j js.1 i (mem_filter.mp hi).1 (js.2.trans (mem_filter.mp hi).2.symm)])
    · obtain ⟨m,hm,dm⟩ := read.2
      refine ih u (fun i => k i-1) m hm (by omega) ?_ ?_ ?_ dm
      · intro i hi
        have e := mem_filter.mp hi
        have := small i e.1
        omega
      · exact fun i hi => nn i (mem_filter.mp hi).1
      · intro i hi j hj e
        have u1 := mem_filter.mp hi
        have u2 := mem_filter.mp hj
        exact same i u1.1 j u2.1 (by omega)

/-- The last coordinate is the degree in the independent parameter. -/
structure Ex where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  q : ℕ

def deg (p : Ex) := p.a+p.b+p.c+p.d+p.e
def val (m : ℕ) (x : ℕ → ℝ) (p : Ex) :=
  x 0^p.a*x 1^p.b*x 2^p.c*x 3^p.d*x 4^p.e*x m^p.q

def permitted (m : ℕ) (p : Ex) :=
  (m = 3 → p.d = 0 ∧ p.e = 0) ∧ (m = 4 → p.e = 0)

def wt (m : ℕ) (p : Ex) : ℕ :=
  match m with
  | 3 => p.b+6*p.c
  | 4 => p.b+16*p.c+22*p.d
  | _ => p.b+16*p.c+66*p.d+72*p.e

def slots : ℕ → ℕ
  | 3 => 31
  | 4 => 111
  | _ => 361

def code (E m : ℕ) (high : Bool) (p : Ex) : ℕ :=
  cond high (Nat.add (wt m p) (Nat.mul (slots m) p.q)) (Nat.add p.q (Nat.mul E (wt m p)))

def plus (p r : Ex) : Ex :=
  ⟨p.a+r.a,p.b+r.b,p.c+r.c,p.d+r.d,p.e+r.e,p.q+r.q⟩

lemma degree_add (p r : Ex) : deg (plus p r) = deg p + deg r := by simp only [deg,plus]; omega

lemma value_add (m : ℕ) (x : ℕ → ℝ) (p r : Ex) :
    val m x (plus p r) = val m x p * val m x r := by
  simp only [val,plus,pow_add]
  ring

lemma code_add (E m : ℕ) (high : Bool) (p r : Ex) :
    code E m high (plus p r) = code E m high p + code E m high r := by
  have w : wt m (plus p r) = wt m p + wt m r := by
    unfold wt
    split <;> simp only [plus] <;> omega
  cases high
  · change (plus p r).q + E * wt m (plus p r) = (p.q + E * wt m p) + (r.q + E * wt m r)
    rw [w,Nat.mul_add]
    simp only [plus]; omega
  · change wt m (plus p r) + slots m * (plus p r).q =
      wt m p + slots m * p.q + (wt m r + slots m * r.q)
    rw [w]; simp only [plus,Nat.mul_add]; omega

lemma permitted_add (m : ℕ) (p r : Ex) (hp : permitted m p) (hr : permitted m r) :
    permitted m (plus p r) := by
  constructor
  · intro h; simp [plus,(hp.1 h).1,(hp.1 h).2,(hr.1 h).1,(hr.1 h).2]
  · intro h; simp [plus,hp.2 h,hr.2 h]

lemma weight_lt {m : ℕ} {p : Ex} (h : deg p ≤ 5) : wt m p < slots m := by
  unfold wt slots
  unfold deg at h
  split <;> omega

lemma marks4 {b c d B C D : ℕ} (hp : b+c+d ≤ 5) (hr : B+C+D ≤ 5)
    (hw : b+16*c+22*d = B+16*C+22*D) : d ≤ D := by
  by_contra! h
  by_cases k : d = D+1
  · by_cases e : C ≤ c+1 <;> omega
  by_cases k' : d = D+2
  · by_cases e : C ≤ c+2 <;> omega
  have eq : d = D+3 := by omega
  by_cases e : C = c+4 <;> omega

lemma marks5a {b c d e B C D U : ℕ} (hp : b+c+d+e ≤ 5) (hr : B+C+D+U ≤ 5)
    (hw : b+16*c+66*d+72*e = B+16*C+66*D+72*U) : d+e ≤ D+U := by
  by_contra! h
  by_cases k : C ≤ 3
  · omega
  by_cases k' : C = 5
  · have h1 : d+e ≤ 1 := by omega
    by_cases k0 : c = 0 <;> omega
  have eq : d+e = D+U+1 := by omega
  by_cases v : U = 0
  · omega
  by_cases v1 : e = 0 <;> omega

lemma marks5b {b c d e B C D U : ℕ} (hp : b+c+d+e ≤ 5) (hr : B+C+D+U ≤ 5)
    (hw : b+16*c+66*d+72*e = B+16*C+66*D+72*U) (hu : d+e = D+U) : c ≤ C := by
  by_contra! h
  have eq : c = C+1 := by omega
  by_cases k : U ≤ e+2 <;> omega

lemma weight_eq {m : ℕ} {p r : Ex} (hp : deg p ≤ 5) (hd : deg p = deg r)
    (hp' : permitted m p) (hr' : permitted m r) (hw : wt m p = wt m r)
    (hq : p.q = r.q) : p = r := by
  rcases p with ⟨a,b,c,d,e,q⟩
  rcases r with ⟨A,B,C,D,U,Q⟩
  simp only [deg,permitted] at hp hd hp' hr' hq
  obtain rfl := hq
  have j : b+c+d+e ≤ 5 := by omega
  have k : B+C+D+U ≤ 5 := by omega
  unfold wt at hw
  split at hw
  · have h := hp'.1 rfl
    have k := hr'.1 rfl
    dsimp only at hw
    congr 1 <;> omega
  · have h := hp'.2 rfl
    have t := hr'.2 rfl
    dsimp only at hw
    have dj : b+c+d ≤ 5 := by omega
    have dk : B+C+D ≤ 5 := by omega
    have de := le_antisymm (marks4 dj dk hw) (marks4 dk dj hw.symm)
    congr 1 <;> omega
  · dsimp only at hw
    have de := le_antisymm (marks5a j k hw) (marks5a k j hw.symm)
    have ce := le_antisymm (marks5b j k hw de) (marks5b k j hw.symm de.symm)
    congr 1 <;> omega
lemma ordered_lt {a b D E : ℕ} (ha : a < D) (hb : b < E) : a + D*b < D*E := by
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left D hb)
  rw [Nat.mul_succ]
  omega

lemma ordered_eq {a b c d D : ℕ} (ha : a < D) (hc : c < D)
    (h : a + D*b = c + D*d) : a = c ∧ b = d := by
  have e := congrArg (fun u => u % D) h
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hc] at e
  exact ⟨e,Nat.eq_of_mul_eq_mul_left (by omega : 0 < D) (by omega)⟩

lemma code_lt {m E : ℕ} {p : Ex} (high : Bool) (h : deg p ≤ 5) (hq : p.q < E) :
    code E m high p < slots m * E := by
  cases high
  · rw [Nat.mul_comm]
    exact ordered_lt hq (weight_lt h)
  · exact ordered_lt (weight_lt h) hq

lemma code_eq {m E : ℕ} {p r : Ex} {high : Bool} (hp : deg p ≤ 5) (hd : deg p = deg r)
    (hp' : permitted m p) (hr' : permitted m r) (pq : p.q < E) (rq : r.q < E)
    (hw : code E m high p = code E m high r) : p = r := by
  cases high
  · have h := ordered_eq pq rq hw
    exact weight_eq hp hd hp' hr' h.2 h.1
  · have h := ordered_eq (weight_lt (m:=m) hp) (weight_lt (hd ▸ hp : deg r ≤ 5)) hw
    exact weight_eq hp hd hp' hr' h.1 h.2

abbrev Store := ℤ × ℕ × ℕ

def low (a b : ℕ) : ℕ := cond (Nat.ble a b) a b
lemma low_spec (a b : ℕ) : low a b ≤ a ∧ low a b ≤ b := by
  unfold low
  cases h : Nat.ble a b with
  | true => exact ⟨le_rfl,Nat.le_of_ble_eq_true h⟩
  | false =>
    have : ¬ a ≤ b := fun u => by rw [Nat.ble_eq_true_of_le u] at h; cases h
    exact ⟨by simp only [cond_false]; omega,le_rfl⟩

def keep (E m : ℕ) (high : Bool) (B : ℕ) (x : ℕ → ℝ) (a : Store) (r : ℝ) (n d : ℕ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (c : ι → ℤ) (p : ι → Ex),
    (∑ i ∈ s, c i * (B:ℤ)^(code E m high (p i))) = a.1 ∧
    (∑ i ∈ s, (c i:ℝ) * val m x (p i)) = r ∧
    (∑ i ∈ s, (c i).natAbs) ≤ n ∧
    ∀ i ∈ s, permitted m (p i) ∧ (p i).q ≤ d ∧ a.2.1 ≤ deg (p i) ∧ deg (p i) ≤ a.2.2

def basic (E m : ℕ) (high : Bool) (B : ℕ) (p : Ex) : Store :=
  (Int.ofNat (Nat.pow B (code E m high p)), deg p, deg p)

lemma keep_var (E m : ℕ) (high : Bool) (B : ℕ) (x : ℕ → ℝ) (p : Ex) (hp : permitted m p) :
    keep E m high B x (basic E m high B p) (val m x p) 1 p.q := by
  refine ⟨Unit,{()},fun _ => 1,fun _ => p,?_,?_,?_,?_⟩
  · change (∑ _i ∈ ({()} : Finset Unit), (1:ℤ) * (B:ℤ)^code E m high p) = ((B^(code E m high p):ℕ):ℤ)
    simp
  · simp
  · simp
  · exact fun i hi => ⟨hp,le_rfl,le_rfl,le_rfl⟩

def origin : Ex := ⟨0,0,0,0,0,0⟩
def constant (z : ℤ) : Store := (z,cond (Nat.beq z.natAbs 0) 5 0,0)

lemma keep_int (E m : ℕ) (high : Bool) (B : ℕ) (x : ℕ → ℝ) (z : ℤ) :
    keep E m high B x (constant z) (z:ℝ) z.natAbs 0 := by
  have zero : code E m high origin = 0 := by
    have a : wt m origin = 0 := by unfold wt; split <;> simp [origin]
    cases high
    · change 0 + E * wt m origin = 0
      rw [a,mul_zero,add_zero]
    · change wt m origin + slots m * 0 = 0
      rw [a,mul_zero,add_zero]
  by_cases h : z = 0
  · subst z
    refine ⟨Unit,∅,fun _ => 0,fun _ => origin,?_⟩
    simp [constant]
  · have k : Nat.beq z.natAbs 0 = false := by
      cases e : Nat.beq z.natAbs 0 with
      | false => rfl
      | true => exact False.elim (h (Int.natAbs_eq_zero.mp (Nat.eq_of_beq_eq_true e)))
    refine ⟨Unit,{()},fun _ => z,fun _ => origin,?_,?_,?_,?_⟩
    · simp [constant,zero]
    · simp [val,origin]
    · simp
    · simp [permitted,constant,k,origin,deg]

noncomputable def add (a b : Store) : Store :=
  (Int.add a.1 b.1,low a.2.1 b.2.1,nmax a.2.2 b.2.2)
def mul (a b : Store) : Store :=
  (Int.mul a.1 b.1,Nat.add a.2.1 b.2.1,Nat.add a.2.2 b.2.2)

lemma keep_plus (E m : ℕ) (high : Bool) (B : ℕ) (x : ℕ → ℝ) (a b : Store) (r t : ℝ)
    (n k d : ℕ) (ha : keep E m high B x a r n d) (hb : keep E m high B x b t k d) :
    keep E m high B x (add a b) (r+t) (n+k) d := by
  obtain ⟨ι,s,c,p,h1,h2,h3,h4⟩ := ha
  obtain ⟨κ,u,f,v,g1,g2,g3,g4⟩ := hb
  refine ⟨ι ⊕ κ,s.disjSum u,Sum.elim c f,Sum.elim p v,?_,?_,?_,?_⟩
  · rw [sum_disjSum]; exact congrArg₂ (· + ·) h1 g1
  · rw [sum_disjSum]; exact congrArg₂ (· + ·) h2 g2
  · rw [sum_disjSum]; exact Nat.add_le_add h3 g3
  · intro i hi
    have l := low_spec a.2.1 b.2.1
    have w := le_nmax a.2.2 b.2.2
    rcases mem_disjSum.mp hi with ⟨i,hu,rfl⟩|⟨i,hu,rfl⟩
    · obtain ⟨u1,u2,u3,u4⟩ := h4 i hu
      exact ⟨u1,u2,l.1.trans u3,u4.trans w.1⟩
    · obtain ⟨u1,u2,u3,u4⟩ := g4 i hu
      exact ⟨u1,u2,l.2.trans u3,u4.trans w.2⟩

lemma keep_mul (E m : ℕ) (high : Bool) (B : ℕ) (x : ℕ → ℝ) (a b : Store) (r t : ℝ)
    (n k d e : ℕ) (ha : keep E m high B x a r n d) (hb : keep E m high B x b t k e) :
    keep E m high B x (mul a b) (r*t) (n*k) (d+e) := by
  obtain ⟨ι,s,c,p,h1,h2,h3,h4⟩ := ha
  obtain ⟨κ,u,f,v,g1,g2,g3,g4⟩ := hb
  refine ⟨ι × κ,s ×ˢ u,fun i => c i.1 * f i.2,fun i => plus (p i.1) (v i.2),?_,?_,?_,?_⟩
  · change _ = a.1*b.1
    rw [← h1,← g1,sum_mul_sum,sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [code_add,pow_add]
    ring
  · rw [← h2,← g2,sum_mul_sum,sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [value_add,Int.cast_mul]
    ring
  · apply le_trans _ (Nat.mul_le_mul h3 g3)
    rw [sum_mul_sum,sum_product]
    simp only [Int.natAbs_mul,le_refl]
  · intro i hi
    obtain ⟨hs,hu⟩ := mem_product.mp hi
    obtain ⟨p1,p2,p3,p4⟩ := h4 i.1 hs
    obtain ⟨q1,q2,q3,q4⟩ := g4 i.2 hu
    refine ⟨permitted_add _ _ _ p1 q1,Nat.add_le_add p2 q2,?_,?_⟩
    · rw [degree_add]; exact Nat.add_le_add p3 q3
    · rw [degree_add]; exact Nat.add_le_add p4 q4

def gap (m i : ℕ) : Ex :=
  cond (Nat.beq i m) ⟨0,0,0,0,0,1⟩
    (match i with
    | 0 => ⟨1,0,0,0,0,0⟩
    | 1 => ⟨0,1,0,0,0,0⟩
    | 2 => ⟨0,0,1,0,0,0⟩
    | 3 => ⟨0,0,0,1,0,0⟩
    | _ => ⟨0,0,0,0,1,0⟩)

noncomputable def gaps (K E m : ℕ) (high : Bool) : LateSign.Ring Store where
  add := add
  mul := mul
  int := constant
  var := fun i => basic E m high (Nat.pow 2 K) (gap m i)
  vd := fun i => (gap m i).q
  nn := fun a => (Nat.ble a.2.2 5).and ((Nat.ble a.2.2 a.2.1).and
    (Packed.posBits K (Nat.mul (slots m) E) a.1))
  ok := fun n d => (Nat.blt (Nat.mul 2 n) (Nat.pow 2 K)).and (Nat.blt d E)
  rel := keep E m high (2^K)
  rel_mono := by
    rintro x a r n d n' d' ⟨ι,s,c,p,h1,h2,h3,h4⟩ hn hd
    exact ⟨ι,s,c,p,h1,h2,h3.trans hn,fun i hi =>
      ⟨(h4 i hi).1,(h4 i hi).2.1.trans hd,(h4 i hi).2.2⟩⟩
  rel_add := keep_plus E m high (2^K)
  rel_mul := keep_mul E m high (2^K)
  rel_int := keep_int E m high (2^K)
  rel_nn := by
    rintro x a r n d hx hk h ⟨ι,s,c,p,h1,h2,h3,h4⟩
    have hk : (Nat.blt (2*n) (2^K) && Nat.blt d E) = true := hk
    have h : (Nat.ble a.2.2 5 && (Nat.ble a.2.2 a.2.1 &&
        Packed.posBits K (slots m*E) a.1)) = true := h
    simp only [Bool.and_eq_true,Nat.blt_eq] at hk h
    have top := Nat.le_of_ble_eq_true h.1
    have bot := Nat.le_of_ble_eq_true h.2.1
    obtain ⟨A,eq,sg⟩ := Packed.posBits_sound _ _ _ h.2.2
    rw [← h2]
    refine slot_sign (2^K) (Nat.two_pow_pos K) (slots m*E) s (fun i => code E m high (p i))
      c (fun i => val m x (p i)) A ?_ (by omega) ?_ ?_ ?_ sg
    · rw [h1,eq]
    · intro i hi
      obtain ⟨_,hu,_,hw⟩ := h4 i hi
      exact code_lt high (hw.trans top) (hu.trans_lt hk.2)
    · intro i _
      unfold val
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (pow_nonneg (hx _) _) (pow_nonneg (hx _) _)) (pow_nonneg (hx _) _))
        (pow_nonneg (hx _) _)) (pow_nonneg (hx _) _)) (pow_nonneg (hx _) _)
    · intro i hi j hj hcode
      obtain ⟨p1,p2,p3,p4⟩ := h4 i hi
      obtain ⟨q1,q2,q3,q4⟩ := h4 j hj
      rw [code_eq (p4.trans top) (by omega : deg (p i) = deg (p j)) p1 q1
        (p2.trans_lt hk.2) (q2.trans_lt hk.2) hcode]

lemma gaps_vars (K E m : ℕ) (high : Bool) (hm : 3 ≤ m) (hu : m ≤ 5) :
    vars (m+1) _ (gaps K E m high) := by
  intro x i hi
  have h : permitted m (gap m i) ∧ val m x (gap m i) = x i := by
    interval_cases m <;> interval_cases i <;> constructor
    all_goals first | decide | simp [gap,val,permitted,Nat.beq]
  have ok := keep_var E m high (2^K) x (gap m i) h.1
  rw [h.2] at ok
  exact ok

lemma gaps_mono (K E m : ℕ) (high : Bool) : Mono (gaps K E m high) := by
  intro n n' d h k
  have k : (Nat.blt (2*n) (2^K) && Nat.blt d E) = true := k
  change (Nat.blt (2*n') (2^K) && Nat.blt d E) = true
  simp only [Bool.and_eq_true,Nat.blt_eq] at k ⊢
  exact ⟨by omega,k.2⟩
end Dense
end

section
namespace ClockGrid
open LateSign ClockFive ClockExit
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

/-- Coefficient tables at the four corners of a rectangle, in units of 10⁻¹¹.
The arguments select the upper endpoint first in common position, then in q.
The three common bands are indexed from zero. -/
structure Tile where
  l : ℤ
  r : ℤ
  d : ℤ
  f : ℤ
  band : ℕ
  br : Bool
  g : Bool → ℤ
  tab : Bool → Bool → ℕ → List ℤ

def indices : ℕ → List (Fin 5 × Fin 5 × Fin 5)
  | 0 => [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,1),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3)]
  | 1 => [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,1),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(2,2,2),(2,2,3),(2,3,3)]
  | 2 => [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,1),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(1,1,1),(1,1,2),(1,2,2),(1,2,3),(2,2,2),(2,2,3)]
  | 3 => [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,1),(0,1,2),(0,2,2),(0,2,3),(1,1,2),(1,2,2),(2,2,2),(2,2,3)]
  | _ => [(0,0,0),(0,0,1),(0,0,2),(0,1,2),(0,2,2),(1,2,2),(2,2,2)]

section poly
variable {α : Type} [Add α] [Sub α] [Mul α] [Cst α]
def tick (m : Tile) (x : α) := cst m.l 999 + cst m.r 999*x
def gam (m : Tile) (x : α) := cst (m.g false) 99999999999 + cst (m.g true) 99999999999*x
def loc (m : Tile) (s : Bool) : α := cst (if s then m.f else m.d) 999
def scalars (l : List ℤ) : List α := l.map fun z => cst z 99999999999
def prices (m : Tile) (s : Bool) (j : ℕ) (x : α) : List α :=
  lineL x (scalars (m.tab s false j)) (scalars (m.tab s true j))
def ggF (e Q : α) :=
  cst 1 9999999 * (cst 7091762 0*pw e 3-cst 7368560 0*(Q*pw e 2)-
    cst 1332839 0*(Q*Q*e)+cst 1609668 0*pw Q 3)
/-- Clear the normalized common survival with a denominator specific to its
band. On the first band the activation already has a factor of dg. -/
def scaleF (b : ℕ) (e Q : α) :=
  match b with
  | 0 => pw e 5
  | 1 => dgF e Q*e
  | _ => dgF e Q
def aaF (b : ℕ) (d e Q : α) :=
  let k := dgF e Q
  match b with
  | 0 => pw e 4 + Q*ggF e Q*(one-d)
  | 1 => k+(cst 21 49*pw e 2-k)*(d-one)
  | _ => cst 21 49*e*(cst 3 0-d)

def YF (m : Tile) (s : Bool) (e Q : α) :=
  scaleF m.band e Q - cst 21 49*((e-Q)*aaF m.band (loc m s) e Q)

def pc (m : Tile) (s : Bool) (x h : α) (a b c : Fin 5 → α) (j : ℕ) :=
  comb h (5-j) a b c (prices m s j x) (indices j)

def poly5 (h t : α) (F : ℕ → α) :=
  F 0+t*F 1+(t-h)*t*(F 2+(t+h)*F 3+(t*t+t*h+h*h)*F 4)

def rowTest (m : Tile) (s : Bool) (p : ℕ) (va vb vc : Bool) (x h t a b c : α) : α :=
  let e := one+x
  let Q := tick m x
  let k := dgF e Q
  let z := cst 21 49*(e*(e-Q))
  let D := scaleF m.band e Q
  let y := YF m s e Q
  let F := pc m s x h (pinrow h a va) (pinrow h b vb) (pinrow h c vc)
  pw k 4 * (D*poly5 h t F - cst 77 999999999999*(y*e*pw h 5)) -
    h*formF p (D*e) (y*e) (y*gam m x) (k*h) (k*h-z*t) (k*h-z*a) (k*h-z*b) (k*h-z*c)

def sortedTest (m : Tile) (s : Bool) (j p : ℕ) (g0 g1 g2 g3 g4 x : α) : α :=
  let c1 := g0+g1
  let c2 := c1+g2
  let c3 := c2+g3
  let c4 := c3+g4
  match j, p with
  | 0, 0 => rowTest m s 0 false false false x c4 g0 c1 c2 c3
  | 0, 1 => rowTest m s 1 false false false x c4 c1 g0 c2 c3
  | 0, 2 => rowTest m s 2 false false false x c4 c2 g0 c1 c3
  | 0, _ => rowTest m s 3 false false false x c4 c3 g0 c1 c2
  | 1, 0 => rowTest m s 0 false false true x c3 g0 c1 c2 c3
  | 1, 1 => rowTest m s 1 false false true x c3 c1 g0 c2 c3
  | 1, _ => rowTest m s 2 false false true x c3 c2 g0 c1 c3
  | 2, 0 => rowTest m s 0 false true true x c2 g0 c1 c2 c2
  | 2, _ => rowTest m s 1 false true true x c2 c1 g0 c2 c2
  | _, _ => rowTest m s 0 true true true x c1 g0 c1 c1 c1


end poly
section map
variable {α γ : Type} [Add α] [Sub α] [Mul α] [Cst α] [Add γ] [Sub γ] [Mul γ] [Cst γ] (φ : Hm α γ)
lemma map_scalars (l) : (scalars l).map φ.f = scalars l := by
  simp [scalars,Function.comp_def]
lemma map_prices (m s j) (x : α) : (prices m s j x).map φ.f = prices m s j (φ.f x) := by
  simp [prices,den_lineL,map_scalars]
lemma map_scaleF (b) (e Q : α) : φ.f (scaleF b e Q) = scaleF b (φ.f e) (φ.f Q) := by
  unfold scaleF; split <;> simp [dgF]
lemma map_aa (b) (d e Q : α) : φ.f (aaF b d e Q) = aaF b (φ.f d) (φ.f e) (φ.f Q) := by
  unfold aaF; dsimp only; split <;> simp [dgF,ggF]
lemma map_y (m s) (e Q : α) : φ.f (YF m s e Q) = YF m s (φ.f e) (φ.f Q) := by
  simp [YF,map_aa,map_scaleF,loc]
lemma map_row (m s p va vb vc) (x h t a b c : α) : φ.f (rowTest m s p va vb vc x h t a b c) =
    rowTest m s p va vb vc (φ.f x) (φ.f h) (φ.f t) (φ.f a) (φ.f b) (φ.f c) := by
  simp only [rowTest,poly5,pc,den_comb,den_pinrow,den_form,map_prices,map_y,map_scaleF,dgF,tick,gam,Hm.ad,Hm.su,Hm.mu,Hm.cs,den_one,den_pw]
lemma map_sortedTest (m s j p) (a b c d e x : α) : φ.f (sortedTest m s j p a b c d e x) =
    sortedTest m s j p (φ.f a) (φ.f b) (φ.f c) (φ.f d) (φ.f e) (φ.f x) := by
  unfold sortedTest; dsimp only; split <;> simp only [map_row,Hm.ad]
end map
def gapsUsed : ℕ → ℕ
  | 0 => 5
  | 1 => 4
  | _ => 3

noncomputable def durationRing (b j : ℕ) :=
  Dense.gaps (match b with | 0 => 320 | 1 => 288 | _ => 256)
    (match b with | 0 => 15 | 1 => 13 | _ => 12) (gapsUsed j) true

lemma durationVars (b j : ℕ) : vars (gapsUsed j+1) _ (durationRing b j) := by
  apply Dense.gaps_vars <;> unfold gapsUsed <;> split <;> decide

def obsVal (j : ℕ) (a b c d e x : ℝ) (i : ℕ) : ℝ :=
  if i = gapsUsed j then x else
    match i with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => 0

lemma durationValues (m s) (j p : ℕ)
    (hj : (j,p) ∈ [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,0),(2,1),(3,0)])
    (a b c d e x : ℝ) :
    let v := fun i => obsVal j a b c d e x (min i (gapsUsed j))
    sortedTest m s j p (v 0) (v 1) (v 2) (v 3) (v 4) x = sortedTest m s j p a b c d e x := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hj
  rcases hj with h|h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> rfl

noncomputable def ordered (m : Tile) (s : Bool) : Bool :=
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,0),(2,1),(3,0)].all fun (j,p) =>
    let g := fun i => Po.var (durationRing m.band j) (min i (gapsUsed j))
    let q := Po.var (durationRing m.band j) (gapsUsed j)
    (sortedTest m s j p (g 0) (g 1) (g 2) (g 3) (g 4) q).good

lemma sortedTest_nonneg (m s) (h : ordered m s = true) (j p : ℕ)
    (hj : (j,p) ∈ [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,0),(2,1),(3,0)])
    (a b c d e x : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hx : 0 ≤ x) :
    0 ≤ sortedTest m s j p a b c d e x := by
  let v := obsVal j a b c d e x
  have hv : ∀ i, 0 ≤ v i := by
    intro i
    unfold v obsVal
    split
    · exact hx
    · split <;> first | assumption | exact le_rfl
  let R := durationRing m.band j
  let g (i : ℕ) : Gh R v := Gh.var _ (durationVars m.band j) (min i (gapsUsed j))
    (Nat.lt_succ_of_le (min_le_right _ _))
  let u : Gh R v := Gh.var _ (durationVars m.band j) (gapsUsed j) (Nat.lt_succ_self _)
  have good := List.all_eq_true.mp h _ hj
  have k := Gh.nonneg hv (sortedTest m s j p (g 0) (g 1) (g 2) (g 3) (g 4) u) (by
    have key := map_sortedTest (poly R v) m s j p (g 0) (g 1) (g 2) (g 3) (g 4) u
    exact (congrArg Po.good key).trans good)
  have ee := map_sortedTest (real R v) m s j p (g 0) (g 1) (g 2) (g 3) (g 4) u
  have eq : (real R v).f u = x := by
    change obsVal j a b c d e x (gapsUsed j) = x
    simp [obsVal]
  rw [eq] at ee
  exact (k.trans_eq ee).trans_eq (durationValues m s j p hj a b c d e x)

lemma position (m s) (h : ordered m s = true) (x t a b c : ℝ) (hx : 0 ≤ x) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (a0 : 0 ≤ a) (ab : a ≤ b) (bc : b ≤ c) (c1 : c ≤ 1) (j : ℕ)
    (hj : j = 0 ∨ (j = 1 ∧ c = 1) ∨ (j = 2 ∧ b = 1) ∨ (j = 3 ∧ a = 1)) :
    ∃ p, spot p t a b c ∧
      0 ≤ rowTest m s p (decide (3 ≤ j)) (decide (2 ≤ j)) (decide (1 ≤ j)) x 1 t a b c := by
  have R (u v : ℝ) : u+(v-u) = v := by ring
  rcases hj with rfl|⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩
  · rcases le_total t a with ta|ta
    · refine ⟨0,Or.inl ⟨rfl,ta⟩,?_⟩
      have g := sortedTest_nonneg m s h 0 0 (by simp) t (a-t) (b-a) (c-b) (1-c) x t0 (by linarith)
        (by linarith) (by linarith) (by linarith) hx
      simp only [sortedTest,R] at g; exact g
    rcases le_total t b with tb|tb
    · refine ⟨1,Or.inr (Or.inl ⟨rfl,ta,tb⟩),?_⟩
      have g := sortedTest_nonneg m s h 0 1 (by simp) a (t-a) (b-t) (c-b) (1-c) x a0 (by linarith)
        (by linarith) (by linarith) (by linarith) hx
      simp only [sortedTest,R] at g; exact g
    rcases le_total t c with tc|tc
    · refine ⟨2,Or.inr (Or.inr (Or.inl ⟨rfl,tb,tc⟩)),?_⟩
      have g := sortedTest_nonneg m s h 0 2 (by simp) a (b-a) (t-b) (c-t) (1-c) x a0 (by linarith)
        (by linarith) (by linarith) (by linarith) hx
      simp only [sortedTest,R] at g; exact g
    · refine ⟨3,Or.inr (Or.inr (Or.inr ⟨rfl,tc⟩)),?_⟩
      have g := sortedTest_nonneg m s h 0 3 (by simp) a (b-a) (c-b) (t-c) (1-t) x a0 (by linarith)
        (by linarith) (by linarith) (by linarith) hx
      simp only [sortedTest,R] at g; exact g
  · subst e
    rcases le_total t a with ta|ta
    · refine ⟨0,Or.inl ⟨rfl,ta⟩,?_⟩
      have g := sortedTest_nonneg m s h 1 0 (by simp) t (a-t) (b-a) (1-b) 0 x t0 (by linarith)
        (by linarith) (by linarith) le_rfl hx
      simp only [sortedTest,R] at g; exact g
    rcases le_total t b with tb|tb
    · refine ⟨1,Or.inr (Or.inl ⟨rfl,ta,tb⟩),?_⟩
      have g := sortedTest_nonneg m s h 1 1 (by simp) a (t-a) (b-t) (1-b) 0 x a0 (by linarith)
        (by linarith) (by linarith) le_rfl hx
      simp only [sortedTest,R] at g; exact g
    · refine ⟨2,Or.inr (Or.inr (Or.inl ⟨rfl,tb,t1⟩)),?_⟩
      have g := sortedTest_nonneg m s h 1 2 (by simp) a (b-a) (t-b) (1-t) 0 x a0 (by linarith)
        (by linarith) (by linarith) le_rfl hx
      simp only [sortedTest,R] at g; exact g
  · subst e
    obtain rfl : c = 1 := le_antisymm c1 bc
    rcases le_total t a with ta|ta
    · refine ⟨0,Or.inl ⟨rfl,ta⟩,?_⟩
      have g := sortedTest_nonneg m s h 2 0 (by simp) t (a-t) (1-a) 0 0 x t0 (by linarith)
        (by linarith) le_rfl le_rfl hx
      simp only [sortedTest,R] at g; exact g
    · refine ⟨1,Or.inr (Or.inl ⟨rfl,ta,t1⟩),?_⟩
      have g := sortedTest_nonneg m s h 2 1 (by simp) a (t-a) (1-t) 0 0 x a0 (by linarith)
        (by linarith) le_rfl le_rfl hx
      simp only [sortedTest,R] at g; exact g
  · subst e
    obtain rfl : b = 1 := le_antisymm (bc.trans c1) ab
    obtain rfl : c = 1 := le_antisymm c1 bc
    refine ⟨0,Or.inl ⟨rfl,t1⟩,?_⟩
    have g := sortedTest_nonneg m s h 3 0 (by simp) t (1-t) 0 0 0 x t0 (by linarith)
      le_rfl le_rfl le_rfl hx
    simp only [sortedTest,R] at g; exact g

end ClockGrid
end

section
namespace ClockGrid
open LateSign ClockFive ClockExit
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def level (b : ℕ) (d q : ℝ) : ℝ :=
  let k := ClockEcho.dg q
  let f := ClockTangent.frontier q
  match b with
  | 0 => f+(k-f)*d
  | 1 => k+(21/50-k)*(d-1)
  | _ => 21/50*(3-d)

def Yend (m : Tile) (s : Bool) (q : ℝ) :=
  1-ClockEcho.elapsed q*level m.band (loc m s) q

def gamma (m : Tile) (x : ℝ) := gam m x/(1+x)

def fieldAt (m : Tile) (s : Bool) (x : ℝ) (j : ℕ) :=
  pl (prices m s j x) (indices j)
def combine (m : Tile) (x c d : ℝ) (j : ℕ) : Plane := fun a b u =>
  c*fieldAt m false x j a b u+d*fieldAt m true x j a b u
def evalAt (m : Tile) (s : Bool) (x t : ℝ) : Plane :=
  fun a b u => poly5 1 t (fun j => fieldAt m s x j a b u)
def evalMix (m : Tile) (x c d t : ℝ) : Plane :=
  fun a b u => poly5 1 t (fun j => combine m x c d j a b u)
def survMix (m : Tile) (q c d : ℝ) := c*Yend m false q+d*Yend m true q

lemma gg_scale (e q : ℝ) : ggF e (e*q) = e^3*ClockGuard.g q := by
  simp only [ggF,pw_real,ClockGuard.g,cst]; push_cast; ring

lemma scale_pos (b : ℕ) {e q : ℝ} (ep : 0 < e) (kp : 0 < ClockEcho.dg q) :
    0 < scaleF b e (e*q) := by
  unfold scaleF
  rw [dgF_real,pw_real]
  split <;> positivity

lemma y_scale (m : Tile) (s : Bool) (e q : ℝ) (kp : 0 < ClockEcho.dg q)
    (hZ : ClockEcho.elapsed q*ClockEcho.dg q = 21/50*(1-q)) :
    YF m s e (e*q) = scaleF m.band e (e*q)*Yend m s q := by
  let d : ℝ := loc m s
  let D := scaleF m.band e (e*q)
  have h : ClockEcho.dg q * (e*aaF m.band d e (e*q)) = D*level m.band d q := by
    unfold D scaleF aaF level
    dsimp only
    rw [dgF_real,gg_scale]
    split <;> simp only [cst,pw_real,one,ClockTangent.frontier] <;> push_cast <;> ring
  apply mul_left_cancel₀ kp.ne'
  rw [YF,Yend,show (cst 21 49 : ℝ) = 21/50 by norm_num [cst]]
  linear_combination D*level m.band d q*hZ - 21/50*(1-q)*h

lemma eval_real (m s p va vb vc) (x q t a b c : ℝ) (hx : 0 ≤ x) (kp : 0 < ClockEcho.dg q)
    (hZ : ClockEcho.elapsed q*ClockEcho.dg q = 21/50*(1-q)) (hq : tick m x = (1+x)*q)
    (h : 0 ≤ rowTest m s p va vb vc x 1 t a b c) :
    (1+x)*(formF p 1 (Yend m s q) (Yend m s q*gamma m x) 1
        (1-ClockEcho.elapsed q*t) (1-ClockEcho.elapsed q*a) (1-ClockEcho.elapsed q*b)
        (1-ClockEcho.elapsed q*c) + Yend m s q*(77/1000000000000)) ≤
      evalAt m s x t (pinrow 1 a va) (pinrow 1 b vb) (pinrow 1 c vc) := by
  have ep : 0 < 1+x := by linarith
  set k := (1+x)^2*ClockEcho.dg q with hk
  have kq : 0 < k := by positivity
  have o1 : (one:ℝ) = 1 := by simp [one,cst]
  have e1 : (cst 77 999999999999:ℝ) = 77/1000000000000 := by simp only [cst]; norm_num
  have g : gam m x = (1+x)*gamma m x := (mul_div_cancel₀ _ ep.ne').symm
  have z (u : ℝ) : k-cst 21 49*((1+x)*(1+x-(1+x)*q))*u = k*(1-ClockEcho.elapsed q*u) := by
    rw [hk]; simp only [cst]; push_cast
    linear_combination ((1+x)^2*u)*hZ
  set D := scaleF m.band (1+x) ((1+x)*q) with hD
  have dp : 0 < D := scale_pos _ ep kp
  have fs := form_scale p (D*(1+x)) (Yend m s q) (Yend m s q*gamma m x) k 1
    (1-ClockEcho.elapsed q*t) (1-ClockEcho.elapsed q*a) (1-ClockEcho.elapsed q*b)
    (1-ClockEcho.elapsed q*c)
  rw [mul_one] at fs
  unfold rowTest at h
  dsimp only at h
  have eqpc (A B C : Row) : pc m s x 1 A B C = fun j => fieldAt m s x j A B C := by
    funext j
    exact comb_pl _ _ _ _ _ _
  simp only [o1,hq,y_scale m s _ _ kp hZ,dgF_real,← hk,pw_real,one_pow,mul_one,one_mul,z,
    ← hD,g,e1,eqpc] at h
  rw [show D*Yend m s q*(1+x)=D*(1+x)*Yend m s q by ring,
    show D*Yend m s q*((1+x)*gamma m x) = D*(1+x)*(Yend m s q*gamma m x) by ring,fs] at h
  apply le_of_mul_le_mul_left _ (show 0 < D*k^4 by positivity)
  unfold evalAt
  linarith only [h]

lemma mixed (m) (h0 : ordered m false = true) (h1 : ordered m true = true) (x q c d : ℝ) (hx : 0 ≤ x)
    (kp : 0 < ClockEcho.dg q) (zp : 0 < ClockEcho.elapsed q) (hZ : ClockEcho.elapsed q*ClockEcho.dg q = 21/50*(1-q))
    (hq : tick m x = (1+x)*q) (hc : 0 ≤ c) (hd : 0 ≤ d) (cd : c+d = 1) (yp : 0 < survMix m q c d)
    (t a b e : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1) (a0 : 0 ≤ a) (ab : a ≤ b) (be : b ≤ e) (e1 : e ≤ 1) (j : ℕ)
    (hj : j = 0 ∨ (j = 1 ∧ e = 1) ∨ (j = 2 ∧ b = 1) ∨ (j = 3 ∧ a = 1)) :
    let A := pinrow 1 a (decide (3 ≤ j))
    let B := pinrow 1 b (decide (2 ≤ j))
    let C := pinrow 1 e (decide (1 ≤ j))
    let Z := ClockEcho.elapsed q
    let Y := survMix m q c d
    (1+x)*(Y*(kernel Y (gamma m x) (Z*t) (Z*a) (Z*b) (Z*e) Z+77/1000000000000)) ≤
      evalMix m x c d t A B C := by
  intro A B C Z Y
  obtain ⟨p,hp,g0⟩ := position m false h0 x t a b e hx t0 t1 a0 ab be e1 j hj
  obtain ⟨p',hp',g1⟩ := position m true h1 x t a b e hx t0 t1 a0 ab be e1 j hj
  have r0 := eval_real m false p _ _ _ x q t a b e hx kp hZ hq g0
  have r1 := eval_real m true p' _ _ _ x q t a b e hx kp hZ hq g1
  have ker (p) (hp : spot p t a b e) (Y γ : ℝ) (yp : 0 < Y) := form_kernel p Y γ (Z*t) (Z*a) (Z*b) (Z*e) Z yp
    (mul_le_mul_of_nonneg_left ab zp.le) (mul_le_mul_of_nonneg_left be zp.le)
    (by nlinarith) (by
      rcases hp with ⟨e,h⟩|⟨e,h,h'⟩|⟨e,h,h'⟩|⟨e,h⟩
      · exact Or.inl ⟨e,mul_le_mul_of_nonneg_left h zp.le⟩
      · exact Or.inr (Or.inl ⟨e,mul_le_mul_of_nonneg_left h zp.le,mul_le_mul_of_nonneg_left h' zp.le⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨e,mul_le_mul_of_nonneg_left h zp.le,mul_le_mul_of_nonneg_left h' zp.le⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨e,mul_le_mul_of_nonneg_left h zp.le⟩)))
  have same (Y γ : ℝ) (yp : 0 < Y) := (ker p hp Y γ yp).symm.trans (ker p' hp' Y γ yp)
  have base (Y g : ℝ) (yp : 0 < Y) : formF p 1 Y g 1 (1-Z*t) (1-Z*a) (1-Z*b) (1-Z*e) =
      formF p' 1 Y g 1 (1-Z*t) (1-Z*a) (1-Z*b) (1-Z*e) := by
    have := same Y (g/Y) yp
    rwa [mul_div_cancel₀ _ yp.ne'] at this
  have swap (Y g : ℝ) : formF p 1 Y g 1 (1-Z*t) (1-Z*a) (1-Z*b) (1-Z*e) =
      formF p' 1 Y g 1 (1-Z*t) (1-Z*a) (1-Z*b) (1-Z*e) := by
    have u := base (|Y|+1) g (by positivity)
    have v := base (|Y|+2) g (by positivity)
    have w (p : ℕ) : formF p 1 Y g 1 (1-Z*t) (1-Z*a) (1-Z*b) (1-Z*e) =
        (|Y|+2-Y)*formF p 1 (|Y|+1) g 1 (1-Z*t) (1-Z*a) (1-Z*b) (1-Z*e) -
        (|Y|+1-Y)*formF p 1 (|Y|+2) g 1 (1-Z*t) (1-Z*a) (1-Z*b) (1-Z*e) := by
      unfold formF; split <;> ring
    rw [w p,w p',u,v]

  rw [← swap] at r1
  have mx := form_mix p c d (Yend m false q) (Yend m true q) (Yend m false q*gamma m x)
    (Yend m true q*gamma m x) 1 (1-Z*t) (1-Z*a) (1-Z*b) (1-Z*e) cd
  rw [show c*(Yend m false q*gamma m x)+d*(Yend m true q*gamma m x)=Y*gamma m x by
    unfold Y survMix; ring] at mx
  rw [show c*Yend m false q+d*Yend m true q = Y from rfl] at mx
  rw [mul_add,ker p hp Y _ yp,mx]
  have M : evalMix m x c d t A B C =
      c*evalAt m false x t A B C + d*evalAt m true x t A B C := by
    unfold evalMix evalAt poly5 combine; ring
  rw [M]
  refine le_trans (le_of_eq ?_) ((add_le_add (mul_le_mul_of_nonneg_left r0 hc)
    (mul_le_mul_of_nonneg_left r1 hd)).trans (le_of_eq ?_))
  · unfold Y survMix Z; ring
  · rfl

lemma eval_sw (m x c d t) : ∀ a b u, evalMix m x c d t a b u = evalMix m x c d t b a u := by
  intro a b u
  have v (j) : combine m x c d j a b u = combine m x c d j b a u := by
    unfold combine fieldAt; rw [pl_swap _ _ a b u,pl_swap _ _ a b u]
  simp only [evalMix,poly5,v]
lemma eval_cy (m x c d t) : cycles (evalMix m x c d t) := by
  intro a b u
  have v (j) : combine m x c d j a b u = combine m x c d j b u a := by
    unfold combine fieldAt; rw [pl_cycle _ _ a b u,pl_cycle _ _ a b u]
  simp only [evalMix,poly5,v]
lemma at_rows (m) (h0 : ordered m false = true) (h1 : ordered m true = true) (x q c d : ℝ) (hx : 0 ≤ x)
    (kp : 0 < ClockEcho.dg q) (zp : 0 < ClockEcho.elapsed q) (hZ : ClockEcho.elapsed q*ClockEcho.dg q = 21/50*(1-q))
    (hq : tick m x = (1+x)*q) (hc : 0 ≤ c) (hd : 0 ≤ d) (cd : c+d = 1) (yp : 0 < survMix m q c d)
    (t : ℝ) (A B C : Row) (t0 : 0 ≤ t) (t1 : t ≤ 1) (ha : pin A) (hb : pin B) (he : pin C)
    (ab : A 1 ≤ B 1) (be : B 1 ≤ C 1) :
    let Z := ClockEcho.elapsed q
    let Y := survMix m q c d
    (1+x)*(Y*(kernel Y (gamma m x) (Z*t) (Z*A 1) (Z*B 1) (Z*C 1) Z+77/1000000000000)) ≤
      evalMix m x c d t A B C := by
  dsimp only
  have M := mixed m h0 h1 x q c d hx kp zp hZ hq hc hd cd yp t
  have a0 := ha.1
  have c1 := he.2.1
  have b1 := hb.2.1
  have s0 := eval_sw m x c d t
  have y0 := eval_cy m x c d t
  obtain ⟨a,aa⟩ : ∃ a, a = A 1 := ⟨_,rfl⟩
  obtain ⟨b,bb⟩ : ∃ b, b = B 1 := ⟨_,rfl⟩
  obtain ⟨e,ee⟩ : ∃ e, e = C 1 := ⟨_,rfl⟩
  rw [← aa,← bb] at ab
  rw [← bb,← ee] at be
  rw [← aa] at a0
  rw [← bb] at b1
  rw [← ee] at c1
  rcases pin_row ha with ra|⟨va,ra⟩ <;> rcases pin_row hb with rb|⟨vb,rb⟩ <;>
    rcases pin_row he with rc|⟨vc,rc⟩ <;> rw [← aa,← bb,← ee,ra,rb,rc,← aa,← bb,← ee]
  · exact M a b e t0 t1 a0 ab be c1 0 (Or.inl rfl)
  · exact M a b e t0 t1 a0 ab be c1 1 (Or.inr (Or.inl ⟨rfl,ee.trans vc⟩))
  · have hb1 : b = 1 := bb.trans vb
    have he1 : e = 1 := le_antisymm c1 (hb1 ▸ be)
    rw [(flipF s0 y0 _ _ _).2]
    have r := M a b e t0 t1 a0 ab be c1 1 (Or.inr (Or.inl ⟨rfl,he1⟩))
    rw [he1,hb1] at r ⊢; exact r
  · exact M a b e t0 t1 a0 ab be c1 2 (Or.inr (Or.inr (Or.inl ⟨rfl,bb.trans vb⟩)))
  · have ha1 : a = 1 := aa.trans va
    have hb1 : b = 1 := le_antisymm b1 (ha1 ▸ ab)
    have he1 : e = 1 := le_antisymm c1 (hb1 ▸ be)
    rw [(flipF s0 y0 _ _ _).1]
    have r := M a b e t0 t1 a0 ab be c1 1 (Or.inr (Or.inl ⟨rfl,he1⟩))
    rw [he1,hb1,ha1] at r ⊢; exact r
  · have ha1 : a = 1 := aa.trans va
    have hb1 : b = 1 := le_antisymm b1 (ha1 ▸ ab)
    rw [s0]
    have r := M a b e t0 t1 a0 ab be c1 2 (Or.inr (Or.inr (Or.inl ⟨rfl,hb1⟩)))
    rw [hb1,ha1] at r ⊢; exact r
  · have ha1 : a = 1 := aa.trans va
    have hb1 : b = 1 := bb.trans vb
    have he1 : e = 1 := le_antisymm c1 (hb1 ▸ be)
    rw [(flipF s0 y0 _ _ _).1]
    have r := M a b e t0 t1 a0 ab be c1 2 (Or.inr (Or.inr (Or.inl ⟨rfl,hb1⟩)))
    rw [he1,hb1,ha1] at r ⊢; exact r
  · exact M a b e t0 t1 a0 ab be c1 3 (Or.inr (Or.inr (Or.inr ⟨rfl,aa.trans va⟩)))

end
end ClockGrid
end

open ClockGrid LateSign ClockFive ClockExit in
theorem condorcet_clock_ordered_atoms (m) (h0 : ordered m false = true) (h1 : ordered m true = true) (x q c d : ℝ) (hx : 0 ≤ x)
    (kp : 0 < ClockEcho.dg q) (zp : 0 < ClockEcho.elapsed q) (hZ : ClockEcho.elapsed q*ClockEcho.dg q = 21/50*(1-q))
    (hq : tick m x = (1+x)*q) (hc : 0 ≤ c) (hd : 0 ≤ d) (cd : c+d = 1) (yp : 0 < survMix m q c d)
    (t : ℝ) (A B C : Row) (t0 : 0 ≤ t) (t1 : t ≤ 1) (ha : pin A) (hb : pin B) (he : pin C)
    (ab : A 1 ≤ B 1) (be : B 1 ≤ C 1) :
    let Z := ClockEcho.elapsed q
    let Y := survMix m q c d
    (1+x)*(Y*(kernel Y (gamma m x) (Z*t) (Z*A 1) (Z*B 1) (Z*C 1) Z+77/1000000000000)) ≤
      evalMix m x c d t A B C := by
  exact ClockGrid.at_rows m h0 h1 x q c d hx kp zp hZ hq hc hd cd yp t A B C t0 t1 ha hb he ab be
