import AFTD.Prelude

/-!
# rainbow_path_centered_budget

Topic: combinatorics   Node: d4499abd9f22

Provenance: helper lemma. OP-4899, IN-4004. The palette question after Theorem A of arXiv:2612.51107, p. 2. Compare Lemma 1.2 and the repeated-incidence principle of coloring_profile_repeated_incidence. Here distinct positions are charged directly to one marginal each.

Independently sample d colours using the probability rows B. Let R be the probability of distinct colours. On distinct lists sum a_i b_j over distinct ordered colours absent from the list, taking zero for other lists. For zero-sum vectors a,b and every real t, twice t times this expectation plus twice t times their inner product is at most the product of squared norms plus t squared times the following quantity. Take 1−R plus 2(d²+1) times the sum over rows of the expected share a_i² divided by the squared norm of a, using zero shares for the zero vector.
-/

set_option maxHeartbeats 1600000
namespace RP
open Finset
variable {m q : ℕ}

abbrev emb (m q : ℕ) := {f : Fin m → Fin q // Function.Injective f}

noncomputable def wt (B : Fin m → Fin q → ℝ) (f : Fin m → Fin q) := ∏ i, B i (f i)
noncomputable def R (B : Fin m → Fin q → ℝ) := ∑ f : emb m q, wt B f.val
noncomputable def pair (S : Finset (Fin q)) (a b : Fin q → ℝ) :=
  (∑ c ∈ S, a c) * (∑ c ∈ S, b c) - ∑ c ∈ S, a c * b c

lemma free_mem (f : Fin m → Fin q) (c : Fin q) :
    c ∈ (univ \ univ.image f) ↔ c ∉ Set.range f := by
  simp [Set.mem_range]

lemma free_card (f : emb m q) :
    (univ \ univ.image f.val).card = q - m := by
  rw [card_sdiff_of_subset (subset_univ _), card_image_of_injective _ f.property,
    card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]

lemma free_snoc (f : Fin m → Fin q) (c : Fin q) :
    univ \ univ.image (Fin.snoc f c) = (univ \ univ.image f).erase c := by
  ext y
  rw [free_mem, mem_erase, free_mem, Fin.range_snoc, Set.mem_insert_iff, not_or]

lemma sum_extend (F : (Fin (m+1) → Fin q) → ℝ)
    (join : (Fin m → Fin q) → Fin q → Fin (m+1) → Fin q)
    (inj : ∀ f g c d, join f c = join g d → f = g ∧ c = d)
    (sur : ∀ z, ∃ f c, join f c = z)
    (ok : ∀ f c, Function.Injective (join f c) ↔ Function.Injective f ∧ c ∉ Set.range f) :
    ∑ z : emb (m+1) q, F z.val =
      ∑ f : emb m q, ∑ c ∈ univ \ univ.image f.val, F (join f.val c) := by
  rw [sum_sigma' (σ := fun _ : emb m q => Fin q)]
  symm
  refine sum_bij (fun z hz => ⟨join z.1.val z.2,
    (ok _ _).mpr ⟨z.1.property,(free_mem _ _).mp (mem_sigma.mp hz).2⟩⟩)
    (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro z _ w _ e
    have eq : join z.1.val z.2 = join w.1.val w.2 := congrArg Subtype.val e
    obtain ⟨h,k⟩ := inj _ _ _ _ eq
    exact Sigma.ext (Subtype.ext h) (heq_of_eq k)
  · intro z _
    obtain ⟨f,c,e⟩ := sur z.val
    have h := (ok f c).mp (by rw [e]; exact z.property)
    exact ⟨⟨⟨f,h.1⟩,c⟩,mem_sigma.mpr ⟨mem_univ _,(free_mem _ _).mpr h.2⟩,Subtype.ext e⟩

lemma sum_cons (F : (Fin (m+1) → Fin q) → ℝ) :
    ∑ z : emb (m+1) q, F z.val =
      ∑ f : emb m q, ∑ c ∈ univ \ univ.image f.val, F (Fin.cons c f.val) := by
  refine sum_extend F (fun f c => Fin.cons c f) ?_ ?_ ?_
  · exact fun _ _ _ _ e => (Fin.cons_inj.mp e).symm
  · exact fun z => ⟨Fin.tail z,z 0,Fin.cons_self_tail z⟩
  · intro f c
    exact Fin.cons_injective_iff.trans and_comm

lemma sum_snoc (F : (Fin (m+1) → Fin q) → ℝ) :
    ∑ z : emb (m+1) q, F z.val =
      ∑ f : emb m q, ∑ c ∈ univ \ univ.image f.val, F (Fin.snoc f.val c) := by
  refine sum_extend F (fun f c => Fin.snoc f c) ?_ ?_ ?_
  · exact fun _ _ _ _ e => Fin.snoc_inj.mp e
  · exact fun z => ⟨Fin.init z,z (Fin.last _),Fin.snoc_init_self z⟩
  · exact fun _ _ => Fin.snoc_injective_iff

lemma wt_cons (B : Fin m → Fin q → ℝ) (a : Fin q → ℝ) (f : Fin m → Fin q) (c : Fin q) :
    wt (Fin.cons a B) (Fin.cons c f) = wt B f * a c := by
  rw [wt, Fin.prod_univ_succ, wt]
  simp only [Fin.cons_zero,Fin.cons_succ,mul_comm]

lemma wt_snoc (B : Fin m → Fin q → ℝ) (b : Fin q → ℝ) (f : Fin m → Fin q) (c : Fin q) :
    wt (Fin.snoc B b) (Fin.snoc f c) = wt B f * b c := by
  rw [wt, Fin.prod_univ_castSucc, wt]
  simp only [Fin.snoc_castSucc,Fin.snoc_last]

lemma R_cons (B : Fin m → Fin q → ℝ) (a : Fin q → ℝ) :
    R (Fin.cons a B) = ∑ f : emb m q, wt B f.val * ∑ c ∈ univ \ univ.image f.val, a c := by
  rw [R, sum_cons (wt (Fin.cons a B))]
  simp only [wt_cons, mul_sum]

lemma R_snoc (B : Fin m → Fin q → ℝ) (b : Fin q → ℝ) :
    R (Fin.snoc B b) = ∑ f : emb m q, wt B f.val * ∑ c ∈ univ \ univ.image f.val, b c := by
  rw [R, sum_snoc (wt (Fin.snoc B b))]
  simp only [wt_snoc, mul_sum]

lemma empty_emb (q : ℕ) : (univ : Finset (emb 0 q)) =
    {⟨Fin.elim0, by intro i; exact Fin.elim0 i⟩} := by
  ext f
  simp only [mem_univ,mem_singleton,true_iff]
  exact Subtype.ext (funext fun i => Fin.elim0 i)

lemma R_zero (B : Fin 0 → Fin q → ℝ) : R B = 1 := by
  rw [R, empty_emb, sum_singleton, wt]
  simp

lemma R_one (B : Fin 1 → Fin q → ℝ) : R B = ∑ c, B 0 c := by
  have e : R B = R (Fin.cons (B 0) (Fin.tail B)) := by rw [Fin.cons_self_tail]
  rw [e, R_cons, empty_emb, sum_singleton, wt]
  simp

lemma pair_erase (S : Finset (Fin q)) (a b : Fin q → ℝ) :
    ∑ c ∈ S, b c * (∑ d ∈ S.erase c, a d) = pair S a b := by
  calc
    _ = ∑ c ∈ S, ((∑ d ∈ S, a d) * b c - a c * b c) := by
      refine sum_congr rfl fun c hc => ?_
      rw [← sum_erase_add _ a hc]
      ring
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, pair]

lemma R_pair (B : Fin m → Fin q → ℝ) (a b : Fin q → ℝ) :
    R (Fin.cons a (Fin.snoc B b)) =
      ∑ f : emb m q, wt B f.val * pair (univ \ univ.image f.val) a b := by
  rw [R_cons, sum_snoc (fun f => wt (Fin.snoc B b) f * ∑ c ∈ univ \ univ.image f, a c)]
  refine sum_congr rfl fun f _ => ?_
  simp only [wt_snoc,free_snoc,mul_assoc,← mul_sum,pair_erase]

lemma pair_shift (S : Finset (Fin q)) (a b : Fin q → ℝ) (r : ℝ) :
    pair S (fun c => a c - r) (fun c => b c - r) =
      pair S a b - (S.card*r - r) * ((∑ c ∈ S, a c) + ∑ c ∈ S, b c) +
        (S.card*r - r) * (S.card*r) := by
  have cross :
      ∑ c ∈ S, (a c - r)*(b c - r) =
        ∑ c ∈ S, (a c*b c - a c*r - r*b c + r*r) := by
    exact sum_congr rfl fun _ _ => by ring
  unfold pair
  rw [cross]
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,← mul_sum]
  ring

lemma R_centered (B : Fin m → Fin q → ℝ) (a b : Fin q → ℝ) (hq : m+1 < q) :
    R (Fin.cons a (Fin.snoc B b)) -
      (1 - ((m:ℝ)+1)/q) * (R (Fin.cons a B) + R (Fin.snoc B b)) +
      (1 - ((m:ℝ)+1)/q) * (1 - (m:ℝ)/q) * R B =
      ∑ f : emb m q, wt B f.val *
        pair (univ \ univ.image f.val) (fun c => a c - 1/q) (fun c => b c - 1/q) := by
  have qpos : (q:ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have e : ((q:ℝ)-m)*(1/q) = 1 - (m:ℝ)/q := by field_simp
  have e' : (1 - (m:ℝ)/q) - 1/q = 1 - ((m:ℝ)+1)/q := by ring
  rw [R_pair, R_cons, R_snoc, R, ← sum_add_distrib, mul_sum, mul_sum, ← sum_sub_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  rw [pair_shift, free_card, Nat.cast_sub (by omega : m ≤ q), e, e']
  ring

lemma wt_nonneg (B : Fin m → Fin q → ℝ) (h0 : ∀ i c, 0 ≤ B i c) (f : Fin m → Fin q) :
    0 ≤ wt B f := prod_nonneg (fun i _ => h0 i _)

lemma R_snoc_le (B : Fin m → Fin q → ℝ) (b : Fin q → ℝ) (h0 : ∀ i c, 0 ≤ B i c)
    (hb : ∀ c, 0 ≤ b c) (hs : ∑ c, b c = 1) : R (Fin.snoc B b) ≤ R B := by
  rw [R_snoc,R]
  refine sum_le_sum fun f _ => mul_le_of_le_one_right (wt_nonneg B h0 _) ?_
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun c _ _ => hb c)).trans_eq hs

lemma R_le_prod (B : Fin m → Fin q → ℝ) (h0 : ∀ i c, 0 ≤ B i c) :
    R B ≤ ∏ i, ∑ c, B i c := by
  let F := fun f : emb m q => f.val
  have hinj : Function.Injective F := fun _ _ e => Subtype.ext e
  calc
    R B = ∑ f ∈ univ.image F, wt B f := by rw [sum_image hinj.injOn]; rfl
    _ ≤ ∑ f, wt B f := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun f _ _ => wt_nonneg B h0 f)
    _ = ∏ i, ∑ c, B i c := (Fintype.prod_sum (κ := fun _ => Fin q) B).symm

lemma R_bounds (B : Fin m → Fin q → ℝ) (h0 : ∀ i c, 0 ≤ B i c)
    (hs : ∀ i, ∑ c, B i c = 1) : R B ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨sum_nonneg (fun f _ => wt_nonneg B h0 f.val), (R_le_prod B h0).trans_eq ?_⟩
  simp [hs]

lemma R_charge_row (B : Fin m → Fin q → ℝ) (h0 : ∀ i c, 0 ≤ B i c)
    (hs : ∀ i, ∑ c, B i c = 1) (α : Fin q → ℝ) (hα : ∀ c, 0 ≤ α c) (j : Fin m) :
    (∑ f : emb m q, wt B f.val * α (f.val j)) ≤ ∑ c, α c * B j c := by
  let C (i : Fin m) (c : Fin q) := B i c * (if j = i then α c else 1)
  have pos (i c) : 0 ≤ C i c := by
    apply mul_nonneg (h0 i _)
    split
    · exact hα _
    exact zero_le_one
  have ew (f : Fin m → Fin q) : wt C f = wt B f * α (f j) := by
    unfold wt C
    rw [prod_mul_distrib,prod_ite_eq,if_pos (mem_univ _)]
  calc
    _ = R C := sum_congr rfl fun f _ => (ew f.val).symm
    _ ≤ ∏ i, ∑ c, C i c := R_le_prod C pos
    _ = _ := by
      rw [prod_eq_single j]
      · exact sum_congr rfl fun c _ => by simp [C,mul_comm]
      · intro i _ hi
        simpa only [C, if_neg hi.symm, mul_one] using hs i
      · exact fun h => (h (mem_univ _)).elim

lemma R_charge (B : Fin m → Fin q → ℝ) (h0 : ∀ i c, 0 ≤ B i c)
    (hs : ∀ i, ∑ c, B i c = 1) (α : Fin q → ℝ) (hα : ∀ c, 0 ≤ α c) :
    (∑ f : emb m q, wt B f.val * (∑ c ∈ univ.image f.val, α c)) ≤
      ∑ i : Fin m, ∑ c : Fin q, α c * B i c := by
  have eq (f : emb m q) : ∑ c ∈ univ.image f.val, α c = ∑ i, α (f.val i) :=
    sum_image f.property.injOn
  simp_rw [eq, mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun i _ => R_charge_row B h0 hs α hα i

end RP
set_option maxHeartbeats 1200000
namespace RP
open Finset
noncomputable section
variable {q d : ℕ}

def energy (a : Fin q → ℝ) := ∑ i, a i ^ 2
def ip (a b : Fin q → ℝ) := ∑ i, a i * b i
def share (a : Fin q → ℝ) (i : Fin q) := a i ^ 2 / energy a
def coef (d : ℕ) : ℝ := 2 * ((d:ℝ)^2+1)

lemma en_nn (a : Fin q → ℝ) : 0 ≤ energy a := sum_nonneg (fun _ _ => sq_nonneg _)
lemma share_nn (a : Fin q → ℝ) (i) : 0 ≤ share a i := div_nonneg (sq_nonneg _) (en_nn _)
lemma sum_share (a : Fin q → ℝ) : ∑ i, share a i ≤ 1 := by
  unfold share
  rw [← sum_div]
  change energy a / energy a ≤ 1
  rcases (en_nn a).eq_or_lt with e|h
  · simp [← e]
  exact (div_self h.ne').le

lemma share_eq (a : Fin q → ℝ) (S : Finset (Fin q)) :
    energy a * (∑ i ∈ S, share a i) = ∑ i ∈ S, a i ^ 2 := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rcases (en_nn a).eq_or_lt with h|h
  · have le : a i ^ 2 ≤ energy a := single_le_sum (f:=fun j => a j ^ 2)
      (fun j _ => sq_nonneg _) (mem_univ i)
    rw [← h,zero_mul]
    exact le_antisymm (sq_nonneg _) (le.trans h.ge)
  exact mul_div_cancel₀ _ h.ne'

lemma young_sq {x A B : ℝ} (ha : 0 ≤ A) (h : x^2 ≤ A * B) (hb : 0 ≤ B) (r : ℝ) :
    2 * r * x ≤ A + r^2 * B := by
  rcases ha.eq_or_lt with e|p
  · have : x = 0 := by nlinarith [show x ^ 2 ≤ 0 by simpa [← e] using h]
    rw [this, mul_zero]
    exact add_nonneg ha (mul_nonneg (sq_nonneg _) hb)
  apply le_of_mul_le_mul_left _ p
  nlinarith only [sq_nonneg (A - r*x), mul_le_mul_of_nonneg_left h (sq_nonneg r)]

lemma short_charge (a b : Fin q → ℝ) (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0)
    (S : Finset (Fin q)) (cnt : S.card ≤ d) (r : ℝ) :
    2*r*(pair (univ \ S) a b + ip a b) ≤
      energy a * energy b + r^2 * (coef d * ∑ i ∈ S, share a i) := by
  have splitA := sum_sdiff (subset_univ S) (f:=a)
  have splitB := sum_sdiff (subset_univ S) (f:=b)
  rw [ha] at splitA
  rw [hb] at splitB
  have eq : pair (univ \ S) a b + ip a b =
      (∑ i ∈ S, a i) * (∑ i ∈ S, b i) + (∑ i ∈ S, a i * b i) := by
    unfold pair ip
    rw [eq_neg_of_add_eq_zero_left splitA,eq_neg_of_add_eq_zero_left splitB]
    linarith only [sum_sdiff (subset_univ S) (f:=fun i => a i * b i)]
  have trunc (c : Fin q → ℝ) : (∑ i ∈ S, c i)^2 ≤ (d:ℝ) * (∑ i ∈ S, c i^2) :=
    (sq_sum_le_card_mul_sum_sq (s:=S) (f:=c)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast cnt) (sum_nonneg (fun _ _ => sq_nonneg _)))
  have small : ∑ i ∈ S, b i ^ 2 ≤ energy b :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have h₁ : ((∑ i ∈ S, a i) * (∑ i ∈ S, b i))^2 ≤
      (d:ℝ)^2 * (∑ i ∈ S, a i ^ 2) * energy b := by
    rw [mul_pow]
    have k := mul_le_mul (trunc a) ((trunc b).trans (mul_le_mul_of_nonneg_left small
      (Nat.cast_nonneg _))) (sq_nonneg _) ((sq_nonneg _).trans (trunc a))
    exact k.trans_eq (by ring)
  have h₂ := (sum_mul_sq_le_sq_mul_sq S a b).trans (mul_le_mul_of_nonneg_left small
    (sum_nonneg fun i _ => sq_nonneg (a i)))
  rw [eq]
  apply young_sq (mul_nonneg (en_nn a) (en_nn b)) _
    (mul_nonneg (by unfold coef; positivity) (sum_nonneg fun i _ => share_nn a i)) r
  rw [show energy a * energy b * (coef d * ∑ i ∈ S, share a i) =
    coef d * (energy a * ∑ i ∈ S, share a i) * energy b by ring,share_eq]
  unfold coef
  nlinarith only [h₁,h₂,sq_nonneg ((∑ i ∈ S, a i)*(∑ i ∈ S, b i) - ∑ i ∈ S, a i*b i)]

end
end RP
set_option maxHeartbeats 1300000
namespace RP
noncomputable section
open Finset
variable {q d : ℕ}
def shift (a : Fin q → ℝ) (i : Fin q) := a i - 1 / (q:ℝ)

lemma shift_sum (a : Fin q → ℝ) (hq : 0 < q) (ha : ∑ i, a i = 1) :
    ∑ i, shift a i = 0 := by
  simp [shift,sum_sub_distrib,ha,show (q:ℝ) ≠ 0 by exact_mod_cast hq.ne']

lemma shift_energy (a : Fin q → ℝ) (hq : 0 < q) (ha : ∑ i, a i = 1) :
    energy (shift a) = energy a - 1 / (q:ℝ) := by
  unfold energy shift
  simp_rw [sub_sq,sum_add_distrib,sum_sub_distrib,
    ← sum_mul,← mul_sum,ha,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have pos : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp
  ring

def remainder (B : Fin d → Fin q → ℝ) (a b : Fin q → ℝ) :=
  ∑ f : emb d q, wt B f.val * pair (univ \ univ.image f.val) a b

lemma charge_bound (B : Fin d → Fin q → ℝ) (h0 : ∀ i c, 0 ≤ B i c)
    (hs : ∀ i, ∑ c, B i c = 1) (a b : Fin q → ℝ) (ha : ∑ i, a i = 0)
    (hb : ∑ i, b i = 0) (r : ℝ) :
    2*r*(remainder B a b + ip a b) ≤ energy a * energy b +
      r^2 * (1 - R B + coef d * ∑ i, ∑ c, share a c * B i c) := by
  have rest : 2*r*ip a b ≤ energy a * energy b + r^2 := by
    simpa using young_sq (mul_nonneg (en_nn a) (en_nn b))
      (show ip a b ^ 2 ≤ energy a * energy b * 1 by
        rw [mul_one]; exact sum_mul_sq_le_sq_mul_sq univ a b) zero_le_one r
  have err := mul_le_mul_of_nonneg_left rest (sub_nonneg.mpr (R_bounds B h0 hs).2)
  have bound : 2*r*(remainder B a b + R B * ip a b) ≤
      R B * (energy a * energy b) + r^2 * coef d *
        ∑ f : emb d q, wt B f.val * (∑ c ∈ univ.image f.val, share a c) := by
    unfold remainder R
    rw [sum_mul,sum_mul,← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro f _
    have size : (univ.image f.val).card ≤ d := card_image_le.trans (by simp)
    have step := mul_le_mul_of_nonneg_left
      (short_charge a b ha hb _ size r) (wt_nonneg B h0 f.val)
    linarith only [step]
  have charge := mul_le_mul_of_nonneg_left (R_charge B h0 hs _ (share_nn a))
    (show 0 ≤ r^2 * coef d by unfold coef; positivity)
  linarith only [charge,bound,err]

end
end RP

open Finset

theorem rainbow_path_centered_budget {d q : ℕ} (B : Fin d → Fin q → ℝ)
    (h0 : ∀ i c, 0 ≤ B i c) (hs : ∀ i, ∑ c, B i c = 1)
    (a b : Fin q → ℝ) (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0) (t : ℝ) :
    2*t*(RP.remainder B a b + RP.ip a b) ≤ RP.energy a * RP.energy b +
      t^2 * (1 - RP.R B + RP.coef d * ∑ i, ∑ c, RP.share a c * B i c) := by
  exact RP.charge_bound B h0 hs a b ha hb t
