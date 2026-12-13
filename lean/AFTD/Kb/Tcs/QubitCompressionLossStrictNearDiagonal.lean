import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLossFlatPhaseBound
import AFTD.Kb.Tcs.QubitCompressionLoss
import AFTD.Kb.Tcs.QubitCompressionLossUnitaryConj
import AFTD.Kb.Tcs.QubitCompressionLossHollowExtremumRowOrthogonality
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.F

/-!
# qubit_compression_loss_strict_near_diagonal

Topic: quantum   Node: 4ab3ad10ae97

Provenance: original. Related work: OP-3544, inspired by the scalar-compression objective in arXiv:2612.14414, Equation (3), and the dephasing example in Proposition 3. Experiment 60523 tested the two-phase estimate used here. The paper establishes an exact dimension threshold and leaves this quantitative extremum outside its scope.

For every natural n ≥ 4, let A be n−1 traceless Hermitian n by n complex matrices with trace(A i * A j) equal to one when i = j and zero otherwise. Suppose 64 n^10 times the sum, over all matrices in the family and all off-diagonal positions, of the squared complex moduli of their entries is strictly less than one. If some two matrices in the family do not commute, there exists a complex n by 2 matrix Q with Qᴴ Q = I and qubit_compression_loss A Q strictly less than 2/n.
-/

namespace QFlat
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable {n : ℕ}
local notation "V" => Fin n → ℂ
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Fam" => Fin (n-1) → Matrix (Fin n) (Fin n) ℂ
variable {A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ}

def rest (a b : Fin n) := (univ.erase a).erase b
lemma mem_rest {a b k : Fin n} : k ∈ rest a b ↔ k ≠ b ∧ k ≠ a := by simp [rest]
lemma num {a b : Fin n} (ab : a ≠ b) (hn : 3 ≤ n) : (rest a b).card = n-2 := by
  rw [rest,card_erase_of_mem (by simp [Ne.symm ab]),card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin]
  omega
lemma separate {a b : Fin n} (ab : a ≠ b) (f : V) :
    ∑ k, f k = f a + (f b + ∑ k ∈ rest a b, f k) := by
  rw [rest,add_sum_erase _ _ (show b ∈ univ.erase a by simp [Ne.symm ab]),add_sum_erase _ _ (mem_univ a)]

lemma polygon {ι : Type} [Fintype ι] (h : 2 ≤ Fintype.card ι) :
    ∃ f : ι → ℂ, (∀ k, ‖f k‖ = 1) ∧ ∑ k, f k = 0 := by
  let m := Fintype.card ι
  have hm : 2 ≤ m := h
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (m:ℂ))
  have hr : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m (by omega)
  let e : ι ≃ Fin m := Fintype.equivFin ι
  refine ⟨fun k => ζ^(e k).val, fun k => ?_, ?_⟩
  · rw [norm_pow,hr.norm'_eq_one (by omega),one_pow]
  · rw [Equiv.sum_comp e (fun j : Fin m => ζ^j.val),
      Fin.sum_univ_eq_sum_range (fun i => ζ^i)]
    exact hr.geom_sum_eq_zero (by omega)

lemma opposite {a b c : Fin n} (ab : a ≠ b) (hn : 4 ≤ n) (hc : c ∈ rest a b) :
    ∃ z : Fin n → ℂ, reg z ∧ zero z ∧ z a = 1 ∧ z b = -1 ∧ z c = I := by
  let S := rest a b
  have sc : 2 ≤ Fintype.card S := by rw [Fintype.card_coe,num ab (by omega)]; omega
  obtain ⟨f,hf,hs⟩ := polygon sc
  let r := I * conj (f ⟨c,hc⟩)
  have hr : ‖r‖ = 1 := by simp [r,norm_mul,hf]
  let z := fun k => if h : k ∈ S then r * f ⟨k,h⟩ else (if k = a then (1:ℂ) else -1)
  have za : z a = 1 := by simp [z,S,mem_rest]
  have zb : z b = -1 := by simp [z,S,mem_rest,Ne.symm ab]
  refine ⟨z,?_,?_,za,zb,?_⟩
  · intro k
    unfold z
    split
    · rw [norm_mul,hr,hf,one_mul]
    · split <;> simp
  · have q : ∑ k ∈ S, z k = 0 := by
      rw [← Finset.sum_attach S z,← univ_eq_attach]
      have e : ∀ k : S, z k = r * f k := fun k => dif_pos k.property
      simp only [e,← mul_sum,hs,mul_zero]
    rw [zero,separate ab z,za,zb,q]
    ring
  · have one : conj (f ⟨c,hc⟩) * f ⟨c,hc⟩ = 1 := by
      rw [← normSq_eq_conj_mul_self,normSq_eq_norm_sq,hf,one_pow,ofReal_one]
    unfold z
    rw [dif_pos (show c ∈ S from hc)]
    simp only [r,mul_assoc,one,mul_one]

lemma aligned {a b : Fin n} (ab : a ≠ b) (hn : 3 ≤ n) :
    ∃ z : Fin n → ℂ, reg z ∧ zero z ∧ 1 ≤ ‖1 + conj (z a) * z b‖ := by
  obtain ⟨f,hf,hs⟩ := polygon (ι := Fin n) (by rw [Fintype.card_fin]; omega)
  have fc : conj (f a) * f a = 1 := unit_c hf a
  have pa : ∃ k ∈ univ.erase a, 1 ≤ ‖1 + conj (f a)*f k‖ := by
    by_contra! t
    have ne : (univ.erase a).Nonempty := ⟨b,by simp [Ne.symm ab]⟩
    have l : ∀ k ∈ univ.erase a, (conj (f a)*f k).re < -1/2 := by
      intro k hk
      have v := pow_lt_pow_left₀ (t k hk) (norm_nonneg _) (show (2:ℕ) ≠ 0 by decide)
      rw [← normSq_eq_norm_sq,normSq_add,normSq_one,normSq_eq_norm_sq,norm_mul,
        Complex.norm_conj,hf,hf,one_mul,one_mul,conj_re] at v
      linarith
    have s := sum_lt_sum_of_nonempty ne l
    have sm : ∑ k ∈ univ.erase a, conj (f a)*f k = -1 := by
      have q : ∑ k, conj (f a)*f k = 0 := by rw [← mul_sum,hs,mul_zero]
      rw [← add_sum_erase _ _ (mem_univ a),fc] at q
      linear_combination q
    rw [← Complex.re_sum,sm,neg_re,one_re,sum_const,card_erase_of_mem (mem_univ a),card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub (by omega),Nat.cast_one] at s
    linarith [show (3:ℝ) ≤ (n:ℝ) by exact_mod_cast hn]
  obtain ⟨k,hk,v⟩ := pa
  have ak := Ne.symm (ne_of_mem_erase hk)
  let p := Equiv.swap b k
  refine ⟨fun j => f (p j),fun j => hf _,(Equiv.sum_comp p f).trans hs,?_⟩
  simpa [p,Equiv.swap_apply_of_ne_of_ne ab ak] using v
end
end QFlat
namespace QFlat
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable {n : ℕ}
local notation "V" => Fin n → ℂ
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Fam" => Fin (n-1) → Matrix (Fin n) (Fin n) ℂ
variable {A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ}
lemma sum_weight (a b : Fin n) (z : V) (h0 : zero z) : zero (weight a b z) := by
  unfold zero at *
  simp only [weight,sum_add_distrib,← mul_sum,← map_sum,h0,map_zero,mul_zero,add_zero]
lemma weight_norm (a b : Fin n) (z : V) (hz : reg z) (i : Fin n) :
    ‖weight a b z i‖ ≤ 2 := by
  apply (norm_add_le _ _).trans
  unfold reg at hz
  simp [norm_mul,hz]
  <;> norm_num

lemma swap_test {a b c d : Fin n} (hc : c ∈ rest a b) (hd : d ∈ rest a b) (r z : V) :
    test a b r z - test a b r (z ∘ Equiv.swap c d) =
    (weight a b z c - weight a b z d)*(r c-r d) := by
  by_cases cd : c=d
  · subst d; simp
  obtain ⟨cb,ca⟩ := mem_rest.mp hc
  obtain ⟨db,da⟩ := mem_rest.mp hd
  let w := weight a b z
  have h : weight a b (z ∘ Equiv.swap c d) = w ∘ Equiv.swap c d := by
    funext i
    simp only [w,weight,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (Ne.symm ca) (Ne.symm da),
      Equiv.swap_apply_of_ne_of_ne (Ne.symm cb) (Ne.symm db)]
  unfold test
  rw [h,separate cd,separate cd (fun k => (w ∘ Equiv.swap c d) k * r k)]
  have rem : ∑ k ∈ rest c d, (w ∘ Equiv.swap c d) k * r k = ∑ k ∈ rest c d, w k * r k := by
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨kd,kc⟩ := mem_rest.mp hk
    rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne kc kd]
  rw [rem,Function.comp_apply,Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
  unfold w
  ring

lemma rest_sum {a b : Fin n} (ab : a ≠ b) {r : Fin n → ℂ} (hr : zero r) (eq : r a = r b) :
    ∑ k ∈ rest a b, r k = -2 * r a := by
  rw [zero,separate ab r,← eq] at hr
  linear_combination hr

lemma centered {a b c : Fin n} (hn : 4 ≤ n) (ab : a ≠ b) (hc : c ∈ rest a b)
    (r : V) (hr : zero r) (eq : r a = r b) (K : ℝ) (hk : 0 ≤ K)
    (ht : ∀ z : Fin n → ℂ, reg z → zero z → ‖test a b r z‖ ≤ K) :
    ‖((rest a b).card:ℂ) * r c + 2*r a‖ ≤ 2 * (rest a b).card * K := by
  obtain ⟨z,hz,h0,za,zb,zc⟩ := opposite ab hn hc
  let S := rest a b
  let w := weight a b z
  have wa : w a = 0 := by simp [w,weight,za,zb]
  have wb : w b = 0 := by simp [w,weight,za,zb]
  have wc : w c = 2*I := by simp [w,weight,za,zb,zc]; ring
  have sw : ∑ k ∈ S, w k = 0 := by
    rw [rest_sum ab (r := w) (sum_weight a b z h0) (wa.trans wb.symm),wa,mul_zero]
  have sr : ∑ i ∈ S, r i = -2*r a := rest_sum ab hr eq
  have e : ∑ d ∈ S, (w c-w d)*(r c-r d) = w c * ((S.card:ℂ)*r c+2*r a) + test a b r z := by
    have f : test a b r z = ∑ i ∈ S, w i * r i := by
      change ∑ i, w i * r i = _
      rw [separate ab,wa,wb,zero_mul,zero_mul,zero_add,zero_add]
    simp only [sub_mul,mul_sub,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_mul,sr,sw,f]
    ring
  have sumle : ‖∑ d ∈ S, (w c-w d)*(r c-r d)‖ ≤ S.card * (K + K) := by
    apply (norm_sum_le _ _).trans
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun d hd => ?_
    rw [← swap_test hc hd r z]
    exact (norm_sub_le _ _).trans (add_le_add (ht _ hz h0)
      (ht _ (fun i => hz _) ((Equiv.sum_comp (Equiv.swap c d) z).trans h0)))
  have sub := norm_sub_le (∑ d ∈ S, (w c-w d)*(r c-r d)) (test a b r z)
  rw [e,add_sub_cancel_right,norm_mul,wc,norm_mul,Complex.norm_I,Complex.norm_ofNat,mul_one] at sub
  rw [e] at sumle
  rw [wc] at sumle
  have sn : (1:ℝ) ≤ S.card := by exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨c,hc⟩)
  change ‖(S.card:ℂ)*r c+2*r a‖ ≤ 2*(S.card:ℝ)*K
  nlinarith only [sumle,sub,ht z hz h0,mul_le_mul_of_nonneg_right sn hk,hk]

lemma coordinate {a b : Fin n} (hn : 4 ≤ n) (ab : a ≠ b)
    (r : V) (hr : zero r) (eq : r a = r b) (K : ℝ) (hk : 0 ≤ K)
    (ht : ∀ z : Fin n → ℂ, reg z → zero z → ‖test a b r z‖ ≤ K) (c : Fin n) :
    ‖r c‖ ≤ 8 * n * K := by
  let S := rest a b
  have sn : (S.card:ℝ)+2 = n := by rw [show S.card = n-2 from num ab (by omega),Nat.cast_sub (by omega)]; norm_num
  have sp : 1 ≤ (S.card:ℝ) := by linarith [show (4:ℝ) ≤ (n:ℝ) by exact_mod_cast hn]
  have nk : K ≤ (n:ℝ)*K := by nlinarith [mul_le_mul_of_nonneg_right sp hk]
  obtain ⟨z,hz,h0,ht1⟩ := aligned ab (by omega : 3 ≤ n)
  let w := weight a b z
  let t := 1 + conj (z a)*z b
  have wa : w a = t := by
    unfold w weight t
    rw [unit_c hz]
    ring
  have wb : w b = t := by
    unfold w weight t
    rw [mul_comm (z b),unit_c hz]
  have sw : ∑ k ∈ S, w k = -2*t := by
    rw [rest_sum ab (r := w) (sum_weight a b z h0) (wa.trans wb.symm),wa]
  have f : test a b r z = t * r a + (t * r a + ∑ i ∈ S, w i * r i) := by
    change ∑ i, w i * r i = _
    rw [separate ab,wa,wb,← eq]
  have e : 2*((S.card:ℂ)+2)*t*r a =
      (S.card:ℂ) * test a b r z - ∑ i ∈ S, w i*((S.card:ℂ)*r i+2*r a) := by
    have er : ∑ i ∈ S, w i*((S.card:ℂ)*r i+2*r a) =
        (S.card:ℂ)*(∑ i ∈ S, w i*r i) + (∑ i ∈ S, w i)*(2*r a) := by
      rw [mul_sum,sum_mul,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [er,sw,f]; ring
  have sr : ‖∑ i ∈ S, w i*((S.card:ℂ)*r i+2*r a)‖ ≤ S.card * (2*(2*S.card*K)) := by
    apply (norm_sum_le _ _).trans
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    rw [norm_mul]
    exact mul_le_mul (weight_norm a b z hz i) (centered hn ab hi r hr eq K hk ht)
      (norm_nonneg _) (by norm_num)
  have la : ‖r a‖ ≤ 3*n*K := by
    have sub := norm_sub_le ((S.card:ℂ)*test a b r z)
      (∑ i ∈ S, w i*((S.card:ℂ)*r i+2*r a))
    rw [← e,show (S.card:ℂ)+2 = (n:ℂ) by exact_mod_cast sn,norm_mul,norm_mul,norm_mul,
      Complex.norm_ofNat,Complex.norm_natCast,norm_mul,Complex.norm_natCast] at sub
    have d := mul_le_mul_of_nonneg_left (ht z hz h0) (Nat.cast_nonneg S.card)
    have e1 : 1 ≤ ‖t‖ := ht1
    have e2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1
      (show 0 ≤ 2*(n:ℝ) by positivity)) (norm_nonneg (r a))
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*(n:ℝ) by positivity)
    have sk := mul_le_mul_of_nonneg_right sp hk
    rw [← sn] at e2 sub ⊢
    nlinarith only [e2,sub,d,sr,sk,hk,mul_nonneg (sq_nonneg (S.card:ℝ)) hk]
  by_cases hc : c ∈ S
  · have u := centered hn ab hc r hr eq K hk ht
    have d := norm_sub_le ((S.card:ℂ)*r c+2*r a) (2*r a)
    rw [add_sub_cancel_right,norm_mul,Complex.norm_natCast,norm_mul,Complex.norm_ofNat] at d
    apply le_of_mul_le_mul_left _ (show 0 < (S.card:ℝ) by linarith)
    have p : S.card * K ≤ n*K := mul_le_mul_of_nonneg_right (by linarith) hk
    change ‖(S.card:ℂ)*r c+2*r a‖ ≤ 2*(S.card:ℝ)*K at u
    nlinarith only [la,d,u,p,mul_le_mul_of_nonneg_right sp (show 0 ≤ (n:ℝ)*K by positivity)]
  · change c ∉ rest a b at hc
    simp only [mem_rest,not_and_or,not_not] at hc
    rcases hc with hcb|hca
    · rw [hcb,← eq]; nlinarith [show 0 ≤ (n:ℝ)*K by positivity]
    · rw [hca]; nlinarith [show 0 ≤ (n:ℝ)*K by positivity]
end
end QFlat
namespace QFlat
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable {n : ℕ}
local notation "V" => Fin n → ℂ
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Fam" => Fin (n-1) → Matrix (Fin n) (Fin n) ℂ
variable {A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ}
def stationary (A : Fam) : Prop := ∀ a b, a ≠ b → edge A a b a = edge A a b b
def traceless (A : Fam) := ∀ i, (A i).trace = 0
lemma single_mass (A : Fam) (a b : Fin n) :
    ∑ i, normSq (off (A i) a b) ≤ mass A := by
  refine sum_le_sum fun i _ => ?_
  apply le_trans _ (single_le_sum (f := fun k => ∑ l, normSq (off (A i) k l))
    (fun k _ => sum_nonneg fun _ _ => normSq_nonneg _) (mem_univ a))
  exact single_le_sum (f := fun l => normSq (off (A i) a l))
    (fun _ _ => normSq_nonneg _) (mem_univ b)
lemma edge_zero (t : traceless A) (a b : Fin n) : zero (edge A a b) := by
  unfold zero edge
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [← sum_mul]
  change (A i).trace * _ = _
  rw [t i,zero_mul]

lemma max_bound (hn : 4 ≤ n) (h : herm A) (g : gram A) (t : traceless A)
    (st : stationary A) (hl : large A) (a b k l : Fin n) :
    normSq (comb A (fun j => off (A j) a b) k l) ≤
      (8 * (n:ℝ)^3 * mass A)^2 := by
  by_cases ab : a=b
  · subst b; simp [comb,off_diag,sq_nonneg]
  by_cases kl : k=l
  · subst l
    have q := coordinate hn ab (edge A a b) (edge_zero t a b) (st a b ab)
      _ (mul_nonneg (sq_nonneg (n:ℝ)) (mass_nn A))
      (fun z hz h0 => qubit_compression_loss_flat_phase_bound n (by omega) A h g hl a b ab z hz h0) k
    have e : comb A (fun j => off (A j) a b) k k = edge A a b k := by
      simp [comb,edge,off,ab,mul_comm]
    rw [e,normSq_eq_norm_sq]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact q.trans_eq (by ring)
  · have q := cs (fun j => off (A j) a b) (fun j => off (A j) k l)
    have e : comb A (fun j => off (A j) a b) k l =
        ∑ j, off (A j) a b * off (A j) k l := by simp [comb,off,kl]
    rw [e]
    apply q.trans
    apply (mul_le_mul (single_mass A a b) (single_mass A k l)
      (sum_nonneg fun _ _ => normSq_nonneg _) (mass_nn _)).trans
    rw [← pow_two]
    apply pow_le_pow_left₀ (mass_nn A)
    apply le_mul_of_one_le_left (mass_nn _)
    have u : (1:ℝ) ≤ (n:ℝ)^3 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ n by omega))
    linarith

lemma gap (hn : 4 ≤ n) (h : herm A) (g : gram A) (t : traceless A)
    (st : stationary A) (hl : large A) :
    mass A = 0 ∨ 1 ≤ 64*(n:ℝ)^10 * mass A := by
  have q : mass A = ∑ a, ∑ b, ∑ i, normSq (off (A i) a b) := by
    unfold mass wt
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have d : mass A ≤ ∑ _a : Fin n, ∑ _b : Fin n, ∑ _k : Fin n, ∑ _l : Fin n,
      (8 * (n:ℝ)^3 * mass A)^2 := by
    nth_rw 1 [q]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    rw [← energy h g (fun i => off (A i) a b)]
    exact sum_le_sum fun k _ => sum_le_sum fun l _ => max_bound hn h g t st hl a b k l
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at d
  rcases (mass_nn A).eq_or_lt with e|e
  · exact Or.inl e.symm
  right
  apply le_of_mul_le_mul_left _ e
  linear_combination d

lemma mass_zero (h : mass A = 0) (i : Fin (n-1)) (a b : Fin n) (ab : a ≠ b) : A i a b = 0 := by
  have d := single_mass A a b
  rw [h] at d
  have v := (single_le_sum (f := fun i => normSq (off (A i) a b))
    (fun _ _ => normSq_nonneg _) (mem_univ i)).trans d
  simpa [off,ab] using normSq_eq_zero.mp (le_antisymm v (normSq_nonneg _))

lemma comm_zero (h : mass A = 0) (i j : Fin (n-1)) : A i * A j = A j * A i := by
  have d : ∀ k, A k = Matrix.diagonal (fun l => A k l l) := by
    intro k
    ext a b
    by_cases ab : a = b
    · subst b; simp
    rw [mass_zero h k a b ab,Matrix.diagonal_apply_ne _ ab]
  rw [d i,d j,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  simp only [mul_comm]

end
end QFlat
namespace QFlat
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable {n : ℕ}
local notation "V" => Fin n → ℂ
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Fam" => Fin (n-1) → Matrix (Fin n) (Fin n) ℂ
variable {A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ}

def diagMass (A : Fam) := ∑ i, ∑ a, normSq (A i a a)
def changeBasis (A : Fam) (U : Mat) := fun i => Uᴴ * A i * U
lemma sum_diag_mass (h : herm A) (g : gram A) :
    mass A + diagMass A = ((n - 1 : ℕ):ℝ) := by
  unfold mass diagMass
  rw [← sum_add_distrib]
  have e : ∀ i, wt (A i) + (∑ a, normSq (A i a a)) = 1 := by
    intro i
    have q : ∑ a, ∑ b, normSq (A i a b) = 1 := by
      apply Complex.ofReal_injective
      simpa only [ofReal_sum,normSq_eq_conj_mul_self,if_true,ofReal_one] using ortho_sum h g i i
    rw [← q,wt,← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    have eq : ∀ b, normSq (off (A i) a b) = normSq (A i a b) - if b = a then normSq (A i a a) else 0 := by
      intro b
      by_cases ab : a=b
      · subst b; simp [off]
      · simp [off,ab,Ne.symm ab]
    simp [eq,sum_sub_distrib]
  simp [e]

lemma changeH (h : herm A) (U : Mat) : herm (changeBasis A U) := by
  intro i
  simp [changeBasis,Matrix.IsHermitian,conjTranspose_mul,(h i).eq,Matrix.mul_assoc]
lemma changeG (g : gram A) (U : Mat) (hu : Uᴴ * U = 1) : gram (changeBasis A U) := by
  have hu' : U * Uᴴ = 1 := mul_eq_one_comm.mp hu
  intro i j
  have e : changeBasis A U i * changeBasis A U j = Uᴴ * (A i * A j) * U := by
    calc
      _ = Uᴴ * A i * (U * Uᴴ) * A j * U := by simp only [changeBasis,Matrix.mul_assoc]
      _ = _ := by rw [hu',Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [e,Matrix.trace_mul_cycle,hu',Matrix.one_mul,g i j]

def R (a b : Fin n) (r : ℝ) (v : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if j=a then (if i=a then (r:ℂ) else 0) + (if i=b then v else 0)
    else if j=b then (if i=b then (r:ℂ) else 0) - (if i=a then conj v else 0)
    else if i=j then 1 else 0

lemma Rcol {a b : Fin n} (ab : a ≠ b) (r : ℝ) (v : ℂ) (X : Mat) (i : Fin n) :
    (X * R a b r v) i a = X i a * r + X i b * v ∧
    (X * R a b r v) i b = X i b * r - X i a * conj v ∧
    ∀ c, c ≠ a → c ≠ b → (X * R a b r v) i c = X i c := by
  refine ⟨?_,?_,?_⟩
  · simp [R,Matrix.mul_apply,mul_add,mul_ite,sum_add_distrib]
  · simp [R,Matrix.mul_apply,Ne.symm ab,mul_sub,mul_ite,sum_sub_distrib]
  · intros; simp_all [R,Matrix.mul_apply,mul_ite]
lemma Runit {a b : Fin n} (ab : a ≠ b) (r : ℝ) (v : ℂ) (p : r*r + normSq v = 1) :
    (R a b r v)ᴴ * R a b r v = 1 := by
  have pc : (r:ℂ)*r + conj v*v = 1 := by
    rw [← normSq_eq_conj_mul_self,← ofReal_mul,← ofReal_add,p,ofReal_one]
  ext i j
  obtain ⟨la,lb,lc⟩ := Rcol ab r v (R a b r v)ᴴ i
  by_cases ja : j=a
  · subst j
    rw [la]
    by_cases ia : i=a
    · subst i; simpa [R,ab,Ne.symm ab,← starRingEnd_apply] using pc
    by_cases ib : i=b
    · subst i; simp [R,ab,Ne.symm ab,← starRingEnd_apply]; ring
    simp [R,ia,ib,Ne.symm ia,Ne.symm ib,Matrix.one_apply]
  by_cases jb : j=b
  · subst j
    rw [lb]
    by_cases ia : i=a
    · subst i; simp [R,ab,Ne.symm ab,← starRingEnd_apply]; ring
    by_cases ib : i=b
    · subst i; simp [R,ab,Ne.symm ab,← starRingEnd_apply]; linear_combination pc
    simp [R,ia,ib,Ne.symm ia,Ne.symm ib,Matrix.one_apply]
  rw [lc j ja jb]
  simp [R,ja,jb,Matrix.one_apply,eq_comm (a := i) (b := j)]
  <;> split_ifs <;> simp_all

lemma Rdiag {a b : Fin n} (ab : a ≠ b) (r : ℝ) (v : ℂ) (X : Mat) :
    let Y := (R a b r v)ᴴ * X * R a b r v
    Y a a = (X a a * r + X a b * v)*r + (X b a*r + X b b*v)*conj v ∧
    Y b b = (X b b * r - X b a * conj v)*r - (X a b*r-X a a*conj v)*v ∧
    ∀ c, c ≠ a → c ≠ b → Y c c = X c c := by
  dsimp only
  rw [Matrix.mul_assoc]
  have x : (R a b r v)ᴴ * (X * R a b r v) =
      ((X * R a b r v)ᴴ * R a b r v)ᴴ := by simp
  rw [x]
  refine ⟨?_,?_,?_⟩
  · rw [conjTranspose_apply,(Rcol ab r v _ a).1]
    simp only [conjTranspose_apply,(Rcol ab r v X a).1,(Rcol ab r v X b).1,
      ← starRingEnd_apply,map_add,map_mul,starRingEnd_self_apply,conj_ofReal]
  · rw [conjTranspose_apply,(Rcol ab r v _ b).2.1]
    simp only [conjTranspose_apply,(Rcol ab r v X b).2.1,(Rcol ab r v X a).2.1,
      ← starRingEnd_apply,map_sub,map_mul,starRingEnd_self_apply,conj_ofReal]
  · intro c ca cb
    rw [conjTranspose_apply,(Rcol ab r v _ c).2.2 c ca cb,conjTranspose_apply,star_star,
      (Rcol ab r v X c).2.2 c ca cb]
end
end QFlat
namespace QFlat
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable {n : ℕ}
local notation "V" => Fin n → ℂ
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Fam" => Fin (n-1) → Matrix (Fin n) (Fin n) ℂ
variable {A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ}

lemma delta_pair (x y u : ℂ) (hx : conj x=x) (hy : conj y=y) :
    2*(u*(x-y)).re ≤ normSq (x+u) + normSq (y-u) - (normSq x + normSq y) := by
  rw [add_comm x u,normSq_add,normSq_sub,hx]
  have t : (y * conj u).re = (u*y).re := by
    rw [← conj_re (y * conj u),map_mul,hy,starRingEnd_self_apply,mul_comm]
  rw [t,mul_sub,sub_re]
  linarith [normSq_nonneg u]

lemma moved {a b : Fin n} (ab : a ≠ b) (X : Mat) (hx : X.IsHermitian)
    (z : ℂ) (hz : normSq z = 1) (t r : ℝ) (pr : r*r*(1+t^2) = 1) :
    let Y := (R a b r ((r:ℂ)*t*z))ᴴ * X * R a b r ((r:ℂ)*t*z)
    2*(r*r)*(2*t*(z*(X a b*(X a a-X b b))).re -
      t^2 * normSq (X a a - X b b)) ≤
    (∑ k, normSq (Y k k)) - ∑ k, normSq (X k k) := by
  let v := (r:ℂ)*t*z
  let Y := (R a b r v)ᴴ * X * R a b r v
  let d := X a a-X b b
  let u := (r:ℂ)*r*((t:ℂ)*(z*X a b+conj z*X b a) - (t:ℂ)^2*d)
  have h0 : conj z*z = 1 := by rw [← normSq_eq_conj_mul_self,hz,ofReal_one]
  have h1 : (r:ℂ)*r*(1+(t:ℂ)^2)=1 := by exact_mod_cast pr
  obtain ⟨za,zb,rest'⟩ := Rdiag ab r v X
  have ea : Y a a = X a a + u := by
    unfold Y
    rw [za]
    unfold u d v
    simp only [map_mul,conj_ofReal]
    linear_combination X a a*h1 + (r:ℂ)^2*t^2*X b b*h0
  have eb : Y b b = X b b - u := by
    unfold Y
    rw [zb]
    unfold u d v
    simp only [map_mul,conj_ofReal]
    linear_combination X b b*h1 + (r:ℂ)^2*t^2*X a a*h0
  have es : ∑ k, normSq (Y k k) - ∑ k, normSq (X k k) =
      normSq (X a a+u)+normSq (X b b-u)-(normSq (X a a)+normSq (X b b)) := by
    rw [← sum_sub_distrib,← sum_subset (subset_univ ({a,b}:Finset (Fin n)))]
    · simp [ea,eb,ab]
    · intro k _ hk
      simp only [mem_insert,mem_singleton,not_or] at hk
      simp [Y,rest' k hk.1 hk.2]
  dsimp only
  rw [es]
  have ha : conj (X a a)=X a a := hx.apply a a
  have hb : conj (X b b)=X b b := hx.apply b b
  have hd : conj d=d := by simp [d,ha,hb]
  have eq : u*d = ((r*r:ℝ):ℂ)*((t:ℂ)*(z*(X a b*d) + conj (z*(X a b*d))) -
      ((t^2*normSq d:ℝ):ℂ)) := by
    unfold u
    simp only [map_mul,hd,show conj (X a b) = X b a from hx.apply b a,ofReal_mul,ofReal_pow,
      normSq_eq_conj_mul_self]
    ring
  have er := congrArg Complex.re eq
  simp only [re_ofReal_mul,sub_re,add_re,conj_re,ofReal_re] at er
  apply le_trans _ (delta_pair (X a a) (X b b) u ha hb)
  change _ ≤ 2*(u*d).re
  rw [er]
  unfold d
  exact le_of_eq (by ring)

lemma stat (h : herm A)
    (mx : ∀ U : Matrix (Fin n) (Fin n) ℂ, Uᴴ * U = 1 →
      diagMass (changeBasis A U) ≤ diagMass A) : stationary A := by
  intro a b ab
  let w := edge A a b a - edge A a b b
  let D := ∑ i, normSq (A i a a - A i b b)
  have van : ∀ z : ℂ, normSq z = 1 → -2*(z*w).re = 0 := by
    intro z hz
    apply OP3544.Rotation.small_linear (y:=D)
    intro t
    let r := (Real.sqrt (1+t^2))⁻¹
    have rp : 0 < r := by unfold r; positivity
    have pr : r*r*(1+t^2) = 1 := by
      unfold r
      rw [← mul_inv,Real.mul_self_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]
    have pu : r*r + normSq ((r:ℂ)*t*z) = 1 := by
      rw [normSq_mul,normSq_mul,normSq_ofReal,normSq_ofReal,hz]
      linear_combination pr
    have m := mx _ (Runit ab r _ pu)
    have q := sum_le_sum (s:=univ) (fun i _ => moved ab (A i) (h i) z hz t r pr)
    have ew : ∑ i, z*(A i a b*(A i a a-A i b b)) = z*w := by
      simp only [w,edge,← sum_sub_distrib,mul_sum]
      apply sum_congr rfl
      intros; ring
    rw [← mul_sum,sum_sub_distrib,← mul_sum,← mul_sum,← Complex.re_sum,ew,sum_sub_distrib] at q
    unfold diagMass changeBasis at m
    apply nonneg_of_mul_nonneg_right _ (show 0 < 2*(r*r) by positivity)
    unfold D
    linarith only [q,m]
  have z1 := van 1 (by simp)
  have z2 := van I (by simp)
  simp at z1 z2
  exact sub_eq_zero.mp (show w = 0 from Complex.ext (by simpa using z1) (by simpa using z2))

end
end QFlat
namespace QFlat
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable {n : ℕ}
local notation "V" => Fin n → ℂ
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Fam" => Fin (n-1) → Matrix (Fin n) (Fin n) ℂ
variable {A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ}
open scoped Matrix.Norms.Elementwise
lemma compact (n : ℕ) :
    IsCompact {U : Matrix (Fin n) (Fin n) ℂ | Uᴴ * U = 1} := by
  have closed : IsClosed {U : Matrix (Fin n) (Fin n) ℂ | Uᴴ * U = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  apply (isCompact_closedBall (0 : Matrix (Fin n) (Fin n) ℂ) 1).of_isClosed_subset closed
  intro U hu
  change Uᴴ * U = 1 at hu
  rw [Metric.mem_closedBall,dist_zero_right,Matrix.norm_le_iff zero_le_one]
  intro i j
  have s : ∑ k, normSq (U k j) = 1 := by
    apply Complex.ofReal_injective
    have t := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M j j) hu
    simpa [Matrix.mul_apply,conjTranspose_apply,ofReal_sum,normSq_eq_conj_mul_self] using t
  have p := single_le_sum (f:=fun k => normSq (U k j)) (fun _ _ => normSq_nonneg _) (mem_univ i)
  rw [s,normSq_eq_norm_sq] at p
  nlinarith

lemma local_result (hn : 4 ≤ n) (h : herm A) (g : gram A) (t : traceless A) (hl : large A)
    (he : 64*(n:ℝ)^10 * mass A < 1) : ∀ i j, A i * A j = A j * A i := by
  have cont : Continuous (fun U => diagMass (changeBasis A U)) := by
    unfold diagMass changeBasis
    fun_prop
  obtain ⟨U,hU,hm⟩ := (compact n).exists_isMaxOn ⟨1,by simp⟩ cont.continuousOn
  change Uᴴ * U = 1 at hU
  have hu : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  let F := changeBasis A U
  have mx : ∀ V' : Matrix (Fin n) (Fin n) ℂ, V'ᴴ * V' = 1 →
      diagMass (changeBasis A V') ≤ diagMass F := by
    intro V' q
    exact hm q
  have st : stationary F := by
    apply stat (changeH h U)
    intro V' q
    have p := mx (U*V') (by rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ U,hU,Matrix.one_mul,q])
    have e : changeBasis F V' = changeBasis A (U * V') := by
      funext i; simp only [F,changeBasis,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [e]; exact p
  have le : mass F ≤ mass A := by
    have z := mx 1 (by simp)
    have z' : diagMass A ≤ diagMass F := by
      rw [show changeBasis A 1 = A by funext i; simp [changeBasis]] at z
      exact z
    have a := sum_diag_mass h g
    have b : mass F + diagMass F = _ := sum_diag_mass (changeH h U) (changeG g U hU)
    linarith
  have ft : traceless F := by
    intro i
    unfold F changeBasis
    rw [Matrix.trace_mul_cycle,hu,Matrix.one_mul,t i]
  have fl : large F := by
    intro Q' q
    unfold F changeBasis
    rw [qubit_compression_loss_unitary_conj]
    apply hl
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ U,hU,Matrix.one_mul,q]
  have z := (gap hn (changeH h U) (changeG g U hU) ft st fl).resolve_right
    (not_le.mpr (lt_of_le_of_lt (mul_le_mul_of_nonneg_left le (by positivity)) he))
  intro i j
  have eq := congrArg (fun X => U * X * Uᴴ) (comm_zero z i j)
  have simplify : ∀ k l, U * (F k * F l) * Uᴴ = A k * A l := by
    intro k l
    calc
      _ = (U*Uᴴ) * A k * (U*Uᴴ) * A l * (U*Uᴴ) := by simp only [F,changeBasis,Matrix.mul_assoc]
      _ = _ := by simp [hu]
  exact (simplify _ _).symm.trans (eq.trans (simplify _ _))
end
end QFlat

theorem qubit_compression_loss_strict_near_diagonal (n : ℕ) (hn : 4 ≤ n)
    (A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ)
    (hH : ∀ j, (A j).IsHermitian) (ht : ∀ j, (A j).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (he : 64*(n:ℝ)^10 * (∑ i, ∑ a, ∑ b, Complex.normSq (if a = b then 0 else A i a b)) < 1)
    (hc : ∃ i j, A i * A j ≠ A j * A i) :
    ∃ Q : Matrix (Fin n) (Fin 2) ℂ, Q.conjTranspose * Q = 1 ∧
      qubit_compression_loss A Q < 2/(n:ℝ) := by
  by_contra! no
  obtain ⟨i,j,ne⟩ := hc
  exact ne (QFlat.local_result hn hH hg ht no he i j)
