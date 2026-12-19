import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicDoublePair
import AFTD.Kb.NumberTheory.SternDiatomicDyadicRelation
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.Tcs.F

/-!
# stern_diatomic_dyadic_lifted_edges

Topic: elementary_number_theory   Node: 2c034e620c97

Provenance: original. Related work: arXiv:2612.26228 §5.1, Conjectures 5.1 and 5.2 (OP-3911). Nonvanishing beyond the parity classes by lifting an integral test vector modulo eight.

Let H(h,n) be the rational order-n Hankel determinant with entries s(h+i+j) for i,j from zero through n−1, where s is the diatomic sequence. For nonnegative b,t put h=2^b and k=2^(b+2t+1). Both orders 4k−h+1 and 4k+1 give nonzero determinants at shift h. At shift one this includes 2^(2t+3) and 2^(2t+3)+1.
-/

namespace DiatomicLift
open Matrix LUMoment
noncomputable section

abbrev s (j : ℕ) : ℤ := sternDiatomic j
abbrev t (j : ℕ) : ℤ := DiatomicBinary.half j
abbrev F := ZMod 2
def r {n : ℕ} (h : ℕ) (v : Fin n → ℤ) (i : ℕ) : ℤ :=
  ∑ j : Fin n, v j * s (i+j.val+h)
def valid {n : ℕ} (h : ℕ) (v : Fin n → ℤ) := ∀ i < n, (4:ℤ) ∣ r h v i
def clean (h n : ℕ) := ∀ v : Fin n → ℤ, valid h v → ∀ i, (2:ℤ) ∣ v i
def primitive {n : ℕ} (v : Fin n → ℤ) := ∃ i, ¬(2:ℤ) ∣ v i

lemma two (j : ℕ) : s j + s (j+1) + s (j+2) = 2 * t j := by
  unfold s t
  exact_mod_cast DiatomicBinary.twice j

lemma triple {n : ℕ} (h : ℕ) (v : Fin n → ℤ) (i : ℕ) :
    r h v i + r h v (i+1) + r h v (i+2) = 2 * ∑ j, v j * t (i+j.val+h) := by
  unfold r
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show i+1+j.val+h=i+j.val+h+1 by omega,show i+2+j.val+h=i+j.val+h+2 by omega]
  linear_combination (v j) * two (i+j.val+h)

lemma halfrow {n : ℕ} {h : ℕ} {v : Fin n → ℤ} (hv : valid h v)
    (i : ℕ) (hi : i+2 < n) : (2:ℤ) ∣ ∑ j, v j * t (i+j.val+h) := by
  have h₁ := hv i (by omega)
  have h₂ := hv (i+1) (by omega)
  have h₃ := hv (i+2) hi
  have := triple h v i
  omega

lemma extra_even {n : ℕ} {h : ℕ} {v : Fin n → ℤ} (hn : 2 ≤ n) (hv : valid h v) :
    (2:ℤ) ∣ r h v n := by
  have h₀ := hv (n-2) (by omega)
  have h₁ := hv (n-2+1) (by omega)
  have hx := triple h v (n-2)
  rw [show n-2+2=n by omega] at hx
  omega

lemma primitive_kernel {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} (hz : M.det = 0) :
    ∃ v : Fin n → ℤ, primitive v ∧ M *ᵥ v = 0 := by
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  clear hv
  generalize hd : (v i).natAbs = d
  induction d using Nat.strong_induction_on generalizing v with
  | h d ih =>
    by_cases hp : primitive v
    · exact ⟨v,hp,he⟩
    unfold primitive at hp
    push Not at hp
    choose w hw using hp
    have e : v = (2:ℤ) • w := funext hw
    rw [e,Matrix.mulVec_smul] at he
    have hM : M *ᵥ w = 0 := by
      funext j
      have h := congrFun he j
      change (2:ℤ) * (M *ᵥ w) j = 0 at h
      exact (mul_eq_zero.mp h).resolve_left (by decide)
    have hw' := hw i
    exact ih (w i).natAbs (by omega) w hM (by omega) rfl

lemma get_kernel {h n : ℕ}
    (hz : (hankel (fun j => (sternDiatomic j : ℚ)) h n).det = 0) :
    ∃ v : Fin n → ℤ, primitive v ∧ ∀ i < n, r h v i = 0 := by
  have hz' : (hankel s h n).det = 0 := by
    have eq : (Int.castRingHom ℚ).mapMatrix (hankel s h n) =
        hankel (fun j => (sternDiatomic j : ℚ)) h n := by
      ext i j
      simp [s,hankel]
    have hh : ((hankel s h n).det : ℚ) = 0 := by
      change (Int.castRingHom ℚ) (hankel s h n).det = _
      rw [RingHom.map_det,eq,hz]
    exact_mod_cast hh
  obtain ⟨v,hv,he⟩ := primitive_kernel hz'
  refine ⟨v,hv,fun i hi => ?_⟩
  have eq := congrFun he ⟨i,hi⟩
  simpa only [r, Matrix.mulVec, dotProduct, hankel, Pi.zero_apply, mul_comm] using eq

lemma residue_zero {z : ℤ} (h : (2:ℤ) ∣ z) : (z : F) = 0 := by
  obtain ⟨w,rfl⟩ := h
  rw [Int.cast_mul,Int.cast_ofNat,show (2:F) = 0 by decide,zero_mul]
lemma even_of_zero {z : ℤ} (h : (z : F)=0) : (2:ℤ) ∣ z := by
  by_contra hn
  have ht := residue_zero (z:=z-1) (by omega)
  rw [Int.cast_sub,h,Int.cast_one] at ht
  exact (by decide : (0:F)-1 ≠ 0) ht

end
end DiatomicLift

namespace DiatomicBinary
open Matrix LUMoment
noncomputable section
lemma regular_filtered (h n : ℕ) (hf : (hankel filt h n).det ≠ 0) :
    ((Int.castRingHom F).mapMatrix (filtered h n)).det ≠ 0 := by
  intro hd
  obtain ⟨v,hv,hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  let w := fun j : Fin n => v (.inl j)
  let x := v (.inr 0)
  let y := v (.inr 1)
  have van (i : ℕ) (hi : i < n+2) :
      (∑ j : Fin n, b (i+j.val+h) * w j) + (s (i+h)*x+s (i+1+h)*y) = 0 := by
    obtain ⟨t,ht⟩ := (finSumFinEquiv (m:=n) (n:=2)).surjective ⟨i,hi⟩
    have he := congrFun hk t
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,
      RingHom.mapMatrix_apply,Matrix.map_apply,filtered,Sum.elim_inl,Sum.elim_inr,
      ht, Int.coe_castRingHom, Int.cast_natCast,Pi.zero_apply] at he
    exact he
  have hw : w = 0 := by
    by_contra hw
    apply hf
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨w,hw,?_⟩
    funext i
    have hp := period (i.val+h)
    have hq := period (i.val+1+h)
    have hs : (∑ j : Fin n, filt (i.val+j.val+h) * w j) = 0 := by
      have hl (j : Fin n) : filt (i.val+j.val+h) * w j =
          b (i.val+j.val+h) * w j + b (i.val+1+j.val+h) * w j + b (i.val+2+j.val+h) * w j := by
        rw [filt,add_mul,add_mul,show i.val+1+j.val+h=i.val+j.val+h+1 by omega,
          show i.val+2+j.val+h=i.val+j.val+h+2 by omega]
      simp_rw [hl,Finset.sum_add_distrib]
      rw [show i.val+h+1=i.val+1+h by omega,show i.val+h+2=i.val+2+h by omega] at hp
      rw [show i.val+1+h+1=i.val+1+1+h by omega,show i.val+1+h+2=i.val+2+1+h by omega] at hq
      linear_combination van i (by omega) + van (i.val+1) (by omega) + van (i.val+2) (by omega)
        - x * hp - y * hq
    exact hs
  have h₁ := van 0 (by omega)
  have h₂ := van 1 (by omega)
  rw [hw] at h₁ h₂
  simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero,zero_add, Nat.add_comm 1 h,
    show 1+1+h=h+2 by omega] at h₁ h₂
  obtain ⟨hx,hy⟩ := pair_inj h x y h₁ h₂
  apply hv
  funext i
  cases i with
  | inl j => exact congrFun hw j
  | inr j => fin_cases j
             · exact hx
             · exact hy

end
end DiatomicBinary


namespace DiatomicLift
open Matrix LUMoment
noncomputable section

lemma all_even (h n : ℕ) (hf : (hankel DiatomicBinary.filt h n).det ≠ 0) :
    clean h (n+2) := by
  intro v hv j
  apply even_of_zero
  by_contra hj
  apply DiatomicBinary.regular_filtered h n hf
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  let e : Fin n ⊕ Fin 2 ≃ Fin (n+2) := finSumFinEquiv
  let M := DiatomicBinary.filtered h n
  refine ⟨fun i => (v (e i) : F),?_,?_⟩
  · intro he
    obtain ⟨t,rfl⟩ := e.surjective j
    exact hj (congrFun he t)
  · funext i
    have hd : (2:ℤ) ∣ ∑ k : Fin n ⊕ Fin 2, v (e k) * M k i := by
      cases i with
      | inl i =>
        have eq := e.sum_comp (fun q => v q * t (q.val+i.val+h))
        have hx := halfrow hv i.val (by omega)
        rw [show (∑ j, v j * t (i.val+j.val+h)) =
            ∑ j, v j * t (j.val+i.val+h) by
          apply Finset.sum_congr rfl; intro j _; rw [Nat.add_comm i.val]] at hx
        exact eq.symm ▸ hx
      | inr i =>
        have eq := e.sum_comp (fun q => v q * s (q.val+i.val+h))
        have hx : (2:ℤ) ∣ r h v i.val := dvd_trans (by decide : (2:ℤ) ∣ 4) (hv i.val (by omega))
        unfold r at hx
        rw [show (∑ j, v j * s (i.val+j.val+h)) =
            ∑ j, v j * s (j.val+i.val+h) by
          apply Finset.sum_congr rfl; intro j _; rw [Nat.add_comm i.val]] at hx
        exact eq.symm ▸ hx
    have he := residue_zero hd
    rw [Int.cast_sum] at he
    simp only [Int.cast_mul] at he
    exact he

lemma endpoints (a h : ℕ) (hl : h ≤ 2^(a+1)) :
    clean h (4*2^a-h) ∧ clean h (4*2^a+2) := by
  have hx (m : ℕ) (hm : m+h=4*2^a ∨ m=4*2^a+2) : clean h m := by
    have hp : 0 < 2^a := pow_pos (by decide) _
    have hh : 2^(a+1)=2^a*2 := pow_succ _ _
    obtain ⟨d,rfl⟩ : ∃ d, m=d+2 := ⟨m-2,by omega⟩
    exact all_even _ _ (DiatomicBinary.regular a 1 (by omega) h d hl (by omega))
  have hh : 2^(a+1)=2^a*2 := pow_succ _ _
  exact ⟨hx _ (.inl (by omega)),hx _ (.inr rfl)⟩

end
end DiatomicLift

namespace DiatomicLift
open Matrix LUMoment
noncomputable section

lemma lower {h n : ℕ} (hc : clean h n)
    (v q : Fin (n+1) → ℤ) (hv : valid h v) (hp : primitive v)
    (hq : valid h q) (hl : q (Fin.last n)=1) :
    ∀ i, (2:ℤ) ∣ v i - q i := by
  let z := v (Fin.last n)
  let w := fun i : Fin (n+1) => v i - z * q i
  have hw : w (Fin.last n) = 0 := by simp [w,z,hl]
  have hc' : ∀ i, (2:ℤ) ∣ w i := by
    have hvalid : valid h (fun i : Fin n => w i.castSucc) := by
      intro i hi
      have he : r h (fun i : Fin n => w i.castSucc) i = r h v i - z * r h q i := by
        have e : r h w i = r h v i - z * r h q i := by
          simp only [r,w,sub_mul,Finset.sum_sub_distrib, mul_assoc,Finset.mul_sum]
        rw [← e]
        unfold r
        rw [Fin.sum_univ_castSucc (fun j : Fin (n+1) => w j * s (i+j.val+h)),hw,
          zero_mul,add_zero]
        rfl
      rw [he]
      exact dvd_sub (hv _ (by omega)) (dvd_mul_of_dvd_right (hq _ (by omega)) _)
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [hw]; exact dvd_zero _
    · exact hc _ hvalid j
  have ho : (2:ℤ) ∣ z-1 := by
    by_contra he
    have ht : (2:ℤ) ∣ z := by omega
    obtain ⟨i,hi⟩ := hp
    have hx := dvd_mul_of_dvd_left ht (q i)
    have hx' := hc' i
    dsimp only [w] at hx'
    omega
  intro i
  have he := dvd_add (hc' i) (dvd_mul_of_dvd_left ho (q i))
  dsimp only [w] at he
  rw [show v i - z * q i + (z-1)*q i = v i - q i by ring] at he
  exact he

lemma upper_aux {h n : ℕ} (hc : clean h (n+1)) (v : Fin n → ℤ)
    (hv : valid h v) (hd : (4:ℤ) ∣ r h v n) : ∀ i, (2:ℤ) ∣ v i := by
  have hp : valid h (Fin.snoc v (0:ℤ)) := by
    intro i hi
    have he : r h (Fin.snoc v (0:ℤ)) i = r h v i := by
      unfold r
      rw [Fin.sum_univ_castSucc]
      simp
    rw [he]
    by_cases h' : i=n
    · exact h' ▸ hd
    · exact hv i (by omega)
  intro i
  simpa using hc _ hp i.castSucc

lemma upper {h n : ℕ} (hn : 2 ≤ n) (hc : clean h (n+1))
    (v q : Fin n → ℤ) (hv : valid h v) (hp : primitive v)
    (hq : valid h q) (hp' : primitive q) :
    ∀ i, (2:ℤ) ∣ v i - q i := by
  have hc' (x : Fin n → ℤ) (hx : valid h x) (hy : primitive x) : r h x n % 4 = 2 := by
    have he := extra_even hn hx
    have hnz : ¬ (4:ℤ) ∣ r h x n := by
      intro hd
      obtain ⟨i,hi⟩ := hy
      exact hi (upper_aux hc _ hx hd i)
    omega
  have ha := hc' v hv hp
  have hb := hc' q hq hp'
  have he (i : ℕ) : r h (fun j => v j-q j) i = r h v i - r h q i := by
    simp [r,sub_mul,Finset.sum_sub_distrib]
  apply upper_aux hc (fun j => v j-q j)
  · intro i hi
    rw [he]
    exact dvd_sub (hv i hi) (hq i hi)
  · rw [he]
    omega

def quad {n : ℕ} (h : ℕ) (q : Fin n → ℤ) := ∑ i, q i * r h q i.val

lemma obstruction {h n : ℕ} (v q : Fin n → ℤ) (hz : ∀ i < n, r h v i = 0)
    (hq : valid h q) (he : ∀ i, (2:ℤ) ∣ v i - q i) :
    (8:ℤ) ∣ quad h q := by
  have hzero : ∑ i : Fin n, v i * r h q i.val = 0 := by
    simp only [r,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    calc
      _ = q j * r h v j.val := by
        rw [r, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Nat.add_comm i.val]
        ring
      _ = 0 := by rw [hz _ j.isLt, mul_zero]
  have hd : (8:ℤ) ∣ ∑ i, (v i-q i)*r h q i.val := by
    apply Finset.dvd_sum
    intro i _
    exact mul_dvd_mul (he i) (hq i.val i.isLt)
  simp only [sub_mul,Finset.sum_sub_distrib,hzero,zero_sub,dvd_neg] at hd
  exact hd

lemma criterion (h n : ℕ) (hn : 2 ≤ n) (q : Fin n → ℤ)
    (hq : valid h q) (hb : ¬(8:ℤ) ∣ quad h q)
    (hc : (clean h (n-1) ∧ ∀ i : Fin n, i.val+1=n → q i=1) ∨ clean h (n+1)) :
    (hankel (fun j => (sternDiatomic j : ℚ)) h n).det ≠ 0 := by
  intro hz
  obtain ⟨v,hv,he⟩ := get_kernel hz
  have hv' : valid h v := by intro i hi; rw [he _ hi]; exact dvd_zero _
  apply hb
  apply obstruction v q he hq
  rcases hc with ⟨hc,hl⟩|hc
  · cases n with
    | zero => omega
    | succ m => exact lower hc v q hv' hv hq (hl (Fin.last m) rfl)
  · apply upper hn hc v q hv' hv hq
    by_contra hp
    unfold primitive at hp
    push Not at hp
    apply hb
    apply Finset.dvd_sum
    intro i _
    exact mul_dvd_mul (hp i) (hq _ i.isLt)

end
end DiatomicLift

namespace DiatomicLift
open Matrix LUMoment
noncomputable section

lemma even (i : ℕ) : s (2*i)=s i := congrArg Nat.cast (stern_diatomic_double_pair i).1
lemma odd (i : ℕ) : s (2*i+1)=s i+s (i+1) := by
  unfold s
  rw [(stern_diatomic_double_pair i).2,Nat.cast_add]

def f (k i : ℕ) := s (i+2*k) + s (i+3*k) + s (i+4*k)

lemma four (a i : ℕ) (hi : i ≤ 4*2^a) : (4:ℤ) ∣ f (2^a) i - 2*s i := by
  induction a generalizing i with
  | zero =>
    norm_num at hi
    obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩ := DiatomicBlocks.small
    interval_cases i <;> norm_num [f,s,e0,e1,e2,e3,e4,e5,e6,e7,e8]
  | succ a ih =>
    rw [pow_succ] at hi ⊢
    obtain ⟨j,rfl|rfl⟩ : ∃ j, i=2*j ∨ i=2*j+1 := ⟨i/2,by omega⟩
    · have e (l : ℕ) : s (2*j+l*(2^a*2))=s (j+l*2^a) := by
        rw [show 2*j+l*(2^a*2)=2*(j+l*2^a) by ring,even]
      rw [f,e,e,e,even]
      exact ih j (by omega)
    · have e (l : ℕ) : s (2*j+1+l*(2^a*2))=s (j+l*2^a)+s (j+1+l*2^a) := by
        rw [show 2*j+1+l*(2^a*2)=2*(j+l*2^a)+1 by ring,odd,
          show j+l*2^a+1=j+1+l*2^a by ring]
      rw [f,e,e,e,odd]
      have h₀ := ih j (by omega)
      have h₁ := ih (j+1) (by omega)
      unfold f at h₀ h₁
      omega

lemma period (i m : ℕ) : (2:ℤ) ∣ s (i+3*m)-s i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show i+3*(m+1)=i+3*m+1+2 by omega]
    have ht := two (i+3*m)
    have hs := two (i+3*m+1)
    rw [show i+3*m+1+1=i+3*m+2 by omega] at hs
    omega

lemma adjust (b : ℕ) : ∃ l : ℕ, (l=1 ∨ l=2) ∧ 3 ∣ l+2^b := by
  induction b with
  | zero => exact ⟨2,.inr rfl,by decide⟩
  | succ b ih =>
    obtain ⟨l,hl,hd⟩ := ih
    rw [pow_succ]
    rcases hl with rfl|rfl
    · exact ⟨2,.inr rfl,by omega⟩
    · exact ⟨1,.inl rfl,by omega⟩

lemma valid_eval (a h l : ℕ) (hl : 3 ∣ l+h) (i : ℕ) (hi : i ≤ 4*2^a) :
    (4:ℤ) ∣ f (2^a) i + 2*s (i+l+h) := by
  obtain ⟨m,hm⟩ := hl
  have hp := period i m
  rw [Nat.add_assoc,hm]
  have := four a i hi
  omega

lemma scale (a n : ℕ) : s (2^a*n) = s n := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ',mul_assoc,even,ih]

lemma pred (p i : ℕ) (hi : 0 < i) : s (2^p*i-1) = s (i-1) + (p:ℤ)*s i := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hp : 0 < 2^p*i := mul_pos (pow_pos (by decide) _) hi
    rw [pow_succ',mul_assoc,show 2*(2^p*i)-1 = 2*(2^p*i-1)+1 by omega,odd,
      Nat.sub_add_cancel hp,scale p i,ih,Nat.cast_succ]
    ring

lemma boundary (b p i : ℕ) (hi : 0 < i) :
    s (i*2^(b+p)-2^b) = s (i-1)+(p:ℤ)*s i := by
  have hx : i*2^(b+p)-2^b=2^b*(2^p*i-1) := by
    rw [pow_add,Nat.mul_sub,mul_one]
    ring_nf
  rw [hx,scale,pred p i hi]

lemma triple_values (b p : ℕ) :
    let h := 2^b
    let k := 2^(b+p)
    f k (2*k-h) + f k (3*k-h) + f k (4*k-h) = 20*((p:ℤ)+1) := by
  let h : ℕ := 2^b
  let k : ℕ := 2^(b+p)
  have hk : h ≤ k := Nat.pow_le_pow_right (by decide) (by omega)
  have term (i j : ℕ) (hi : 1 ≤ i) :
      s (i*k-h+j*k)=s (i+j-1) + (p:ℤ)*s (i+j) := by
    have hu : h ≤ i*k := hk.trans (Nat.le_mul_of_pos_left _ hi)
    rw [show i*k-h+j*k=(i+j)*k-h by rw [add_mul]; omega]
    exact boundary b p (i+j) (by omega)
  change f k (2*k-h) + f k (3*k-h) + f k (4*k-h) = _
  unfold f
  simp only [term 2 2 (by decide),term 2 3 (by decide),term 2 4 (by decide),
    term 3 2 (by decide),term 3 3 (by decide),term 3 4 (by decide),
    term 4 2 (by decide),term 4 3 (by decide),term 4 4 (by decide)]
  obtain ⟨_,_,_,e3,e4,e5,e6,e7,e8⟩ := DiatomicBlocks.small
  norm_num [s,e3,e4,e5,e6,e7,e8]
  ring

end
end DiatomicLift

namespace DiatomicLift
open Matrix LUMoment
noncomputable section

lemma windows (b t' n : ℕ)
    (hn : n=4*2^(b+(2*t'+1))-2^b+1 ∨ n=4*2^(b+(2*t'+1))+1) :
    (hankel (fun j => (sternDiatomic j : ℚ)) (2^b) n).det ≠ 0 := by
  let p := 2*t'+1
  let h : ℕ := 2^b
  let k : ℕ := 2^(b+p)
  have hp : 0 < h := pow_pos (by decide) _
  have hk : h*2 ≤ k := by
    change 2^b*2 ≤ 2^(b+p)
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [p]; omega)
  change n=4*k-h+1 ∨ n=4*k+1 at hn
  obtain ⟨l,hl,hadj⟩ := adjust b
  let x : Fin n := ⟨2*k-h,by omega⟩
  let y : Fin n := ⟨3*k-h,by omega⟩
  let z : Fin n := ⟨4*k-h,by omega⟩
  let w : Fin n := ⟨l,by omega⟩
  let q : Fin n → ℤ := Pi.single x 1 + Pi.single y 1 + Pi.single z 1 + Pi.single w 2
  have eval (g : Fin n → ℤ) : (∑ i, q i * g i) = g x + g y + g z + 2*g w := by
    change dotProduct q g = _
    simp [q,add_dotProduct,single_dotProduct]
  have he (i : ℕ) : r h q i = f k i + 2*s (i+l+h) := by
    rw [r,eval (fun j => s (i+j.val+h))]
    dsimp only [x,y,z,w,f]
    rw [show i+(2*k-h)+h=i+2*k by omega,show i+(3*k-h)+h=i+3*k by omega,
      show i+(4*k-h)+h=i+4*k by omega]
  have hq : valid h q := by
    intro i hi
    rw [he]
    exact valid_eval (b+p) h l hadj i (show i ≤ 4*k by omega)
  have hb : ¬(8:ℤ) ∣ quad h q := by
    have hmain : f k (2*k-h)+f k (3*k-h)+f k (4*k-h)=20*((p:ℤ)+1) := triple_values b p
    have hh : (4:ℤ) ∣ f k l - 2 * s l := four (b+p) l (show l ≤ 4*k by omega)
    have hs : s l = 1 := by
      obtain ⟨_,e1,e2,_⟩ := DiatomicBlocks.small
      rcases hl with rfl|rfl <;> simp [s,e1,e2]
    have hsum : quad h q =
        (f k (2*k-h)+f k (3*k-h)+f k (4*k-h)) + 2*f k l + 2*r h q l := by
      rw [quad,eval (fun j => r h q j.val)]
      dsimp only [x,y,z,w]
      rw [he (2*k-h),he (3*k-h),he (4*k-h),
        show 2*k-h+l+h = l+2*k by omega, show 3*k-h+l+h=l+3*k by omega,
        show 4*k-h+l+h=l+4*k by omega]
      unfold f
      ring
    have hv := hq l (by omega)
    rw [hsum,hmain]
    dsimp only [p]
    omega
  apply criterion h n (by omega) q hq hb
  obtain ⟨h₁,h₂⟩ := endpoints (b+p) h (by rw [pow_succ]; change h ≤ k*2; omega)
  rcases hn with ht|ht
  · left
    constructor
    · rw [show n-1=4*k-h by omega]
      exact h₁
    · intro i hi
      have hi' : i=z := Fin.ext (by dsimp [z]; omega)
      have hx : z≠x := by intro e; have := congrArg Fin.val e; dsimp [x,z] at this; omega
      have hy : z≠y := by intro e; have := congrArg Fin.val e; dsimp [y,z] at this; omega
      have hw : z≠w := by intro e; have := congrArg Fin.val e; dsimp [w,z] at this; omega
      simp [q,hi',hx,hy,hw]
  · right
    rw [show n+1=4*k+2 by omega]
    exact h₂

end
end DiatomicLift

theorem stern_diatomic_dyadic_lifted_edges (b t n : ℕ)
    (hn : n=4*2^(b+(2*t+1))-2^b+1 ∨ n=4*2^(b+(2*t+1))+1) :
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (2^b) n).det ≠ 0 :=
  DiatomicLift.windows b t n hn
