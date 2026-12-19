import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicDyadicComplementaryLifts
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# stern_diatomic_filtered_dilation_valuation

Topic: elementary_number_theory   Node: 634a881156e4

Provenance: original. Related work: OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. A sufficient condition for a valuation identity at all simultaneous dyadic dilations.

Use the fixed diatomic sequence s from the knowledge base, with s(0)=0, s(1)=1, s(2j)=s(j), s(2j+1)=s(j)+s(j+1). Let b(j) be DiatomicBinary.half j, the natural number (s(j)+s(j+1)+s(j+2))/2. Write H(f,h,n) for LUMoment.hankel f h n, the square matrix of size n with entry f(h+i+j) at zero-based row i and column j. Let h,n,a be natural numbers. Work over the integers and put A=H(s,h,n), D=H(s,h+1,n), B=H(b,h,n). Suppose five integer n by n matrices L,J,U,W,C and an integer c satisfy LBJ=cC, LAJ=cU, LDJ=cW. Suppose U and W have even entries on and below the diagonal and C has odd diagonal and even entries below it. There is an integer z not divisible by two such that (det L · det J)^(2^a) · det H(b,2^a·h,2^a·n) = (c^n)^(2^a) · z.
-/

namespace DiatomicScale
open Matrix Kronecker LUMoment DiatomicLift
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 2300
variable {h n d : ℕ}
abbrev A (h n : ℕ) := hankel s h n
abbrev B (h n : ℕ) := hankel t h n
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

lemma interp (a j : ℕ) (hj : j≤2^a) :
    ∃ p q : ℤ, ∀ k, s (2^a*k+j)=p*s k+q*s (k+1) := by
  induction a generalizing j with
  | zero =>
    norm_num at hj
    interval_cases j
    · exact ⟨1,0,by simp⟩
    · exact ⟨0,1,by simp⟩
  | succ a ih =>
    rw [pow_succ'] at hj ⊢
    obtain ⟨p,q,hp⟩:=ih (j/2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one j with he|he
    · refine ⟨p,q,fun k => ?_⟩
      rw [show 2*2^a*k+j=2*(2^a*k+j/2) by rw [mul_assoc,mul_add];omega,even,hp]
    obtain ⟨u,v,hu⟩:=ih (j/2+1) (by omega)
    refine ⟨p+u,q+v,fun k => ?_⟩
    rw [show 2*2^a*k+j=2*(2^a*k+j/2)+1 by rw [mul_assoc,mul_add];omega,odd,hp,
      Nat.add_assoc,hu]
    ring

lemma inner (a j : ℕ) (hj : j+1<2^a) :
    ∃ p q : ℤ, ∀ k, t (2^a*k+j)=p*s k+q*s (k+1) := by
  induction a generalizing j with
  | zero => norm_num at hj
  | succ a ih =>
    rw [pow_succ'] at hj ⊢
    obtain ⟨u,v,hu⟩:=interp a (j/2+1) (by omega)
    rcases Nat.mod_two_eq_zero_or_one j with he|he
    · obtain ⟨p,q,hp⟩:=interp a (j/2) (by omega)
      refine ⟨p+u,q+v,fun k => ?_⟩
      rw [show 2*2^a*k+j=2*(2^a*k+j/2) by rw [mul_assoc,mul_add];omega,
        DiatomicPair.t_even,hp,Nat.add_assoc,hu]
      ring
    obtain ⟨p,q,hp⟩:=ih (j/2) (by omega)
    refine ⟨p+u,q+v,fun k => ?_⟩
    rw [show 2*2^a*k+j=2*(2^a*k+j/2)+1 by rw [mul_assoc,mul_add];omega,
      DiatomicPair.t_odd,hp,Nat.add_assoc,hu]
    ring

lemma center (a : ℕ) (k : ℕ) :
    t (2^a*k+(2^a-1))=t k+(a:ℤ)*s (k+1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hp : 0<2^a := by positivity
    rw [pow_succ',show 2*2^a*k+(2*2^a-1)=2*(2^a*k+(2^a-1))+1 by
      rw [mul_assoc,mul_add];omega,DiatomicPair.t_odd,ih,
      show 2^a*k+(2^a-1)+1=2^a*(k+1) by rw [mul_add,mul_one];omega]
    have red (b i : ℕ) : s (2^b*i)=s i := by
      induction b with
      | zero => simp
      | succ b hb => rw [pow_succ',mul_assoc,even,hb]
    rw [red,Nat.cast_succ]
    ring

lemma expand (a j : ℕ) (hj : j+1<2*2^a) :
    ∃ p q r : ℤ, ((r:ZMod 2) = if j+1=2^a then 1 else 0) ∧
      ∀ k, t (2^a*k+j)=p*s k+q*s (k+1)+r*t k := by
  rcases lt_trichotomy (j+1) (2^a) with hl|he|hg
  · obtain ⟨p,q,hp⟩:=inner a j hl
    exact ⟨p,q,0,by simp [hl.ne],by simp [hp]⟩
  · refine ⟨0,a,1,by simp [he],fun k => ?_⟩
    rw [show j=2^a-1 by omega,center]
    ring
  obtain ⟨u,v,hu⟩:=inner a (j-2^a) (by omega)
  refine ⟨-v,u-v,2*v,by rw [if_neg hg.ne',ZMod.intCast_zmod_eq_zero_iff_dvd]; exact dvd_mul_right _ _,fun k => ?_⟩
  rw [show 2^a*k+j=2^a*(k+1)+(j-2^a) by rw [mul_add,mul_one];omega,hu]
  linear_combination v * DiatomicLift.two k

lemma parts (h n a : ℕ) :
    ∃ P Q R : Mat (2^a), (∀ i j, (R i j:ZMod 2)=if i.val+j.val+1=2^a then 1 else 0) ∧
      (B (2^a*h) (n*2^a)).submatrix finProdFinEquiv finProdFinEquiv =
       A h n ⊗ₖ P + A (h+1) n ⊗ₖ Q + B h n ⊗ₖ R := by
  have aux (i j : Fin (2^a)):=expand a (i.val+j.val) (by omega)
  choose p q r hr he using aux
  refine ⟨of p,of q,of r,hr,?_⟩
  ext ⟨i,u⟩ ⟨j,v⟩
  change t (u.val+2^a*i.val+(v.val+2^a*j.val)+2^a*h) =
    s (i.val+j.val+h)*p u v+s (i.val+j.val+(h+1))*q u v+t (i.val+j.val+h)*r u v
  rw [show u.val+2^a*i.val+(v.val+2^a*j.val)+2^a*h =
    2^a*(i.val+j.val+h)+(u.val+v.val) by ring,he,Nat.add_assoc (i.val+j.val) h]
  ring

lemma residue {x : ℤ} : (x:ZMod 2)=0 ↔ 2 ∣ x := by
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd x 2)

def merge (U W C : Mat n) (P Q R : Mat d) :=
  U ⊗ₖ P + W ⊗ₖ Q + C ⊗ₖ R

lemma unit {U W C : Mat n} (hu : ∀ i j, j ≤ i → 2 ∣ U i j) (hw : ∀ i j, j ≤ i → 2 ∣ W i j)
    (P Q R : Mat d) (hr : ∀ i j, (R i j:ZMod 2)=if i.val+j.val+1=d then 1 else 0)
    (hc : ∀ i j, j ≤ i → (C i j:ZMod 2)=if i=j then 1 else 0) :
    ¬2 ∣ (merge U W C P Q R).det := by
  intro hz
  let K := (Int.castRingHom (ZMod 2)).mapMatrix (merge U W C P Q R)
  have hk : K.det=0 := by
    unfold K
    rw [← RingHom.map_det]
    exact residue.mpr hz
  obtain ⟨v,hv,he⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hk
  obtain ⟨x,hx⟩:=Function.ne_iff.mp hv
  let S := Finset.univ.filter (fun j => v j ≠ 0)
  obtain ⟨⟨i,k⟩,hi,hmax⟩:=Finset.exists_max_image S Prod.fst
    ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
  have hi' := (Finset.mem_filter.mp hi).2
  let u : Fin d := ⟨d-1-k.val,by omega⟩
  have entry (j : Fin n) (l : Fin d) (hj : j ≤ i) :
      K (i,u) (j,l) = if i=j ∧ k=l then 1 else 0 := by
    have test : u.val+l.val+1=d ↔ k=l := by simp only [u,Fin.ext_iff];omega
    change ((U i j*P u l+W i j*Q u l+C i j*R u l:ℤ):ZMod 2)=_
    simp only [Int.cast_add,Int.cast_mul,residue.mpr (hu i j hj),residue.mpr (hw i j hj),
      hc i j hj,hr,test]
    by_cases e : i=j <;> simp [e]
  have z := congrFun he (i,u)
  change (∑ j,K (i,u) j * v j)=0 at z
  rw [Finset.sum_eq_single (i,k),entry i k le_rfl,if_pos ⟨rfl,rfl⟩,one_mul] at z
  · exact hi' z
  · rintro ⟨j,l⟩ hj hne
    by_cases h0 : v (j,l)=0
    · rw [h0,mul_zero]
    have hj' : j ≤ i:=hmax (j,l) (Finset.mem_filter.mpr ⟨hj,h0⟩)
    rw [entry j l hj',if_neg (fun a => hne (Prod.ext a.1.symm a.2.symm)),zero_mul]
  · simp



lemma ratio (h n a : ℕ) (L J U W C : Mat n) (b : ℤ)
    (hb : L * B h n * J = b • C)
    (ha : L * A h n * J = b • U) (he : L * A (h+1) n * J = b • W)
    (hu : ∀ i j, j ≤ i → 2 ∣ U i j) (hw : ∀ i j, j ≤ i → 2 ∣ W i j)
    (hc : ∀ i j, j ≤ i → (C i j:ZMod 2)=if i=j then 1 else 0) :
    ∃ z : ℤ, ¬2 ∣ z ∧ (L.det * J.det)^(2^a) * (B (2^a*h) (n*2^a)).det =
      (b^n)^(2^a) * z := by
  obtain ⟨P,Q,R,hr,hp⟩:=parts h n a
  let K:=merge U W C P Q R
  let D := (B (2^a*h) (n*2^a)).submatrix
    (finProdFinEquiv : Fin n × Fin (2^a) ≃ _) finProdFinEquiv
  have eq : L ⊗ₖ (1:Mat (2^a)) * D * J ⊗ₖ (1:Mat (2^a)) = b • K := by
    unfold K merge D
    rw [hp]
    simp only [Matrix.mul_add,Matrix.add_mul,← Matrix.mul_kronecker_mul,
      Matrix.one_mul,Matrix.mul_one,ha,he,hb,Matrix.smul_kronecker,smul_add]
  have e:=congrArg Matrix.det eq
  simp only [D,Matrix.det_mul,Matrix.det_submatrix_equiv_self,Matrix.det_kronecker,
    Matrix.det_smul,Fintype.card_fin,Matrix.det_one,one_pow,mul_one,Fintype.card_prod] at e
  refine ⟨K.det,unit hu hw P Q R hr hc,?_⟩
  rw [mul_pow,←pow_mul]
  rw [←e]
  ring

end
end DiatomicScale

theorem stern_diatomic_filtered_dilation_valuation (h n a : ℕ)
    (L J U W C : Matrix (Fin n) (Fin n) ℤ) (b : ℤ)
    (hb : L * LUMoment.hankel (fun k => (DiatomicBinary.half k : ℤ)) h n * J = b • C)
    (ha : L * LUMoment.hankel (fun k => (sternDiatomic k : ℤ)) h n * J = b • U)
    (he : L * LUMoment.hankel (fun k => (sternDiatomic k : ℤ)) (h+1) n * J = b • W)
    (hu : ∀ i j, j ≤ i → 2 ∣ U i j) (hw : ∀ i j, j ≤ i → 2 ∣ W i j)
    (hc : ∀ i j, j ≤ i → (C i j:ZMod 2)=if i=j then 1 else 0) :
    ∃ z : ℤ, ¬2 ∣ z ∧ (L.det * J.det)^(2^a) *
      (LUMoment.hankel (fun k => (DiatomicBinary.half k : ℤ)) (2^a*h) (2^a*n)).det =
      (b^n)^(2^a) * z := by
  rw [Nat.mul_comm (2^a) n]
  exact DiatomicScale.ratio h n a L J U W C b hb ha he hu hw hc
