import AFTD.Prelude
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuSpliceValid
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.LuOrbitTrace
import AFTD.Kb.Tcs.LuNormOneWeights
import AFTD.Kb.Tcs.LuGirthNormOneDivisors
import AFTD.Kb.Tcs.LuMixedPowerWord
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# lu_girth_smooth_parts

Topic: graphs   Node: 218172a7f377

Provenance: original. Related work: OP-3475, arXiv:2612.15984, Conjecture 1. Compare the divisibility cases in its introduction, arXiv:2611.32201 and lu_girth_norm_one_divisors.

Let F be a finite field in universe zero as in OP-3475 (F : Type 0, [Field F] [Finite F]), with q = Nat.card F. Let p be a natural number with [Fact p.Prime] [CharP F p] and p ≠ 2. Let d,m,r,t,s,k be natural numbers. Assume d and m are odd, d*m ≥ 3, d divides q+1, m divides (q−1)^r, t divides q−1, and t < q−1. Suppose k ≥ 2 and either k+4 = 2*d*m*t*p^s or k+5 = 2*d*m*t*p^s. Then the girth of lazebnik_ustimenko_lambda_graph F k is 2*d*m*t*p^s.
-/

namespace LUSplice
open LUJac

def Symmetric (F : Type) [Field F] (n : ℕ) :=
  ∃ v : List F, v.length=n ∧ v.Palindrome ∧ Valid v

variable {F : Type} [Field F] {m n : ℕ}

lemma unpack (h : Symmetric F m) (hm : 2 ≤ m) :
    ∃ (a : F) (w : List F), w.length+2=m ∧ w.Palindrome ∧ Valid (a::(w++[a])) := by
  obtain ⟨v,hv,hs,hw⟩ := h
  cases hs with
  | nil => simp at hv;omega
  | singleton => simp at hv;omega
  | @cons_concat a w hs =>
    exact ⟨a,w,by simpa using hv,hs,hw⟩

lemma odd_neg_one (h2 : (2:F) ≠ 0) (ho : Odd n) : (-1:F)^n ≠ 1 := by
  rw [ho.neg_one_pow]
  intro he
  exact h2 (by linear_combination -he)

lemma grow (h2 : (2:F) ≠ 0) (h : Symmetric F m) (hm : 2 ≤ m)
    (ho : Odd n) (z : F) (hz : IsPrimitiveRoot z n) :
    Symmetric F (m*n) := by
  obtain ⟨a,w,hl,hs,hw⟩ := unpack h hm
  have hn : 0 < n := by obtain ⟨l,hl⟩ := ho;omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨he,hv⟩ := lu_splice_valid h2 hs hw _ hn z (-1) hz (odd_neg_one h2 ho) (by simp)
  let u := run (expandBlock w a) z (-1*z) k
  have hi : left a (-1) = a := by
    rw [left,show (1:F)- -1=2 by ring,mul_div_cancel_left₀ _ h2]
  have hj : right a (-1) = a := by rw [right,hi];ring
  have eq : run (expandBlock w a) z (-1) (k+1) = a::a::(w++u) := by
    rw [run,show expandBlock w a (-1)=a::a::w by rw [expandBlock,hi,hj,block]]
    rfl
  rw [eq] at he hv
  have hp : (w++u).Palindrome := by
    apply List.Palindrome.of_reverse_eq
    rw [List.reverse_append,hs.reverse_eq]
    apply rev_aux
    intro i j hij
    apply reflect hs
    rw [show (-1*z*z^i)*(-1*z*z^j) = z^(i+j+1+1) by rw [pow_succ,pow_succ,pow_add];ring,
      hij,hz.pow_eq_one]
  refine ⟨a::((w++u)++[a]),?_,.cons_concat a hp,LUJac.rotate hv⟩
  rw [hl] at he
  simpa [add_assoc] using he
end LUSplice

namespace LUSplice
open Polynomial LUTorus
variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ} {z : E}

def Law (z : E) (f : E → F) :=
  ∀ i : ℕ, let b := -(z^i)
           f b ≠ 0 ∧ algebraMap F E (f b) * ((1-b)*(1-b*z)) = b+b*z

lemma eq_ratio (f : E → F) (b u : E) (he : b*u*z=1) (hb : b ≠ 1) (hb' : b*z ≠ 1)
    (hl : algebraMap F E (f b) * ((1-b)*(1-b*z)) = b+b*z)
    (hr : algebraMap F E (f u) * ((1-u)*(1-u*z)) = u+u*z) :
    f b = f u := by
  apply (algebraMap F E).injective
  apply mul_right_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hb.symm) (sub_ne_zero.mpr hb'.symm))
  rw [hl]
  linear_combination -b^2*z*hr + (algebraMap F E (f u)*(1+b*u*z-b-b*z)-b*(1+z))*he

lemma avoid (hz : z^n=1) (hn : (-1:E)^n ≠ 1) (i : ℕ) : -(z^i) ≠ 1 := by
  intro e
  have h : -(z^i) = (-1:E)*z^i := by ring
  apply hn
  have he := congrArg (fun x : E => x^n) e
  simpa only [h,mul_pow,pow_right_comm z i n,hz,one_pow,mul_one] using he

lemma fixed_chain (F : Type) [Field F] [Algebra F E]
    (h : E) (hz : z^n=1) (hn : (-1:E)^n ≠ 1) (hh : h*z=z+1) (f : E → F)
    (hf : Law z f) (i m : ℕ) :
    let b := -(z^i)
    let w := run (fun u => [f u]) z b m
    w.length = m ∧ (∀ c ∈ w, c ≠ 0) ∧
      L (C z) (C b) m ≠ 0 ∧ ∀ x : F[X],
      Q (x.map (algebraMap F E)) (C h) (C z) (C (b*z)) m * H (C b) =
      L (C z) (C b) m • (H (C (b*z^m)) *
        (mapRingHom (algebraMap F E)).mapMatrix (LUJac.P x w)) := by
  induction m generalizing i with
  | zero => simp [run,L,LUJac.P,Q]
  | succ m ih =>
    let b := -(z^i)
    have hu : b ≠ 1 := avoid hz hn i
    obtain ⟨hc,he⟩ := hf i
    have hi := ih (i+1)
    rw [pow_succ,← neg_mul] at hi
    obtain ⟨hl,hw,hL,hQ⟩ := hi
    have hC : 1-C b ≠ (0:E[X]) := by rw [← map_one C,← map_sub];exact C_ne_zero.mpr (sub_ne_zero.mpr hu.symm)
    dsimp only
    rw [run,List.singleton_append]
    refine ⟨by rw [List.length_cons,hl],List.forall_mem_cons.mpr ⟨hc,hw⟩,?_,?_⟩
    · rw [L,← map_mul]; exact mul_ne_zero hL hC
    · intro x
      rw [Q,Matrix.mul_assoc,local_step x (-(z^i)) z h _ hh he,Matrix.mul_smul,← Matrix.mul_assoc,
        ← map_mul C (-(z^i)*z),hQ,Matrix.smul_mul,smul_smul,L,← map_mul C (-(z^i)) z,
        mul_comm (1-C (-(z^i))),LUJac.P,_root_.map_mul (mapRingHom (algebraMap F E)).mapMatrix,
        pow_succ',← mul_assoc (-(z^i)) z,Matrix.mul_assoc]

lemma orbit_sym (h2 : (2:E) ≠ 0) (h3 : 3 ≤ n) (ho : Odd n) (hz : IsPrimitiveRoot z n)
    (f : E → F) (hf : Law z f) : Symmetric F n := by
  have hz0 := hz.ne_zero (by omega)
  have hn := odd_neg_one h2 ho
  have hh := fixed_chain F ((z+1)/z) hz.pow_eq_one hn (div_mul_cancel₀ _ hz0) f hf 0 n
  rw [pow_zero] at hh
  obtain ⟨hl,hw,hL,hQ⟩ := hh
  refine ⟨_,hl,List.Palindrome.of_reverse_eq ?_,orbit_valid h3 _ _ _ hz hn _ hl hw hL hQ⟩
  have he := rev_aux (w:=[]) (fun u => [f u]) z (-1) (-1) n
  simp only [List.append_nil,List.nil_append,List.reverse_singleton,List.singleton_inj] at he
  apply he
  intro i j hij
  rw [neg_one_mul,neg_one_mul]
  apply eq_ratio (z:=z) f _ _ _ (avoid hz.pow_eq_one hn i) _ (hf i).2 (hf j).2
  · rw [neg_mul_neg,← pow_add,← pow_succ,hij,hz.pow_eq_one]
  · rw [neg_mul,← pow_succ]
    exact avoid hz.pow_eq_one hn (i+1)

lemma roots (F : Type) [Field F] [Finite F] (n : ℕ) (_hn : 0 < n) (hd : n ∣ Nat.card F - 1) :
    ∃ z : F, IsPrimitiveRoot z n := by
  let := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at hd
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  let E := AlgebraicClosure F
  have h : ((Fintype.card F - 1 : ℕ) : E) ≠ 0 := by
    rw [Nat.cast_sub (by omega),Nat.cast_one,← map_natCast (algebraMap F E),show (Fintype.card F : F) = 0 by simp,
      map_zero]; simp
  let : NeZero (n:E) := ⟨by
    obtain ⟨k,hk⟩ := hd
    intro e
    apply h
    rw [hk,Nat.cast_mul,e,zero_mul]⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) n
  have he : z^Fintype.card F = z := by
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card F),pow_succ,
      (hz.pow_eq_one_iff_dvd _).mpr hd,one_mul]
  obtain ⟨u,hu⟩ := LUTorus.descend F z he
  exact ⟨u,(show IsPrimitiveRoot (algebraMap F E u) n by rw [hu];exact hz).of_map_of_injective
    (algebraMap F E).injective⟩
end LUSplice

namespace LUSplice
variable {F : Type} [Field F] [Finite F] {n : ℕ}

lemma split (h2 : (2:F) ≠ 0) (h3 : 3 ≤ n) (ho : Odd n) (hd : n ∣ Nat.card F-1) :
    Symmetric F n := by
  obtain ⟨z,hz⟩ := roots F n (by omega) hd
  let f := fun u : F => (u+u*z)/((1-u)*(1-u*z))
  apply orbit_sym h2 h3 ho hz f
  intro i
  let b := -(z^i)
  have h0 : b ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (hz.ne_zero (by omega)))
  have hb : b ≠ 1 := avoid hz.pow_eq_one (odd_neg_one h2 ho) i
  have hc : b*z ≠ 1 := by
    unfold b
    rw [neg_mul,← pow_succ]
    exact avoid hz.pow_eq_one (odd_neg_one h2 ho) (i+1)
  have ht := mul_ne_zero (sub_ne_zero.mpr hb.symm) (sub_ne_zero.mpr hc.symm)
  have hz' : 1+z ≠ 0 := by
    intro e
    apply hz.pow_ne_one_of_pos_of_lt (l:=2) (by decide) (by omega)
    rw [show z = -1 by linear_combination e];simp
  exact ⟨div_ne_zero (by rw [show b+b*z=b*(1+z) by ring];exact mul_ne_zero h0 hz') ht,
    div_mul_cancel₀ _ ht⟩

lemma nonsplit (h2 : (2:F) ≠ 0) (h3 : 3 ≤ n) (ho : Odd n) (hd : n ∣ Nat.card F+1) :
    Symmetric F n := by
  classical
  let := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at hd
  let E := AlgebraicClosure F
  have hq : ((Fintype.card F+1 : ℕ) : E) ≠ 0 := by
    rw [← map_natCast (algebraMap F E)]
    simp
  let : NeZero (n : E) := ⟨by
    obtain ⟨j,hj⟩ := hd
    intro e;apply hq
    rw [hj,Nat.cast_mul,e,zero_mul]⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) n
  let g := algebraMap F E
  have he : (2:E) ≠ 0 := by simpa only [map_ofNat,map_zero] using g.injective.ne h2
  let f := fun u : E => Function.invFun g ((u+u*z)/((1-u)*(1-u*z)))
  apply orbit_sym he h3 ho hz f
  intro i
  let b := -(z^i)
  have h0 : b ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (hz.ne_zero (by omega)))
  have hb : b ≠ 1 := avoid hz.pow_eq_one (odd_neg_one he ho) i
  have hc : b*z ≠ 1 := by
    unfold b
    rw [neg_mul,← pow_succ]
    exact avoid hz.pow_eq_one (odd_neg_one he ho) (i+1)
  have ht := mul_ne_zero (sub_ne_zero.mpr hb.symm) (sub_ne_zero.mpr hc.symm)
  have hz' : 1+z ≠ 0 := by
    intro e
    apply hz.pow_ne_one_of_pos_of_lt (l:=2) (by decide) (by omega)
    rw [show z = -1 by linear_combination e];simp
  have hp : z^(Fintype.card F+1)=1 := (hz.pow_eq_one_iff_dvd _).mpr hd
  have hneg : (-1:E)^(Fintype.card F+1)=1 := by
    rw [pow_succ,← show g (-1) = -1 by simp,← map_pow,FiniteField.pow_card];simp;ring
  have hb' : b^(Fintype.card F+1)=1 := by
    rw [show b=(-1:E)*z^i by unfold b;ring,mul_pow,hneg,pow_right_comm z i,hp,one_pow,one_mul]
  obtain ⟨c,hc',hc''⟩ := LUTorus.ratio F b (b*z) hb' (by rw [mul_pow,hb',hp,one_mul]) hb hc
    (by rw [show b+b*z=b*(1+z) by ring];exact mul_ne_zero h0 hz')
  have hf : f b = c := by
    unfold f
    rw [← (eq_div_iff ht).mpr hc'']
    exact Function.leftInverse_invFun g.injective c
  change f b ≠ 0 ∧ _
  rw [hf]
  exact ⟨hc',hc''⟩
end LUSplice

namespace LUSplice
variable {F : Type} [Field F] [Finite F]

lemma build (h2 : (2:F) ≠ 0) (d m r : ℕ)
    (hd : Odd d) (hm : Odd m) (hd' : d ∣ Nat.card F+1) (hm' : m ∣ (Nat.card F-1)^r)
    (hn : 3 ≤ d*m) : Symmetric F (d*m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases he : m=1
    · rw [he,mul_one] at hn ⊢
      exact nonsplit h2 hn hd hd'
    have hp := Nat.minFac_prime he
    have hp' := hp.dvd_of_dvd_pow ((Nat.minFac_dvd m).trans hm')
    obtain ⟨u,hu⟩ := Nat.minFac_dvd m
    rw [mul_comm] at hu
    rw [hu] at hm hm' hn ⊢
    obtain ⟨hu',ho⟩ := Nat.odd_mul.mp hm
    have h1 : 1 < m.minFac := hp.one_lt
    have h0 : 0 < u := by obtain ⟨j,hj⟩ := hu';omega
    have hlt : u < m := by
      have hl := Nat.mul_lt_mul_of_pos_left h1 h0
      rw [mul_one] at hl
      exact hl.trans_eq hu.symm
    rw [← mul_assoc] at hn ⊢
    by_cases hu1 : d*u=1
    · rw [hu1,one_mul] at hn ⊢
      exact split h2 hn ho hp'
    have hb : 3 ≤ d*u := by obtain ⟨j,hj⟩ := hd.mul hu';omega
    have hw := ih u hlt hu' ((dvd_mul_right u _).trans hm') hb
    obtain ⟨z,hz⟩ := roots F _ hp.pos hp'
    exact grow h2 hw (by omega) ho z hz

lemma terminal (h2 : (2:F) ≠ 0) (n : ℕ) (hn : 2 ≤ n) (hw : Symmetric F n)
    (t : ℕ) (hd : t ∣ Nat.card F-1) (hlt : t < Nat.card F-1) :
    ∃ v : List F, v.length = n*t ∧ LUJac.Valid v := by
  have ht := Nat.pos_of_dvd_of_pos hd (by omega)
  obtain ⟨z,hz⟩ := roots F t ht hd
  obtain ⟨b,hb⟩ := roots F _ (by omega : 0 < Nat.card F-1) (dvd_refl _)
  obtain ⟨a,w,hl,hs,hw'⟩ := unpack hw hn
  obtain ⟨he,hv⟩ := lu_splice_valid h2 hs hw' t ht z b hz
    (hb.pow_ne_one_of_pos_of_lt ht.ne' hlt) (hb.ne_zero (by omega))
  rw [hl] at he
  exact ⟨_,he,hv⟩
end LUSplice

theorem lu_girth_smooth_parts (F : Type) [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (hp : p ≠ 2)
    (d m r t s k : ℕ) (hd : Odd d) (hm : Odd m) (h : 3 ≤ d*m)
    (hd' : d ∣ Nat.card F+1) (hm' : m ∣ (Nat.card F-1)^r)
    (ht : t ∣ Nat.card F-1) (hlt : t < Nat.card F-1)
    (hk : 2 ≤ k) (hkn : k+4 = 2*d*m*t*p^s ∨ k+5 = 2*d*m*t*p^s) :
    (lazebnik_ustimenko_lambda_graph F k).girth = 2*d*m*t*p^s := by
  have h2 : (2:F) ≠ 0 := by
    have h' := (Fact.out : p.Prime).two_le
    have hh : ¬ p ∣ 2 := fun h₀ => by have := Nat.le_of_dvd (by decide) h₀;omega
    simpa using mt (CharP.cast_eq_zero_iff F p 2).mp hh
  have hw := LUSplice.build h2 d m r hd hm hd' hm' h
  obtain ⟨w,hl,hv⟩ := LUSplice.terminal h2 _ (by omega) hw t ht hlt
  have hr := LUTorus.repeat_valid w hv p s
  have he : 2*d*m*t*p^s = 2*(List.replicate (p^s) w).flatten.length := by
    rw [(LUWalk.replicate_info w hv.1 _).1,hl]; ring
  rw [he] at hkn ⊢
  exact LUTorus.graph_of_valid _ hr k hk hkn
