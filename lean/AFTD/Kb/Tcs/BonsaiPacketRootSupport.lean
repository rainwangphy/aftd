import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_packet_root_support

Topic: combinatorics   Node: f9fbd2378ecd

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2386, experiments 69948 and 69951. See lean/AFTD/Scratch/In2386/Budget.md.

Let A and B be ancestor orders on Fin n and take two induced forests on U and V of the same size m. Suppose their unweighted forms have constant coefficients in Y equal to (X−1)^r X^(m−r) and (X−1)^u X^(m−u), respectively, where u<r≤m. These powers record the numbers of components. If the difference is (Y−X)W, some Y coefficient of W contains an X power j with j+r+1<m.
-/

namespace BonsaiBudget
open Polynomial Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 4000
abbrev R := Polynomial ℤ
abbrev S := Polynomial R
abbrev K := FractionRing S
local notation "ι" => algebraMap S K
def v : S := C X * X
def b : S := 1-C (1-X)*X
def φ : S →+* K := eval₂RingHom
  (eval₂RingHom (Int.castRingHom _) (ι b)⁻¹) (ι v / ι b)
lemma inj : Function.Injective (ι) := IsFractionRing.injective S K
lemma φX : φ X = ι v / ι b := by simp [φ]
lemma φCX : φ (C X) = (ι b)⁻¹ := by simp [φ]
lemma φCC (a : ℤ) : φ (C (C a)) = ι (C (C a)) := by simp [φ]
lemma bdeg : b.natDegree=1 := by
  unfold b
  have n : (1-X:R) ≠ 0 := by
    intro e
    have := congrArg (eval (0:ℤ)) e
    norm_num at this
  compute_degree!
  exact fun h => n (by linear_combination -h)
lemma bn : ι b ≠ 0 := by
  intro e
  have z := inj (e.trans (map_zero _).symm)
  have t := bdeg
  simp [z] at t
lemma vdeg : v.natDegree=1 := by unfold v; compute_degree!
lemma cancel {D P : S} {a d : ℕ} (e : b^a * X^d * D = (v-1)*P) :
    v-1 ∣ D := by
  have w : Prime (v-1) := by
    have h : IsRelPrime (X:R) (-1) := (isUnit_one.neg).isRelPrime_right
    have wt : Irreducible (C (X:R) * X + C (-1)) := irreducible_C_mul_X_add_C (show (X:R) ≠ 0 from X_ne_zero) h
    rw [v,sub_eq_add_neg,← map_one (C : R →+* S),← map_neg]
    exact wt.prime
  have g : (v-1).natDegree=1 := by unfold v; compute_degree!
  have no (c : R) (nc : c ≠ 0) : ¬ v-1 ∣ C c := by
    intro h
    have l := natDegree_le_of_dvd h (C_ne_zero.mpr nc)
    rw [g,natDegree_C] at l
    omega
  have nx : ¬ v-1 ∣ X := by
    intro h
    have h' := dvd_sub (dvd_mul_of_dvd_right h (C (X:R))) (dvd_refl (v-1))
    apply no 1 one_ne_zero
    convert h' using 1
    rw [map_one,v]
    ring
  have nb : ¬ v-1 ∣ b := by
    intro h
    have h' : v-1 ∣ C ((X:R)-(1-X))*X := by
      convert dvd_add h (dvd_refl (v-1)) using 1
      unfold v b
      rw [map_sub]
      ring
    have z : (X:R)-(1-X) ≠ 0 := by
      intro hz
      have := congrArg (eval (0:ℤ)) hz
      norm_num at this
    exact no _ z ((w.dvd_or_dvd h').resolve_right nx)
  have m := w.dvd_or_dvd (show v-1 ∣ b^a * X^d * D from ⟨P,e⟩)
  apply m.resolve_left
  intro h
  rcases w.dvd_or_dvd h with u|u
  · exact nb (w.dvd_of_dvd_pow u)
  exact nx (w.dvd_of_dvd_pow u)

variable {m n a p r u : ℕ} {H G : S}

def Good (r : ℕ) (H : S) :=
  H.eval 1 = 1 ∧
  (r=0 → H=1) ∧
  (∃ J, H=1+C X*J) ∧
  ∀ p : ℕ, ∃ (h : ℕ) (L E V : S), h ≤ r ∧
    L.natDegree ≤ p ∧ L.eval 1=0 ∧ (p=0 → E=0) ∧
    H=C ((1-X)^h)*(1+C X*L+C (X^2)*E)+X^(p+1)*V

lemma start : Good 0 1 := by
  refine ⟨by simp,fun _ => rfl,⟨0,by simp⟩,?_⟩
  exact fun p => ⟨0,0,0,0,by simp,by simp,by simp,by simp,by simp⟩

lemma combine (f : Good r H) (g : Good u G) : Good (r+u) (H*G) := by
  obtain ⟨l,h⟩ := f.2.2.1
  obtain ⟨j,t⟩ := g.2.2.1
  refine ⟨by rw [eval_mul,f.1,g.1,one_mul],fun e => by
    rw [f.2.1 (by omega),g.2.1 (by omega),one_mul],⟨l+j+C X*l*j,by rw [h,t]; ring⟩,?_⟩
  intro p
  obtain ⟨d,L,E,U,hd,hL,zL,eL,h1⟩ := f.2.2.2 p
  obtain ⟨i,M,F,V,hi,hM,zM,eM,h2⟩ := g.2.2.2 p
  let T := E*(1+C X*M+C (X^2)*F)+F*(1+C X*L)+L*M
  refine ⟨d+i,L+M,T,U*G + C ((1-X)^d)*(1+C X*L+C (X^2)*E)*V,
    by omega,natDegree_add_le_of_degree_le hL hM,by rw [eval_add,zL,zM,add_zero],?_,?_⟩
  · intro z
    have z0 : L=0 := by
      rw [eq_C_of_natDegree_eq_zero (by omega : L.natDegree=0)] at zL ⊢
      simp_all only [eval_C,map_zero]
    simp [T,eL z,eM z,z0]
  have split : H*G =
      C ((1-X)^d)*(1+C X*L+C (X^2)*E)*(C ((1-X)^i)*(1+C X*M+C (X^2)*F)) +
      X^(p+1)*(U*G + C ((1-X)^d)*(1+C X*L+C (X^2)*E)*V) := by
    rw [h1,h2]; ring
  rw [split,pow_add (1-X:R) d i,map_mul]
  unfold T
  rw [map_pow C (X:R) 2]
  ring

def push (r : ℕ) (H : S) := C (1-X) + C X * X^r * H
lemma graft (f : Good r H) : Good 1 (push r H) := by
  refine ⟨by simp [push,f.1],by simp,⟨X^r*H-1,by simp only [push,map_sub,map_one]; ring⟩,?_⟩
  intro p
  by_cases h : r≤p
  · obtain ⟨J,hJ⟩ : ∃ J, H=1+C X*J ∧ (r=0 → J=0) := by
      by_cases z : r=0
      · exact ⟨0,by simp [f.2.1 z],by simp⟩
      obtain ⟨J,e⟩ := f.2.2.1
      exact ⟨J,e,by simp [z]⟩
    refine ⟨0,X^r-1,X^r*J,0,by decide,?_,by simp,?_,?_⟩
    · exact (natDegree_sub_le _ _).trans (by simp [h])
    · intro e
      rw [hJ.2 (by omega),mul_zero]
    simp only [push,hJ.1,map_sub,map_pow,map_one,pow_zero]
    ring
  refine ⟨1,0,0,C X*X^(r-(p+1))*H,by decide,by simp,by simp,by simp,?_⟩
  rw [push,show X^r = (X:S)^(p+1)*X^(r-(p+1)) by rw [←pow_add,Nat.add_sub_of_le (by omega)]]
  simp only [pow_one,mul_zero,add_zero,mul_one]
  ring

def Model (m r : ℕ) (F H : S) := (ι b)^m * φ F = ι (X^r * H)
lemma mulModel {F G₁ : S} (f : Model m r F H) (g : Model n u G₁ G) :
    Model (m+n) (r+u) (F*G₁) (H*G) := by
  unfold Model at *
  rw [pow_add,map_mul,mul_mul_mul_comm,f,g,←map_mul,pow_add,mul_mul_mul_comm]
lemma treeModel {F : S} (f : Model m r F H) :
    Model (m+1) 1 (X * F + C ((X-1)*X^m)) (push r H) := by
  unfold Model at *
  have z : ι v = ι (C X)*ι X := map_mul (ι) _ _
  have g : ι b = 1 - (1-ι (C X))*ι X := by simp only [b,map_sub,map_one,map_mul]
  rw [pow_succ',map_add,map_mul,φX,map_mul C,map_pow C,map_sub C,map_one,
    map_mul,map_sub,map_pow,map_one,φCX,mul_add]
  have one : ι b * (ι b)^m * ((ι v / ι b) * φ F) = ι v * ι (X^r * H) := by
    rw [←f]
    rw [div_eq_mul_inv]
    linear_combination (ι b)^m * ι v * φ F * mul_inv_cancel₀ bn
  have two : ι b * (ι b)^m * (((ι b)⁻¹-1)*((ι b)⁻¹)^m) = 1-ι b := by
    rw [inv_pow]
    calc
      _ = (ι b * (ι b)⁻¹ - ι b)*((ι b)^m*((ι b)^m)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ bn,mul_inv_cancel₀ (pow_ne_zero m bn),mul_one]
  rw [one,two,z,g]
  simp only [push,pow_one,map_mul,map_add,map_sub,map_one]
  ring

lemma make {A : Fin n → Fin n → Prop} (ha : is_bonsai_ancestor_order A)
    (U : Finset (Fin n)) :
    ∃ r : ℕ, ∃ H : S, r≤U.card ∧ Good r H ∧ Model U.card r (BonsaiLeaf.form A U) H ∧
      (BonsaiLeaf.form A U).coeff 0 = (X-1)^r * X^(U.card-r) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with e|hu
    · subst U
      refine ⟨0,1,by simp,start,by simp [Model,BonsaiLeaf.empty],by simp [BonsaiLeaf.empty]⟩
    obtain ⟨W,h⟩ := BonsaiLeaf.peel ha hu
    obtain ⟨x,hx,hx'⟩ := h.2.1
    by_cases w : W=U
    · subst W
      obtain ⟨u,G,_,g,t,_⟩ := ih _ (erase_ssubset hx)
      rw [BonsaiLeaf.tree_form ha hx hx',←card_erase_add_one hx]
      refine ⟨1,push u G,by omega,graft g,treeModel t,?_⟩
      rw [coeff_zero_eq_eval_zero,eval_add,eval_C,eval_mul,eval_X]; simp
    obtain ⟨r,H,rl,f,ef,cf⟩ := ih W (Finset.ssubset_iff_subset_ne.mpr ⟨h.1,w⟩)
    obtain ⟨u,G,ul,g,eg,cg⟩ := ih (U \ W) ⟨sdiff_subset,fun b => (mem_sdiff.mp (b (h.1 hx))).2 hx⟩
    have dj : Disjoint W (U \ W) := disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
    have c := card_union_of_disjoint dj
    rw [union_sdiff_of_subset h.1] at c
    rw [BonsaiLeaf.part_form h,c]
    refine ⟨r+u,H*G,by omega,combine f g,mulModel ef eg,?_⟩
    rw [coeff_zero_eq_eval_zero,eval_mul,←coeff_zero_eq_eval_zero,←coeff_zero_eq_eval_zero (BonsaiLeaf.form A (U \ W)),cf,cg,show W.card+(U \ W).card-(r+u)=
      (W.card-r)+((U \ W).card-u) by omega,pow_add,pow_add,mul_mul_mul_comm]

lemma count {n r u : ℕ} (hr : r≤n) (hu : u≤n)
    (e : (X-1)^r * X^(n-r) = (X-1)^u * (X:R)^(n-u)) : r=u := by
  have f (r u : ℕ) (hr : r≤n) (hu : u≤n)
      (e : (X-1)^r * X^(n-r) = (X-1)^u * (X:R)^(n-u)) : u≤r := by
    by_contra! h
    rw [show n-r=n-u+(u-r) by omega,pow_add (X:R),mul_comm ((X:R)^(n-u)),←mul_assoc] at e
    have d := mul_right_cancel₀ (pow_ne_zero (n-u) X_ne_zero) e
    have l := congrArg (eval (0:ℤ)) d
    simp [zero_pow (show u-r≠0 by omega)] at l
    exact pow_ne_zero u (by decide : (-1:ℤ) ≠ 0) l.symm
  exact le_antisymm (f u r hu hr e.symm) (f r u hr hu e)

lemma packed (W : S) (cut : ∀ i, ∀ j ∈ (W.coeff i).support, n ≤ j+r) :
    ∃ (a : ℕ) (P : S), P.natDegree ≤ a+r ∧ ι P = (ι b)^(a+n) * φ W := by
  let a := W.natDegree + W.support.sup (fun i => (W.coeff i).natDegree)
  let term := fun i j => C (C ((W.coeff i).coeff j)) * v^i * b^(a+n-(i+j))
  have bd (i : ℕ) (h : i ∈ W.support) (j : ℕ) (v : j ∈ (W.coeff i).support) : i+j≤a :=
    Nat.add_le_add (le_natDegree_of_mem_supp _ h) ((le_natDegree_of_mem_supp _ v).trans
      (Finset.le_sup (f:=fun i => (W.coeff i).natDegree) h))
  refine ⟨a,∑ i ∈ W.support, ∑ j ∈ (W.coeff i).support, term i j,?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    apply natDegree_sum_le_of_forall_le
    intro j hj
    have := bd i hi j hj
    have := cut i j hj
    unfold term
    refine (natDegree_mul_le.trans (Nat.add_le_add_right (natDegree_mul_le) _)).trans ?_
    rw [natDegree_C,natDegree_pow,natDegree_pow,vdeg,bdeg]
    omega
  conv_rhs => rw [as_sum_support_C_mul_X_pow W]
  rw [map_sum,map_sum,mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  conv_rhs => rw [as_sum_support_C_mul_X_pow (W.coeff i)]
  rw [map_sum,map_mul,map_sum,map_sum,sum_mul,mul_sum]
  refine sum_congr rfl ?_
  intro j hj
  unfold term
  simp only [map_mul,map_pow,φCC,φX,φCX]
  have pp : (ι b)^(a+n)=(ι b)^(i+j+(a+n-(i+j))) := by rw [Nat.add_sub_of_le (by have := bd i hi j hj; omega)]
  rw [pp,
    pow_add (ι b),pow_add (ι b),div_pow]
  simp only [inv_pow,div_eq_mul_inv]
  have h₁ := mul_inv_cancel₀ (pow_ne_zero i bn)
  have h₂ := mul_inv_cancel₀ (pow_ne_zero j bn)
  linear_combination -(ι (C (C ((W.coeff i).coeff j)))) * ι v^i * ι b^(a+n-(i+j)) * (h₁ * (((ι b)^j)*((ι b)^j)⁻¹) + h₂)

def geo (p : ℕ) : S := ∑ i ∈ range (p+1), X^i
lemma geoId : geo p*(X-1) = X^(p+1)-1 := by
  rw [geo,geom_sum_mul]
lemma read (f : S) (l : f.natDegree ≤ p) :
    (geo p*f).coeff p = f.eval 1 := by
  rw [geo,sum_mul,finsetSum_coeff,eval_eq_sum_range' (by omega : f.natDegree < p+1)]
  let e := fun i : ℕ => p-i
  apply sum_bij' (fun i _ => e i) (fun i _ => e i)
  · intro i hi
    simp [e]
  · intro i hi
    simp [e]
  · intro i hi
    exact Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi))
  · intro i hi
    exact Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi))
  intro i hi
  have h : i ≤ p := Nat.le_of_lt_succ (mem_range.mp hi)
  simp [coeff_X_pow_mul',h,e]
lemma low (f : S) : (X^(p+1)*f).coeff p = 0 := by simp [coeff_X_pow_mul']
lemma top (f : S) : (X^p*f).coeff p = f.coeff 0 := by simp [coeff_X_pow_mul']
def test (p : ℕ) := (∑ i ∈ range (p+1), v^i) * geo p
lemma tc (p : ℕ) : (test p).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero,test,geo,eval_mul,eval_finsetSum,eval_finsetSum]
  simp only [eval_pow,eval_X,v,eval_mul,mul_zero]
  simp [zero_pow_eq]
lemma zeroTest (D : S) (dd : D.natDegree ≤ p+1) (e : D.eval 1=0) (dv : v-1 ∣ D) :
    (test p*D).coeff p = 0 := by
  obtain ⟨M,hM⟩ := dv
  rw [hM,eval_mul,eval_sub,eval_one,show v.eval 1=X by simp [v]] at e
  have a : (X:R)-1 ≠ 0 := by
    intro e
    have := congrArg (eval (0:ℤ)) e
    norm_num at this
  obtain ⟨U,hU⟩ := dvd_iff_isRoot.mpr (show IsRoot M 1 from (mul_eq_zero.mp e).resolve_left a)
  rw [map_one] at hU
  have deg : U.coeff p = 0 := by
    by_cases z : U=0
    · simp [z]
    have c : (X:S)-1 ≠ 0 := by
      intro e
      have := congrArg (eval (0:R)) e
      simp at this
    have g : (v-1).natDegree=1 := by unfold v; compute_degree!
    have k : v-1 ≠ 0 := fun v0 => by simp [v0] at g
    have t : (X-(1:S)).natDegree=1 := by simpa using natDegree_X_sub_C (1:R)
    rw [hM,hU,natDegree_mul k (mul_ne_zero c z),natDegree_mul c z,
      g,t] at dd
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have form : test p*D = X^(p+1) * (C (X^(p+1))*(X^(p+1)-1)*U-U)+U := by
    rw [test,hM,hU,show (∑ i ∈ range (p+1), v^i)*geo p*((v-1)*((X-1)*U)) = ((∑ i ∈ range (p+1), v^i)*(v-1)) * (geo p*(X-1))*U by ring,
      geoId,geom_sum_mul,v,mul_pow,map_pow]
    ring
  rw [form,coeff_add,low,deg,zero_add]

lemma testShape (l : 0<p) (L E : S) (hL : L.natDegree ≤ p) (zL : L.eval 1=0) :
    ∃ c : R, (test p * (1+C X*L + C (X^2)*E)).coeff p = 1+X+X^2*c := by
  have part : ∃ Q, (∑ i ∈ range (p+1), v^i) = 1+C X*X+C (X^2)*Q := by
    rcases p with _|p
    · omega
    refine ⟨X^2*(∑ i ∈ range p, v^i),?_⟩
    rw [sum_range_succ',sum_range_succ']
    simp only [pow_zero,pow_succ,← Finset.sum_mul,v]
    simp only [map_mul,map_one]
    ring
  obtain ⟨Q,hQ⟩ := part
  let T := geo p*(Q*(1+C X*L+C (X^2)*E) + E*(1+C X*X) + X*L)
  have form : test p * (1+C X*L+C (X^2)*E) =
      geo p * 1+C X*(geo p*X+geo p*L)+C (X^2)*T := by
    unfold test T
    rw [hQ,map_pow]
    ring
  refine ⟨T.coeff p,?_⟩
  rw [form,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_add,
    read _ (by simp),read _ (by simp; omega),read L hL,zL,eval_one,eval_X]
  ring

lemma impossible {a b : ℕ} (c : R)
    (h : (1-X)^a = (1-X)^b*(1+X+X^2*c)) : False := by
  have z : (1-X:R) ≠ 0 := by
    intro e
    have := congrArg (eval (0:ℤ)) e
    norm_num at this
  have l : b≤a := by
    by_contra! t
    rw [show b=a+(b-a) by omega,pow_add,mul_assoc] at h
    have m := mul_left_cancel₀ (pow_ne_zero a z) ((mul_one _).trans h)
    have := congrArg (eval (1:ℤ)) m
    simp [zero_pow (show b-a≠0 by omega)] at this
  rw [show a=b+(a-b) by omega,pow_add] at h
  have e := mul_left_cancel₀ (pow_ne_zero b z) h
  have m := congrArg (fun f : R => (derivative f).eval 0) e
  simp [derivative_pow] at m
  omega

lemma stop (g : Good u G) (h : Good r H) (pos : 0<p)
    (d : (X^p*H-G).natDegree ≤ p+1) (dvd : v-1 ∣ X^p*H-G) : False := by
  have e := zeroTest _ d (by simp [g.1,h.1]) dvd
  obtain ⟨a,L,E,V,_,dL,zL,eL,h1⟩ := h.2.2.2 0
  obtain ⟨b,M,F,U,_,dM,zM,_,h2⟩ := g.2.2.2 p
  have z0 : L=0 := by
    rw [eq_C_of_natDegree_eq_zero (by omega : L.natDegree=0)] at zL ⊢
    simp_all only [eval_C,map_zero]
  rw [z0,eL rfl] at h1
  simp only [mul_zero,add_zero,mul_one] at h1
  obtain ⟨c,hc⟩ := testShape pos M F dM zM
  have eq : test p*(X^p*H-G) =
      X^p*(C ((1-X)^a)*test p) - C ((1-X)^b)*(test p*(1+C X*M+C (X^2)*F)) +
      X^(p+1)*(test p*(V-U)) := by rw [h1,h2,pow_succ]; ring
  rw [eq,coeff_add,coeff_sub,low,top,coeff_C_mul,tc,mul_one,coeff_C_mul,hc,
      add_zero,sub_eq_zero] at e
  exact impossible c e

lemma main {F L W : S} (l : u<r) (hn : r≤n) (h : Good r H) (g : Good u G)
    (f : Model n r F H) (t : Model n u L G) (e : (X-C X)*W=F-L)
    (cut : ∀ i, ∀ j ∈ (W.coeff i).support, n≤j+r+1) : False := by
  obtain ⟨a,P,d,k⟩ := packed W (n:=n-1) (r:=r) (by
    intro i j hj
    have := cut i j hj
    omega)
  let p := r-u
  let D := X^p*H-G
  have m : b^a*X^u*D=(v-1)*P := by
    have de : X^u*D=X^r*H-X^u*G := by
      unfold D
      rw [mul_sub,←mul_assoc,←pow_add,Nat.add_sub_of_le l.le]
    apply inj
    rw [mul_assoc,de,map_mul,map_sub,←f,←t,←mul_sub,←map_sub,←e,
      map_mul φ,map_sub φ,φX,φCX,map_mul,map_sub,map_one,k,map_pow,
      pow_add,show (ι b)^n = (ι b)^(n-1)*ι b by rw [←pow_succ,Nat.sub_add_cancel (by omega)]]
    rw [div_eq_mul_inv]
    linear_combination (ι b)^a * (ι b)^(n-1) * (ι v-1) * φ W * mul_inv_cancel₀ bn
  refine stop g h (p:=p) (by unfold p; omega) ?_ (cancel m)
  by_cases z : D=0
  · change D.natDegree ≤ _
    simp [z]
  have y : b ≠ 0 := fun e => bn (by rw [e,map_zero])
  have j := congrArg natDegree m
  rw [natDegree_mul (mul_ne_zero (pow_ne_zero a y) (pow_ne_zero u X_ne_zero)) z,
    natDegree_mul (pow_ne_zero a y) (pow_ne_zero u X_ne_zero),natDegree_pow,bdeg,natDegree_X_pow] at j
  have v0 := natDegree_mul_le (p:=v-1) (q:=P)
  rw [show (v-1).natDegree=1 by unfold v; compute_degree!] at v0
  change D.natDegree ≤ _
  unfold p
  omega

end
end BonsaiBudget

open Polynomial in
theorem bonsai_packet_root_support
    {n r u : ℕ} {A B : Fin n → Fin n → Prop} (ha : is_bonsai_ancestor_order A)
    (hb : is_bonsai_ancestor_order B) {U V : Finset (Fin n)} (size : U.card = V.card)
    (hr : r ≤ U.card) (l : u < r)
    (a : (BonsaiLeaf.form A U).coeff 0 = (X-1)^r * X^(U.card-r))
    (b : (BonsaiLeaf.form B V).coeff 0 = (X-1)^u * X^(V.card-u))
    (W : Polynomial (Polynomial ℤ))
    (fac : (X - C X)*W = BonsaiLeaf.form A U - BonsaiLeaf.form B V) :
    ∃ i j : ℕ, j ∈ (W.coeff i).support ∧ j+r+1 < U.card := by
  obtain ⟨s,H,hs,h,f,cf⟩ := BonsaiBudget.make ha U
  obtain ⟨t,G,ht,g,y,cy⟩ := BonsaiBudget.make hb V
  have sr := BonsaiBudget.count hs hr (cf.symm.trans a)
  have tu := BonsaiBudget.count ht (show u≤V.card by omega) (cy.symm.trans b)
  subst s
  subst t
  rw [←size] at y
  by_contra! bad
  exact BonsaiBudget.main l hr h g f y fac bad
