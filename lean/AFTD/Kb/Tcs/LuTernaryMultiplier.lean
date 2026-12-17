import AFTD.Prelude
import AFTD.Kb.Tcs.LuGirthSmoothParts
import AFTD.Kb.Tcs.LuRatioSubstitution
import AFTD.Kb.Tcs.LuReflectedMultiplier
import AFTD.Kb.Tcs.LuSpliceValid
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.LuDyadicLift
import AFTD.Kb.Tcs.LuPeriodicRatio
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.G

/-!
# lu_ternary_multiplier

Topic: graphs   Node: 6da2b62cf095

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Experiments 65166, 65167, 65173, 65181. Compare the root-of-unity construction in lu_girth_smooth_parts.

Over any finite field of order greater than seven outside characteristics two and three, let m be an odd length supporting a palindromic pure Jacobi word. Then every length 2 m 3^j supports a nonzero pure Jacobi word, without a cube-root assumption on the field.
-/

set_option maxHeartbeats 4400000
set_option maxRecDepth 5800
namespace LUTri
open LUJac LUSplice Polynomial
variable {F : Type} [Field F] {x y t z u s : F} {l : List F}
noncomputable section
abbrev Mx (F : Type) [Field F] := Matrix (Fin 2) (Fin 2) F[X]
def rot (s : F) : Mx F := !![1, -3*C s; C s,1]
def base (l : List F) := P (X^2) ((-3:F)::l)
def tower (l : List F) : ℕ → Mx F
  | 0 => base l
  | n+1 => let A := tower l n
           A*rot 1*A*rot (-1)*A

lemma cube (A : Mx F) (h : A 0 1=3*A 1 0) :
    let B := A*rot 1*A*rot (-1)*A
    B 0 1=3*B 1 0 ∧ B.trace=A.trace^3 := by
  simp [rot,Matrix.mul_apply,Fin.sum_univ_two,Matrix.trace_fin_two,h]
  <;> constructor <;> ring

lemma trace (hp : l.Palindrome) (ht : (base l).trace = (X^2)^(l.length+1)) (j : ℕ) (s : F) :
    (tower l j * rot s).trace = X^(2*((l.length+1)*3^j)) := by
  have aux (i : ℕ) : tower l i 0 1 = 3*tower l i 1 0 ∧
      (tower l i).trace = (X^2)^((l.length+1)*3^i) := by
    induction i with
    | zero =>
      rw [tower,pow_zero,mul_one]
      refine ⟨?_,ht⟩
      simp [base,P,LUJac.M,Matrix.mul_apply,Fin.sum_univ_two,map_ofNat,mirror hp]
      <;> ring
    | succ i ih =>
      have v := cube _ ih.1
      rw [tower]
      refine ⟨v.1,?_⟩
      rw [v.2,ih.2,Nat.pow_succ 3 i,←Nat.mul_assoc,←pow_mul]
  rw [pow_mul,←(aux j).2]
  simp [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,rot,(aux j).1]
  <;> ring

def frame (u x : F) : Mx F := !![X,X*C u;1,C x]

def path (m : ℕ) (A : Mx F) (u x t y : F) : Prop :=
  ∃ w : List F, w.length=2*m ∧ (∀ a ∈ w, a≠0) ∧
    P X w * frame t y=frame u x * A

lemma cat {m n : ℕ} {A B : Mx F} {r w : F}
    (a : path m A u x t y) (b : path n B t y r w) :
    path (m+n) (A*B) u x r w := by
  obtain ⟨p,l,h,e⟩ := a
  obtain ⟨q,k,g,f⟩ := b
  refine ⟨q++p,by rw [List.length_append,l,k];omega,List.forall_mem_append.mpr ⟨g,h⟩,?_⟩
  rw [app,Matrix.mul_assoc,f,←Matrix.mul_assoc,e,Matrix.mul_assoc]

lemma atom (c : F) (hu : x≠u) (ht : t≠x) (h : (t-x)*y=c-t*x) :
    path 1 !![X^2-C t,C t*X^2-C c;1,C t] u x t y := by
  refine ⟨[t-x,x-u],rfl,?_,?_⟩
  · simp [sub_ne_zero.mpr ht,sub_ne_zero.mpr hu]
  have e := congrArg (C : F →+* F[X]) h
  simp only [map_mul,map_sub] at e
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [P,LUJac.M,frame,Matrix.mul_apply,Fin.sum_univ_two]
  all_goals first | ring1 | linear_combination -e | linear_combination -X*e

lemma step (hu : x≠u) (ht : -3*s≠x) (h : (-3*s-x)*y= -3-(-3*s)*x) :
    path 1 (LUJac.M (X^2) (-3:F)*rot s) u x (-3*s) y := by
  have e : LUJac.M (X^2) (-3:F)*rot s =
      !![X^2-C (-3*s),C (-3*s)*X^2-C (-3:F);1,C (-3*s)] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [LUJac.M,rot,Matrix.mul_apply,Fin.sum_univ_two,map_ofNat] <;> ring
  rw [e];exact atom _ hu ht h

lemma inside (c : F) (hu : x≠u) (hx : x≠0) :
    path 1 (LUJac.M (X^2) c) u x 0 (-c/x) := by
  have h : ((0:F)-x)*(-c/x)=c-0*x := by field_simp <;> ring
  simpa [LUJac.M] using (atom c hu (Ne.symm hx) h)

lemma middle (hp : l.Palindrome) (even : Even l.length)
    (nz : ∀ c ∈ l, c≠0) (hu : x≠u) (hx : x≠0) (hn : l≠[]) :
    path l.length (P (X^2) l) u x 0 x := by
  induction hp generalizing u x with
  | nil => exact (hn rfl).elim
  | singleton => simp at even
  | @cons_concat c w h ih =>
    have nc := nz _ (List.mem_cons_self ..)
    have ev : Even w.length := by simpa [Nat.even_add_one,Nat.odd_add_one] using even
    have ny : -c/x≠0 := div_ne_zero (neg_ne_zero.mpr nc) hx
    have a := inside c hu hx
    have b := inside c (u:=0) ny ny
    rw [show -c/(-c/x)=x by field_simp] at b
    rw [P,app,P,P,Matrix.one_mul,List.length_cons,List.length_append,List.length_singleton]
    by_cases e : w=[]
    · subst w;rw [P,Matrix.mul_one];exact cat a b
    have r := ih ev (fun c hc => nz c (by simp [hc])) ny ny e
    rw [Nat.add_comm w.length]
    exact cat (cat a r) b

lemma whole (hp : l.Palindrome) (ev : Even l.length)
    (nz : ∀ c ∈ l, c≠0) (hu : x≠u) (hx : x≠0)
    (ht : -3*s≠x) (h : (-3*s-x)*y= -3-(-3*s)*x) :
    path (l.length+1) (base l * rot s) u x (-3*s) y := by
  rw [base,P,Matrix.mul_assoc]
  by_cases e : l=[]
  · subst l;rw [P,Matrix.one_mul];exact step hu ht h
  exact cat (middle hp ev nz hu hx e) (step hx ht h)

def good (x : F) : Prop :=
  x≠0 ∧ x≠1 ∧ x≠-1 ∧ x≠3 ∧ x≠-3 ∧ x^2≠-3

lemma seed (F : Type) [Field F] [Finite F] (hq : 7 < Nat.card F) : ∃ x : F, good x := by
  classical
  let _ := Fintype.ofFinite F
  have avoid (z : F) : ∃ x : F, x≠0 ∧ x≠1 ∧ x≠-1 ∧ x≠3 ∧ x≠-3 ∧ x≠z ∧ x≠-z := by
    let l : List F := [0,1,-1,3,-3,z,-z]
    have h : l.toFinset.card < (Finset.univ : Finset F).card :=
      calc
        _ ≤ l.length := List.toFinset_card_le _
        _ = 7 := rfl
        _ < _ := by simpa [Nat.card_eq_fintype_card] using hq
    obtain ⟨x,_,hx⟩ := Finset.exists_mem_notMem_of_card_lt_card h
    exact ⟨x,by simpa [l] using hx⟩
  by_cases h : ∃ z : F, z^2= -3
  · obtain ⟨z,hz⟩ := h
    obtain ⟨x,a,b,c,d,e,r,s⟩ := avoid z
    refine ⟨x,a,b,c,d,e,?_⟩
    intro hx
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hz.symm)).elim r s
  obtain ⟨x,a,b,c,d,e,_⟩ := avoid 0
  exact ⟨x,a,b,c,d,e,fun v => h ⟨x,v⟩⟩

def orbit (x y : F) : Prop :=
  y=x ∨ (1-x)*y=x+3 ∨ (1+x)*y=x-3 ∨
    (x-3)*y=3*(x+1) ∨ x*y=3 ∨ (x+3)*y= -3*(x-1)

lemma noOpp (h2 : (2:F)≠0) (hx : good x) (o : orbit x y) : x+y≠0 := by
  obtain ⟨a,b,c,d,e,f⟩ := hx
  intro h
  rw [show y= -x by linear_combination h] at o
  rcases o with p|p|p|p|p|p
  · apply mul_ne_zero h2 a;linear_combination -p
  · apply mul_ne_zero (sub_ne_zero.mpr d) (sub_ne_zero.mpr c);linear_combination p
  · apply mul_ne_zero (sub_ne_zero.mpr e) (sub_ne_zero.mpr b);linear_combination -p
  all_goals apply f;linear_combination -p

lemma nextGood (h2 : (2:F)≠0) (h3 : (3:F)≠0) (hx : good x)
    (ht : t=3 ∨ t= -3) (r : (t-x)*y= -3-t*x) : good y ∧ y≠t := by
  obtain ⟨a,b,c,d,e,f⟩ := hx
  have h4 := mul_ne_zero h2 h2
  have h6 := mul_ne_zero h2 h3
  have h12 := mul_ne_zero h4 h3
  have nt : y≠t := by
    rintro rfl
    rcases ht with rfl|rfl <;> apply h12 <;> linear_combination r
  have n : y^2≠ -3 := by
    intro l
    have s : y+x=0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm nt))
      rw [mul_zero]
      linear_combination r-l
    apply f
    linear_combination (x-y)*s+l
  refine ⟨⟨?_,?_,?_,?_,?_,n⟩,nt⟩
  · rintro rfl
    rcases ht with rfl|rfl
    · apply c;apply mul_left_cancel₀ h3;linear_combination r
    · apply b;apply mul_left_cancel₀ h3;linear_combination -r
  · rintro rfl
    rcases ht with rfl|rfl
    · apply e;apply mul_left_cancel₀ h2;linear_combination r
    · apply a;apply mul_left_cancel₀ h4;linear_combination -r
  · rintro rfl
    rcases ht with rfl|rfl
    · apply a;apply mul_left_cancel₀ h4;linear_combination r
    · apply d;apply mul_left_cancel₀ h2;linear_combination -r
  · rintro rfl
    rcases ht with rfl|rfl
    · exact nt rfl
    · apply c;apply mul_left_cancel₀ h6;linear_combination -r
  · rintro rfl
    rcases ht with rfl|rfl
    · apply b;apply mul_left_cancel₀ h6;linear_combination r
    · exact nt rfl

lemma move (h2 : (2:F)≠0) (h3 : (3:F)≠0) (o : orbit x y)
    (ht : t=3 ∨ t= -3) (r : (t-y)*z= -3-t*y) : orbit x z := by
  have h4 := mul_ne_zero h2 h2
  have h6 := mul_ne_zero h2 h3
  have h12 := mul_ne_zero h4 h3
  unfold orbit
  rcases ht with rfl|rfl <;> rcases o with e|e|e|e|e|e
  · right;right;right;left;linear_combination -r-(z-3)*e
  · right;right;right;right;left;apply mul_left_cancel₀ h4
    linear_combination -(1-x)*r-(z-3)*e
  · right;right;right;right;right;apply mul_left_cancel₀ h2
    linear_combination (1+x)*r+(z-3)*e
  · left;apply mul_left_cancel₀ h12
    linear_combination -(x-3)*r-(z-3)*e
  · right;left;apply mul_left_cancel₀ h3
    linear_combination -x*r-(z-3)*e
  · right;right;left;apply mul_left_cancel₀ h6
    linear_combination (x+3)*r+(z-3)*e
  · right;right;right;right;right;linear_combination -r-(z+3)*e
  · right;right;right;left;apply mul_left_cancel₀ h2
    linear_combination (1-x)*r+(z+3)*e
  · right;right;right;right;left;apply mul_left_cancel₀ h4
    linear_combination -(1+x)*r-(z+3)*e
  · right;left;apply mul_left_cancel₀ h6
    linear_combination (x-3)*r+(z+3)*e
  · right;right;left;apply mul_left_cancel₀ h3
    linear_combination -x*r-(z+3)*e
  · left;apply mul_left_cancel₀ h12
    linear_combination -(x+3)*r-(z+3)*e

lemma advance (h2 : (2:F)≠0) (h3 : (3:F)≠0) (hy : good y)
    (o : orbit x y) (ht : t=3 ∨ t= -3) :
    ∃ z : F, (t-y)*z= -3-t*y ∧ good z ∧ orbit x z ∧ z≠t ∧ t≠y := by
  have ne : t≠y := by
    rcases ht with rfl|rfl
    · exact Ne.symm hy.2.2.2.1
    exact Ne.symm hy.2.2.2.2.1
  let z := (-3-t*y)/(t-y)
  have r : (t-y)*z= -3-t*y := mul_div_cancel₀ _ (sub_ne_zero.mpr ne)
  obtain ⟨g,k⟩ := nextGood h2 h3 hy ht r
  exact ⟨z,r,g,move h2 h3 o ht r,k,ne⟩

lemma follows (h2 : (2:F)≠0) (h3 : (3:F)≠0) (hp : l.Palindrome) (ev : Even l.length)
    (nz : ∀ c ∈ l, c≠0) (j : ℕ) (hy : good y) (o : orbit x y) :
    ∃ z : F, good z ∧ orbit x z ∧ ∀ (u s w : F), y≠u → -3*s≠z →
      (-3*s-z)*w= -3-(-3*s)*z →
      path ((l.length+1)*3^j) (tower l j*rot s) u y (-3*s) w := by
  induction j generalizing y with
  | zero =>
    rw [pow_zero,mul_one,tower]
    exact ⟨y,hy,o,fun _ _ _ a b c => whole hp ev nz a hy.1 b c⟩
  | succ j ih =>
    obtain ⟨a,ga,oa,pa⟩ := ih hy o
    obtain ⟨b,eb,gb,ob,hb,na⟩ := advance h2 h3 ga oa (Or.inr rfl)
    obtain ⟨c,gc,oc,pc⟩ := ih gb ob
    obtain ⟨d,ed,gd,od',hd,nc⟩ := advance h2 h3 gc oc (Or.inl rfl)
    obtain ⟨e,ge,oe,pe⟩ := ih gd od'
    refine ⟨e,ge,oe,?_⟩
    intro u s w h n f
    have ha := pa u 1 b h (by simpa using na) (by simpa using eb)
    have hc := pc (-3*1) (-1) d (by simpa using hb) (by simpa using nc) (by simpa using ed)
    have he := pe (-3*(-1)) s w (by simpa using hd) n f
    rw [tower,pow_succ,←Nat.mul_assoc,show (l.length+1)*3^j*3 =
      (l.length+1)*3^j + (l.length+1)*3^j + (l.length+1)*3^j by omega]
    simpa only [Matrix.mul_assoc] using cat (cat ha hc) he

lemma make (h2 : (2:F)≠0) (h3 : (3:F)≠0) (hx : good x) (hp : l.Palindrome)
    (ev : Even l.length) (nz : ∀ c ∈ l, c≠0)
    (ht : (base l).trace = (X^2)^(l.length+1)) (j : ℕ) :
    ∃ w : List F, w.length=2*((l.length+1)*3^j) ∧ Valid w := by
  obtain ⟨z,g,o,steps⟩ := follows h2 h3 hp ev nz j hx (show orbit x x from Or.inl rfl)
  have sum := noOpp h2 hx o
  let t := (-3+x*z)/(x+z)
  have eq : t*(x+z)= -3+x*z := div_mul_cancel₀ _ sum
  have nzx : x≠t := by
    intro k
    rw [←k] at eq
    apply hx.2.2.2.2.2
    linear_combination eq
  have nzt : t≠z := by
    intro k
    rw [k] at eq
    apply g.2.2.2.2.2
    linear_combination eq
  let s := t/(-3)
  have st : -3*s=t := mul_div_cancel₀ _ (neg_ne_zero.mpr h3)
  obtain ⟨w,len,nw,r⟩ := steps t s x nzx (by rwa [st]) (by rw [st];linear_combination eq)
  rw [st] at r
  have dn : (frame t x).det≠0 := by
    have h : (frame t x).det=X*C (x-t) := by simp [frame,Matrix.det_fin_two];ring
    rw [h]
    exact mul_ne_zero X_ne_zero (C_ne_zero.mpr (sub_ne_zero.mpr nzx))
  refine ⟨w,len,LUFold.valid_of_X nw ?_⟩
  rw [LUJac.trace_similar _ _ _ r dn,trace hp ht,len]

lemma center (p : l.Palindrome) (o : Odd l.length) :
    ∃ (v : List F) (a : F), l=v++(a::v.reverse) := by
  induction p with
  | nil => simp at o
  | singleton a => exact ⟨[],a,rfl⟩
  | cons_concat b _ ih =>
    obtain ⟨v,a,rfl⟩ := ih (by simpa [Nat.odd_add_one,Nat.even_add_one] using o)
    exact ⟨b::v,a,by simp⟩

lemma prepare (h3 : (3:F)≠0) (p : l.Palindrome) (o : Odd l.length) (hl : Valid l) :
    ∃ v : List F, v.length+1=l.length ∧ v.Palindrome ∧ Even v.length ∧
      (∀ c ∈ v, c≠0) ∧ (base v).trace=(X^2)^(v.length+1) := by
  obtain ⟨w,a,rfl⟩ := center p o
  have ha : a≠0 := hl.1 a (by simp)
  let k := -3/a
  have nk : k≠0 := div_ne_zero (neg_ne_zero.mpr h3) ha
  let z := w.map (k*·)
  let v := z.reverse++z
  have ln : v.length+1=(w++a::w.reverse).length := by simp [v,z];omega
  have nz : ∀ c ∈ z, c≠0 := by
    intro c h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact mul_ne_zero nk (hl.1 b (by simp [hb]))
  refine ⟨v,ln,.of_reverse_eq (by simp [v]),by simp [v,even_two_mul,←two_mul],
    List.forall_mem_append.mpr ⟨fun c h => nz c (List.mem_reverse.mp h),nz⟩,?_⟩
  have h := LUThick.scale_trace (hl.2 X (by simp)) k nk (X^2)
  rw [List.map_append,List.map_cons,List.map_reverse,show k*a= -3 by exact div_mul_cancel₀ _ ha] at h
  change (P (X^2) (z++((-3:F)::z.reverse))).trace=_ at h
  rw [app,Matrix.trace_mul_comm,←app] at h
  rw [ln]
  exact h
end
end LUTri

open LUSplice in
theorem lu_ternary_multiplier {F : Type} [Field F] [Finite F] (h2 : (2:F)≠0)
    (h3 : (3:F)≠0) (hq : 7 < Nat.card F) {m : ℕ} (ho : Odd m) (hs : Symmetric F m) (j : ℕ) :
    ∃ w : List F, w.length=2*(m*3^j) ∧ LUJac.Valid w := by
  obtain ⟨x,hx⟩ := LUTri.seed F hq
  obtain ⟨v,rfl,p,h⟩ := hs
  obtain ⟨l,len,hp,ev,nz,ht⟩ := LUTri.prepare h3 p ho h
  rw [←len]
  exact LUTri.make h2 h3 hx hp ev nz ht j
