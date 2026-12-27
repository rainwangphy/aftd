import AFTD.Prelude

/-!
# coloring_profile_triple_scalar

Topic: information   Node: 70917cba7b5d

Provenance: helper lemma. OP-4256, IN-2886. Proposed extension of arXiv:2612.29650 Theorem 11 to arbitrary row sizes via arXiv:2612.27023 Theorem IV.13. The triangle case of the nested support comparison. The local exchanges alone fail in experiments 74639, 74652 and 82139.

For every triple of row sizes s,t,u at least two, some x>0 and integer loads i≤k give a nested profile of loads i,k,k after a permutation of the sizes, with positive private counts and nonpositive signed value at 1/x. For every z≥0 giving nonpositive signed value to any seven nonnegative integer support counts of those row sizes, 1/x≤z. Here a shared letter conflicts with all shared letters, and private classes contribute one linear factor per row.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ColoringTri
noncomputable section
set_option maxHeartbeats 1000000

/-- Signed value multiplied by x³. The pair counts omit rows one, two and three. -/
def F (x h a b c p q r : ℝ) : ℝ :=
  (x-p)*(x-q)*(x-r) - x*(a*(x-p)+b*(x-q)+c*(x-r)) - x^2*h

/-- Chain value for row sizes s,t,u and loads i,k,k. -/
def G (x s t u i k : ℝ) : ℝ :=
  (x-s+i)*((x-t+k)*(x-u+k)-x*k) - x*i*(s-i)

lemma firstValue (x h a b c p q r : ℝ) :
    x * G x (p+h+b+c) (q+h+a+c) (r+h+a+b) (h+b) (h+a) =
      c*p*(x*(a-b)-q*r) - x*(c^2*b+p*q*(b-c)+c*x*h) +
      (x-c)*F x h a b c p q r := by
  unfold G F
  ring

lemma lowerValue (x a c p q r : ℝ) :
    x * G x (p+0+c+c) (q+0+a+c) (r+0+a+c) c (a-1) =
      (c*p-(x-p))*(x*(a-c)-q*r-x) - x*c*(c+1)^2 +
      (x-c-1)*F x 0 a c c p q r := by
  unfold G F
  ring

lemma raiseValue (x a c p t u : ℝ) :
    (x-p-c) * G x (p+0+c+c) t u (c+1) a =
      G x (p+0+c+c) t u c a * (x-p-c+1) +
      x*c*(p+c) - x*(p-1)*(x-p-c) := by
  unfold G
  ring

lemma lowerLoad {x a c p q r : ℝ} (hx : 0 < x) (hc : 0 ≤ c)
    (hz : F x 0 a c c p q r = 0)
    (hm : 0 ≤ x*(a-c)-q*r) (hu : x*(a-c)-q*r ≤ x)
    (hs : x-p ≤ c*p+c*(c+1)^2) :
    G x (p+0+c+c) (q+0+a+c) (r+0+a+c) c (a-1) ≤ 0 := by
  apply le_of_mul_le_mul_left _ hx
  rw [lowerValue,hz]
  simp only [mul_zero,add_zero]
  have h := mul_le_mul_of_nonneg_right
    (show x-p-c*p ≤ c*(c+1)^2 by linarith only [hs]) (sub_nonneg.mpr hu)
  have k := mul_nonneg (mul_nonneg hc (sq_nonneg (c+1))) hm
  linarith only [h,k]

lemma raiseLoad {x p c a t u : ℝ} (hc : 1 ≤ c) (hp : 2 ≤ p)
    (hs : c*p+c*(c+1)^2 < x-p)
    (hd : G x (p+0+c+c) t u c a ≤ c*p) :
    G x (p+0+c+c) t u (c+1) a ≤ 0 := by
  have cp : 0 < c*p := mul_pos (by linarith) (by linarith)
  have l : c*(p+c^2+2*c) < x-p-c := by linarith only [hs]
  have e : 0 < c := by linarith
  have f : 0 < p := by linarith
  have h : 0 < x-p-c := lt_trans (by positivity) l
  have hx : 0 < x := by linarith
  have j : 2*p+c ≤ (p-1)*(p+c^2+2*c) := by
    have z := mul_nonneg (show 0 ≤ p-2 by linarith) (show 0 ≤ p+c^2+2*c-1 by
      linarith only [hp,hc,sq_nonneg c])
    have w := mul_nonneg (show 0 ≤ c-1 by linarith) (show 0 ≤ c+2 by linarith)
    linarith only [z,w]
  have k : 2*c*p+c^2 ≤ (p-1)*(x-p-c) := by
    linarith only [mul_le_mul_of_nonneg_left j e.le,
      mul_le_mul_of_nonneg_left l.le (show 0 ≤ p-1 by linarith)]
  have b := mul_le_mul_of_nonneg_right hd (show 0 ≤ x-p-c+1 by linarith)
  have w := mul_le_mul_of_nonneg_left (show x-p-c+1 ≤ x by linarith) cp.le
  apply le_of_mul_le_mul_left _ h
  rw [raiseValue,mul_zero]
  linarith only [b,w,mul_le_mul_of_nonneg_left k hx.le]

lemma triangle {x h a b c p q r : ℝ} (hx : 0 < x) (hh : h = 0 ∨ 1 ≤ h)
    (hab : a = b ∨ b+1 ≤ a) (hbc : b = c ∨ c+1 ≤ b) (hc : 1 ≤ c)
    (hp : p = 0 ∨ p = 1 ∨ 2 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hs : p+h+b+c ≤ x) (hz : F x h a b c p q r = 0)
    (move : 1 ≤ p → b+1 ≤ a → 0 ≤ x*(1-a+c)+q*(r-p+1)) :
    let s := p+h+b+c
    let t := q+h+a+c
    let u := r+h+a+b
    G x s t u (h+b) (h+a) ≤ 0 ∨
      (h=0 ∧ b=c ∧ c+1 ≤ a ∧ 2 ≤ p ∧
        (G x s t u c (a-1) ≤ 0 ∨ G x s t u (c+1) a ≤ 0)) := by
  dsimp only
  by_cases d : G x (p+h+b+c) (q+h+a+c) (r+h+a+b) (h+b) (h+a) ≤ 0
  · exact Or.inl d
  right
  have hd := mul_pos hx (lt_of_not_ge d)
  have he := firstValue x h a b c p q r
  rw [hz,mul_zero,add_zero] at he
  have hb : c ≤ b := by rcases hbc with e|e <;> linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hp0 : 0 ≤ p := by rcases hp with e|e|e <;> linarith
  have hh0 : 0 ≤ h := by rcases hh with e|e <;> linarith
  have hw : 0 ≤ x*(c^2*b+p*q*(b-c)+c*x*h) := by
    have := sub_nonneg.mpr hb
    positivity
  have m : 0 < x*(a-b)-q*r := by
    apply pos_of_mul_pos_right _ (mul_nonneg hc0.le hp0)
    linarith only [hd,he,hw]
  have hp1 : 1 ≤ p := by
    rcases hp with e|e|e
    · have pos : 0 < c*p*(x*(a-b)-q*r) := by linarith only [hd,he,hw]
      rw [e,mul_zero,zero_mul] at pos
      exact (lt_irrefl _ pos).elim
    · exact e.ge
    · linarith
  have ab : b+1 ≤ a := by
    rcases hab with e|e
    · rw [e,sub_self,mul_zero] at m
      linarith only [m,mul_nonneg hq hr]
    · exact e
  have mu : x*(a-c)-q*r ≤ x := by
    linarith only [move hp1 ab,mul_nonneg hq (sub_nonneg.mpr hp1)]
  have bc : b = c := by
    rcases hbc with e|e
    · exact e
    · linarith only [mu,m,mul_le_mul_of_nonneg_left e hx.le]
  subst b
  have limit : c^2+x*h < p := by
    apply lt_of_mul_lt_mul_left _ hx.le
    have z : 0 < p*(x*(a-c)-q*r)-x*(c^2+x*h) := by
      apply pos_of_mul_pos_right _ hc0.le
      linarith only [he,hd]
    linarith only [z,mul_le_mul_of_nonneg_left mu hp0]
  have h0 : h = 0 := by
    rcases hh with e|e
    · exact e
    · linarith only [limit,hs,hc,e,mul_le_mul_of_nonneg_left e hx.le,sq_nonneg c]
  subst h
  have hp2 : 2 ≤ p := by
    have s : 1 ≤ c^2 := by nlinarith only [hc]
    rcases hp with e|e|e
    · linarith only [e,s,limit]
    · linarith only [e,s,limit]
    · exact e
  refine ⟨rfl,rfl,ab,hp2,?_⟩
  by_cases small : x-p ≤ c*p+c*(c+1)^2
  · exact Or.inl (lowerLoad hx hc0.le hz m.le mu small)
  · right
    apply raiseLoad hc hp2 (lt_of_not_ge small)
    apply le_of_mul_le_mul_left _ hx
    rw [zero_add,zero_add] at he
    linarith only [he,mul_le_mul_of_nonneg_left mu (mul_nonneg hc0.le hp0),
      show 0 ≤ x*c^3 by positivity]

end
end ColoringTri

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace ColoringTri
noncomputable section

def fits (s t u h a b c p q r : ℕ) : Prop :=
  s = p+h+b+c ∧ t = q+h+a+c ∧ u = r+h+a+b

def val (h a b c p q r : ℕ) (z : ℝ) : ℝ :=
  (1-p*z)*(1-q*z)*(1-r*z) - z*(h+a*(1-p*z)+b*(1-q*z)+c*(1-r*z))

lemma scale (h a b c p q r : ℕ) {x : ℝ} (hx : 0 < x) :
    F x h a b c p q r = x^3 * val h a b c p q r x⁻¹ := by
  unfold F val
  field_simp
  ring

def below (s t u : ℕ) (z : ℝ) : Prop :=
  0 ≤ z ∧ ∃ h a b c p q r : ℕ, fits s t u h a b c p q r ∧ val h a b c p q r z ≤ 0

def floorAt (s t u : ℕ) (x : ℝ) : Prop :=
  ∀ h a b c p q r : ℕ, fits s t u h a b c p q r → 0 ≤ F x h a b c p q r

lemma closed (s t u : ℕ) : IsClosed {z | below s t u z} := by
  let n := s+t+u+1
  let S (v : Fin 7 → Fin n) := {z : ℝ | 0 ≤ z ∧
    fits s t u (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ∧
    val (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) z ≤ 0}
  have eq : {z | below s t u z} = ⋃ v, S v := by
    ext z
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨hz,h,a,b,c,p,q,r,fit,hv⟩
      unfold fits at fit
      exact ⟨![⟨h,by unfold n; omega⟩,⟨a,by unfold n; omega⟩,⟨b,by unfold n; omega⟩,
        ⟨c,by unfold n; omega⟩,⟨p,by unfold n; omega⟩,⟨q,by unfold n; omega⟩,
        ⟨r,by unfold n; omega⟩], hz,fit,hv⟩
    · rintro ⟨v,hz,hf,hv⟩
      exact ⟨hz,_,_,_,_,_,_,_,hf,hv⟩
  rw [eq]
  apply isClosed_iUnion_of_finite
  intro v
  by_cases ok : fits s t u (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  · simp only [S, ok, true_and]
    rw [Set.ofPred_and]
    exact (isClosed_le continuous_const continuous_id).inter
      (isClosed_le (by unfold val; fun_prop) continuous_const)
  simp [S,ok]
end
end ColoringTri

open ColoringTri in
theorem coloring_profile_triple_barrier (s t u : ℕ)
    (hs : 2 ≤ s) (ht : 2 ≤ t) (hu : 2 ≤ u) :
    ∃ x : ℝ, 0 < x ∧ (s:ℝ) ≤ x ∧ (t:ℝ) ≤ x ∧ (u:ℝ) ≤ x ∧
      floorAt s t u x ∧
      (∃ h a b c p q r : ℕ, fits s t u h a b c p q r ∧ F x h a b c p q r = 0) ∧
      ∀ z : ℝ, below s t u z → x⁻¹ ≤ z := by
  let S := {z : ℝ | below s t u z}
  have lb : (0:ℝ) ∈ lowerBounds S := fun _ h => h.1
  have ws : 0 < (s:ℝ) := by positivity
  have wt : 0 < (t:ℝ) := by positivity
  have wu : 0 < (u:ℝ) := by positivity
  have priv (z : ℝ) (hz : 0 ≤ z) (e : (1-s*z)*(1-t*z)*(1-u*z) = 0) : z ∈ S :=
    ⟨hz,0,0,0,0,s,t,u,by simp [fits], by simp [val,e]⟩
  have one := priv (s:ℝ)⁻¹ (by positivity) (by simp [ws.ne'])
  have two := priv (t:ℝ)⁻¹ (by positivity) (by simp [wt.ne'])
  have three := priv (u:ℝ)⁻¹ (by positivity) (by simp [wu.ne'])
  let z := sInf S
  have least : IsLeast S z :=
    ⟨(closed s t u).csInf_mem ⟨_,one⟩ ⟨0,lb⟩, fun _ h => csInf_le ⟨0,lb⟩ h⟩
  obtain ⟨hz,h,a,b,c,p,q,r,fit,hv⟩ := least.1
  have pos : 0 < z := hz.lt_of_ne (by intro e; rw [← e] at hv; norm_num [val] at hv)
  have lo (h a b c p q r : ℕ) (fit : fits s t u h a b c p q r) :
      0 ≤ val h a b c p q r z := by
    by_contra! neg
    have co : Continuous (val h a b c p q r) := by unfold val; fun_prop
    obtain ⟨v,mem,eq⟩ := intermediate_value_Icc' pos.le co.continuousOn
      (show (0:ℝ) ∈ Set.Icc (val h a b c p q r z) (val h a b c p q r 0)
        from ⟨neg.le,by simp [val]⟩)
    have e := le_antisymm mem.2 (least.2 (show v ∈ S from ⟨mem.1,h,a,b,c,p,q,r,fit,eq.le⟩))
    rw [e] at eq
    exact neg.ne eq
  have hi : 0 < z⁻¹ := inv_pos.mpr pos
  have low : floorAt s t u z⁻¹ := by
    intro h a b c p q r ok
    rw [scale _ _ _ _ _ _ _ hi,inv_inv]
    exact mul_nonneg (by positivity) (lo _ _ _ _ _ _ _ ok)
  refine ⟨z⁻¹,hi,?_,?_,?_,low,⟨h,a,b,c,p,q,r,fit,?_⟩,?_⟩
  · simpa using (one_div_le_one_div_of_le pos (least.2 one))
  · simpa using (one_div_le_one_div_of_le pos (least.2 two))
  · simpa using (one_div_le_one_div_of_le pos (least.2 three))
  · rw [scale _ _ _ _ _ _ _ hi, inv_inv,le_antisymm hv (lo _ _ _ _ _ _ _ fit),mul_zero]
  intro v hv
  rw [inv_inv]
  exact least.2 hv

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace ColoringTri
noncomputable section
set_option maxHeartbeats 800000

def nest (s t u : ℕ) (x : ℝ) : Prop :=
  ∃ i k : ℕ, i ≤ k ∧ i < s ∧ k < t ∧ k < u ∧ G x s t u i k ≤ 0

def win (s t u : ℕ) (x : ℝ) : Prop :=
  nest s t u x ∨ nest t s u x ∨ nest u s t x

variable {s t u h a b c p q r i k : ℕ} {x : ℝ}

lemma nest.flip (H : nest s t u x) : nest s u t x := by
  obtain ⟨i,k,d,e,f,g,h⟩ := H
  exact ⟨i,k,d,e,g,f,by simpa only [G,mul_comm (x-u+k) (x-t+k)] using h⟩

lemma win.swap (H : win s t u x) : win t s u x := by
  rcases H with h|h|h
  · exact .inr (.inl h)
  · exact .inl h
  exact .inr (.inr h.flip)

lemma win.flip (H : win s t u x) : win s u t x := by
  rcases H with h|h|h
  · exact .inl h.flip
  · exact .inr (.inr h)
  exact .inr (.inl h)

lemma dropMiddle (hx : 0 < x) (ht : 2 ≤ t) (ls : (s:ℝ) < x) (lt : (t:ℝ) < x)
    (lu : (u:ℝ) < x) (hi : i ≤ s) (hiu : i ≤ u)
    (e : G x s t u i t ≤ 0) : nest t s u x := by
  have f : (x-s+i)*(x-u+i)-x*i ≤ 0 := by
    apply le_of_mul_le_mul_left _ hx
    unfold G at e
    linarith only [e]
  have j : i < s := hi.lt_of_ne (by
    intro h
    rw [h] at f
    nlinarith only [f, mul_pos hx (sub_pos.mpr lu)])
  have l : i < u := hiu.lt_of_ne (by
    intro h
    rw [h] at f
    nlinarith only [f, mul_pos hx (sub_pos.mpr ls)])
  refine ⟨0,i,by omega,by omega,j,l,?_⟩
  simpa only [G,Nat.cast_zero,mul_zero,zero_mul,add_zero,sub_zero] using
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr lt.le) f

lemma proper (hx : 0 < x) (hs : 2 ≤ s) (ht : 2 ≤ t) (hu : 2 ≤ u)
    (ls : (s:ℝ) ≤ x) (lt : (t:ℝ) ≤ x) (lu : (u:ℝ) ≤ x)
    (hik : i ≤ k) (hi : i ≤ s) (hk : k ≤ t) (hl : k ≤ u)
    (e : G x s t u i k ≤ 0) : win s t u x := by
  by_cases eq : (s:ℝ) = x ∨ (t:ℝ) = x ∨ (u:ℝ) = x
  · refine Or.inl ⟨0,0,by omega,by omega,by omega,by omega,?_⟩
    rcases eq with e|e|e <;> simp [G,e]
  push Not at eq
  obtain ⟨ne,nt,nu⟩ := eq
  rcases hk.eq_or_lt with rfl|kt
  · exact .inr (.inl (dropMiddle hx ht (ls.lt_of_ne ne) (lt.lt_of_ne nt)
      (lu.lt_of_ne nu) hi (hik.trans hl) e))
  rcases hl.eq_or_lt with rfl|ku
  · have v : G x s k t i k ≤ 0 := by unfold G at *; linarith only [e]
    exact .inr (.inr (dropMiddle hx hu (ls.lt_of_ne ne) (lu.lt_of_ne nu)
      (lt.lt_of_ne nt) hi (hik.trans hk) v))
  left
  rcases hi.eq_or_lt with rfl|small
  · refine ⟨0,k,by omega,by omega,kt,ku,?_⟩
    have f : (x-t+k)*(x-u+k)-x*k ≤ 0 := by
      apply le_of_mul_le_mul_left _ hx
      unfold G at e
      linarith only [e]
    simpa only [G,Nat.cast_zero,mul_zero,zero_mul,add_zero,sub_zero] using
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ls) f
  exact ⟨i,k,hik,small,kt,ku,e⟩

structure Peak (s t u h a b c p q r : ℕ) (x : ℝ) : Prop where
  hs : 2 ≤ s
  ht : 2 ≤ t
  hu : 2 ≤ u
  hx : 0 < x
  ls : (s:ℝ) ≤ x
  lt : (t:ℝ) ≤ x
  lu : (u:ℝ) ≤ x
  low : floorAt s t u x
  fit : fits s t u h a b c p q r
  eq : F x h a b c p q r = 0

lemma Peak.swap (w : Peak s t u h a b c p q r x) :
    Peak t s u h b a c q p r x := by
  refine ⟨w.ht,w.hs,w.hu,w.hx,w.lt,w.ls,w.lu,?_,?_,?_⟩
  · intro h a b c p q r ok
    have z := w.low h b a c q p r (by unfold fits at *; omega)
    unfold F at *
    linarith only [z]
  · have := w.fit
    unfold fits at *
    omega
  have := w.eq
  unfold F at *
  linarith only [this]

lemma Peak.flip (w : Peak s t u h a b c p q r x) :
    Peak s u t h a c b p r q x := by
  refine ⟨w.hs,w.hu,w.ht,w.hx,w.ls,w.lu,w.lt,?_,?_,?_⟩
  · intro h a b c p q r ok
    have z := w.low h a c b p r q (by unfold fits at *; omega)
    unfold F at *
    linarith only [z]
  · have := w.fit
    unfold fits at *
    omega
  have := w.eq
  unfold F at *
  linarith only [this]

lemma Peak.reduce (w : Peak s t u h a b c p q r x) (ba : b ≤ a) (cb : c ≤ b) :
    win s t u x := by
  obtain ⟨hs,ht,hu,hx,ls,lt,lu,low,⟨rfl,rfl,rfl⟩,eq⟩ := w
  have goal : G x (p+h+b+c) (q+h+a+c) (r+h+a+b) (h+b) (h+a) ≤ 0 ∨
      (h=0 ∧ b=c ∧ c+1 ≤ a ∧ 2 ≤ p ∧
        (G x (p+h+b+c) (q+h+a+c) (r+h+a+b) c ((a:ℝ)-1) ≤ 0 ∨
         G x (p+h+b+c) (q+h+a+c) (r+h+a+b) (c+1) a ≤ 0)) := by
    by_cases z : c = 0
    · left
      apply le_of_mul_le_mul_left _ hx
      rw [firstValue,eq,z]
      simp
      positivity
    have move : 1 ≤ (p:ℝ) → (b:ℝ)+1 ≤ a → 0 ≤ x*(1-a+c)+(q:ℝ)*(r-p+1) := by
      intro hp hba
      have hp' : 1 ≤ p := by exact_mod_cast hp
      have hba' : b+1 ≤ a := by exact_mod_cast hba
      have m := low h (a-1) b (c+1) (p-1) q (r+1) (by unfold fits; omega)
      rw [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub hp'] at m
      push_cast at m
      unfold F at m eq
      linarith only [m,eq]
    have H : h = 0 ∨ 1 ≤ h := by omega
    have A : a = b ∨ b+1 ≤ a := by omega
    have B : b = c ∨ c+1 ≤ b := by omega
    have P : p = 0 ∨ p = 1 ∨ 2 ≤ p := by omega
    have e := triangle hx (h:=h) (a:=a) (b:=b) (c:=c) (p:=p) (q:=q) (r:=r)
      (by exact_mod_cast H) (by exact_mod_cast A) (by exact_mod_cast B)
      (by exact_mod_cast (show 1 ≤ c by omega)) (by exact_mod_cast P)
      (by positivity) (by positivity) (by simpa using ls) eq move
    dsimp only at e
    exact_mod_cast e
  rcases goal with main|⟨hh,bc,ca,pp,left|right⟩
  · apply proper hx hs ht hu ls lt lu (i:=h+b) (k:=h+a) (by omega) (by omega) (by omega) (by omega)
    push_cast
    exact main
  · apply proper hx hs ht hu ls lt lu (i:=c) (k:=a-1) (by omega) (by omega) (by omega) (by omega)
    rw [Nat.cast_sub (show 1 ≤ a by omega)]
    push_cast
    exact left
  apply proper hx hs ht hu ls lt lu (i:=c+1) (k:=a) (by omega) (by omega) (by omega) (by omega)
  push_cast
  exact right

lemma Peak.solve (w : Peak s t u h a b c p q r x) : win s t u x := by
  rcases le_total b a with ba|ab
  · rcases le_total c b with cb|bc
    · exact w.reduce ba cb
    rcases le_total c a with ca|ac
    · exact (w.flip.reduce ca bc).flip
    exact (w.flip.swap.reduce ac ba).swap.flip
  rcases le_total c a with ca|ac
  · exact (w.swap.reduce ab ca).swap
  rcases le_total c b with cb|bc
  · exact (w.swap.flip.reduce cb ac).flip.swap
  exact (w.swap.flip.swap.reduce bc ab).swap.flip.swap

end
end ColoringTri

open ColoringTri in
theorem coloring_profile_triple_scalar (s t u : ℕ) (hs : 2 ≤ s) (ht : 2 ≤ t) (hu : 2 ≤ u) :
    ∃ x : ℝ, 0 < x ∧ win s t u x ∧ ∀ z, below s t u z → x⁻¹ ≤ z := by
  obtain ⟨x,hx,ls,lt,lu,low,⟨h,a,b,c,p,q,r,fit,eq⟩,base⟩ :=
    coloring_profile_triple_barrier s t u hs ht hu
  have w : Peak s t u h a b c p q r x := ⟨hs,ht,hu,hx,ls,lt,lu,low,fit,eq⟩
  exact ⟨x,hx,w.solve,base⟩
