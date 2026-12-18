import AFTD.Prelude
import AFTD.Kb.Tcs.LuPowerSplitPair
import AFTD.Kb.Tcs.LuSplitReversal
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.M

/-!
# lu_power_split_sixteen

Topic: graphs   Node: d0fca081de54

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. The simultaneous split test behind monomial inflation. Experiments 65053, 66059, 66093 and 66096.

Let F be a finite field of odd order at least five. For every positive m, suppose every size h+1 with 0≤h<16m admits a polynomial with constant coefficient one passing all splits at both X^(h+1) and X^h. Then size 16m+1 also admits such a polynomial. This is the remaining induction step after the binary restarts of lu_power_split_pair. For h not divisible by 16 there are at most three terminal zero digits after a binary one.
-/

set_option maxHeartbeats 2600000
set_option maxRecDepth 4000

namespace LUSparse
open Polynomial LUNil
variable {F : Type} [Field F]

lemma one {P : F[X]} (h : P.coeff 0 ≠ 0) : good 1 P := by
  have d : (X:F[X])^1 ∣ P * 1 - C (P.coeff 0) := by
    simp [X_dvd_iff]
  have a := (lu_split_reversal h d (r:=0) (s:=0) (by simp) (by simp) (by simp)).mpr
    ⟨zero_split _ _ (pow_ne_zero _ X_ne_zero),zero_split _ _ (pow_ne_zero _ X_ne_zero)⟩
  rw [natDegree_X_pow] at a
  exact ⟨a,zero_split _ _ (pow_ne_zero _ X_ne_zero)⟩

lemma jump {x y : ℕ} (lt : y < x) (le : y ≤ x-y)
    {P : F[X]} {a b : F} (ha : a ≠ 0) (gap : X^y ∣ P-C b) (g : good x P)
    (k : y ≠ 0 → good x (P-X^(x-y)*C (b^2/a))) :
    good (2*x-y) (C a+X^(x-y)*P) := by
  by_cases hy : y=0
  · rw [hy,Nat.sub_zero,Nat.sub_zero,two_mul]
    exact LUNil.even (by omega) g ha
  let T := P-X^(x-y)*C (b^2/a)
  have d : X^y ∣ P*T-C (b^2) := by
    have t : X^y ∣ T-C b := by
      unfold T
      rw [sub_right_comm]
      exact dvd_sub gap (dvd_mul_of_dvd_left (pow_dvd_pow X le) _)
    convert dvd_add (dvd_mul_of_dvd_right t P) (dvd_mul_of_dvd_left gap (C b)) using 1
    rw [map_pow]
    ring
  apply halves (T:=C (-a)+X^(x-y)*T) (by omega) (neg_ne_zero.mpr (mul_ne_zero ha ha))
  · have e : C a * C (b^2/a) = C (b^2) := by rw [←map_mul,mul_div_cancel₀ _ ha]
    rw [show 2*x-y=(x-y)+(x-y)+y by omega,pow_add,pow_add]
    convert mul_dvd_mul_left (X^(x-y)*X^(x-y)) d using 1
    rw [map_neg,map_neg,map_mul,←e]
    unfold T
    ring
  · exact lift_prefix _ x (by omega) (by omega) (by omega) (by omega) (by omega) g _
  exact lift_prefix _ x (by omega) (by omega) (by omega) (by omega) (by omega) (k hy) _

section Midpoint
variable [DecidableEq F]

def Rich (F : Type) [Field F] : Prop :=
  (2 : F) ≠ 0 ∧ Set.InjOn (fun n : ℕ => (n:F)) (↑(Finset.range 5) : Set ℕ)

lemma midpoint (h : Rich F) {s : Finset F} (hs : 2 ≤ s.card) (u : s.card ≤ 4) :
    ∃ a ∈ s, ∃ b ∈ s, (a+b)/2 ∉ s := by
  by_contra! closed
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  have advance (v : F) (hv : v ∈ s) : v+(b-a) ∈ s := by
    have hsurj : Set.SurjOn (fun w : F => (w+a)/2) (↑s) (↑s) := by
      apply Finset.surjOn_of_injOn_of_card_le
      · exact fun x hx => closed x hx a ha
      · intro x hx y hy e
        exact add_right_cancel ((div_left_inj' h.1).mp e)
      · exact le_rfl
    obtain ⟨w,hw,ew⟩ := hsurj (show (v+b)/2 ∈ (↑s : Set F) from closed v hv b hb)
    have e : w+a=v+b := (div_left_inj' h.1).mp ew
    rwa [show v+(b-a)=w by linear_combination -e]
  let f : ℕ → F := fun i => a+i*(b-a)
  have all (i : ℕ) : f i ∈ s := by
    induction i with
    | zero => simpa [f] using ha
    | succ i ih =>
      rw [show f (i+1) = f i+(b-a) by unfold f;push_cast;ring]
      exact advance _ ih
  have inj : Set.InjOn f (↑(Finset.range 5) : Set ℕ) := by
    intro i hi j hj e
    exact h.2 hi hj (mul_right_cancel₀ (sub_ne_zero.mpr ne.symm) (add_left_cancel e))
  have c := Finset.card_le_card (show (Finset.range 5).image f ⊆ s by
    intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    exact all _)
  rw [Finset.card_image_of_injOn inj, Finset.card_range] at c
  omega

def sndSq (t : F) (s : Finset F) := s.image (fun x => (t-x)^2)

lemma pick (h : Rich F) (s : Finset F) (hz : 0 ∈ s) (u : s.card ≤ 4) :
    ∃ t : F, t ∉ s ∧ (s.card=1 → t=1) ∧ (sndSq t s).card ≤ max 1 (s.card-1) := by
  by_cases l : s.card ≤ 1
  · have e : s={0} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hz)
      (by simpa using l)).symm
    subst s
    exact ⟨1, by simp [sndSq]⟩
  obtain ⟨a,ha,b,hb,m⟩ := midpoint h (by omega) u
  let t := (a+b)/2
  have lt : (sndSq t s).card < s.card := by
    refine lt_of_le_of_ne Finset.card_image_le ?_
    intro e
    have eq := Finset.card_image_iff.mp e ha hb (by
      have d : t-a=-(t-b) := by
        unfold t
        field_simp [h.1]
        <;> ring
      rw [d,neg_sq])
    apply m
    rwa [eq,←two_mul,mul_div_cancel_left₀ _ h.1]
  exact ⟨t,m, by omega,by omega⟩
end Midpoint

end LUSparse

namespace LUSparse
open Polynomial LUNil
structure Budget where
  cap : ℕ
  plain : Bool
  deriving DecidableEq, Repr

def fresh : Budget := ⟨1,true⟩

def charge (w x z : Budget) : Budget :=
  if x.cap = 1 ∧ z.cap = 1 ∧ w.plain=true then ⟨w.cap+1,true⟩ else
    ⟨w.cap+w.cap*(max 1 (x.cap-1)*z.cap), false⟩

def bump (B : ℕ → Budget) (x y z : ℕ) (i : ℕ) :=
  if i=y ∧ 0 < i then charge (B i) (B x) (B z) else B i

inductive Chain : ℕ → ℕ → (ℕ → Budget) → Prop
  | base {B : ℕ → Budget} (h : (B 1).cap ≤ 4) : Chain 1 0 B
  | step {B : ℕ → Budget} {g z x y : ℕ}
      (e : z+y=2*x) (p : y < x) (l : y ≤ x-y) (r : g ≤ x-y)
      (a : (B z).cap ≤ 4) (b : (B x).cap ≤ 4)
      (v : ∀ i, x < i → i < z → B i = fresh)
      (rest : Chain x y (bump B x y z)) : Chain z g B

section Sets
variable {F : Type} [Field F] [DecidableEq F]

def fits (b : Budget) (s : Finset F) : Prop :=
  0 ∈ s ∧ s.card ≤ b.cap ∧
  (b.plain=true → ∀ a ∈ s, ∃ i : ℕ, i < b.cap ∧ (i:F)=a)

def Chosen (s : Finset F) (t : F) := t ∉ s ∧ (s.card=1 → t=1) ∧
    (sndSq t s).card ≤ max 1 (s.card-1)

lemma small {s : Finset F} {b : Budget} (h : fits b s) (u : b.cap=1) : s={0} := by
  exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h.1)
    (by simpa [u] using h.2.1)).symm

def shifts (s t : Finset F) (a b : F) :=
  Finset.image₂ (fun x y => x/(a-y)) (sndSq b s) t

lemma shift_mem {s t : Finset F} {a b d e : F} (hd : d ∈ s) (he : e ∈ t) :
    (b-d)^2/(a-e) ∈ shifts s t a b :=
  Finset.mem_image₂.mpr ⟨_,Finset.mem_image.mpr ⟨_,hd,rfl⟩,_,he,rfl⟩

def added (u v : Finset F) := u ∪ Finset.image₂ (·+·) u v

lemma fit_added {w x z : Budget} {u s t : Finset F} {a b : F}
    (hu : fits w u) (hs : fits x s) (ht : fits z t)
    (ha : Chosen t a) (hb : Chosen s b) :
    fits (charge w x z) (added u (shifts s t a b)) := by
  refine ⟨Finset.mem_union_left _ hu.1,?_⟩
  rw [charge]
  split
  · rename_i eq
    rcases eq with ⟨hx,hz,hw⟩
    have e : shifts s t a b = {1} := by
      have i := small hs hx
      have j := small ht hz
      have A := ha.2.1 (by simp [j])
      have B := hb.2.1 (by simp [i])
      simp [i,j,A,B,shifts,sndSq]
    rw [e]
    have inc : ∀ a ∈ added u ({1} : Finset F), ∃ i : ℕ, i < w.cap+1 ∧ (i:F)=a := by
      intro a h
      rcases Finset.mem_union.mp h with h|h
      · obtain ⟨j,hj,rfl⟩ := hu.2.2 hw a h
        exact ⟨j,by omega,rfl⟩
      obtain ⟨d,hd,c,hc,rfl⟩ := Finset.mem_image₂.mp h
      obtain ⟨j,hj,rfl⟩ := hu.2.2 hw d hd
      exact ⟨j+1,by omega,by simp [Finset.mem_singleton.mp hc]⟩
    refine ⟨?_,fun _ => inc⟩
    have sub : added u ({1} : Finset F) ⊆ (Finset.range (w.cap+1)).image (fun i : ℕ => (i:F)) := by
      intro v hv
      obtain ⟨j,hj,rfl⟩ := inc v hv
      exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp))
  · refine ⟨?_,by simp⟩
    apply (Finset.card_union_le _ _).trans
    apply Nat.add_le_add hu.2.1
    apply (Finset.card_image₂_le _ _ _).trans
    apply Nat.mul_le_mul hu.2.1
    apply (Finset.card_image₂_le _ _ _).trans
    exact Nat.mul_le_mul (hb.2.2.trans (by have := hs.2.1;omega)) ht.2.1

def alter (E : ℕ → Finset F) (y : ℕ) (S : Finset F) (i : ℕ) :=
  if i=y ∧ 0 < i then added (E i) S else E i

def matchesAt (n : ℕ) (E : ℕ → Finset F) (D : F[X]) :=
  ∀ i, 0 < i → i ≤ n → D.coeff (n-i) ∈ E i

lemma chain_good {n g : ℕ} {B : ℕ → Budget} (chain : Chain n g B) (h : Rich F)
    (E : ℕ → Finset F) (ok : ∀ i, 0 < i → i ≤ n → fits (B i) (E i))
    (t : F) (goodt : Chosen (E n) t) :
    ∃ P : F[X], ∀ D : F[X], matchesAt n E D →
      good n (P-D) ∧ P.coeff 0 = t ∧ X^g ∣ P-D-C (t-D.coeff 0) := by
  induction chain generalizing E t with
  | base =>
    refine ⟨C t,fun D d => ⟨one ?_,by simp,by simp⟩⟩
    rw [coeff_sub,coeff_C_zero]
    exact sub_ne_zero.mpr (fun eq => goodt.1 (eq.symm ▸ d 1 Nat.zero_lt_one le_rfl))
  | @step B g z x y e p l r a b v rest ih =>
    have xz : x < z := by omega
    obtain ⟨u,hu⟩ := pick h (E x) (ok x (by omega) (by omega)).1
      ((ok x (by omega) (by omega)).2.1.trans b)
    let S := shifts (E x) (E z) t u
    let E' := alter E y S
    have newok : ∀ i, 0 < i → i ≤ x → fits (bump B x y z i) (E' i) := by
      intro i hi le
      unfold E' alter bump
      split
      · exact fit_added (ok i hi (by omega)) (ok x (by omega) (by omega))
          (ok z (by omega) le_rfl) goodt hu
      · exact ok i hi (by omega)
    have top : E' x=E x := by simp [E',alter,show x≠y by omega]
    obtain ⟨P,IH⟩ := ih E' newok u (by rw [top];exact hu)
    let j := x-y
    refine ⟨C t+X^j*P,fun D d => ?_⟩
    have dz : D.coeff 0 ∈ E z := by simpa using d z (by omega) le_rfl
    have non : t-D.coeff 0 ≠ 0 := sub_ne_zero.mpr (fun et => goodt.1 (et.symm ▸ dz))
    have dv : X^j ∣ D-C (D.coeff 0) := by
      rw [X_pow_dvd_iff]
      intro i hi
      rw [coeff_sub,coeff_C]
      split
      · subst i;simp
      · rename_i ne
        have w := d (z-i) (by omega) (by omega)
        have b1 : (B (z-i)).cap=1 := by rw [v (z-i) (by omega) (by omega)];rfl
        rw [show z-(z-i)=i by omega,small (ok (z-i) (by omega) (by omega)) b1,
          Finset.mem_singleton] at w
        simp [w]
    obtain ⟨A,hA⟩ := dv
    have DA : D = C (D.coeff 0)+X^j*A := by rw [←hA];ring
    have ma : matchesAt x E A := by
      intro i hp hix
      have w := d i hp (by omega)
      rw [DA,coeff_add,coeff_C,if_neg (by omega),zero_add,
        show z-i=(x-i)+j by omega,coeff_X_pow_mul] at w
      exact w
    have keep (i) : E i ⊆ E' i := by
      unfold E' alter
      split
      · exact Finset.subset_union_left
      · exact Finset.Subset.refl _
    obtain ⟨gp,_,low⟩ := IH A (fun i hi hx => keep i (ma i hi hx))
    rw [show C t + X^j*P-D = C (t-D.coeff 0)+X^j*(P-A) by
      rw [map_sub,mul_sub,←hA];ring]
    constructor
    · rw [show z=2*x-y by omega]
      apply jump p l non low gp
      intro hy
      let c := (u-A.coeff 0)^2/(t-D.coeff 0)
      have cs : c ∈ S := shift_mem (by simpa using ma x (by omega) le_rfl) dz
      rw [show P-A-X^(x-y)*C ((u-A.coeff 0)^2/(t-D.coeff 0)) = P-(A+X^(x-y)*C c) by unfold c;ring]
      refine (IH _ ?_).1
      intro i hip hx
      rw [coeff_add,coeff_mul_C,coeff_X_pow]
      by_cases eq : i=y
      · subst i
        simp only [if_true,↓reduceIte,one_mul]
        unfold E' alter
        rw [if_pos ⟨rfl,by omega⟩]
        exact Finset.mem_union_right _ (Finset.mem_image₂.mpr ⟨_,ma _ hip hx,_,cs,rfl⟩)
      · rw [if_neg (by omega),zero_mul,add_zero]
        exact keep i (ma i hip hx)
    refine ⟨by rw [coeff_add,coeff_C_zero,coeff_X_pow_mul',if_neg (by omega),add_zero],?_⟩
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (pow_dvd_pow X r) _

end Sets
end LUSparse

namespace LUSparse

abbrev Sheet := ℕ → Budget
def blank : Sheet := fun _ => fresh
def ask (y : ℕ) (B : Sheet) : Sheet := fun i =>
  if i=y ∧ 0 < i then charge (B i) fresh fresh else B i

def Free (B : Sheet) (x : ℕ) := ∀ i, x ≤ i → B i=fresh

lemma askZero (B : Sheet) : ask 0 B=B := by
  funext i
  simp [ask,show ¬ (i=0 ∧ 0 < i) by omega]

lemma Free.askLt {x y : ℕ} {B : Sheet} (f : Free B x) (lt : y < x) :
    Free (ask y B) x := by
  intro i hi
  rw [ask,if_neg (by omega),f _ hi]

lemma Chain.pos {g n : ℕ} {B : Sheet} (h : Chain n g B) : 0 < n := by
  cases h <;> omega

lemma Chain.weaken {g n j : ℕ} {B : Sheet} (h : Chain n g B) (le : j ≤ g) : Chain n j B := by
  cases h with
  | base a => rw [show j=0 by omega];exact .base a
  | step e p l r a b v rest => exact .step e p l (le.trans r) a b v rest

lemma pop {B : Sheet} {x y z g j : ℕ} (e : z+y=2*x) (lt : y < x) (half : y ≤ x-y)
    (r : g ≤ x-y) (l : y ≤ j) (f : Free B x)
    (c : Chain x j (ask y B)) : Chain z g B := by
  refine .step e lt half r ?_ ?_ (fun i hi _ => f i hi.le) ?_
  · rw [f _ (by omega)];decide
  · rw [f _ le_rfl];decide
  have be : bump B x y z=ask y B := by
    funext i
    unfold bump ask
    rw [f x le_rfl,f z (by omega)]
  rw [be]
  exact c.weaken l

def Body (u a b : ℕ) (B : Sheet) := Chain u 0 (ask a (ask b B))

def Shell (n : ℕ) := ∃ x a b, a < x ∧ b < x ∧ n+2*a+b=8*x ∧ Body x a b blank

lemma bridge {B : Sheet} {x t a b w n : ℕ} (eq : n+4*t+2*a+b=8*x)
    (half : w+w ≤ x) (ta : t ≤ w) (la : a+t ≤ x) (lb : b+t ≤ x) (ha : a < x) (hb : b < x)
    (free : Free B x) (c : Chain x w (ask t (ask a (ask b B)))) :
    Chain n w B := by
  have c1 : Chain (2*x-t) (x-t) (ask a (ask b B)) :=
    pop (x:=x) (y:=t) (by omega) (by omega) (by omega) (by omega) ta
      ((free.askLt hb).askLt ha) c
  have c2 : Chain (4*x-2*t-a) (2*x-t-a) (ask b B) :=
    pop (x:=2*x-t) (y:=a) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun i hi => free.askLt hb i (by omega)) c1
  exact pop (x:=4*x-2*t-a) (y:=b) (by omega) (by omega) (by omega) (by omega)
    (by omega) (fun i hi => free i (by omega)) c2

lemma Shell.toChain {n : ℕ} (h : Shell n) : Chain n 0 blank := by
  obtain ⟨x,a,b,ha,hb,e,k⟩ := h
  exact bridge (x:=x) (t:=0) (by omega) (by omega) le_rfl (by omega) (by omega) ha hb
    (fun _ _ => rfl) (by rw [askZero];exact k)

def Prefix (M : ℕ) (A : Sheet) :=
  ∀ B : Sheet, (B M).cap ≤ 4 → (∀ i, 0 < i → i < M → B i=A i) → Chain M (M/2) B

def Aligned (M n : ℕ) (A B : Sheet) :=
  Prefix M A ∧ (∀ i, 0 < i → i ≤ n → A (i*M)=B i) ∧
    ∀ i, M < i → i ≤ n*M → ¬M∣i → A i=fresh

lemma Chain.scale {n g : ℕ} {B : Sheet} (c : Chain n g B) {M : ℕ} (hm : 0 < M)
    (A : Sheet) (h : Aligned M n A B) :
    Chain (n*M) (max (M/2) (g*M)) A := by
  induction c generalizing A with
  | base a =>
    have w := h.2.1 1 Nat.zero_lt_one le_rfl
    rw [one_mul] at w
    rw [one_mul,zero_mul,max_eq_left (Nat.zero_le _)]
    exact h.1 _ (w.symm ▸ a) (fun _ _ _ => rfl)
  | @step B g z x y e p l r a b v rest ih =>
    have xz : x < z := by omega
    have e' : z*M+y*M=2*(x*M) := by rw [←Nat.add_mul,e,Nat.mul_assoc]
    have p' := Nat.mul_lt_mul_of_pos_right p hm
    have xm := Nat.le_mul_of_pos_left M (show 0 < x by omega)
    have zm := Nat.mul_lt_mul_of_pos_right xz hm
    have d : (x-y)*M=x*M-y*M := Nat.sub_mul x y M
    have m : M ≤ x*M-y*M := by rw [←d];exact Nat.le_mul_of_pos_left _ (by omega)
    have ax := h.2.1 x (by omega) (by omega)
    have az := h.2.1 z (by omega) le_rfl
    refine .step e' p' (by rw [←d];exact Nat.mul_le_mul_right M l) (max_le (by omega)
      (by rw [←d];exact Nat.mul_le_mul_right M r)) (by rwa [az]) (by rwa [ax]) ?_ ?_
    · intro i hi hj
      by_cases dv : M∣i
      · obtain ⟨k,rfl⟩ := dv
        rw [Nat.mul_comm M k] at *
        have lo : x < k := Nat.lt_of_mul_lt_mul_right hi
        have up : k < z := Nat.lt_of_mul_lt_mul_right hj
        rw [h.2.1 k (by omega) up.le,v k lo up]
      exact h.2.2 _ (by omega) hj.le dv
    apply Chain.weaken (ih (bump A (x*M) (y*M) (z*M)) ?_) (le_max_right _ _)
    constructor
    · intro D top low
      apply h.1 D top
      intro i hi lim
      rw [low _ hi lim,bump,if_neg]
      rintro ⟨rfl,ip⟩
      by_cases t : y=0
      · simp [t] at ip
      exact (Nat.not_le.mpr lim) (Nat.le_mul_of_pos_left _ (by omega))
    constructor
    · intro i hi lim
      have q : i*M=y*M ↔ i=y := by exact ⟨Nat.eq_of_mul_eq_mul_right hm,fun s => by rw [s]⟩
      have im := Nat.mul_pos hi hm
      simp only [bump,q,h.2.1 i hi (by omega),ax,az,hi,im,and_true]
    · intro i hi lim dv
      unfold bump
      rw [if_neg (show ¬ (i=y*M ∧ 0 < i) by rintro ⟨rfl,_⟩;exact dv (dvd_mul_left _ _))]
      exact h.2.2 i hi (lim.trans zm.le) dv

end LUSparse

namespace LUSparse

lemma ask_eq_of_lt {y i : ℕ} (h : i < y) (B : Sheet) : ask y B i=B i := by
  simp [ask, show i≠y by omega]

lemma ask_comm (a b : ℕ) (C : Sheet) : ask a (ask b C)=ask b (ask a C) := by
  funext i
  by_cases h : a=b
  · rw [h]
  unfold ask
  split_ifs <;> first | rfl | omega

lemma Aligned.init {M : ℕ} {A : Sheet} (n : ℕ)
    (p : Prefix M A) (f : Free A M) : Aligned M n A blank :=
  ⟨p,fun i hi _ => f _ (Nat.le_mul_of_pos_left _ hi),fun i hi _ _ => f _ hi.le⟩

lemma Aligned.target {M n : ℕ} {A B : Sheet} (al : Aligned M n A B)
    (hm : 0 < M) (y : ℕ) :
    Aligned M n (ask (y*M) A) (ask y B) := by
  constructor
  · intro C top low
    apply al.1 C top
    intro i hi lt
    rw [low i hi lt,ask]
    apply if_neg
    rintro ⟨rfl,h⟩
    by_cases z : y=0
    · simp [z] at h
    exact (not_le.mpr lt) (Nat.le_mul_of_pos_left _ (by omega))
  constructor
  · intro i hi lim
    have q : i*M=y*M ↔ i=y := ⟨Nat.eq_of_mul_eq_mul_right hm,fun s => by rw [s]⟩
    simp only [ask,q,Nat.mul_pos hi hm,hi,and_true,al.2.1 i hi lim]
  intro i hi lim dv
  rw [ask,if_neg (show ¬ (i=y*M ∧ 0 < i) by rintro ⟨rfl,_⟩;exact dv (dvd_mul_left _ _)),al.2.2 _ hi lim dv]

def Counts (l : List ℕ) (A : Sheet) : Sheet := l.foldr ask A

def after : ℕ → List ℕ → ℕ
  | x, [] => x
  | x, y::l => after (2*x-y) l

def loss : ℕ → List ℕ → ℕ
  | x, [] => x
  | x, y::l => loss (2*x+y) l

lemma countFree {l : List ℕ} {A : Sheet} {x : ℕ}
    (f : Free A x) (h : ∀ i∈l, i < x) : Free (Counts l A) x := by
  induction l with
  | nil => exact f
  | cons y l ih => exact (ih (fun i e => h i (by simp [e]))).askLt (h y (by simp))

lemma run {n w : ℕ} (l : List ℕ) {A : Sheet} (free : Free A n) (h : w+w ≤ n)
    (p : 0 < w) (lo : ∀ y ∈ l, y ≤ w) (ch : Chain n w (Counts l A)) (d : ℕ) :
    Chain (after n l) w A ∧ n ≤ after n l ∧ after n l+loss d l=2^l.length*(n+d) := by
  induction l generalizing n d with
  | nil => exact ⟨ch,le_rfl,by simp [after,loss]⟩
  | cons y l ih =>
    have yw := lo y (by simp)
    have low : ∀ i ∈ l, i ≤ w := fun i e => lo i (by simp [e])
    have nc : Chain (2*n-y) w (Counts l A) :=
      pop (x:=n) (y:=y) (by omega) (by omega) (by omega) (by omega) le_rfl
        (countFree free (fun i e => (low i e).trans_lt (by omega))) (ch.weaken yw)
    obtain ⟨a,b,c⟩ := ih (n:=2*n-y) (fun i hi => free i (by omega)) (by omega) low nc (2*d+y)
    refine ⟨a,by rw [after];omega,?_⟩
    rw [after,loss,c,List.length_cons,pow_succ,mul_assoc,show 2*n-y+(2*d+y)=2*(n+d) by omega]

def Start (m t : ℕ) := Chain m 0 blank ∧ (0 < t → Shell m)

lemma lifted {M m t : ℕ} {C : Sheet} (hm : 2 ≤ M) (ht : t ≤ M/2) (f : Free C M)
    (p : Prefix M (ask t C)) (s : Start m t) :
    ∃ w, Chain w (M/2) C ∧ M ≤ w ∧ w+4*t=m*M := by
  have al := fun n => Aligned.init n p (f.askLt (by omega : t < M))
  by_cases z : t=0
  · refine ⟨m*M,?_,Nat.le_mul_of_pos_left M s.1.pos,by omega⟩
    have v := s.1.scale (by omega : 0 < M) _ (al m)
    rw [z,askZero] at v
    exact v.weaken (le_max_left _ _)
  obtain ⟨x,a,b,ha,hb,e,body⟩ := s.2 (by omega)
  have pos : 0 < M := by omega
  have h1 := ((al x).target pos b).target pos a
  unfold Body at body
  have k := body.scale pos _ h1
  rw [ask_comm (b*M) t,ask_comm (a*M) t] at k
  have H : M ≤ x*M := Nat.le_mul_of_pos_left _ (by omega)
  have aM : a*M+M ≤ x*M := by simpa [Nat.succ_mul] using Nat.mul_le_mul_right M ha
  have bM : b*M+M ≤ x*M := by simpa [Nat.succ_mul] using Nat.mul_le_mul_right M hb
  have em := congrArg (·*M) e
  simp only [Nat.add_mul,Nat.mul_assoc] at em
  refine ⟨m*M-4*t,?_,by omega,by omega⟩
  exact bridge (x:=x*M) (a:=a*M) (b:=b*M) (t:=t) (by omega) (by omega)
    ht (by omega) (by omega) (by omega) (by omega) (fun i hi => f i (by omega))
    (k.weaken (le_max_left _ _))

lemma packet {M m t a b n : ℕ} {l : List ℕ} (hm : 2 ≤ M) (ht : t ≤ M/2)
    (ha : a ≤ M/2) (hb : b ≤ M/2) (ll : ∀ i∈l, i ≤ M/2)
    (p : Prefix M (ask t (Counts l (ask a (ask b blank)))))
    (start : Start m t)
    (eq : n+(8*loss (4*t) l+2*a+b)=(8*2^l.length*M)*m) : Shell n := by
  have f : Free (ask a (ask b blank)) M :=
    ((show Free blank M from fun _ _ => rfl).askLt (by omega : b < M)).askLt (by omega)
  obtain ⟨w,c,low,h⟩ := lifted hm ht (countFree f (fun i e => (ll i e).trans_lt (by omega))) p start
  obtain ⟨k,r,d⟩ := run l (fun i hi => f i (by omega)) (by omega)
    (by omega) ll c (4*t)
  refine ⟨after w l,a,b,by omega,by omega,?_,k.weaken (Nat.zero_le _)⟩
  rw [h] at d
  rw [show 8*2^l.length*M*m=8*(2^l.length*(m*M)) by ring,←d] at eq
  omega

end LUSparse

namespace LUSparse

def clearGap (B : Sheet) (x z : ℕ) : Bool :=
  (List.range z).all fun i => decide (i ≤ x ∨ B i = fresh)

def passes (n g : ℕ) (B : Sheet) (l : List ℕ) : Bool :=
  match l with
  | [] => decide (n=1 ∧ g=0 ∧ (B 1).cap ≤ 4)
  | x::v =>
    let y := 2*x-n
    decide (n+y=2*x ∧ y < x ∧ y ≤ x-y ∧ g ≤ x-y ∧ (B n).cap ≤ 4 ∧ (B x).cap ≤ 4) &&
    clearGap B x n && passes x y (bump B x y n) v

lemma clearGap.imp {B : Sheet} {x z : ℕ} (c : clearGap B x z=true) :
    ∀ i, x < i → i < z → B i=fresh := by
  intro i h l
  exact (of_decide_eq_true (List.all_eq_true.mp c i (List.mem_range.mpr l))).resolve_left h.not_ge

lemma passes.imp {n g : ℕ} {B : Sheet} {l : List ℕ} (c : passes n g B l=true) :
    Chain n g B := by
  induction l generalizing n g B with
  | nil =>
    simp only [passes,decide_eq_true_eq] at c
    rcases c with ⟨rfl,rfl,e⟩
    exact .base e
  | cons x v ih =>
    simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at c
    rcases c with ⟨⟨⟨e,p,l,r,a,b⟩,clear⟩,hc⟩
    exact .step e p l r a b (clearGap.imp clear) (ih hc)

lemma Chain.congr {n g : ℕ} {B : Sheet} (c : Chain n g B) (A : Sheet)
    (h : ∀ i, 0 < i → i ≤ n → A i=B i) : Chain n g A := by
  induction c generalizing A with
  | base a => exact .base (by rwa [h _ Nat.zero_lt_one le_rfl])
  | @step B g z x y e p l r a b v rest ih =>
    have ax := h x (by omega) (by omega)
    have az := h z (by omega) le_rfl
    refine .step e p l r (by rwa [az]) (by rwa [ax]) ?_ (ih _ ?_)
    · intro i hi lim
      rw [h _ (by omega) lim.le,v _ hi lim]
    intro i hi lim
    unfold bump
    rw [h i hi (by omega),ax,az]

def prefixOK (M : ℕ) (B : Sheet) (l : List ℕ) : Bool :=
  decide (M=2*(M/2) ∧ 2 ≤ M) && clearGap B (M/2) M && passes (M/2) 0 B l

lemma prefixOK.imp {M : ℕ} {B : Sheet} {l : List ℕ} (c : prefixOK M B l=true) :
    2 ≤ M ∧ Prefix M B := by
  simp only [prefixOK,decide_eq_true_eq,Bool.and_eq_true] at c
  rcases c with ⟨⟨⟨e,m⟩,clr⟩,test⟩
  refine ⟨m,?_⟩
  intro A h lo
  have k := (passes.imp test).congr A (fun i hi le => lo i hi (by omega))
  have top {n j : ℕ} {D : Sheet} (a : Chain n j D) : (D n).cap ≤ 4 := by
    cases a <;> assumption
  refine .step (x:=M/2) (y:=0) (by omega) (by omega) (by omega) (by omega) h (top k) ?_ ?_
  · intro i hi lim
    rw [lo i (by omega) lim,clearGap.imp clr i hi lim]
  have eq : bump A (M/2) 0 M = A := by
    funext i
    unfold bump
    rw [if_neg (by omega)]
  rw [eq]
  exact k

structure Recipe where
  M : ℕ
  xs : List ℕ
  t : ℕ
  l : List ℕ
  a : ℕ
  b : ℕ

abbrev Rule := ℕ × ℕ × ℕ

def Recipe.ok (r : Recipe) : Bool :=
  decide (r.t ≤ r.M/2 ∧ r.a ≤ r.M/2 ∧ r.b ≤ r.M/2) &&
  r.l.all (fun x => decide (x ≤ r.M/2)) &&
  prefixOK r.M (ask r.t (Counts r.l (ask r.a (ask r.b blank)))) r.xs

def Recipe.rule (r : Recipe) : Rule :=
  (8*2^r.l.length*r.M, 8*loss (4*r.t) r.l+2*r.a+r.b, r.t)

def RuleValid (r : Rule) : Prop :=
  ∀ {n m : ℕ}, n+r.2.1=r.1*m → Start m r.2.2 → Shell n

lemma Recipe.valid (r : Recipe) (o : r.ok=true) : RuleValid r.rule := by
  simp only [Recipe.ok,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at o
  rcases o with ⟨⟨⟨ht,ha,hb⟩,ll⟩,p⟩
  obtain ⟨hm,pp⟩ := prefixOK.imp p
  intro n m e s
  exact packet hm ht ha hb ll pp s e

def misses : List ℕ :=
  [1,2,3,4,5,6,7,9,10,11,12,17,25,33,34,35,37,49,57,73,113]

def Complete (n : ℕ) := Chain n 0 blank ∧ (n ∉ misses → Shell n)

lemma Shell.complete {n : ℕ} (q : Shell n) : Complete n := ⟨q.toChain, fun _ => q⟩

structure Direct where
  n : ℕ
  x : ℕ
  a : ℕ
  b : ℕ
  xs : List ℕ

def Direct.ok (d : Direct) : Bool :=
  if d.n ∈ misses then passes d.n 0 blank d.xs
  else decide (d.a < d.x ∧ d.b < d.x ∧ d.n+2*d.a+d.b=8*d.x) &&
    passes d.x 0 (ask d.a (ask d.b blank)) d.xs

lemma Direct.complete (d : Direct) (o : d.ok=true) : Complete d.n := by
  unfold Direct.ok at o
  split at o
  · rename_i h
    exact ⟨passes.imp o,fun k => False.elim (k h)⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at o
  exact Shell.complete ⟨d.x,d.a,d.b,o.1.1,o.1.2.1,o.1.2.2,passes.imp o.2⟩

end LUSparse

namespace LUSparse

def fires (n : ℕ) (r : Rule) : Bool :=
  let m := (n+r.2.1)/r.1
  decide (0 < m ∧ m < n ∧ n+r.2.1=r.1*m ∧ (r.2.2=0 ∨ m ∉ misses))

def easy (core : List ℕ) (rules : List Rule) (n : ℕ) :=
  decide (n∈core) || rules.any (fires n)

def supports (core : List ℕ) (rules : List Rule) (r : Rule) : Bool :=
  decide (16 ≤ r.1 ∧ 1536%r.1=0 ∧ r.2.1 < 3*r.1) &&
    misses.all (fun m => let n := r.1*m-r.2.1
                         decide (n=0 ∨ (r.2.2=0 ∧ m < n)) || easy core rules n)

def reaches (j : ℕ) (r : Rule) : Bool := decide ((j+r.2.1)%r.1=0)

def covers (core : List ℕ) (rules heads : List Rule) :=
  heads.all (fun r => decide (r∈rules) && supports core rules r) &&
  (List.range 1536).all (fun j => heads.any (reaches j))

lemma baseStep {core : List ℕ} {rules : List Rule} (bc : ∀ j ∈ core, Complete j)
    (br : ∀ r ∈ rules, RuleValid r)
    (n : ℕ) (ih : ∀ m < n, 0 < m → Complete m)
    (hit : easy core rules n=true) : Complete n := by
  simp only [easy,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at hit
  rcases hit with hit|⟨r,inside,o⟩
  · exact bc _ hit
  simp only [fires,decide_eq_true_eq] at o
  obtain ⟨c,k⟩ := ih _ o.2.1 o.1
  apply Shell.complete
  exact br r inside o.2.2.1 ⟨c,fun h => k (o.2.2.2.resolve_left h.ne')⟩

lemma cover_all {core : List ℕ} {rules heads : List Rule} (bc : ∀ j ∈ core, Complete j)
    (br : ∀ r ∈ rules, RuleValid r) (h : covers core rules heads=true)
    (n : ℕ) (hn : 0 < n) : Complete n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    simp only [covers,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at h
    obtain ⟨r,hr,o⟩ := h.2 (n%1536) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    obtain ⟨inside,ok⟩ := h.1 r hr
    have good : RuleValid r := br r inside
    simp only [supports,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨lb,mod,loss⟩,short⟩ := ok
    have rd : r.1 ∣ n+r.2.1 := by
      have v := Nat.dvd_of_mod_eq_zero mod
      have w : (n%1536+r.2.1)%r.1=0 := of_decide_eq_true o
      rw [Nat.add_mod,Nat.mod_mod_of_dvd _ v,←Nat.add_mod] at w
      exact Nat.dvd_of_mod_eq_zero w
    obtain ⟨m,eq⟩ := rd
    have p : 0 < m := by
      by_contra! z
      rw [show m=0 by omega,mul_zero] at eq
      omega
    by_cases bad : m∈misses
    · have cc := short m bad
      rw [show r.1*m-r.2.1=n by omega] at cc
      rcases cc with (e|⟨e,lt⟩)|direct
      · omega
      · exact (good eq ⟨(ih m lt p).1,fun h => False.elim (h.ne' e)⟩).complete
      exact baseStep bc br n ih direct
    have lm : 8 ≤ m := by
      by_contra! small
      apply bad
      interval_cases m <;> decide
    have lt : m < n := by
      have h1 := Nat.mul_le_mul_left (m-8) lb
      have h2 : r.1*m=r.1*8+(m-8)*r.1 := by
        rw [mul_comm (m-8),←mul_add,Nat.add_sub_of_le lm]
      omega
    obtain ⟨c,k⟩ := ih m lt p
    exact (good eq ⟨c,fun _ => k bad⟩).complete

end LUSparse

set_option maxHeartbeats 5000000
set_option maxRecDepth 9000
namespace LUSparse

def examples0 : List Direct :=
  [⟨1,0,0,0,[]⟩,
   ⟨2,0,0,0,[1]⟩,
   ⟨3,0,0,0,[2,1]⟩,
   ⟨4,0,0,0,[2,1]⟩,
   ⟨5,0,0,0,[3,2,1]⟩,
   ⟨6,0,0,0,[4,2,1]⟩,
   ⟨7,0,0,0,[4,2,1]⟩,
   ⟨8,1,0,0,[]⟩,
   ⟨9,0,0,0,[6,3,2,1]⟩,
   ⟨10,0,0,0,[6,4,2,1]⟩]

lemma examples0_ok : examples0.all Direct.ok = true := by decide +kernel

def examples1 : List Direct :=
  [⟨11,0,0,0,[6,4,2,1]⟩,
   ⟨12,0,0,0,[8,4,2,1]⟩,
   ⟨17,0,0,0,[10,6,3,2,1]⟩,
   ⟨18,3,2,2,[2,1]⟩,
   ⟨19,3,2,1,[2,1]⟩,
   ⟨20,3,1,2,[2,1]⟩,
   ⟨25,0,0,0,[13,7,4,2,1]⟩,
   ⟨33,0,0,0,[20,12,7,4,2,1]⟩,
   ⟨34,0,0,0,[20,12,6,4,2,1]⟩,
   ⟨35,0,0,0,[21,14,7,4,2,1]⟩]

lemma examples1_ok : examples1.all Direct.ok = true := by decide +kernel

def examples2 : List Direct :=
  [⟨36,6,4,4,[4,2,1]⟩,
   ⟨37,0,0,0,[22,12,7,4,2,1]⟩,
   ⟨49,0,0,0,[28,14,7,4,2,1]⟩,
   ⟨57,0,0,0,[29,15,8,4,2,1]⟩,
   ⟨67,10,6,1,[6,3,2,1]⟩,
   ⟨73,0,0,0,[44,26,15,8,4,2,1]⟩,
   ⟨113,0,0,0,[68,38,23,12,8,4,2,1]⟩,
   ⟨121,18,6,11,[11,6,4,2,1]⟩,
   ⟨132,20,12,4,[12,7,4,2,1]⟩,
   ⟨169,22,0,7,[12,7,4,2,1]⟩]

lemma examples2_ok : examples2.all Direct.ok = true := by decide +kernel

def examples3 : List Direct :=
  [⟨229,30,0,11,[18,11,6,4,2,1]⟩,
   ⟨265,38,8,23,[23,12,8,4,2,1]⟩,
   ⟨388,56,30,0,[30,16,8,4,2,1]⟩,
   ⟨389,58,30,15,[30,15,8,4,2,1]⟩,
   ⟨404,60,30,16,[30,16,8,4,2,1]⟩,
   ⟨451,66,22,33,[33,22,11,6,4,2,1]⟩,
   ⟨481,66,4,39,[39,20,12,6,4,2,1]⟩,
   ⟨485,64,2,23,[38,23,12,8,4,2,1]⟩,
   ⟨489,64,0,23,[38,23,12,8,4,2,1]⟩]

lemma examples3_ok : examples3.all Direct.ok = true := by decide +kernel

def examples : List Direct := (examples0 ++ examples1 ++ examples2 ++ examples3)
lemma examples_ok : examples.all Direct.ok = true := by
  simp only [examples,List.all_append,examples0_ok,examples1_ok,examples2_ok,examples3_ok,Bool.and_self]

def book0 : List Recipe :=
  [⟨2,[],0,[],0,0⟩,
   ⟨2,[],0,[],0,1⟩,
   ⟨2,[],0,[],1,0⟩,
   ⟨2,[],0,[],1,1⟩,
   ⟨4,[1],0,[],1,2⟩,
   ⟨4,[1],0,[],2,1⟩,
   ⟨4,[1],0,[],2,2⟩,
   ⟨2,[],0,[1],0,0⟩,
   ⟨2,[],0,[1],0,1⟩,
   ⟨2,[],0,[1],1,0⟩,
   ⟨2,[],0,[1],1,1⟩,
   ⟨6,[2,1],0,[],1,2⟩]

lemma book0_ok : book0.all Recipe.ok = true := by decide +kernel

def book1 : List Recipe :=
  [⟨6,[2,1],0,[],2,1⟩,
   ⟨6,[2,1],0,[],2,2⟩,
   ⟨6,[2,1],0,[],2,3⟩,
   ⟨6,[2,1],0,[],3,2⟩,
   ⟨6,[2,1],0,[],3,3⟩,
   ⟨6,[2,1],1,[],2,0⟩,
   ⟨6,[2,1],2,[],2,0⟩,
   ⟨6,[2,1],2,[],2,2⟩,
   ⟨6,[2,1],2,[],3,3⟩,
   ⟨4,[1],0,[1],1,2⟩,
   ⟨4,[1],0,[1],2,1⟩,
   ⟨4,[1],0,[1],2,2⟩]

lemma book1_ok : book1.all Recipe.ok = true := by decide +kernel

def book2 : List Recipe :=
  [⟨4,[1],0,[2],1,2⟩,
   ⟨4,[1],0,[2],2,1⟩,
   ⟨4,[1],0,[2],2,2⟩,
   ⟨2,[],0,[1,1],0,0⟩,
   ⟨2,[],0,[1,1],0,1⟩,
   ⟨2,[],0,[1,1],1,0⟩,
   ⟨8,[2,1],1,[],4,4⟩,
   ⟨10,[3,2,1],0,[],2,0⟩,
   ⟨12,[4,2,1],0,[],4,4⟩,
   ⟨12,[4,2,1],0,[],6,1⟩,
   ⟨12,[4,2,1],0,[],4,6⟩,
   ⟨12,[3,2,1],0,[],6,3⟩]

lemma book2_ok : book2.all Recipe.ok = true := by decide +kernel

def book3 : List Recipe :=
  [⟨6,[2,1],0,[2],2,0⟩,
   ⟨6,[2,1],0,[2],2,2⟩,
   ⟨6,[2,1],0,[3],0,0⟩,
   ⟨6,[2,1],0,[2],3,3⟩,
   ⟨6,[2,1],0,[3],0,2⟩,
   ⟨6,[2,1],0,[3],0,3⟩,
   ⟨6,[2,1],0,[3],2,0⟩,
   ⟨6,[2,1],0,[3],3,0⟩,
   ⟨6,[2,1],0,[3],2,3⟩,
   ⟨12,[4,2,1],1,[],4,4⟩,
   ⟨12,[4,2,1],1,[],6,1⟩,
   ⟨12,[4,2,1],1,[],4,6⟩]

lemma book3_ok : book3.all Recipe.ok = true := by decide +kernel

def book4 : List Recipe :=
  [⟨12,[3,2,1],2,[],6,1⟩,
   ⟨12,[3,2,1],2,[],6,2⟩,
   ⟨12,[3,2,1],2,[],6,3⟩,
   ⟨6,[2,1],2,[3],0,3⟩,
   ⟨6,[2,1],2,[3],3,0⟩,
   ⟨14,[4,2,1],0,[],0,4⟩,
   ⟨14,[4,2,1],0,[],2,1⟩,
   ⟨14,[4,2,1],0,[],1,4⟩,
   ⟨14,[4,2,1],0,[],0,7⟩,
   ⟨14,[4,2,1],0,[],2,4⟩,
   ⟨14,[4,2,1],0,[],4,1⟩,
   ⟨14,[4,2,1],0,[],4,2⟩]

lemma book4_ok : book4.all Recipe.ok = true := by decide +kernel

def book5 : List Recipe :=
  [⟨14,[4,2,1],0,[],2,7⟩,
   ⟨14,[4,2,1],0,[],4,4⟩,
   ⟨14,[4,2,1],0,[],7,0⟩,
   ⟨14,[4,2,1],0,[],4,7⟩,
   ⟨14,[4,2,1],0,[],7,7⟩,
   ⟨14,[4,2,1],1,[],2,1⟩,
   ⟨14,[4,2,1],1,[],4,2⟩,
   ⟨14,[4,2,1],2,[],2,1⟩,
   ⟨14,[4,2,1],2,[],1,4⟩,
   ⟨14,[4,2,1],2,[],0,7⟩,
   ⟨14,[4,2,1],2,[],2,4⟩,
   ⟨14,[4,2,1],2,[],4,1⟩]

lemma book5_ok : book5.all Recipe.ok = true := by decide +kernel

def book6 : List Recipe :=
  [⟨14,[4,2,1],2,[],4,2⟩,
   ⟨14,[4,2,1],2,[],2,7⟩,
   ⟨14,[4,2,1],2,[],4,4⟩,
   ⟨14,[4,2,1],2,[],7,0⟩,
   ⟨14,[4,2,1],2,[],4,7⟩,
   ⟨14,[4,2,1],2,[],7,7⟩,
   ⟨14,[4,2,1],4,[],0,4⟩,
   ⟨14,[4,2,1],4,[],2,2⟩,
   ⟨14,[4,2,1],4,[],0,7⟩,
   ⟨14,[4,2,1],4,[],2,4⟩,
   ⟨14,[4,2,1],4,[],4,2⟩,
   ⟨14,[4,2,1],4,[],2,7⟩]

lemma book6_ok : book6.all Recipe.ok = true := by decide +kernel

def book7 : List Recipe :=
  [⟨14,[4,2,1],4,[],4,4⟩,
   ⟨14,[4,2,1],4,[],7,0⟩,
   ⟨4,[1],0,[1,1],1,2⟩,
   ⟨4,[1],0,[1,1],2,1⟩,
   ⟨4,[1],0,[1,1],2,2⟩,
   ⟨4,[1],0,[2,1],1,2⟩,
   ⟨4,[1],0,[2,1],2,1⟩,
   ⟨4,[1],0,[2,1],2,2⟩,
   ⟨4,[1],0,[2,2],1,2⟩,
   ⟨4,[1],0,[2,2],2,1⟩,
   ⟨2,[],0,[1,1,1],0,0⟩,
   ⟨8,[2,1],1,[2],4,4⟩]

lemma book7_ok : book7.all Recipe.ok = true := by decide +kernel

def book8 : List Recipe :=
  [⟨20,[6,3,2,1],0,[],6,1⟩,
   ⟨20,[6,3,2,1],0,[],6,2⟩,
   ⟨20,[6,3,2,1],0,[],6,3⟩,
   ⟨20,[5,3,2,1],0,[],10,1⟩,
   ⟨20,[6,3,2,1],0,[],6,10⟩,
   ⟨20,[6,3,2,1],0,[],10,6⟩,
   ⟨20,[6,3,2,1],0,[],10,10⟩,
   ⟨20,[5,3,2,1],2,[],10,10⟩,
   ⟨20,[6,3,2,1],3,[],6,3⟩,
   ⟨20,[6,3,2,1],6,[],10,10⟩,
   ⟨22,[6,4,2,1],0,[],4,1⟩,
   ⟨22,[6,4,2,1],0,[],4,2⟩]

lemma book8_ok : book8.all Recipe.ok = true := by decide +kernel

def book9 : List Recipe :=
  [⟨22,[6,4,2,1],0,[],0,11⟩,
   ⟨22,[6,4,2,1],0,[],4,4⟩,
   ⟨22,[6,4,2,1],0,[],6,1⟩,
   ⟨22,[6,4,2,1],0,[],4,6⟩,
   ⟨22,[6,4,2,1],0,[],2,11⟩,
   ⟨22,[6,4,2,1],0,[],6,11⟩,
   ⟨22,[6,4,2,1],0,[],11,4⟩,
   ⟨22,[6,4,2,1],0,[],11,6⟩,
   ⟨22,[6,4,2,1],1,[],2,1⟩,
   ⟨22,[6,4,2,1],1,[],4,6⟩,
   ⟨22,[6,4,2,1],2,[],2,1⟩,
   ⟨22,[6,4,2,1],2,[],0,11⟩]

lemma book9_ok : book9.all Recipe.ok = true := by decide +kernel

def book10 : List Recipe :=
  [⟨22,[6,3,2,1],2,[],6,0⟩,
   ⟨22,[6,4,2,1],2,[],2,11⟩,
   ⟨22,[6,4,2,1],4,[],0,6⟩,
   ⟨22,[6,4,2,1],4,[],1,6⟩,
   ⟨22,[6,4,2,1],4,[],4,1⟩,
   ⟨22,[6,4,2,1],4,[],0,11⟩,
   ⟨22,[6,4,2,1],4,[],4,4⟩,
   ⟨22,[6,4,2,1],4,[],6,1⟩,
   ⟨22,[6,4,2,1],4,[],2,11⟩,
   ⟨22,[6,4,2,1],4,[],6,11⟩,
   ⟨22,[6,4,2,1],4,[],11,4⟩,
   ⟨22,[6,4,2,1],4,[],11,6⟩]

lemma book10_ok : book10.all Recipe.ok = true := by decide +kernel

def book11 : List Recipe :=
  [⟨22,[6,4,2,1],6,[],0,11⟩,
   ⟨12,[3,2,1],0,[2],6,1⟩,
   ⟨12,[3,2,1],0,[3],6,3⟩,
   ⟨12,[4,2,1],0,[4],6,1⟩,
   ⟨24,[8,4,2,1],1,[],12,2⟩,
   ⟨6,[2,1],0,[2,3],0,3⟩,
   ⟨24,[8,4,2,1],1,[],8,12⟩,
   ⟨12,[4,2,1],0,[6],6,1⟩,
   ⟨12,[4,2,1],0,[6],4,6⟩,
   ⟨12,[3,2,1],0,[6],6,3⟩,
   ⟨24,[7,4,2,1],2,[],0,7⟩,
   ⟨24,[6,3,2,1],2,[],12,3⟩]

lemma book11_ok : book11.all Recipe.ok = true := by decide +kernel

def book12 : List Recipe :=
  [⟨24,[6,3,2,1],2,[],12,6⟩,
   ⟨12,[4,2,1],1,[6],6,1⟩,
   ⟨24,[7,4,2,1],4,[],0,7⟩,
   ⟨12,[3,2,1],2,[0],6,3⟩,
   ⟨24,[7,4,2,1],4,[],12,7⟩,
   ⟨12,[3,2,1],2,[3],6,3⟩,
   ⟨12,[3,2,1],2,[6],2,0⟩,
   ⟨12,[3,2,1],2,[6],0,6⟩,
   ⟨12,[3,2,1],2,[6],1,6⟩,
   ⟨12,[3,2,1],2,[6],3,3⟩,
   ⟨12,[3,2,1],2,[6],2,6⟩,
   ⟨12,[3,2,1],2,[6],3,6⟩]

lemma book12_ok : book12.all Recipe.ok = true := by decide +kernel

def book13 : List Recipe :=
  [⟨12,[3,2,1],2,[6],6,1⟩,
   ⟨12,[3,2,1],2,[6],6,2⟩,
   ⟨12,[3,2,1],2,[6],6,3⟩,
   ⟨24,[7,4,2,1],7,[],4,7⟩,
   ⟨12,[3,2,1],3,[6],2,6⟩,
   ⟨24,[7,4,2,1],7,[],12,4⟩,
   ⟨6,[2,1],2,[0,3],0,3⟩,
   ⟨12,[4,2,1],4,[6],6,1⟩,
   ⟨26,[7,4,2,1],0,[],4,2⟩,
   ⟨14,[4,2,1],0,[1],2,1⟩,
   ⟨14,[4,2,1],0,[2],0,7⟩,
   ⟨14,[4,2,1],0,[2],4,1⟩]

lemma book13_ok : book13.all Recipe.ok = true := by decide +kernel

def book14 : List Recipe :=
  [⟨14,[4,2,1],0,[2],2,7⟩,
   ⟨28,[8,4,2,1],0,[],14,0⟩,
   ⟨28,[8,4,2,1],0,[],14,1⟩,
   ⟨28,[8,4,2,1],0,[],8,14⟩,
   ⟨14,[4,2,1],0,[2],4,7⟩,
   ⟨14,[4,2,1],0,[4],0,7⟩,
   ⟨14,[4,2,1],0,[4],7,7⟩,
   ⟨28,[8,4,2,1],1,[],4,14⟩,
   ⟨28,[8,4,2,1],1,[],8,8⟩,
   ⟨14,[4,2,1],0,[7],0,2⟩,
   ⟨28,[8,4,2,1],1,[],14,0⟩,
   ⟨28,[8,4,2,1],1,[],14,1⟩]

lemma book14_ok : book14.all Recipe.ok = true := by decide +kernel

def book15 : List Recipe :=
  [⟨28,[8,4,2,1],1,[],8,14⟩,
   ⟨14,[4,2,1],0,[7],0,7⟩,
   ⟨14,[4,2,1],0,[7],4,7⟩,
   ⟨28,[7,4,2,1],2,[],14,1⟩,
   ⟨14,[4,2,1],2,[2],0,7⟩,
   ⟨14,[4,2,1],2,[2],2,7⟩,
   ⟨14,[4,2,1],2,[2],4,7⟩,
   ⟨14,[4,2,1],2,[4],0,7⟩,
   ⟨14,[4,2,1],2,[4],7,7⟩,
   ⟨14,[4,2,1],2,[7],4,7⟩,
   ⟨14,[4,2,1],4,[2],0,7⟩,
   ⟨14,[4,2,1],4,[2],2,7⟩]

lemma book15_ok : book15.all Recipe.ok = true := by decide +kernel

def book16 : List Recipe :=
  [⟨14,[4,2,1],4,[7],0,7⟩,
   ⟨30,[8,4,2,1],0,[],2,8⟩,
   ⟨30,[8,4,2,1],0,[],0,15⟩,
   ⟨30,[8,4,2,1],0,[],4,15⟩,
   ⟨30,[8,4,2,1],0,[],15,0⟩,
   ⟨30,[8,4,2,1],1,[],2,1⟩,
   ⟨30,[8,4,2,1],0,[],15,8⟩,
   ⟨30,[8,4,2,1],1,[],4,1⟩,
   ⟨30,[8,4,2,1],0,[],15,15⟩,
   ⟨30,[8,4,2,1],2,[],4,15⟩,
   ⟨30,[8,4,2,1],4,[],0,15⟩,
   ⟨30,[8,4,2,1],8,[],4,15⟩]

lemma book16_ok : book16.all Recipe.ok = true := by decide +kernel

def book17 : List Recipe :=
  [⟨30,[8,4,2,1],8,[],15,0⟩,
   ⟨4,[1],0,[1,0,2],2,2⟩,
   ⟨8,[2,1],0,[1,4],4,1⟩,
   ⟨4,[1],0,[1,1,1],0,2⟩,
   ⟨4,[1],0,[1,1,1],2,0⟩,
   ⟨4,[1],0,[1,1,1],2,2⟩,
   ⟨4,[1],0,[2,1,1],2,1⟩,
   ⟨4,[1],0,[2,1,1],2,2⟩,
   ⟨4,[1],0,[2,2,1],2,1⟩,
   ⟨34,[10,6,3,2,1],0,[],3,6⟩,
   ⟨34,[10,6,3,2,1],0,[],6,3⟩,
   ⟨34,[10,6,3,2,1],0,[],6,17⟩]

lemma book17_ok : book17.all Recipe.ok = true := by decide +kernel

def book18 : List Recipe :=
  [⟨38,[10,6,3,2,1],0,[],6,0⟩,
   ⟨38,[10,6,4,2,1],0,[],2,19⟩,
   ⟨38,[10,6,4,2,1],0,[],19,19⟩,
   ⟨40,[12,7,4,2,1],0,[],0,7⟩,
   ⟨40,[12,7,4,2,1],0,[],12,7⟩,
   ⟨40,[12,7,4,2,1],0,[],20,20⟩,
   ⟨42,[12,6,3,2,1],0,[],12,21⟩,
   ⟨42,[14,7,4,2,1],2,[],21,2⟩,
   ⟨22,[6,4,2,1],0,[2],0,11⟩,
   ⟨22,[6,4,2,1],0,[4],2,11⟩,
   ⟨22,[6,4,2,1],0,[4],6,11⟩,
   ⟨22,[6,4,2,1],0,[11],2,11⟩]

lemma book18_ok : book18.all Recipe.ok = true := by decide +kernel

def book19 : List Recipe :=
  [⟨22,[6,4,2,1],0,[11],6,11⟩,
   ⟨44,[11,6,4,2,1],2,[],22,11⟩,
   ⟨44,[11,6,4,2,1],4,[],22,11⟩,
   ⟨44,[11,6,4,2,1],6,[],22,1⟩,
   ⟨44,[11,6,4,2,1],6,[],22,11⟩,
   ⟨22,[6,4,2,1],4,[0],6,11⟩,
   ⟨22,[6,4,2,1],4,[2],0,11⟩,
   ⟨46,[12,6,4,2,1],0,[],6,1⟩,
   ⟨46,[12,8,4,2,1],0,[],0,23⟩,
   ⟨46,[12,8,4,2,1],0,[],8,23⟩,
   ⟨46,[12,8,4,2,1],2,[],0,23⟩,
   ⟨46,[12,8,4,2,1],4,[],8,23⟩]

lemma book19_ok : book19.all Recipe.ok = true := by decide +kernel

def book20 : List Recipe :=
  [⟨46,[12,8,4,2,1],8,[],4,23⟩,
   ⟨46,[12,8,4,2,1],8,[],8,23⟩,
   ⟨46,[12,8,4,2,1],12,[],8,23⟩,
   ⟨24,[7,4,2,1],0,[2],0,7⟩,
   ⟨12,[3,2,1],0,[2,0],6,3⟩,
   ⟨6,[2,1],0,[2,0,3],0,3⟩,
   ⟨48,[14,7,4,2,1],2,[],14,1⟩,
   ⟨12,[3,2,1],0,[2,6],6,3⟩,
   ⟨12,[4,2,1],0,[6,1],6,1⟩,
   ⟨48,[12,7,4,2,1],2,[],24,7⟩,
   ⟨12,[4,2,1],0,[4,6],6,1⟩,
   ⟨48,[12,7,4,2,1],4,[],24,7⟩]

lemma book20_ok : book20.all Recipe.ok = true := by decide +kernel

def book21 : List Recipe :=
  [⟨24,[7,4,2,1],4,[2],0,7⟩,
   ⟨24,[7,4,2,1],4,[0],12,7⟩,
   ⟨12,[3,2,1],2,[6,3],0,3⟩,
   ⟨52,[14,7,4,2,1],0,[],0,14⟩,
   ⟨52,[15,8,4,2,1],0,[],0,15⟩,
   ⟨52,[15,8,4,2,1],0,[],4,15⟩,
   ⟨52,[14,7,4,2,1],0,[],14,1⟩,
   ⟨52,[15,8,4,2,1],0,[],2,26⟩,
   ⟨52,[14,7,4,2,1],0,[],26,7⟩,
   ⟨56,[15,8,4,2,1],0,[],15,15⟩,
   ⟨14,[4,2,1],0,[2,2],0,7⟩,
   ⟨56,[16,8,4,2,1],0,[],28,1⟩]

lemma book21_ok : book21.all Recipe.ok = true := by decide +kernel

def book22 : List Recipe :=
  [⟨28,[8,4,2,1],0,[4],14,1⟩,
   ⟨14,[4,2,1],0,[4,2],2,7⟩,
   ⟨14,[4,2,1],0,[2,7],4,7⟩,
   ⟨14,[4,2,1],2,[2,2],0,7⟩,
   ⟨14,[4,2,1],7,[4,2],0,7⟩,
   ⟨60,[16,8,4,2,1],0,[],8,30⟩,
   ⟨30,[8,4,2,1],0,[2],8,15⟩,
   ⟨30,[8,4,2,1],2,[4],4,15⟩,
   ⟨30,[8,4,2,1],4,[4],4,15⟩,
   ⟨62,[16,8,4,2,1],0,[],0,31⟩,
   ⟨4,[1],0,[1,0,2,2],2,1⟩,
   ⟨4,[1],0,[1,1,0,2],2,2⟩]

lemma book22_ok : book22.all Recipe.ok = true := by decide +kernel

def book23 : List Recipe :=
  [⟨8,[2,1],0,[1,4,2],2,4⟩,
   ⟨4,[1],0,[2,2,1,1],2,1⟩,
   ⟨8,[2,1],1,[1,4,2],2,1⟩,
   ⟨38,[10,6,4,2,1],0,[19],0,4⟩,
   ⟨40,[12,6,4,2,1],0,[6],0,6⟩,
   ⟨40,[12,6,4,2,1],0,[4],12,1⟩,
   ⟨40,[12,7,4,2,1],0,[2],20,2⟩,
   ⟨40,[12,6,4,2,1],0,[6],6,1⟩,
   ⟨40,[12,6,4,2,1],0,[6],1,12⟩,
   ⟨40,[12,7,4,2,1],0,[7],0,7⟩,
   ⟨40,[12,7,4,2,1],0,[12],7,0⟩,
   ⟨40,[12,7,4,2,1],0,[12],0,20⟩]

lemma book23_ok : book23.all Recipe.ok = true := by decide +kernel

def book24 : List Recipe :=
  [⟨40,[12,7,4,2,1],0,[12],12,0⟩,
   ⟨20,[5,3,2,1],0,[2,10],0,10⟩,
   ⟨20,[6,3,2,1],0,[6,3],0,3⟩,
   ⟨42,[14,7,4,2,1],0,[21],4,14⟩,
   ⟨42,[12,6,3,2,1],6,[2],12,21⟩,
   ⟨44,[11,6,4,2,1],0,[2],22,11⟩,
   ⟨22,[6,4,2,1],0,[4,0],6,11⟩,
   ⟨22,[6,4,2,1],0,[11,2],2,11⟩,
   ⟨24,[7,4,2,1],0,[4,2],0,7⟩,
   ⟨12,[3,2,1],0,[2,6,3],0,3⟩,
   ⟨48,[12,7,4,2,1],2,[4],24,7⟩,
   ⟨48,[12,7,4,2,1],4,[0],24,7⟩]

lemma book24_ok : book24.all Recipe.ok = true := by decide +kernel

def book25 : List Recipe :=
  [⟨48,[12,7,4,2,1],2,[24],24,7⟩,
   ⟨48,[14,7,4,2,1],7,[2],0,7⟩,
   ⟨48,[14,7,4,2,1],7,[14],2,7⟩,
   ⟨48,[12,7,4,2,1],7,[24],24,7⟩,
   ⟨48,[14,8,4,2,1],8,[24],14,1⟩,
   ⟨14,[4,2,1],0,[2,2,0],4,7⟩,
   ⟨14,[4,2,1],0,[7,4,2],2,7⟩,
   ⟨30,[8,4,2,1],0,[2,2],4,15⟩,
   ⟨30,[8,4,2,1],0,[2,8],4,15⟩,
   ⟨60,[16,8,4,2,1],0,[16],30,1⟩,
   ⟨62,[16,8,4,2,1],0,[2],4,31⟩,
   ⟨40,[12,6,4,2,1],0,[1,12],2,1⟩]

lemma book25_ok : book25.all Recipe.ok = true := by decide +kernel

def book26 : List Recipe :=
  [⟨40,[12,7,4,2,1],0,[7,0],0,7⟩,
   ⟨40,[12,7,4,2,1],0,[7,0],0,12⟩,
   ⟨40,[10,6,3,2,1],0,[3,20],20,3⟩,
   ⟨42,[14,7,4,2,1],0,[4,2],0,7⟩,
   ⟨22,[6,4,2,1],0,[2,11,0],2,11⟩,
   ⟨44,[11,6,4,2,1],0,[22,2],22,11⟩,
   ⟨22,[6,4,2,1],0,[11,4,0],2,11⟩,
   ⟨22,[6,4,2,1],0,[11,4,0],6,11⟩,
   ⟨46,[12,8,4,2,1],0,[23,8],0,23⟩,
   ⟨46,[12,8,4,2,1],0,[23,23],8,2⟩,
   ⟨12,[3,2,1],0,[6,2,6,3],0,3⟩,
   ⟨48,[12,7,4,2,1],4,[2,0],24,7⟩]

lemma book26_ok : book26.all Recipe.ok = true := by decide +kernel

def book27 : List Recipe :=
  [⟨24,[8,4,2,1],1,[12,1,12],2,1⟩,
   ⟨48,[12,7,4,2,1],4,[0,24],24,7⟩,
   ⟨48,[12,7,4,2,1],7,[24,4],24,7⟩,
   ⟨24,[6,4,2,1],4,[12,1,12],2,1⟩,
   ⟨48,[12,7,4,2,1],7,[24,24],24,7⟩,
   ⟨46,[12,8,4,2,1],0,[23,8,2],12,23⟩]

lemma book27_ok : book27.all Recipe.ok = true := by decide +kernel

def book : List Recipe := (book0 ++ book1 ++ book2 ++ book3 ++ book4 ++ book5 ++ book6 ++ book7 ++ book8 ++ book9 ++ book10 ++ book11 ++ book12 ++ book13 ++ book14 ++ book15 ++ book16 ++ book17 ++ book18 ++ book19 ++ book20 ++ book21 ++ book22 ++ book23 ++ book24 ++ book25 ++ book26 ++ book27)
lemma glue_book {a b : List Recipe} (u : a.all Recipe.ok=true) (v : b.all Recipe.ok=true) :
    (a++b).all Recipe.ok=true := by
  simp only [List.all_append,u,v,Bool.and_self]

lemma book_ok : book.all Recipe.ok = true :=
  (glue_book (glue_book (glue_book (glue_book (glue_book (glue_book (glue_book (glue_book (glue_book (glue_book (glue_book (glue_book (glue_book (glue_book (glue_book (glue_book (glue_book (glue_book (glue_book (glue_book (glue_book (glue_book (glue_book (glue_book (glue_book (glue_book (glue_book book0_ok book1_ok) book2_ok) book3_ok) book4_ok) book5_ok) book6_ok) book7_ok) book8_ok) book9_ok) book10_ok) book11_ok) book12_ok) book13_ok) book14_ok) book15_ok) book16_ok) book17_ok) book18_ok) book19_ok) book20_ok) book21_ok) book22_ok) book23_ok) book24_ok) book25_ok) book26_ok) book27_ok)

def leaders : List Rule :=
  [(16,0,0),
   (16,1,0),
   (16,2,0),
   (16,3,0),
   (32,4,0),
   (32,5,0),
   (32,6,0),
   (32,8,0),
   (32,9,0),
   (32,10,0),
   (32,11,0),
   (48,4,0),
   (48,5,0),
   (48,6,0),
   (48,7,0),
   (48,8,0),
   (48,9,0),
   (48,36,1),
   (48,68,2),
   (48,70,2),
   (48,73,2),
   (64,12,0),
   (64,13,0),
   (64,14,0),
   (64,21,0),
   (64,22,0),
   (64,24,0),
   (64,25,0),
   (64,26,0),
   (64,44,1),
   (96,13,0),
   (96,14,0),
   (96,15,0),
   (96,24,0),
   (96,26,0),
   (96,27,0),
   (96,28,0),
   (96,30,0),
   (96,31,0),
   (96,45,1),
   (96,46,1),
   (96,77,2),
   (96,78,2),
   (96,79,2),
   (96,155,2),
   (96,158,2),
   (128,28,0),
   (128,29,0),
   (128,30,0),
   (128,53,0),
   (128,56,0),
   (128,92,1),
   (192,29,0),
   (192,39,0),
   (192,58,1),
   (192,60,1),
   (192,61,0),
   (192,63,0),
   (192,71,2),
   (192,91,2),
   (192,94,2),
   (192,125,1),
   (192,135,4),
   (192,143,2),
   (192,159,4),
   (192,167,2),
   (192,182,2),
   (192,184,2),
   (192,185,2),
   (192,186,2),
   (192,188,2),
   (192,189,2),
   (192,190,2),
   (192,191,2),
   (192,239,7),
   (256,93,0),
   (384,23,0),
   (384,93,2),
   (384,95,0),
   (384,117,0),
   (384,119,2),
   (384,183,4),
   (384,279,4),
   (384,287,4),
   (384,379,2),
   (512,117,0),
   (512,221,0),
   (512,373,1),
   (768,87,0),
   (768,187,0),
   (768,215,2),
   (768,311,4),
   (768,375,2),
   (768,471,7),
   (768,571,7),
   (768,695,7),
   (768,733,8),
   (1536,599,4),
   (1536,757,1),
   (1536,759,4),
   (1536,1367,7),
   (1536,1525,4),
   (1536,1527,7)]



end LUSparse
set_option maxHeartbeats 15000000
set_option maxRecDepth 9000
namespace LUSparse
lemma tables : covers (examples.map Direct.n) (book.map Recipe.rule) leaders=true := by decide +kernel

lemma complete_all (n : ℕ) (p : 0 < n) : Complete n := by
  refine cover_all ?_ ?_ tables n p
  · intro j e
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp e
    exact d.complete (List.all_eq_true.mp examples_ok d hd)
  intro r e
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp e
  exact q.valid (List.all_eq_true.mp book_ok q hq)

end LUSparse

namespace LUSparse
open Polynomial LUNil

lemma finish {F : Type} [Field F] {n : ℕ} (c : Chain n 0 blank) (h : Rich F) :
    ∃ P : F[X], good n P ∧ P.coeff 0 = 1 := by
  classical
  let E : ℕ → Finset F := fun _ => {0}
  have ok (i : ℕ) (_ : 0 < i) (_ : i ≤ n) : fits (blank i) (E i) := by
    refine ⟨by simp [E],by simp [E,blank,fresh],?_⟩
    intro _ a ha
    exact ⟨0,Nat.zero_lt_one,by simpa [E] using (Finset.mem_singleton.mp ha).symm⟩
  have co : Chosen (E n) 1 := by simp [E,Chosen,sndSq]
  obtain ⟨P,a⟩ := chain_good c h E ok 1 co
  obtain ⟨g,q,_⟩ := a 0 (by intro i hi le;simp [E])
  exact ⟨P,by simpa using g,q⟩

end LUSparse

open Polynomial LUNil LUSparse in
theorem lu_sparse_split_all (F : Type) [Field F] [Fintype F] (hq : 5 ≤ Fintype.card F)
    (h2 : (2:F)≠0) (n : ℕ) (hn : 0 < n) :
    ∃ P : F[X], good n P ∧ P.coeff 0 = 1 := by
  classical
  obtain ⟨p,cp⟩ := CharP.exists F
  by_cases eq : p=0 ∨ 5 ≤ p
  · refine LUSparse.finish (complete_all n hn).1 ⟨h2,?_⟩
    intro i hi j hj e
    rcases eq with rfl|big
    · have h := (CharP.natCast_eq_natCast F 0).mp e
      simpa [Nat.ModEq] using h
    exact CharP.natCast_injOn_Iio F p ((Finset.mem_range.mp hi).trans_le big)
      ((Finset.mem_range.mp hj).trans_le big) e
  let s := (Finset.range p).image (fun j : ℕ => (j:F))
  have h : s.card < (Finset.univ : Finset F).card :=
    lt_of_le_of_lt Finset.card_image_le (by simp only [Finset.card_range,Finset.card_univ];omega)
  obtain ⟨t,_,ht⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  have ht' (j : ℕ) : t ≠ (j:F) := by
    intro e
    exact ht (Finset.mem_image.mpr ⟨j%p,Finset.mem_range.mpr (Nat.mod_lt _ (by omega)),
      (CharP.cast_eq_mod F p j).symm.trans e.symm⟩)
  obtain ⟨P,hp,w⟩ := lu_power_split_pair n t (fun i _ => ht' i) n hn
    ((Nat.lt_two_pow_self (n:=n)).le.trans (Nat.le_succ _))
  exact ⟨P,w,hp⟩

open Polynomial LUNil in
theorem lu_power_split_sixteen (F : Type) [Field F] [Fintype F]
    (hq : 5 ≤ Fintype.card F) (h2 : (2:F) ≠ 0) (m : ℕ) (hm : 0 < m)
    (ih : ∀ h < 16*m, ∃ P : F[X], good (h+1) P ∧ P.coeff 0 = 1) :
    ∃ P : F[X], good (16*m+1) P ∧ P.coeff 0 = 1 := by
  exact lu_sparse_split_all F hq h2 _ (Nat.succ_pos _)
