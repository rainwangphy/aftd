import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFiveReduction
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementContinuous
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# condorcet_clock_residue_sign

Topic: social_choice   Node: f53349833cfc

Provenance: helper lemma. Serves OP-4157 (IN-2762). See state/campaigns/condorcet_four_tools/clock_five.md, experiment 78024.

Sign certificate for an integer polynomial packed into one residue. Let l be a list of integers of length at most f whose absolute values sum to less than half of the base B. Suppose the value at B of the polynomial with these coefficients (the entry at position i is the coefficient of the i-th power) is congruent to the natural number n modulo B^f, and each of the lowest f digits of n in base B is less than B/2. Then the polynomial is nonnegative at every real x >= 0.
-/

namespace LateSign

/-- Integer polynomials with a relation to their real values, a bound on the sum of absolute coefficients and
a degree bound in the packed variable. -/
structure Ring (β : Type) where
  add : β → β → β
  mul : β → β → β
  int : ℤ → β
  var : ℕ → β
  vd : ℕ → ℕ
  nn : β → Bool
  ok : ℕ → ℕ → Bool
  rel : (ℕ → ℝ) → β → ℝ → ℕ → ℕ → Prop
  rel_mono : ∀ x a r n d n' d', rel x a r n d → n ≤ n' → d ≤ d' → rel x a r n' d'
  rel_add : ∀ x a b r s n m d, rel x a r n d → rel x b s m d → rel x (add a b) (r+s) (n+m) d
  rel_mul : ∀ x a b r s n m d e, rel x a r n d → rel x b s m e → rel x (mul a b) (r*s) (n*m) (d+e)
  rel_int : ∀ x z, rel x (int z) (z:ℝ) z.natAbs 0
  rel_nn : ∀ x a r n d, (∀ i, 0 ≤ x i) → ok n d = true → nn a = true → rel x a r n d → 0 ≤ r

def vars (n : ℕ) (β : Type) (R : Ring β) : Prop := ∀ x i, i < n → R.rel x (R.var i) (x i) 1 (R.vd i)

/-! ### Coefficient lists -/
def ev (B : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: l => c + B*ev B l
def nrm : List ℤ → ℕ
  | [] => 0
  | c :: l => c.natAbs + nrm l
noncomputable def rv (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | c :: l => c + x*rv x l
def adl : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a+b) :: adl p q
def scl (a : ℤ) : List ℤ → List ℤ
  | [] => []
  | b :: q => (a*b) :: scl a q
def mll : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => adl (scl a q) (0 :: mll p q)

lemma adl_ok (B : ℤ) (x : ℝ) (p q : List ℤ) : ev B (adl p q) = ev B p + ev B q ∧
    rv x (adl p q) = rv x p + rv x q ∧ nrm (adl p q) ≤ nrm p + nrm q := by
  induction p generalizing q with
  | nil => simp [adl,ev,rv,nrm]
  | cons a p ih =>
    cases q with
    | nil => simp [adl,ev,rv,nrm]
    | cons b q =>
      obtain ⟨h1,h2,h3⟩ := ih q
      refine ⟨by simp only [adl,ev,h1]; ring,by simp only [adl,rv,h2]; push_cast; ring,?_⟩
      have t := Int.natAbs_add_le a b
      simp only [adl,nrm]; omega
lemma scl_ok (B : ℤ) (x : ℝ) (a : ℤ) (q : List ℤ) : ev B (scl a q) = a*ev B q ∧
    rv x (scl a q) = a*rv x q ∧ nrm (scl a q) = a.natAbs*nrm q := by
  induction q with
  | nil => simp [scl,ev,rv,nrm]
  | cons b q ih =>
    obtain ⟨h1,h2,h3⟩ := ih
    refine ⟨by simp only [scl,ev,h1]; ring,by simp only [scl,rv,h2]; push_cast; ring,?_⟩
    simp only [scl,nrm,h3,Int.natAbs_mul]; ring
lemma mll_ok (B : ℤ) (x : ℝ) (p q : List ℤ) : ev B (mll p q) = ev B p * ev B q ∧
    rv x (mll p q) = rv x p * rv x q ∧ nrm (mll p q) ≤ nrm p * nrm q := by
  induction p with
  | nil => simp [mll,ev,rv,nrm]
  | cons a p ih =>
    obtain ⟨h1,h2,h3⟩ := ih
    obtain ⟨s1,s2,s3⟩ := scl_ok B x a q
    obtain ⟨t1,t2,t3⟩ := adl_ok B x (scl a q) (0 :: mll p q)
    refine ⟨by simp only [mll,t1,s1,ev,h1]; ring,by simp only [mll,t2,s2,rv,h2]; push_cast; ring,?_⟩
    simp only [mll]
    refine t3.trans ?_
    simp only [s3,nrm,Int.natAbs_zero,zero_add]
    nlinarith

lemma adl_len (p q : List ℤ) : (adl p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [adl]
  | cons a p ih =>
    cases q with
    | nil => simp [adl]
    | cons b q => simp only [adl,List.length_cons]; have := ih q; omega
lemma scl_len (a : ℤ) (q : List ℤ) : (scl a q).length = q.length := by
  induction q with
  | nil => rfl
  | cons b q ih => simp [scl,ih]
lemma mll_len (p q : List ℤ) (d e : ℕ) (hp : p.length ≤ d+1) (hq : q.length ≤ e+1) :
    (mll p q).length ≤ d+e+1 := by
  induction p generalizing d with
  | nil => simp [mll]
  | cons a p ih =>
    have t := adl_len (scl a q) (0 :: mll p q)
    rw [scl_len,List.length_cons] at t
    simp only [List.length_cons] at hp
    simp only [mll]
    cases d with
    | zero =>
      have : p = [] := List.length_eq_zero_iff.mp (by omega)
      subst this; simp only [mll,List.length_nil] at t ⊢; omega
    | succ d => have := ih d (by omega); omega

/-- The lowest `f` digits of `n` in base `B` are below `B/2`. -/
noncomputable def dig (B : ℕ) (f : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ => true) (fun _ ih n => (Nat.blt (Nat.mul 2 (Nat.mod n B)) B).and (ih (Nat.div n B))) f

lemma digits_nonneg (B : ℕ) (hB : 0 < B) (x : ℝ) (hx : 0 ≤ x) (f : ℕ) (l : List ℤ) (n : ℕ)
    (h : ev B l ≡ n [ZMOD (B:ℤ)^f]) (hn : 2*nrm l < B) (hl : l.length ≤ f) (d : dig B f n = true) :
    0 ≤ rv x l := by
  induction f generalizing l n with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst this; simp [rv]
  | succ f ih =>
    cases l with
    | nil => simp [rv]
    | cons c l =>
      have d' : (Nat.blt (2*(n%B)) B && dig B f (n/B)) = true := d
      simp only [Bool.and_eq_true] at d'
      obtain ⟨d0,d1⟩ := d'
      have d0 : 2*(n%B) < B := Nat.blt_eq.mp d0
      simp only [ev,nrm,List.length_cons] at h hn hl
      have bp : (0:ℤ) < B := by exact_mod_cast hB
      have e : (n:ℤ) = (n%B:ℕ) + B*(n/B:ℕ) := by exact_mod_cast (Nat.mod_add_div n B).symm
      obtain ⟨k,hk⟩ := h.dvd
      rw [pow_succ'] at hk
      have c1 : (c.natAbs:ℤ) = |c| := Int.natCast_natAbs c
      have ca : 2*|c| < B := by rw [← c1]; exact_mod_cast (by omega : 2*c.natAbs < B)
      have d0' : 2*((n%B:ℕ):ℤ) < B := by exact_mod_cast d0
      have dp : (0:ℤ) ≤ ((n%B:ℕ):ℤ) := Int.natCast_nonneg _
      have c4 := neg_abs_le c
      have c5 := le_abs_self c
      have g : ((n%B:ℕ):ℤ)-c = B*((B:ℤ)^f*k+ev B l-(n/B:ℕ)) := by linear_combination hk-e
      have z : (B:ℤ)^f*k+ev B l-(n/B:ℕ) = 0 := by
        by_contra ne
        rcases lt_or_gt_of_ne ne with g'|g'
        · have : (B:ℤ)*((B:ℤ)^f*k+ev B l-(n/B:ℕ)) ≤ B*(-1) := mul_le_mul_of_nonneg_left (by omega) bp.le
          linarith
        · have : (B:ℤ)*1 ≤ B*((B:ℤ)^f*k+ev B l-(n/B:ℕ)) := mul_le_mul_of_nonneg_left (by omega) bp.le
          linarith
      have cz : 0 ≤ c := by rw [z,mul_zero] at g; linarith
      have r := ih l (n/B) (Int.modEq_iff_dvd.mpr ⟨k,by linear_combination -z⟩) (by omega) (by omega) d1
      simp only [rv]
      have : (0:ℝ) ≤ c := by exact_mod_cast cz
      positivity

/-- Polynomials in one variable, packed with base `2^K` into a residue modulo `(2^K)^D`. -/
noncomputable def pack (K D : ℕ) : Ring ℕ where
  add := Nat.add
  mul := fun a b => Nat.mod (Nat.mul a b) (Nat.pow 2 (Nat.mul K D))
  int := fun z => Int.rec (fun n => n) (fun n => Nat.mod (Nat.mul (Nat.succ n) (Nat.sub (Nat.pow 2 (Nat.mul K D)) 1)) (Nat.pow 2 (Nat.mul K D))) z
  var := fun _ => Nat.pow 2 K
  vd := fun _ => 1
  nn := fun a => dig (Nat.pow 2 K) D a
  ok := fun n d => (Nat.blt (Nat.mul 2 n) (Nat.pow 2 K)).and (Nat.blt d D)
  rel := fun x a r n d => ∃ l, ev ((2^K:ℕ):ℤ) l ≡ (a:ℤ) [ZMOD ((2^(K*D):ℕ):ℤ)] ∧ nrm l ≤ n ∧ l.length ≤ d+1 ∧ rv (x 0) l = r
  rel_mono := by
    rintro x a r n d n' d' ⟨l,h1,h2,h3,h4⟩ hn hd
    exact ⟨l,h1,h2.trans hn,by omega,h4⟩
  rel_add := by
    rintro x a b r s n k d ⟨l,h1,h2,h3,h4⟩ ⟨m,g1,g2,g3,g4⟩
    obtain ⟨t1,t2,t3⟩ := adl_ok ((2^K:ℕ):ℤ) (x 0) l m
    refine ⟨adl l m,?_,t3.trans (Nat.add_le_add h2 g2),(adl_len l m).trans (max_le h3 g3),by rw [t2,h4,g4]⟩
    rw [t1]; exact (h1.add g1).trans (by rw [← Nat.cast_add]; rfl)
  rel_mul := by
    rintro x a b r s n k d e ⟨l,h1,h2,h3,h4⟩ ⟨m,g1,g2,g3,g4⟩
    obtain ⟨t1,t2,t3⟩ := mll_ok ((2^K:ℕ):ℤ) (x 0) l m
    refine ⟨mll l m,?_,t3.trans (Nat.mul_le_mul h2 g2),mll_len l m d e h3 g3,by rw [t2,h4,g4]⟩
    rw [t1]; refine (h1.mul g1).trans ?_
    have : ((a*b%2^(K*D):ℕ):ℤ) ≡ ((a*b:ℕ):ℤ) [ZMOD ((2^(K*D):ℕ):ℤ)] :=
      Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
    rw [← Nat.cast_mul]; exact this.symm
  rel_int := fun x z => by
    refine ⟨[z],?_,by simp [nrm],by simp,by simp [rv]⟩
    cases z with
    | ofNat n => simp only [ev,mul_zero,add_zero]; exact Int.ModEq.refl _
    | negSucc n =>
      simp only [ev,mul_zero,add_zero]
      have mp : 1 ≤ 2^(K*D) := Nat.one_le_two_pow
      have : (((n+1)*(2^(K*D)-1)%2^(K*D):ℕ):ℤ) ≡ (((n+1)*(2^(K*D)-1):ℕ):ℤ) [ZMOD ((2^(K*D):ℕ):ℤ)] :=
        Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
      refine Int.ModEq.trans ?_ this.symm
      refine Int.modEq_iff_dvd.mpr ⟨n+1,?_⟩
      rw [Int.negSucc_eq,Nat.cast_mul,Nat.cast_sub mp]; push_cast; ring
  rel_nn := by
    rintro x a r n d hx hk h ⟨l,h1,h2,h3,h4⟩
    simp only [Bool.and_eq_true] at hk
    obtain ⟨g1,g2⟩ := hk
    have g1 : 2*n < 2^K := Nat.blt_eq.mp g1
    have g2 : d < D := Nat.blt_eq.mp g2
    rw [← h4]
    refine digits_nonneg (2^K) (Nat.two_pow_pos K) (x 0) (hx 0) D l a ?_ (by omega) (by omega) h
    rw [pow_mul] at h1; exact_mod_cast h1

lemma vars_pack (K D : ℕ) : vars 1 _ (pack K D) := by
  intro x i hi
  have : i = 0 := by omega
  subst this
  refine ⟨[0,1],?_,by simp [nrm],by simp [pack],by simp [rv]⟩
  simp only [ev,mul_zero,add_zero,mul_one,zero_add]; exact Int.ModEq.refl _

section
variable {β : Type} (R : Ring β)

/-- The new variable is `x 0`. -/
def hrel (x : ℕ → ℝ) : List β → ℝ → ℕ → ℕ → Prop
  | [], r, _, _ => r = 0
  | a :: l, r, n, d => ∃ s t u v, R.rel (fun i => x (i+1)) a s u d ∧ hrel x l t v d ∧ r = s + x 0*t ∧ u+v ≤ n

noncomputable def addL (p : List β) : List β → List β :=
  List.rec (fun q => q) (fun a p ih q => List.rec (a :: p) (fun b q _ => R.add a b :: ih q) q) p
noncomputable def smulL (a : β) (q : List β) : List β := List.rec [] (fun b _ ih => R.mul a b :: ih) q
noncomputable def mulL (p q : List β) : List β :=
  List.rec [] (fun a p ih => List.rec (smulL R a q) (fun _ _ _ => addL R (smulL R a q) (R.int 0 :: ih)) p) p
noncomputable def nnL (p : List β) : Bool := List.rec true (fun a _ ih => (R.nn a).and ih) p

lemma hrel_mono (x) (p : List β) (r : ℝ) (n d n' d' : ℕ) (h : hrel R x p r n d) (hn : n ≤ n') (hd : d ≤ d') :
    hrel R x p r n' d' := by
  induction p generalizing r n n' with
  | nil => exact h
  | cons a p ih =>
    obtain ⟨s,t,u,v,h1,h2,h3,h4⟩ := h
    exact ⟨s,t,u,v,R.rel_mono _ _ _ _ _ _ _ h1 le_rfl hd,ih _ _ _ h2 le_rfl,h3,h4.trans hn⟩
lemma hrel_add (x) (p q : List β) (r s : ℝ) (n m d : ℕ) (hp : hrel R x p r n d) (hq : hrel R x q s m d) :
    hrel R x (addL R p q) (r+s) (n+m) d := by
  induction p generalizing q r s n m with
  | nil =>
    simp only [hrel] at hp; subst hp
    rw [zero_add]; exact hrel_mono R x q s m d _ d hq (by omega) le_rfl
  | cons a p ih =>
    cases q with
    | nil =>
      simp only [hrel] at hq; subst hq
      rw [add_zero]; exact hrel_mono R x (a :: p) r n d _ d hp (by omega) le_rfl
    | cons b q =>
      obtain ⟨r1,r2,u1,u2,h1,h2,rfl,h3⟩ := hp
      obtain ⟨s1,s2,v1,v2,g1,g2,rfl,g3⟩ := hq
      exact ⟨r1+s1,r2+s2,u1+v1,u2+v2,R.rel_add _ _ _ _ _ _ _ _ h1 g1,ih _ _ _ _ _ h2 g2,by ring,by omega⟩
lemma hrel_smul (x) (a : β) (c : ℝ) (k d : ℕ) (ha : R.rel (fun i => x (i+1)) a c k d) (q : List β) (s : ℝ)
    (m e : ℕ) (hq : hrel R x q s m e) : hrel R x (smulL R a q) (c*s) (k*m) (d+e) := by
  induction q generalizing s m with
  | nil => simp only [hrel] at hq; subst hq; simp [smulL,hrel]
  | cons b q ih =>
    obtain ⟨s1,s2,v1,v2,g1,g2,rfl,g3⟩ := hq
    exact ⟨c*s1,c*s2,k*v1,k*v2,R.rel_mul _ _ _ _ _ _ _ _ _ ha g1,ih _ _ g2,by ring,by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ g3⟩
lemma hrel_mul (x) (p q : List β) (r s : ℝ) (n m d e : ℕ) (hp : hrel R x p r n d) (hq : hrel R x q s m e) :
    hrel R x (mulL R p q) (r*s) (n*m) (d+e) := by
  induction p generalizing r n with
  | nil => simp only [hrel] at hp; subst hp; simp [mulL,hrel]
  | cons a p ih =>
    obtain ⟨r1,r2,u1,u2,h1,h2,rfl,h3⟩ := hp
    have a1 := hrel_smul R x a r1 u1 d h1 q s m e hq
    cases p with
    | nil =>
      simp only [hrel] at h2; subst h2
      rw [mul_zero,add_zero]
      exact hrel_mono R x (smulL R a q) _ _ _ _ _ a1 (Nat.mul_le_mul_right _ (by omega)) le_rfl
    | cons a' p =>
      have i0 := R.rel_mono _ _ _ _ _ 0 (d+e) (R.rel_int (fun i => x (i+1)) 0) (by simp) (Nat.zero_le _)
      have t : hrel R x (R.int 0 :: mulL R (a' :: p) q) (x 0*(r2*s)) (u2*m) (d+e) :=
        ⟨0,r2*s,0,u2*m,by simpa using i0,ih _ _ h2,by ring,by omega⟩
      have u := hrel_add R x _ _ _ _ _ _ _ a1 t
      have e' : (r1+x 0*r2)*s = r1*s+x 0*(r2*s) := by ring
      rw [e']
      exact hrel_mono R x _ _ _ _ _ _ u (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ h3) le_rfl
lemma hrel_nn (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (p : List β) (r : ℝ) (n d : ℕ) (hk : R.ok n d = true)
    (hm : ∀ n' ≤ n, R.ok n' d = true) (h : nnL R p = true) (hp : hrel R x p r n d) : 0 ≤ r := by
  induction p generalizing r n with
  | nil => simp only [hrel] at hp; rw [hp]
  | cons a p ih =>
    obtain ⟨r1,r2,u,v,h1,h2,rfl,h3⟩ := hp
    have h' : (R.nn a && nnL R p) = true := h
    simp only [Bool.and_eq_true] at h'
    exact add_nonneg (R.rel_nn _ _ _ _ _ (fun i => hx (i+1)) (hm u (by omega)) h'.1 h1)
      (mul_nonneg (hx 0) (ih _ v (hm v (by omega)) (fun n' hn => hm n' (by omega)) h'.2 h2))

def Mono : Prop := ∀ n n' d, n' ≤ n → R.ok n d = true → R.ok n' d = true

noncomputable def lift (hm : Mono R) : Ring (List β) where
  add := addL R
  mul := mulL R
  int := fun z => Int.rec (fun n => Nat.rec [] (fun _ _ => [R.int (Int.ofNat n)]) n) (fun n => [R.int (Int.negSucc n)]) z
  var := fun i => Nat.rec [R.int 0,R.int 1] (fun i _ => [R.var i]) i
  vd := fun i => Nat.rec 0 (fun i _ => R.vd i) i
  nn := nnL R
  ok := R.ok
  rel := hrel R
  rel_mono := fun x a r n d n' d' => hrel_mono R x a r n d n' d'
  rel_add := fun x a b r s n m d => hrel_add R x a b r s n m d
  rel_mul := fun x a b r s n m d e => hrel_mul R x a b r s n m d e
  rel_int := fun x z => by
    rcases z with (_|n)|n
    · simp [hrel]
    · exact ⟨_,0,_,0,R.rel_int _ _,rfl,by simp,le_rfl⟩
    · exact ⟨_,0,_,0,R.rel_int _ _,rfl,by simp,le_rfl⟩
  rel_nn := fun x a r n d hx hk h hp => hrel_nn R x hx a r n d hk (fun n' hn => hm n n' d hn hk) h hp
end

lemma lift_mono {β : Type} (R : Ring β) (h : Mono R) : Mono (lift R h) := h

/-- The variables of a lifted ring: `0` is the new one. -/
lemma vars_lift {β : Type} (R : Ring β) (hm) (n : ℕ) (h : vars n β R) : vars (n+1) (List β) (lift R hm) := by
  intro x i hi
  cases i with
  | zero =>
    refine ⟨0,1,0,1,(by have h := R.rel_int (fun i => x (i+1)) 0; simp only [Int.cast_zero,Int.natAbs_zero] at h; exact h),⟨1,0,1,0,(by have h := R.rel_int (fun i => x (i+1)) 1; simp only [Int.cast_one,Int.natAbs_one] at h; exact h),rfl,by simp,le_rfl⟩,by simp,le_rfl⟩
  | succ i => exact ⟨x (i+1),0,1,0,h _ i (by omega),rfl,by simp,le_rfl⟩

class Cst (α : Type) where
  cst : ℤ → ℕ → α
export Cst (cst)
noncomputable instance : Cst ℝ := ⟨fun n d => (n:ℝ)/((d+1:ℕ):ℝ)⟩

/-- Polynomials with rational coefficients: a denominator, bounds on the norm and the degree, and an integer polynomial. -/
structure Po {β : Type} (R : Ring β) where
  q : ℕ
  n : ℕ
  d : ℕ
  p : β

section
variable {β : Type} {R : Ring β} {x : ℕ → ℝ}

def frac (R : Ring β) (x : ℕ → ℝ) (a : Po R) (r : ℝ) : Prop := 0 < a.q ∧ ∃ s, R.rel x a.p s a.n a.d ∧ r = s/(a.q:ℝ)

/-- Multiply by a positive integer, skipping the factor one. -/
noncomputable def scal (R : Ring β) (u : ℕ) (a : β) : β := cond (Nat.beq u 1) a (R.mul (R.int (Int.ofNat u)) a)
lemma scal_ok (u : ℕ) (a : β) (r : ℝ) (n d : ℕ) (h : R.rel x a r n d) :
    R.rel x (scal R u a) ((u:ℝ)*r) (u*n) d := by
  unfold scal
  cases e : Nat.beq u 1 with
  | true =>
    have : u = 1 := Nat.eq_of_beq_eq_true e
    subst this; simpa using h
  | false =>
    have := R.rel_mul _ _ _ _ _ _ _ _ _ (R.rel_int x (Int.ofNat u)) h
    simpa using this
noncomputable def nmax (a b : ℕ) : ℕ := cond (Nat.ble a b) b a
lemma le_nmax (a b : ℕ) : a ≤ nmax a b ∧ b ≤ nmax a b := by
  unfold nmax
  cases e : Nat.ble a b with
  | true => exact ⟨Nat.le_of_ble_eq_true e,le_rfl⟩
  | false =>
    have : ¬ a ≤ b := fun h => by rw [Nat.ble_eq_true_of_le h] at e; cases e
    exact ⟨le_rfl,by simp only [cond_false]; omega⟩

/-- Sum over a common denominator. -/
noncomputable def plus (a b : Po R) : Po R :=
  cond (Nat.beq a.q b.q) ⟨a.q,Nat.add a.n b.n,nmax a.d b.d,R.add a.p b.p⟩
    ⟨Nat.mul a.q (Nat.div b.q (Nat.gcd a.q b.q)),
      Nat.add (Nat.mul (Nat.div b.q (Nat.gcd a.q b.q)) a.n) (Nat.mul (Nat.div a.q (Nat.gcd a.q b.q)) b.n),nmax a.d b.d,
      R.add (scal R (Nat.div b.q (Nat.gcd a.q b.q)) a.p) (scal R (Nat.div a.q (Nat.gcd a.q b.q)) b.p)⟩
noncomputable def nega (a : Po R) : Po R := ⟨a.q,a.n,a.d,R.mul (R.int (-1)) a.p⟩

lemma frac_nega (a : Po R) (r : ℝ) (h : frac R x a r) : frac R x (nega a) (-r) := by
  obtain ⟨p,s,h,rfl⟩ := h
  refine ⟨p,-s,?_,by simp only [nega]; ring⟩
  have := R.rel_mul _ _ _ _ _ _ _ _ _ (R.rel_int x (-1)) h
  simpa [nega] using this
lemma frac_plus (a b : Po R) (r t : ℝ) (ha : frac R x a r) (hb : frac R x b t) :
    frac R x (plus a b) (r+t) := by
  obtain ⟨ap,r,hr,rfl⟩ := ha
  obtain ⟨bp,t,ht,rfl⟩ := hb
  obtain ⟨m1,m2⟩ := le_nmax a.d b.d
  unfold plus
  cases e : Nat.beq a.q b.q with
  | true =>
    have e : a.q = b.q := Nat.eq_of_beq_eq_true e
    refine ⟨ap,r+t,?_,by simp only [cond_true,← e]; ring⟩
    exact R.rel_add _ _ _ _ _ _ _ _ (R.rel_mono _ _ _ _ _ _ _ hr le_rfl m1) (R.rel_mono _ _ _ _ _ _ _ ht le_rfl m2)
  | false =>
    obtain ⟨g,hg⟩ : ∃ g, g = Nat.gcd a.q b.q := ⟨_,rfl⟩
    have gp : 0 < g := hg ▸ Nat.gcd_pos_of_pos_left _ ap
    obtain ⟨v,hv⟩ : g ∣ a.q := hg ▸ Nat.gcd_dvd_left _ _
    obtain ⟨u,hu⟩ : g ∣ b.q := hg ▸ Nat.gcd_dvd_right _ _
    have e1 : Nat.div b.q (Nat.gcd a.q b.q) = u := by rw [← hg,hu]; exact Nat.mul_div_cancel_left _ gp
    have e2 : Nat.div a.q (Nat.gcd a.q b.q) = v := by rw [← hg,hv]; exact Nat.mul_div_cancel_left _ gp
    rw [e1,e2]
    have up : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have vp : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; omega)
    refine ⟨Nat.mul_pos ap up,(u:ℝ)*r+(v:ℝ)*t,?_,?_⟩
    · exact R.rel_add _ _ _ _ _ _ _ _ (R.rel_mono _ _ _ _ _ _ _ (scal_ok u _ _ _ _ hr) le_rfl m1)
        (R.rel_mono _ _ _ _ _ _ _ (scal_ok v _ _ _ _ ht) le_rfl m2)
    · change _ = _/((a.q*u:ℕ):ℝ)
      have g0 : (g:ℝ) ≠ 0 := by positivity
      have u0 : (u:ℝ) ≠ 0 := by positivity
      have v0 : (v:ℝ) ≠ 0 := by positivity
      rw [hv,hu]
      push_cast
      field_simp

/-- A polynomial with its real value. -/
structure Gh {β : Type} (R : Ring β) (x : ℕ → ℝ) where
  a : Po R
  r : ℝ
  h : frac R x a r

noncomputable instance : Add (Po R) := ⟨plus⟩
noncomputable instance : Sub (Po R) := ⟨fun a b => plus a (nega b)⟩
noncomputable instance : Mul (Po R) := ⟨fun a b => ⟨Nat.mul a.q b.q,Nat.mul a.n b.n,Nat.add a.d b.d,R.mul a.p b.p⟩⟩
noncomputable instance : Cst (Po R) := ⟨fun n d => ⟨Nat.succ d,n.natAbs,0,R.int n⟩⟩
noncomputable def Po.var (R : Ring β) (i : ℕ) : Po R := ⟨1,1,R.vd i,R.var i⟩
noncomputable def Po.good (a : Po R) : Bool := (R.ok a.n a.d).and (R.nn a.p)

noncomputable instance : Add (Gh R x) := ⟨fun a b => ⟨a.a+b.a,a.r+b.r,frac_plus _ _ _ _ a.h b.h⟩⟩
noncomputable instance : Sub (Gh R x) := ⟨fun a b => ⟨a.a-b.a,a.r-b.r,by
  rw [sub_eq_add_neg]; exact frac_plus _ _ _ _ a.h (frac_nega _ _ b.h)⟩⟩
noncomputable instance : Mul (Gh R x) := ⟨fun a b => ⟨a.a*b.a,a.r*b.r,by
  obtain ⟨p,s,h1,h2⟩ := a.h
  obtain ⟨q,t,g1,g2⟩ := b.h
  refine ⟨Nat.mul_pos p q,s*t,R.rel_mul _ _ _ _ _ _ _ _ _ h1 g1,?_⟩
  change _ = s*t/((a.a.q*b.a.q:ℕ):ℝ)
  rw [h2,g2]
  push_cast
  rw [mul_div_mul_comm]⟩⟩
noncomputable instance : Cst (Gh R x) := ⟨fun n d => ⟨cst n d,cst n d,⟨Nat.succ_pos d,n,R.rel_int _ _,rfl⟩⟩⟩
noncomputable def Gh.var (n : ℕ) (hv : vars n β R) (i : ℕ) (hi : i < n) : Gh R x :=
  ⟨Po.var R i,x i,⟨Nat.one_pos,x i,hv x i hi,by simp [Po.var]⟩⟩

theorem Gh.nonneg (hx : ∀ i, 0 ≤ x i) (g : Gh R x) (h : g.a.good = true) : 0 ≤ g.r := by
  obtain ⟨_,s,h1,h2⟩ := g.h
  rw [h2]
  have h : (R.ok g.a.n g.a.d && R.nn g.a.p) = true := h
  simp only [Bool.and_eq_true] at h
  exact div_nonneg (R.rel_nn x _ _ _ _ hx h.1 h.2 h1) (Nat.cast_nonneg _)
end

/-- Maps that commute with the operations used in the formulas. -/
structure Hm (α γ : Type) [Add α] [Sub α] [Mul α] [Cst α] [Add γ] [Sub γ] [Mul γ] [Cst γ] where
  f : α → γ
  ad : ∀ a b, f (a+b) = f a + f b
  su : ∀ a b, f (a-b) = f a - f b
  mu : ∀ a b, f (a*b) = f a * f b
  cs : ∀ n d, f (cst n d) = cst n d
attribute [scoped simp] Hm.ad Hm.su Hm.mu Hm.cs

noncomputable def real {β : Type} (R : Ring β) (x : ℕ → ℝ) : Hm (Gh R x) ℝ :=
  ⟨Gh.r,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
noncomputable def poly {β : Type} (R : Ring β) (x : ℕ → ℝ) : Hm (Gh R x) (Po R) :=
  ⟨Gh.a,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

/-- Bits per coefficient and number of coefficients in the packed variable. -/
def bits : ℕ := 1536
def slots : ℕ := 20
lemma pack_mono (K D : ℕ) : Mono (pack K D) := by
  intro n n' d h k
  have k : (Nat.blt (2*n) (2^K) && Nat.blt d D) = true := k
  change (Nat.blt (2*n') (2^K) && Nat.blt d D) = true
  simp only [Bool.and_eq_true,Nat.blt_eq] at k ⊢
  exact ⟨by omega,k.2⟩
noncomputable def R1 : Ring ℕ := pack bits slots
lemma mono1 : Mono R1 := pack_mono _ _
noncomputable def R2 := lift R1 mono1
lemma mono2 : Mono R2 := lift_mono _ _
noncomputable def R3 := lift R2 mono2
lemma mono3 : Mono R3 := lift_mono _ _
noncomputable def R4 := lift R3 mono3
lemma mono4 : Mono R4 := lift_mono _ _
noncomputable def R5 := lift R4 mono4
lemma mono5 : Mono R5 := lift_mono _ _
noncomputable def R6 := lift R5 mono5
lemma vars4 : vars 4 _ R4 := vars_lift _ _ 3 (vars_lift _ _ 2 (vars_lift _ _ 1 (vars_pack _ _)))
lemma vars6 : vars 6 _ R6 := vars_lift _ _ 5 (vars_lift _ _ 4 vars4)
end LateSign

namespace LateSign
open ClockFive ClockExit
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

section poly
variable {α : Type} [Add α] [Sub α] [Mul α] [Cst α]

def one : α := cst 1 0
def pw (a : α) : ℕ → α
  | 0 => one
  | 1 => a
  | n+2 => a * pw a (n+1)

/-- Weighted degree of a triple of features. -/
def wt3 (i : Fin 5 × Fin 5 × Fin 5) : ℕ :=
  let f := fun j : Fin 5 => ([0,1,0,2,3] : List ℕ).getD j.val 0
  f i.1 + f i.2.1 + f i.2.2

def sym3 (i : Fin 5 × Fin 5 × Fin 5) (a b c : Fin 5 → α) : α :=
  cst 1 5 * (a i.1*(b i.2.1*c i.2.2+b i.2.2*c i.2.1) + a i.2.1*(b i.1*c i.2.2+b i.2.2*c i.1) +
    a i.2.2*(b i.1*c i.2.1+b i.2.1*c i.1))

/-- A symmetric trilinear price, made homogeneous of degree `m` with `h`. -/
def comb (h : α) (m : ℕ) (a b c : Fin 5 → α) : List α → List (Fin 5 × Fin 5 × Fin 5) → α
  | v :: vs, i :: is => v*(pw h (m-wt3 i)*sym3 i a b c) + comb h m a b c vs is
  | _, _ => cst 0 0

/-- The row of one retirement time `s` in units of `h`; `v` marks the live atom. -/
def pinrow (h s : α) (v : Bool) : Fin 5 → α :=
  fun i => match i with
    | 0 => one
    | 1 => s
    | 2 => if v then one else cst 0 0
    | 3 => s*(h-s)
    | 4 => s*(s*(h-s))

def rawF (h l m n r : α) : α :=
  cst 1 3*pw h 4 + cst 1 11*pw l 4 + cst 1 5*(l*pw m 3) + cst 1 1*(l*m*pw n 2) - l*m*n*r
def echoF (h a b c : α) : α :=
  cst 1 3*pw h 3 + cst 1 11*pw a 3 + cst 1 5*(a*pw b 2) - cst 1 1*(a*b*c)

/-- `Y` times the kernel, homogeneous of degree four in the times, for the position `p` of the common time. -/
def formF (p : ℕ) (e Y g h T A D E : α) : α :=
  Y*(h*echoF h A D E) +
  (match p with
    | 0 => e*(T*(cst 1 11*pw T 3 + cst 1 11*pw A 3 + cst 1 2*(A*pw D 2) - cst 1 1*(A*D*E)))
    | 1 => e*(T*A*(cst 1 5*pw T 2 + cst 1 2*pw D 2 - cst 1 1*(D*E)))
    | 2 => e*(cst 1 1*(T*A*D*(T-E)))
    | _ => cst 0 0) -
  g*(match p with
    | 0 => rawF h T A D E
    | 1 => rawF h A T D E
    | 2 => rawF h A D T E
    | _ => rawF h A D E T)

def lineL (x : α) : List α → List α → List α
  | a :: as, b :: bs => (a+b*x) :: lineL x as bs
  | _, _ => []

/-- Difference of the two sides of the ordered inequality, at one end of the common interval. -/
def ordF (p : ℕ) (va vb vc : Bool) (e qh Y g h t a b c : α) (A0 A1 : List α)
    (I0 I1 : List (Fin 5 × Fin 5 × Fin 5)) : α :=
  let k := cst 21 49*(e*e) + cst 59 499*(qh*e) + cst 461 999*(qh*qh)
  let z := cst 21 49*(e*(e-qh))
  let ra := pinrow h a va
  let rb := pinrow h b vb
  let rc := pinrow h c vc
  pw k 4*(comb h 5 ra rb rc A0 I0 + t*comb h 4 ra rb rc A1 I1) -
    h*formF p e Y g (k*h) (k*h-z*t) (k*h-z*a) (k*h-z*b) (k*h-z*c) -
    cst 77 999999999999*(e*(pw k 4*pw h 5))
end poly

/-! ### Reading the expressions as real polynomials -/
section den
variable {α γ : Type} [Add α] [Sub α] [Mul α] [Cst α] [Add γ] [Sub γ] [Mul γ] [Cst γ] (φ : Hm α γ)
@[scoped simp] lemma den_one : φ.f one = one := by simp [one]
@[scoped simp] lemma den_pw (a : α) (n : ℕ) : φ.f (pw a n) = pw (φ.f a) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [pw]
  | one => rfl
  | more n _ ih => simp only [pw,Hm.mu,ih]
@[scoped simp] lemma den_sym3 (i) (a b c : Fin 5 → α) :
    φ.f (sym3 i a b c) = sym3 i (fun j => φ.f (a j)) (fun j => φ.f (b j)) (fun j => φ.f (c j)) := by
  simp [sym3]
@[scoped simp] lemma den_comb (h : α) (m : ℕ) (a b c : Fin 5 → α) (l : List α) (is) :
    φ.f (comb h m a b c l is) = comb (φ.f h) m (fun j => φ.f (a j)) (fun j => φ.f (b j))
      (fun j => φ.f (c j)) (l.map (φ.f)) is := by
  induction l generalizing is with
  | nil => simp [comb]
  | cons v l ih => cases is with
    | nil => simp [comb]
    | cons i is => simp [comb,ih]
@[scoped simp] lemma den_pinrow (h s : α) (v : Bool) :
    (fun j => φ.f (pinrow h s v j)) = pinrow (φ.f h) (φ.f s) v := by
  funext j; fin_cases j <;> cases v <;> simp [pinrow]
@[scoped simp] lemma den_raw (h l m n r : α) :
    φ.f (rawF h l m n r) = rawF (φ.f h) (φ.f l) (φ.f m) (φ.f n) (φ.f r) := by simp [rawF]
@[scoped simp] lemma den_echo (h a b c : α) :
    φ.f (echoF h a b c) = echoF (φ.f h) (φ.f a) (φ.f b) (φ.f c) := by simp [echoF]
lemma den_form (p : ℕ) (e Y g h T A D E : α) : φ.f (formF p e Y g h T A D E) =
    formF p (φ.f e) (φ.f Y) (φ.f g) (φ.f h) (φ.f T) (φ.f A) (φ.f D) (φ.f E) := by
  unfold formF; split <;> simp
lemma den_lineL (y : α) (l m : List α) :
    (lineL y l m).map (φ.f) = lineL (φ.f y) (l.map (φ.f)) (m.map (φ.f)) := by
  induction l generalizing m with
  | nil => simp [lineL]
  | cons a l ih => cases m with
    | nil => simp [lineL]
    | cons b m => simp [lineL,ih]
lemma den_ord (p va vb vc) (e qh Y g h t a b c : α) (A0 A1 : List α) (I0 I1) :
    φ.f (ordF p va vb vc e qh Y g h t a b c A0 A1 I0 I1) =
      ordF p va vb vc (φ.f e) (φ.f qh) (φ.f Y) (φ.f g) (φ.f h) (φ.f t) (φ.f a)
        (φ.f b) (φ.f c) (A0.map (φ.f)) (A1.map (φ.f)) I0 I1 := by
  simp [ordF,den_form]
end den

/-! ### Link with the kernel -/
noncomputable section
lemma pw_real (a : ℝ) (n : ℕ) : pw a n = a^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [pw,one,cst]
  | one => simp [pw]
  | more n _ ih => simp only [pw,ih]; ring

lemma form_scale (p : ℕ) (e Y g k h T A D E : ℝ) :
    formF p e (e*Y) (e*g) (k*h) (k*T) (k*A) (k*D) (k*E) = e*k^4*formF p 1 Y g h T A D E := by
  unfold formF
  split <;> simp only [rawF,echoF,pw_real,cst] <;> ring

lemma form_kernel (p : ℕ) (Y γ t a b c Z : ℝ) (yp : 0 < Y) (ab : a ≤ b) (bc : b ≤ c) (tz : t ≤ Z)
    (hp : (p=0 ∧ t ≤ a) ∨ (p=1 ∧ a ≤ t ∧ t ≤ b) ∨ (p=2 ∧ b ≤ t ∧ t ≤ c) ∨ (p=3 ∧ c ≤ t)) :
    Y*kernel Y γ t a b c Z = formF p 1 Y (Y*γ) 1 (1-t) (1-a) (1-b) (1-c) := by
  rcases hp with ⟨rfl,h⟩|⟨rfl,h,h'⟩|⟨rfl,h,h'⟩|⟨rfl,h⟩
  · simp only [kernel,cprim,continuous,formF,rawF,echoF,pw_real,cst,min_eq_right h,
      min_eq_right (h.trans ab),min_eq_right (h.trans (ab.trans bc)),min_eq_right tz]
    norm_num; field_simp; ring
  · simp only [kernel,cprim,continuous,formF,rawF,echoF,pw_real,cst,min_eq_left h,
      min_eq_right h',min_eq_right (h'.trans bc),min_eq_right tz]
    norm_num; field_simp; ring
  · simp only [kernel,cprim,continuous,formF,rawF,echoF,pw_real,cst,min_eq_left (ab.trans h),
      min_eq_left h,min_eq_right h',min_eq_right tz]
    norm_num; field_simp; ring
  · simp only [kernel,cprim,continuous,formF,rawF,echoF,pw_real,cst,min_eq_left ((ab.trans bc).trans h),
      min_eq_left (bc.trans h),min_eq_left h,min_eq_right tz]
    norm_num; field_simp; ring
end
end LateSign

namespace LateSign
def I0 : List (Fin 5 × Fin 5 × Fin 5) := [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,0,4),(0,1,1),(0,1,2),(0,1,3),(0,1,4),(0,2,2),(0,2,3),(0,2,4),(0,3,3),(0,3,4),(1,1,1),(1,1,2),(1,1,3),(1,1,4),(1,2,2),(1,2,3),(1,2,4),(1,3,3),(2,2,2),(2,2,3),(2,2,4),(2,3,3),(2,3,4)]
def I1 : List (Fin 5 × Fin 5 × Fin 5) := [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,0,4),(0,1,1),(0,1,2),(0,1,3),(0,1,4),(0,2,2),(0,2,3),(0,2,4),(0,3,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,2,4),(2,2,2),(2,2,3),(2,2,4),(2,3,3)]
/-- list, end of the common interval, end of the time interval: multiplier, then the two prices. -/
def book : ℕ → Bool → Bool → ℤ × List ℤ × List ℤ
  | 0, false, false => (5463568113, [30000, 7309295662, 3386088, 858757360, -858757360, -12013943493, -6772176, -9671458213, 262162551, 2786138, 8682629, 339528356, -3033911510, -2904431984, 5166791794, 3386088, 6376268966, 1814810753, -2786138, 50603847, -398814833, 9453562828, 42, -70431027, 1167625141, 4839526919, 7430513311], [-5286252453, 9344109529, -18840893, 4956595851, 3647072367, -5097677641, 52565148, 847888016, -6254273936, -6632083, 100072451, -2107956121, -2229963994, 661784575, -33722018, -2063174326, 6627611, -407974346, 2476650074, 2194, 167695215, -1212969291, -11522683141])
  | 0, false, true => (5359089707, [172674356, 5981242513, -27545342, -1368326714, 850381510, -9429796159, 350834075, 2047922261, -10156225467, -602515049, -4735978096, 2963518101, -8879518386, 48437761, 3772875342, -200021008, -2670029634, 12922332980, 395323675, 2099827720, -7325903789, 11551165290, 83923308, 2678113777, 1275576284, 2610877019, 1789112698], [-4461860350, 6352239803, 27545342, 4568606655, 6574718954, -1409809038, -1475238043, -5677314466, -9148203467, 1151892369, 5917281560, -2009812621, 179500701, -661201946, 706083448, 1014874533, -34859182, 2924801618, 1986461350, -581534778, -5918271593, -137205543, -8096842737])
  | 0, true, false => (5463568113, [30000, 7309295662, 1828155, 858757360, -858757360, -12013943493, -343907, -9671458213, 262162551, -1656201, 7559587, 305113440, 2023506922, -1612705665, 5166791794, -1484247, 6376268966, 1814810753, 2955032, 48814420, -364799848, 3115371961, -1298789, -58586727, 70114638, -2449827453, 4261580288], [-5286252453, 9344109529, -14259095, 4956595851, 3647072367, -5097677641, 32581498, 847888016, -6254273936, 5587187, 84512225, -1552728015, -7933245586, 661784575, -15933061, -2063174326, -11307091, -360299192, 1831577135, 3449724, 139849575, 837715125, 5832922507])
  | 0, true, true => (5736638010, [70762646, 5910332732, -14871776, 112311582, 917619417, -9044563922, -575739627, -4259009008, -6316401693, 302741589, 644797014, 1143178080, -3562897511, 497421082, 3560615162, 2186021864, 2476622938, 5588454681, -3495770987, -4302658259, -1666065040, 5755403905, 1597618596, 3483988156, 988020672, 2340860985, 585853603], [-4528401216, 7037481508, -11760210, 1682124348, 5398671077, -2910708995, 569003252, 4614277724, -7924726696, -299915019, -371740784, -3475372571, 1414181144, 46348346, -2157386519, -2431784483, 3501134980, 1610477646, 6439183489, -1601501301, -2169189104, -2381811276, 344322919])
  | 1, false, false => (5463568113, [30000, 7309295662, 854958, 850841167, -850841167, -12012287293, 44268, -9653638067, 239373803, -1754184, 17690708, 857613610, 1849006257, -1691305962, 5165135593, -899226, 6359740209, 1839620513, 3019739, 6913301, -893909009, 3337012596, -1265512, -19672052, 82584990, -3024072356, 3972792889], [-5283613722, 9330893174, -4706183, 4967925570, 3602619088, -5080817325, 7658181, 865642117, -6180899237, 5442039, 13119088, -2116350042, -7739408447, 655501883, -2329513, -2124491969, -7952565, -145733457, 2387792565, 1888040, 44588048, -238325606, 7199047191])
  | 1, false, true => (5815064424, [25411, 5887265195, -6954963, 67693119, 3273507530, -9206598354, 7653397, -3187807179, -9420295653, 6256530, -120595732, -591649587, 1359038723, 457698849, 3790312227, 137942048, 2207999182, 5919904287, -285698593, -1919376525, 2223604976, -1568454347, 140801241, 1182560189, -791471043, 1301145228, 1138122593], [-4217911907, 6200090338, 6954963, 1460938395, -315244430, -1825439786, -7653397, 4420040467, -590900350, -36256703, 120595732, 679541370, -1338600512, 755840090, -3923729172, -5679281496, 5950068226, 5176700601, -2281262834, -3250707284, -4418104382, 289526398, -2170393175])
  | 1, true, false => (7769191760, [30595, 6762591404, 47070339, 9008580289, -2969975291, -10178972234, -33656445, -21187327713, 2277356057, -60484233, 162920320, 4071122852, -1544200423, 1705572694, 4159983023, -8155109, 10175854800, 1580107654, 52315974, 3832071889, -8130628675, 1911688781, 3692577, -3946971678, 4002087629, 1141703244, -4006761298], [-7155196340, 18549208190, -364615569, -5044377502, 12986801571, -16684550722, 1308154684, 14669944142, -18676948746, -604258823, 1738033741, -13990119307, -7256176736, 5106449785, -917391137, -3441167340, 546697133, -15308999151, 26875204006, 730610802, 10495685352, -9640586440, 7232007213])
  | 1, true, true => (6987081354, [24763, 7760333233, -60213357, 8865083611, -9591205472, -10516012588, -993924895, -22898301924, 21914936987, 866365034, 1374024917, 2237104304, 5417135865, -663704363, 3759986421, 1047830078, 9798179886, -9258238426, -857669820, 10150465287, -14292298734, -6461529838, -3694085, -10841043493, 11498357819, -10337749698, -172440269], [-5545830768, 11666385187, -79033235, -5632082717, 14691965204, -8855994779, 2316708636, 16540904326, -25261101705, -1878246178, -1304342737, -11020580806, -6623796563, 2481092630, -2247199018, 220806724, 1904945295, -27355326301, 39532575012, -21944141, 21063626283, -21184662478, 18744412086])
  | 2, false, false => (4687796923, [30497, 9649169308, -6520476, 49297391, -28755925, -15530035491, 13040952, -9364328414, -1911539545, 2396072, -1418073314, 2889838192, -5730126815, -4281226112, 6601856229, -7289026, 6108623326, 3540089263, 6143581, 1419610413, -2868400961, 13867595354, -8027245, -18902739, -25879548, -5771236531, 14175156907], [-4687797420, 6082526077, 6520476, 6982397994, 1478755925, -757761432, -4426693, 1057891804, -3969954971, 90797, -771901259, -4016647033, -6939030422, -1077413789, 5011999, -4225514034, -28426930, 723232659, 4033938867, 19112487, 169657089, -96608473, 34444495446])
  | 2, false, true => (4422975517, [24776, 8877392918, 23256139, -85031473, 11765266, -13523152281, 138603121, -7121260035, -2974547707, -270700395, -1066952710, 51891608, 6776646958, -384239733, 5454154876, 1091632981, 4153980953, 5088404380, -2241602741, -2180493368, -2478572897, -3659137551, 1259424382, 6879855093, -1975562502, 3877361243, 2471027824], [-3700673720, 3152839632, -118079920, 4559785579, 8191021407, 1941736359, 136945115, -208499198, -15165801976, 128359132, 2541684937, -2654374652, -11187398591, -1861205464, -1275468374, 5639514471, 2398384779, -5238611216, 6023660824, -1268014585, -7652735000, 5322249632, -5721728777])
  | 2, true, false => (4692361381, [30079, 9622915620, 10223393, 5561928, 174857234, -15453862738, -50566982, -10745061338, -1285440437, 7307466, -549981, 5065550166, -1015656152, -6593586459, 6550860256, 38242682, 7563359491, 2650992312, -5206558, 5448873759, -10480952746, 15439268489, -641159, -5410062140, 5401353859, -20839114573, 15699015379], [-4692361460, 6115626450, -9558244, 7032980142, 1262313199, -838498642, 71976750, 3235233195, -3921772251, -18677499, -2934552691, -7471418244, -12390053863, -1027769911, -59571126, -6244809587, 15441258, -2978667149, 15620758396, 1526568, 11378753445, -13657010694, 15264490914])
  | 2, true, true => (4717802514, [25310, 8884978410, -123436926, -106809151, -467836300, -13264468354, -417939251, -8096846868, -2432188479, 348240667, 976246028, 1464977423, -4982768722, 2196366634, 5215039875, 544924779, 4123561977, 6064620147, -351789270, 1639275284, -5549609840, 19138016004, 971923, -1285626923, 2003078800, -10678950513, 3643547327], [-3955776760, 4080671311, 61690467, 5020312857, 3818339930, 926213409, 147603218, -54937296, -6877163023, -151326192, -42144592, -1300690028, -5464032215, -1487581110, 470486681, -1563081028, -1220639480, -1893260150, 2907212442, 687490575, 5060001142, 1647260335, -263847442])
  | 3, false, false => (4692361381, [30595, 9629017395, 4937062, 39774595, -10695448, -15494186929, 16520169, -10775558454, -667532002, -13197147, -41205481, 5658731055, -3839423747, -3488073088, 6584632954, -22210658, 7544849973, 3874011929, 16743323, -100161219, -6972790343, 11219309121, -2792750, 2921676288, -3097493263, -8773283500, 13128939550], [-4692361976, 6109524675, -4937062, 6998767476, 10695448, -770534697, -64423968, 227917564, -4052469134, 33461192, 418454324, -5982563473, 378739232, -1089182363, 73971238, -3482025884, -44720802, -183212491, 7223911969, 6649404, -2950005781, 3211001012, 26396693266])
  | 3, false, true => (4974223701, [24763, 8021510155, -10702581, -27553099, -29415558, -12219808577, -48052621, -911527195, -7368635566, 34728891, -5581459752, 5570763319, -11489687182, -3580059361, 4948955038, 1412764094, -1554126674, 8331107785, -2744988156, 3284295565, -7266168026, 28589649261, 1356250372, 2247395916, 1786025620, -13613676270, 7188826276], [-4170779901, 5152807119, 274991018, 5273217497, 9163385339, 31470703, -1176878798, -5009354487, -9820438022, 343448554, 1796761457, -6478530294, -7513126508, -1426785523, -473508573, 1241341664, 2394813365, 10279873577, -812748873, -1367789314, -2479461395, -2065015243, 37960104857])
  | 3, true, false => (6671438558, [824575535, 7512047723, 258941115, -2512047723, 727688992, -12414984724, -607787393, -2993100725, -3693581628, 74387564, -55277075, 15662806781, -5372485138, 9348403549, 5192979909, 333916115, 9613751879, -2906097934, 10127583, -14741271987, -354217048, -5513360650, -69584984, 7350326475, -8117083119, 22966243450, -34359140276], [-7460832897, 17790505161, -659789748, 33312238469, -23229570018, -14887869610, 1409484659, -58600848524, 46706432908, -41818280, 3262066139, -13098722415, 16227167922, 4276592152, -567597797, 21250163853, -377030769, 10975433413, -5794049857, 238063239, -7249972697, -6454720370, -16651320347])
  | 3, true, true => (5524417813, [24726, 11891807910, -526690998, 11280529150, -13103021172, -17032406530, 763734415, -31985390075, 23900938981, 120674243, 1379037901, 151348092, 6174201456, 3977204766, 6628067295, -224840413, 20222758102, -12590255231, -150764025, -7564013095, 6229520762, -10283371580, 17886778, 3148658560, -3077511175, 5712364028, 17825127076], [-4585959215, 6372812461, 526690998, -5823819825, 13379900661, -1434272275, -763734415, 22303259578, 865497378, -147395287, -1379037901, -28861556564, -16563542826, -723187723, 202156696, -16691923668, 222852503, 7793745512, -3328933040, -42247943, 7574826355, 53226357809, 58397303991])
  | 4, false, false => (5242030228, [71112424, 6472688769, 12599319, -721141761, 968705246, -10071141610, 225275227, -3724676932, -5292979001, -459972802, -378186890, -828328450, -4336167152, 173644825, 4246007672, -768373833, 962825198, 5915964894, 971821132, 1685959168, 89148184, 13766936728, -163482871, 185886087, -119495716, -4527261039, 329424650], [-4236362915, 5659995276, -12599319, 3488570652, 3973875260, -1268526836, -216471802, 2969745036, -7054128905, 463928607, -524425182, 245855150, -4763649649, -700945302, 1332238071, -1686025444, -2236697954, -2762877507, 651836411, 816269797, 1414932337, 497614512, 13967505195])
  | 4, false, true => (5153146820, [78800444, 6527734146, -767431131, -1716819197, 648925482, -10450002143, 2362340468, -1217545820, -3643605149, -819896834, 738095516, -2442506349, -2881538171, -162601364, 4397623784, -1429426741, 4258808946, 5178105535, 491912312, -9200208997, 397182175, 6080766488, 163025844, 5470743155, 406031520, 970362971, 1988045347], [-3573150402, 3140284230, 754731579, 2755285489, 4123721282, 1942625251, -2361428992, 2114107344, -7782442186, 822821525, -612010577, 2314599925, -2152207741, -1919485120, 2244855121, -4784281205, -1974557988, 5957094094, 556919301, 509260133, -3189660679, -851748740, 8785975161])
  | 4, true, false => (5717594858, [174166575, 5601163882, 0, -625042256, 102616711, -9067519111, -1575074, -2755827040, -1712835911, 15924439, 302310164, -1129294542, -3138771606, -3316017883, 4530490734, -2209216637, -641587438, 3425787992, 2196126463, 10658787963, -7620827161, 8026632741, -736123946, -8704920691, 7561344531, -11322067828, 8873407949], [-4680612688, 7612118964, -117858464, 3085467202, 6453500068, -3393601389, 1056114184, 1148846460, -13355556553, -809186779, 116360293, -1850475093, -2410261910, -635249247, 2137420460, 4862162410, -3132633060, -24275558576, 20446048505, 1607921546, 17898271393, -13462594356, 9645180241])
  | 4, true, true => (6034249643, [361641701, 4558797281, -657001437, -2144463420, 3498514615, -7785620392, 2305779095, 7591973396, -11457548364, -1010644160, -5926408103, -1477010525, -11383281898, -125832147, 3337335322, -155336835, -6863139400, 10110471942, -1970843363, 29508248, -1432333989, 7348115510, 1488404685, 5925580956, 1203886480, 18713529177, 79332462], [-4586712482, 6981664536, 657001555, 4974256592, 1474956765, -1515876546, -4036143308, -11082400820, -3053818329, 1873901779, 7488848167, 3711144689, 12492316099, -1170275145, 1721180965, 5846154211, 1467021359, 3859870612, -1071342977, -1737881979, -9013604528, -2837009032, -30120655162])
  | 5, false, false => (5776936385, [24739, 5998555284, 0, 997656197, -1094598988, -9322970476, 191850346, -5693443032, -1304779102, -147702685, 207931534, -191625034, -1712707772, -1591890765, 3856486480, -337456538, 3057494852, 2675893152, 393553834, 4575647444, -4468896730, 5518356102, -115365369, -4933092262, 4736954583, -5725797815, 626509972], [-4511583756, 7025517776, 214642609, 1107482642, 8633406847, -2686177182, 685947793, 5595468658, -12064815318, -1142538608, -3232155760, -3887822017, -7368859345, 69337935, -1554397310, -2745232772, 1623503051, -9295254288, 16553387921, -67285034, 11437372941, -10992880915, 24480385226])
  | 5, false, true => (6055926615, [14357, 4269138851, 0, 534072689, 669612650, -6007825816, -79662495, -2894565421, 1715680749, 55861647, 1814522470, -5096705892, -1459242209, -225696418, 2290131738, 159920209, 1302373944, -1958230366, -210201812, -1882228409, 5240358313, -38702968, 76140872, 162394780, -245608754, 2709238457, 3194236805], [-2990738739, 5660458733, -2266191441, -3070710305, 59660911, -4636347007, 4599129089, 5133505647, -1936946937, -48159690, 3450494879, 2763785237, 2333729655, 1594699416, -2357723680, 3528446994, 161854319, -9092619583, -3418502713, -89154722, 1522009294, 3592801505, 1248732668])
  | 5, true, false => (7033269564, [24739, 7462619397, 162679092, 3763593710, 6170334337, -10429121996, -623212151, -11284088652, -12023963708, 297853968, 975874541, -2602625786, 9525160461, 2395403645, 3951245501, 1539720441, 7582578333, 4249657888, -2280625440, -4944878440, 6697589872, -14233685961, 939666773, 2890740804, -3445393347, 237448928, -1310445492], [-5446924001, 11516044554, -498058919, -1570669941, 2460582555, -8237435115, 1402075450, 7443800505, -5195535433, -503977589, 1599060436, -2122893548, -5996772442, 1917797743, -1939365448, -1863324293, 2642727943, -5941809735, 4947203756, -1093860776, 2400121053, -989469021, 8203204218])
  | 5, true, true => (5757214833, [14357, 11567494793, -3974544522, 2056913515, -16191061295, -17753907797, 8563177542, 9321264098, 7352933643, -614088498, -16705846325, 21419853192, -11971712587, 243743666, 8864792712, -8728822493, -16610471948, 19459181157, 4799695159, 20348137210, -37623310016, 16449629622, -1398237118, -834802393, 6993881169, 2023446526, 4698439641], [-3256178146, -321307487, 3974544522, 1806801371, 36751672518, 7882216478, -8596646603, -13881221347, -51029859297, 715446146, 14807204461, -19358193892, 2623985644, -5993884274, 8653943965, 20102323685, -4919552311, -24086321874, 43075013153, 1460476117, 3216054447, -10740491187, 4617948154])
  | 6, false, false => (4778407368, [24708, 8661504176, -42559075, 350898153, -1052694187, -12964903085, -574144380, -9260017156, -358770949, 529714546, 1434647782, 2289767282, -4206012091, 1064015310, 5119897208, 1743283328, 6310967001, 2105764068, -2709353060, -3557242927, -2769167012, 8071087376, 1088395861, 2523759988, -1053508, -421609928, -472742480], [-4006592028, 4996578212, -647708024, 4415506453, 9281247640, -950223089, 1954678580, -835534400, -15220981942, -436926006, 1957595701, -5652292991, 2783950748, -476368231, -2433550427, 3937896089, 3954669396, 2704164472, 3592527693, -2386949296, -7707908851, -145817418, 2380839568])
  | 6, false, true => (4537744163, [14357, 6916045105, 36530800, -70935408, 9222208230, -9235064920, 1140051319, 3834796996, -25365723936, -1380044692, -2607818344, -3984107622, -20066163756, -387102801, 3386340648, 1131179310, -6325972638, 19653722031, -3327788201, -3871632295, -2252920326, 17347559261, 2363462716, 7252957258, 3591353675, 15023833483, 802351901], [-2323948814, 594500496, -36530800, -14527363, -6799185215, 3197927438, -1013486908, 7617659756, 6764207289, 955962246, -8315931679, 16196640557, 13459913899, -1941564309, -1257743721, -5469838510, 3605799755, 11961529875, -1091860238, -2257340585, -3767549268, -15805934324, -11996687865])
  | 6, true, false => (7278464899, [4165842648, -5651607409, 534307378, -5421376573, 9879504642, 2781559772, -151916974, 12067848256, -25474948905, -543172737, -5006127958, 1308504799, -13730449790, 4513266745, -345363978, -445963691, -8855513797, 16385118629, 670319312, 49749493354, -46704939240, 15891685088, -63573287, -43174289234, 43062757275, 3054006688, 10617485826], [-9570353196, 23809527808, -534307378, 8351522808, 4923371987, -20050734794, 7256928125, -12409389376, -12289437893, -6707051926, -4270871972, -5228949892, -9121506067, 11695735873, -22527143857, 5442341865, 19845016447, -74251473250, 101467966491, -3430834820, 120000000000, -103087182857, 104389246994])
  | 6, true, true => (4748594396, [240908033, 13967163801, -5226701861, -8670264569, 913750589, -20678069133, 7623779851, -712729180, -8258748193, 1460542090, 14407983741, 5978876745, 2857398757, -2320931523, 8116531202, -2342509535, 4470782902, 10816283581, -1569679001, 26120838298, -46500528057, 9715629133, 54568456, -38482997445, 39232009322, -18299368917, 29825675003], [-2454942739, -4619951602, 5226701861, 5998326064, 14972404106, 12405218050, -7675591278, 7214370370, -22732260845, -1345690429, -15012092645, -7673911340, -13763978178, -5826668857, 2447688968, 16978938157, 1570896572, -73367577531, 52498086277, -209476525, 74579410048, -54320954569, 56940953212])
  | 7, false, false => (4393160812, [24726, 8834941296, -6162491, -13713061, 3022657871, -12642623967, -1698590616, -9453530444, -9954344608, 804237348, 1810014418, 2490260994, -4141906701, -5759090226, 4625370260, 1698176504, 3929816435, 11228502866, -767103907, 3553839661, -8727760381, 16782250159, -28762094, -2451965658, 2792869321, 12284619408, 14462622650], [-3437439114, 2354319103, 6162491, 1693022495, 3931716350, 1908814255, 1608939602, 14962359896, -13019811934, -757969221, -8106133419, 3958358850, -9684776265, -1294920130, -1559002143, -6677122637, 1896438937, 504521119, 4480881538, -1193806799, 6618443977, -11978546935, -23745469010])
  | 7, false, true => (4315430851, [409651413, 5999515757, 6444706, -4879213621, 7264245869, -5915118478, -6893636956, -545370237, -11798268099, 3482926461, 6635171631, -4577167062, -2723778048, -4738722479, 329119231, 10991788964, -6818500606, 15633790885, -11710842614, 12260351718, -26930857864, 17820220627, 4120993090, -8585666502, 21148695156, 4219247256, 9665959712], [-3096683170, 2132092105, -6444706, 5239643427, 1762728388, -1273546496, 6953883455, 12625372348, -18392593041, -3516035988, -17578248287, 15588497802, -16907796626, 2075176997, -12035045988, -912234967, 16374028654, -10359938063, 26382169959, -8090185872, 17602556204, -43057746720, -4674813385])
  | 7, true, false => (4867806504, [273280646, 7450488851, 0, -3272624741, 5109210283, -11822871690, 1183003390, 64149499, -5597528222, -1160370943, 7040679235, -17731088961, -7147518609, 7093495, 4884840709, -985862465, 4955700672, -2786554935, 762402993, -19010866383, 27941273455, -1725586930, 200915876, 7850472050, -6090700396, 12141464091, 4895449346], [-4197567903, 5374492861, -234606788, 6284585910, -2513509333, -673848885, -735278097, -4491374000, -1877233307, 1128197904, -5826665981, 16990283779, 1944495384, -350636803, 569925875, 2700955308, -2079346517, 12592195277, -24415948728, 771943565, -8509466832, 10593845650, 19997127916])
  | 7, true, true => (4920179289, [306490765, 6155561364, 0, -2480918848, 1733364085, -7764707658, -3027869689, -1324630104, -1050982257, 1578456826, 2878636478, -4073930179, -6765017937, 817428627, 3101259039, 223313872, -6366596833, 4565004590, 1262632827, 24880810047, -16200404819, 12866815915, -961935209, -19549353848, 15618060833, -15012882493, -1149596815], [-3613712964, 4043315091, 0, 5815504679, 9666549021, -1379041746, 4796571925, 1091788821, -26824209963, -3318711216, -3541419525, -2849448525, -2681130729, -349177406, -2213320891, 14605066741, 872440202, -50346514673, 48270430415, 722349334, 34646414492, -30049344508, 37079277631])
  | _, _, _ => (0,[],[])
/-- The time interval of a list as numerators over 10^8. -/
def lohi : ℕ → ℤ × ℤ
  | 0 => (0,12000000)
  | 1 => (0,12000000)
  | 2 => (0,12000000)
  | 3 => (0,12000000)
  | 4 => (12000000,20000008)
  | 5 => (12000000,32000000)
  | 6 => (12000000,32000000)
  | 7 => (12000000,24000000)
  | _ => (0,0)
/-- Whether the common survival is above the kink. -/
def high : ℕ → Bool
  | 0 => false
  | 1 => true
  | 2 => false
  | 3 => true
  | 4 => false
  | 5 => true
  | 6 => true
  | 7 => false
  | _ => false
def branch : ℕ → Bool
  | 0 => true
  | 1 => true
  | 2 => false
  | 3 => false
  | 4 => true
  | 5 => true
  | 6 => false
  | 7 => false
  | _ => false
end LateSign

namespace LateSign
open ClockFive ClockExit
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

section
variable {α : Type} [Add α] [Sub α] [Mul α] [Cst α]
def coef (l : List ℤ) : List α := l.map fun z => cst z 9999999999
def endY (m : ℕ) (s : Bool) (e qh : α) : α :=
  if s then (if high m then e else cst 29 49*e + cst 21 49*qh)
  else (if high m then cst 29 49*e + cst 21 49*qh else cst 29 49*e)
def timeH (m : ℕ) (x : α) : α := cst (lohi m).1 99999999 + cst (lohi m).2 99999999*x
def mult (m : ℕ) (s : Bool) (x : α) : α :=
  cst (book m s false).1 9999999999 + cst (book m s true).1 9999999999*x
def list0 (m : ℕ) (s : Bool) (x : α) : List α :=
  lineL x (coef (book m s false).2.1) (coef (book m s true).2.1)
def list1 (m : ℕ) (s : Bool) (x : α) : List α :=
  lineL x (coef (book m s false).2.2) (coef (book m s true).2.2)
/-- Ordered inequality for list `m` and end `s` of the common interval. -/
def ordL (m : ℕ) (s : Bool) (p : ℕ) (va vb vc : Bool) (x h t a b c : α) : α :=
  ordF p va vb vc (one+x) (timeH m x) (endY m s (one+x) (timeH m x)) (mult m s x) h t a b c
    (list0 m s x) (list1 m s x) I0 I1
/-- The atoms in terms of the gaps: `j` private atoms are live, `p` is the position of the common time. -/
def ordP (m : ℕ) (s : Bool) (j p : ℕ) (g0 g1 g2 g3 g4 x : α) : α :=
  let c1 := g0+g1
  let c2 := c1+g2
  let c3 := c2+g3
  let c4 := c3+g4
  match j, p with
  | 0, 0 => ordL m s 0 false false false x c4 g0 c1 c2 c3
  | 0, 1 => ordL m s 1 false false false x c4 c1 g0 c2 c3
  | 0, 2 => ordL m s 2 false false false x c4 c2 g0 c1 c3
  | 0, _ => ordL m s 3 false false false x c4 c3 g0 c1 c2
  | 1, 0 => ordL m s 0 false false true x c3 g0 c1 c2 c3
  | 1, 1 => ordL m s 1 false false true x c3 c1 g0 c2 c3
  | 1, _ => ordL m s 2 false false true x c3 c2 g0 c1 c3
  | 2, 0 => ordL m s 0 false true true x c2 g0 c1 c2 c2
  | 2, _ => ordL m s 1 false true true x c2 c1 g0 c2 c2
  | _, _ => ordL m s 0 true true true x c1 g0 c1 c1 c1

def tailF (x t : α) : α :=
  cst 293916543 49999999999*pw x 7 - cst 40166469 999999999*(pw x 6*t) +
    cst 20186985777 249999999999*(pw x 5*pw t 2) - cst 21612213 999999999*(pw x 4*pw t 3) -
    cst 1944769519 49999999999*(pw x 3*pw t 4) + cst 45939033 999999999*(pw x 2*pw t 5) -
    cst 21021021021 49999999999*(x*pw t 6) + cst 62711768229 124999999999*pw t 7
/-- Row of an extreme moment vector, times `t e^2`. -/
def rowF (e k t : α) (i : Fin 5) : Fin 5 → α := fun j =>
  match j with
  | 0 => t*(e*e)
  | 1 => match i with | 0 => cst 0 0 | 1 => t*k | _ => k*e
  | 2 => match i with | 1 => t*k | _ => cst 0 0
  | 3 => match i with | 3 => k*e | _ => cst 0 0
  | 4 => match i with | 4 => k*e | _ => cst 0 0
def surv (e qh : α) (i : Fin 5) : α :=
  match i with | 0 => e | 1 => cst 29 49*e+cst 21 49*qh | _ => cst 29 49*e
def idleF (e k : α) (i : Fin 5) : α :=
  match i with | 0 => e*e | 1 => e*e-k | _ => cst 29 49*(e*e)
def roomC : α := cst (9997^4) (20000^4-1)
def cutF (br : Bool) : α := if br then roomC else cst 249 999*roomC
def delF (br : Bool) : α := if br then roomC else cst 0 0
def meanF (Y x y z : α) : α := cst 1 3*(Y+x+y+z)
def sqF (m Y x y z : α) : α := (Y-m)*(Y-m)+(x-m)*(x-m)+(y-m)*(y-m)+(z-m)*(z-m)
/-- `S = Y P - loss - delta - 21e-9` in degree seven. -/
def scoreF (br : Bool) (e Y x y z : α) : α :=
  let m := meanF Y x y z
  Y*(x*y*z)*pw e 3 - (pw m 4*pw e 3 - tailF (cst 50 20*(e-m)) e) +
    (cst 1 9*e+cst 3 9*(m-cst 29 49*e))*sqF m Y x y z*pw e 4 - (delF br+cst 21 999999999)*pw e 7
def dgF (e qh : α) : α := cst 21 49*(e*e) + cst 59 499*(qh*e) + cst 461 999*(qh*qh)
def jointF (e x1 x2 x3 b1 b2 b3 : α) : α :=
  cst 1 3*(x1*x2*x3*pw e 3+b1*b2*b3) +
    cst 1 11*((x1*x2*b3+x2*x3*b1+x3*x1*b2)*(e*e)+(x1*b2*b3+x2*b3*b1+x3*b1*b2)*e)
/-- The six coefficients in the fast mass. -/
def capF (W w : α) : α := (W-cst 50 20*w)*(cst 999 999*W-cst 461 999*(cst 50 20*w))
def slowF (W w : α) : α := (W-w)*W-capF W w
def KF (W w : α) : α :=
  (W-w)*W*((W-w)*W)+cst 2 0*((W-w)*W*slowF W w)+cst 3 0*(slowF W w*slowF W w)
def JF (W w : α) : α :=
  cst 4 0*((W-w)*W*((W-w)*W)+(W-w)*W*slowF W w+slowF W w*slowF W w)-cst 56 24*pw W 4
def gapF (br : Bool) (W w : α) : α := (cst 10003 19999-cutF br)*W-w
/-- Ends of the intervals of the fast mass in hundredths; the last interval is repeated backwards. -/
def endW (n : ℕ) : ℤ × ℤ := match n with | 0 => (24,30) | 1 => (30,36) | 2 => (36,42) | _ => (42,36)
/-- Terminal budget from its factors. -/
def coreF (full : Bool) (K J U f W w Y g S E T Q s2 R cd t4 e : α) : α :=
  let body := ((K*U+J*(w*W))*Y-J*(w*W)*g)*S*t4 - f*W*K*(Y*cd*E*(t4*e)) - f*J*W*s2
  if full then body +
    R*t4*(f*pw W 5*(cst 28 24*(cst 4 4*(T-Q)-cst 4 24*E)-cst 4 4*Q)-f*w*pw W 4*(cst 13 9*Q))
  else body
def feeF (e k t : α) (i j l : Fin 5) (A : List α) (I : List (Fin 5 × Fin 5 × Fin 5)) : α :=
  comb one 0 (rowF e k t i) (rowF e k t j) (rowF e k t l) A I
def termF (br hi full : Bool) (i j l : Fin 5) (e qh W w c d Y0 Y1 g0 g1 : α)
    (A00 A01 A10 A11 : List α) (I0 I1 : List (Fin 5 × Fin 5 × Fin 5)) : α :=
  let k := dgF e qh
  let t := e-qh
  let x1 := surv e qh i
  let x2 := surv e qh j
  let x3 := surv e qh l
  let b1 := idleF e k i
  let b2 := idleF e k j
  let b3 := idleF e k l
  coreF full (KF W w) (JF W w) (capF W w) (gapF br W w) W w (c*Y0+d*Y1) (c*g0+d*g1)
    (c*scoreF br e Y0 x1 x2 x3+d*scoreF br e Y1 x1 x2 x3) (x1*x2*x3*pw e 3-b1*b2*b3)
    (jointF e x1 x2 x3 b1 b2 b3) (b1*b2*b3)
    (t*(e*e)*((c+d)*(c*feeF e k t i j l A00 I0+d*feeF e k t i j l A10 I0))+
      (c*(e-Y0)+d*(e-Y1))*(cst 50 20*k)*(c*feeF e k t i j l A01 I1+d*feeF e k t i j l A11 I1))
    ((if hi then c else d)*(k-cst 21 49*(e*t))*(c+d)) (c+d) (pw t 4*e) e
def termL (m : ℕ) (full : Bool) (i j l : Fin 5) (n : ℕ) (y c d x : α) : α :=
  termF (branch m) (high m) full i j l (one+x) (timeH m x) (one+y)
    (cst (endW n).1 99+cst (endW n).2 99*y) c d (endY m false (one+x) (timeH m x))
    (endY m true (one+x) (timeH m x)) (mult m false x) (mult m true x)
    (list0 m false x) (list1 m false x) (list0 m true x) (list1 m true x) I0 I1
end

section maps
variable {α γ : Type} [Add α] [Sub α] [Mul α] [Cst α] [Add γ] [Sub γ] [Mul γ] [Cst γ] (φ : Hm α γ)
lemma map_coef (l : List ℤ) : (coef l).map φ.f = coef l := by simp [coef]
lemma map_endY (m s) (e q : α) : φ.f (endY m s e q) = endY m s (φ.f e) (φ.f q) := by
  unfold endY; split <;> split <;> simp
lemma map_time (m) (x : α) : φ.f (timeH m x) = timeH m (φ.f x) := by simp [timeH]
lemma map_mult (m s) (x : α) : φ.f (mult m s x) = mult m s (φ.f x) := by simp [mult]
lemma map_list0 (m s) (x : α) : (list0 m s x).map φ.f = list0 m s (φ.f x) := by
  simp [list0,den_lineL,map_coef]
lemma map_list1 (m s) (x : α) : (list1 m s x).map φ.f = list1 m s (φ.f x) := by
  simp [list1,den_lineL,map_coef]
lemma map_ordL (m s p va vb vc) (x h t a b c : α) : φ.f (ordL m s p va vb vc x h t a b c) =
    ordL m s p va vb vc (φ.f x) (φ.f h) (φ.f t) (φ.f a) (φ.f b) (φ.f c) := by
  simp only [ordL,den_ord,map_endY,map_time,map_mult,map_list0,map_list1,Hm.ad,den_one]
lemma map_ordP (m s j p) (a b c d e x : α) : φ.f (ordP m s j p a b c d e x) =
    ordP m s j p (φ.f a) (φ.f b) (φ.f c) (φ.f d) (φ.f e) (φ.f x) := by
  unfold ordP; dsimp only; split <;> simp only [map_ordL,Hm.ad]
lemma map_rowF (e k t : α) (i : Fin 5) : (fun j => φ.f (rowF e k t i j)) =
    rowF (φ.f e) (φ.f k) (φ.f t) i := by
  funext j; fin_cases i <;> fin_cases j <;> simp [rowF]
lemma map_surv (e q : α) (i) : φ.f (surv e q i) = surv (φ.f e) (φ.f q) i := by
  fin_cases i <;> simp [surv]
lemma map_idle (e k : α) (i) : φ.f (idleF e k i) = idleF (φ.f e) (φ.f k) i := by
  fin_cases i <;> simp [idleF]
lemma map_cut (br) : φ.f (cutF br) = cutF br := by cases br <;> simp [cutF,roomC]
lemma map_del (br) : φ.f (delF br) = delF br := by cases br <;> simp [delF,roomC]
lemma map_score (br) (e Y x y z : α) : φ.f (scoreF br e Y x y z) =
    scoreF br (φ.f e) (φ.f Y) (φ.f x) (φ.f y) (φ.f z) := by
  simp [scoreF,meanF,sqF,tailF,map_del]
lemma map_fee (e k t : α) (i j l) (A : List α) (I) : φ.f (feeF e k t i j l A I) =
    feeF (φ.f e) (φ.f k) (φ.f t) i j l (A.map φ.f) I := by
  simp only [feeF,den_comb,map_rowF,den_one]
lemma map_core (full) (K J U f W w Y g S E T Q s2 R cd t4 e : α) :
    φ.f (coreF full K J U f W w Y g S E T Q s2 R cd t4 e) = coreF full (φ.f K) (φ.f J) (φ.f U) (φ.f f)
      (φ.f W) (φ.f w) (φ.f Y) (φ.f g) (φ.f S) (φ.f E) (φ.f T) (φ.f Q) (φ.f s2) (φ.f R) (φ.f cd)
      (φ.f t4) (φ.f e) := by
  cases full <;> simp [coreF]
lemma map_termL (m full i j l n) (y c d x : α) : φ.f (termL m full i j l n y c d x) =
    termL m full i j l n (φ.f y) (φ.f c) (φ.f d) (φ.f x) := by
  have hR (h : Bool) : φ.f (if h then c else d) = if h then φ.f c else φ.f d := by cases h <;> rfl
  simp only [termL,termF,map_core,map_score,map_fee,map_surv,map_idle,map_endY,map_time,map_mult,
    map_list0,map_list1,map_cut,hR,KF,JF,capF,slowF,gapF,dgF,jointF,Hm.ad,Hm.su,Hm.mu,Hm.cs,den_pw,den_one]
end maps

/-! ### The finite checks -/
noncomputable def ordOK (m : ℕ) (s : Bool) : Bool :=
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,0),(2,1),(3,0)].all fun (j,p) =>
    (ordP m s j p (Po.var R6 0) (Po.var R6 1) (Po.var R6 2) (Po.var R6 3) (Po.var R6 4) (Po.var R6 5)).good
def triples : List (Fin 5 × Fin 5 × Fin 5) :=
  [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,0,4),(0,1,1),(0,1,2),(0,1,3),(0,1,4),(0,2,2),(0,2,3),(0,2,4),
   (0,3,3),(0,3,4),(0,4,4),(1,1,1),(1,1,2),(1,1,3),(1,1,4),(1,2,2),(1,2,3),(1,2,4),(1,3,3),(1,3,4),
   (1,4,4),(2,2,2),(2,2,3),(2,2,4),(2,3,3),(2,3,4),(2,4,4),(3,3,3),(3,3,4),(3,4,4),(4,4,4)]
noncomputable def termOK (m : ℕ) : Bool :=
  triples.all fun (i,j,l) => [false,true].all fun b => [0,1,2,3].all fun n =>
    (termL m b i j l n (Po.var R4 0) (Po.var R4 1) (Po.var R4 2) (Po.var R4 3)).good

lemma ordP_nonneg (m s) (h : ordOK m s = true) (j p : ℕ)
    (hj : (j,p) ∈ [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,0),(2,1),(3,0)])
    (a b c d e x : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hx : 0 ≤ x) :
    0 ≤ ordP m s j p a b c d e x := by
  let v : ℕ → ℝ := fun i => match i with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => x | _ => 0
  have hv : ∀ i, 0 ≤ v i := by
    intro i; dsimp only [v]; split <;> first | assumption | exact le_rfl
  let g (i : ℕ) (hi : i < 6) : Gh R6 v := Gh.var 6 vars6 i hi
  have good := List.all_eq_true.mp h _ hj
  have k := Gh.nonneg hv (ordP m s j p (g 0 (by omega)) (g 1 (by omega)) (g 2 (by omega))
    (g 3 (by omega)) (g 4 (by omega)) (g 5 (by omega))) (by
      have e := map_ordP (poly R6 v) m s j p (g 0 (by omega)) (g 1 (by omega)) (g 2 (by omega))
        (g 3 (by omega)) (g 4 (by omega)) (g 5 (by omega))
      exact (congrArg Po.good e).trans good)
  have e := map_ordP (real R6 v) m s j p (g 0 (by omega)) (g 1 (by omega)) (g 2 (by omega))
        (g 3 (by omega)) (g 4 (by omega)) (g 5 (by omega))
  exact k.trans_eq e

lemma termL_nonneg (m) (h : termOK m = true) (full : Bool) (i j l : Fin 5) (hi : (i,j,l) ∈ triples)
    (n : ℕ) (hn : n ∈ [0,1,2,3]) (y c d x : ℝ) (hy : 0 ≤ y) (hc : 0 ≤ c) (hd : 0 ≤ d) (hx : 0 ≤ x) :
    0 ≤ termL m full i j l n y c d x := by
  let v : ℕ → ℝ := fun i => match i with | 0 => y | 1 => c | 2 => d | 3 => x | _ => 0
  have hv : ∀ i, 0 ≤ v i := by
    intro i; dsimp only [v]; split <;> first | assumption | exact le_rfl
  let g (i : ℕ) (hi : i < 4) : Gh R4 v := Gh.var 4 vars4 i hi
  have good := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h _ hi) full
    (by cases full <;> simp)) n hn
  have k := Gh.nonneg hv (termL m full i j l n (g 0 (by omega)) (g 1 (by omega)) (g 2 (by omega))
    (g 3 (by omega))) (by
      have e := map_termL (poly R4 v) m full i j l n (g 0 (by omega)) (g 1 (by omega)) (g 2 (by omega))
        (g 3 (by omega))
      exact (congrArg Po.good e).trans good)
  exact k.trans_eq (map_termL (real R4 v) m full i j l n (g 0 (by omega)) (g 1 (by omega))
    (g 2 (by omega)) (g 3 (by omega)))
end LateSign

namespace LateSign
/-- All sign checks of the eight price lists. -/
def signs : Prop := ∀ m < 8, ordOK m false = true ∧ ordOK m true = true ∧ termOK m = true

lemma dig_of (B f n : ℕ) (h : ∀ i < f, 2*(n/B^i%B) < B) : dig B f n = true := by
  induction f generalizing n with
  | zero => rfl
  | succ f ih =>
    have a : Nat.blt (2*(n%B)) B = true := Nat.blt_eq.mpr (by simpa using h 0 (Nat.succ_pos f))
    have b := ih (n/B) (fun i hi => by
      have := h (i+1) (by omega)
      rwa [pow_succ',← Nat.div_div_eq_div_mul] at this)
    change (Nat.blt (2*(n%B)) B && dig B f (n/B)) = true
    rw [a,b]; rfl
lemma ev_sum (B : ℤ) (l : List ℤ) : ev B l = ∑ i : Fin l.length, l.get i*B^i.val := by
  induction l with
  | nil => simp [ev]
  | cons c l ih =>
    rw [ev,ih,Finset.mul_sum]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [List.get_eq_getElem,Fin.val_zero,List.getElem_cons_zero,pow_zero,mul_one,Fin.val_succ,
      List.getElem_cons_succ]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
lemma rv_sum (x : ℝ) (l : List ℤ) : rv x l = ∑ i : Fin l.length, (l.get i:ℝ)*x^i.val := by
  induction l with
  | nil => simp [rv]
  | cons c l ih =>
    rw [rv,ih,Finset.mul_sum]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [List.get_eq_getElem,Fin.val_zero,List.getElem_cons_zero,pow_zero,mul_one,Fin.val_succ,
      List.getElem_cons_succ]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
lemma nrm_sum (l : List ℤ) : nrm l = (l.map Int.natAbs).sum := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [nrm,ih]
end LateSign

/-- The module also holds the polynomial arithmetic and the price lists used by the sign checks of condorcet_clock_late_rules. -/
theorem condorcet_clock_residue_sign (B f n : ℕ) (l : List ℤ) (x : ℝ) (hx : 0 ≤ x) (hl : l.length ≤ f) (hs : 2*(l.map Int.natAbs).sum < B) (hd : ∀ i < f, 2*(n/B^i % B) < B) (h : (∑ i : Fin l.length, l.get i*(B:ℤ)^i.val) ≡ (n:ℤ) [ZMOD (B:ℤ)^f]) : 0 ≤ ∑ i : Fin l.length, (l.get i:ℝ)*x^i.val := by
  rw [← LateSign.rv_sum]
  rw [← LateSign.ev_sum] at h
  rw [← LateSign.nrm_sum] at hs
  exact LateSign.digits_nonneg B (by omega) x hx f l n h hs hl (LateSign.dig_of B f n hd)
