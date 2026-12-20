import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicDoublePair
import AFTD.Kb.NumberTheory.SternDiatomicEvenNeighbors
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicFilteredBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicFilteredPowers
import AFTD.Kb.Tcs.CslibURMStateExt
import AFTD.Kb.Tcs.V

/-!
# stern_diatomic_filtered_automatic

Topic: elementary_number_theory   Node: 28dcddc4b61a

Provenance: original. Related work: OP-3911, arXiv:2612.26228 §5.1, Conjectures 5.1 and 5.2. Fixed-precision approach to the three-term filter, whose shift-four case controls ordinary determinants on the dyadic grid. Compare arXiv:1806.05864 and https://hexagonmath.org/pdf/2611.00101v1 on automaticity for other sequence families.

For every pair of natural numbers p,h, define t(i) by adding the values of the diatomic sequence at i,i+1,i+2, taking natural number division of that sum by two, then reducing in the ring of integers modulo 2^(p+1). Let f(n) be the determinant in that ring of the n by n matrix whose entry in zero-based row i and column j is t(i+j+h), including the empty matrix for n=0. There exist a natural number d and a function s from the natural numbers to the finite set of numbers less than d such that for all natural numbers a,b with s(a)=s(b), simultaneously s(2a)=s(2b), s(2a+1)=s(2b+1), and f(a)=f(b).
-/

namespace DiatomicState
open Matrix DiatomicBinary
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 2800
abbrev Z (p : ℕ) := ZMod (2^(p+1))
abbrev V (p n : ℕ) := Fin n → Z p
variable {p n m : ℕ}

def K (p n : ℕ) : Matrix (Fin n) (Fin n) (Z p) := of fun i j => half (i.val+j.val)
def A (p n : ℕ) (d : ℕ) : Matrix (Fin n) (Fin n) (Z p) :=
  of fun i j => sternDiatomic (i.val+j.val+d)
def solve (x : V p n) := (K p n)⁻¹ *ᵥ x
def step (c : Bool) (x : V p n) := solve (A p n c.toNat *ᵥ x)
def unitV (p : ℕ) (i : Fin n) : V p n := fun j => if j=i then 1 else 0
def run : List Bool → V p n → V p n
  | [], x => x
  | c::w, x => run w (step c x)

lemma run_append (w u : List Bool) (x : V p n) :
    run (w++u) x = run u (run w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih => exact ih _

lemma run_add (w : List Bool) (x y : V p n) :
    run w (x+y)=run w x+run w y := by
  induction w generalizing x y with
  | nil => rfl
  | cons c w ih => simp only [run,step,solve,mulVec_add,ih]

lemma run_scale (w : List Bool) (a : Z p) (x : V p n) :
    run w (a • x)=a • run w x := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih => simp only [run,step,solve,mulVec_smul,ih]

lemma run_sub (w : List Bool) (x y : V p n) :
    run w (x-y)=run w x-run w y := by
  induction w generalizing x y with
  | nil => rfl
  | cons c w ih => simp only [run,step,solve,mulVec_sub,ih]

def low (p : ℕ) : Z p →+* ZMod 2 := ZMod.castHom (dvd_pow_self 2 (by omega : p+1≠0)) _
lemma evenVal {x : Z p} (h : low p x=0) : ∃ y, x=(2:Z p)*y := by
  have e : (x.val : ZMod 2)=0 := by
    rw [← map_natCast (low p), ZMod.natCast_zmod_val,h]
  obtain ⟨y,hy⟩ := (CharP.cast_eq_zero_iff (ZMod 2) 2 x.val).mp e
  refine ⟨y,?_⟩
  have a:=congrArg (fun i:ℕ=>(i:Z p)) hy
  simpa using a

def sumAt (x : V p n) (i : ℕ) := ∑ j : Fin n, (sternDiatomic (i+j.val):Z p)*x j
lemma circ (x : V p n) (i : ℕ) :
    low p (sumAt x i) + low p (sumAt x (i+1)) + low p (sumAt x (i+2))=0 := by
  simp only [sumAt,map_sum,map_mul,map_natCast,← Finset.sum_add_distrib,← add_mul]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [show i+1+j.val=i+j.val+1 by omega,show i+2+j.val=i+j.val+2 by omega]
  exact mul_eq_zero_of_left (period _) _

def tag (c : Bool) (x : V p n) : ZMod 2 × ZMod 2 :=
  (low p (sumAt x c.toNat),low p (sumAt x (c.toNat+1)))
lemma step_pair {x y : V p n} {c d : Bool} (h : tag c x=tag d y) :
    ∃ z : V p n, step c x-step d y=(2:Z p) • z := by
  have he (i : ℕ) : low p (sumAt x (c.toNat+i))=low p (sumAt y (d.toNat+i)) ∧
      low p (sumAt x (c.toNat+i+1))=low p (sumAt y (d.toNat+i+1)) := by
    induction i with
    | zero => exact Prod.mk.inj h
    | succ i ih =>
      rw [← Nat.add_assoc,← Nat.add_assoc]
      exact ⟨ih.2, by linear_combination circ x (c.toNat+i) - circ y (d.toNat+i) - ih.1 - ih.2⟩
  have hh (i : Fin n) : ∃ a : Z p, (A p n c.toNat *ᵥ x - A p n d.toNat *ᵥ y) i=2*a := by
    apply evenVal
    rw [Pi.sub_apply,map_sub,sub_eq_zero]
    convert (he i.val).1 using 2 <;> simp only [A,of_apply,mulVec,dotProduct,sumAt] <;>
      apply Finset.sum_congr rfl <;> intro j _ <;> congr 3 <;> omega
  choose z hz using hh
  refine ⟨solve z,?_⟩
  have e : A p n c.toNat *ᵥ x - A p n d.toNat *ᵥ y=(2:Z p) • z := funext hz
  rw [step,step,solve,solve,solve,←mulVec_sub,e,mulVec_smul]

lemma compress (w : List Bool) (hw : 17≤w.length) (x : V p n) (y : V p m) :
    ∃ t u v : List Bool, w=t++v ∧ u.length<t.length ∧ t.length≤17 ∧
      (∃ a : V p n, run t x-run u x=(2:Z p) • a) ∧
      (∃ b : V p m, run t y-run u y=(2:Z p) • b) := by
  let key := fun i : Fin 17 =>
    (tag (w[i.val]'(by omega)) (run (w.take i.val) x),
     tag (w[i.val]'(by omega)) (run (w.take i.val) y))
  have coll : ∃ i j, i < j ∧ key i=key j := by
    have hk : ¬Function.Injective key := by
      intro hi
      have := Fintype.card_le_of_injective key hi
      simp [ZMod.card] at this
    rw [Function.Injective] at hk
    push Not at hk
    obtain ⟨i,j,h,hne⟩:=hk
    rcases ne_iff_lt_or_gt.mp hne with h1|h1
    · exact ⟨i,j,h1,h⟩
    · exact ⟨j,i,h1,h.symm⟩
  obtain ⟨i,j,hij,hkey⟩:=coll
  refine ⟨w.take (j.val+1),w.take (i.val+1),w.drop (j.val+1),
    (List.take_append_drop _ _).symm,by simp only [List.length_take]; omega,
    by simp only [List.length_take]; omega,?_⟩
  rw [List.take_succ_eq_append_getElem (by omega : j.val<w.length),
      List.take_succ_eq_append_getElem (by omega : i.val<w.length)]
  simp only [run_append,run]
  exact ⟨step_pair (congrArg Prod.fst hkey.symm),step_pair (congrArg Prod.snd hkey.symm)⟩

def same (i : Fin n) (j : Fin m) (x : V p n) (y : V p m) (w : List Bool) :=
  run w x i=run w y j

lemma enough (i : Fin n) (j : Fin m) (b : ℕ) (a : Z p) (ha : a*2^b=0)
    (x : V p n) (y : V p m)
    (short : ∀ w : List Bool, w.length ≤ 17*b → same i j (a • x) (a • y) w)
    (w : List Bool) : same i j (a • x) (a • y) w := by
  induction b generalizing a x y w with
  | zero =>
    simp only [pow_zero,mul_one] at ha
    rw [same,run_scale,run_scale,ha,zero_smul,zero_smul];rfl
  | succ b ih =>
    have recu (l : ℕ) (w : List Bool) (hw : w.length=l) : same i j (a • x) (a • y) w := by
      induction l using Nat.strong_induction_on generalizing w with
      | h l hl =>
        by_cases h : w.length ≤ 17*(b+1)
        · exact short w h
        obtain ⟨t,u,v,rfl,htu,ht,⟨z,hz⟩,⟨r,hr⟩⟩:=compress w (by omega) x y
        have diff (q : List Bool) :
            same i j ((a*2) • z) ((a*2) • r) q ↔
              run (t++q) (a • x) i - run (u++q) (a • x) i =
              run (t++q) (a • y) j - run (u++q) (a • y) j := by
          simp only [same,mul_smul,←hz,←hr,run_scale,run_sub,run_append,Pi.smul_apply,
            Pi.sub_apply,smul_eq_mul,mul_sub]
        have e (q : List Bool) (hq : q.length≤17*b) : same i j ((a*2) • z) ((a*2) • r) q := by
          rw [diff]
          exact congrArg₂ (· - ·) (short (t++q) (by simp only [List.length_append];omega))
            (short (u++q) (by simp only [List.length_append];omega))
        have hv := (diff v).mp (ih (a*2) (by rw [mul_assoc,← pow_succ',ha]) z r e v)
        have hu := hl (u++v).length (by simp only [List.length_append] at *;omega) _ rfl
        unfold same at hu ⊢
        exact sub_left_inj.mp (by rw [hu] at hv;exact hv)
    exact recu _ w rfl

end
end DiatomicState
namespace DiatomicState
open Matrix DiatomicBinary
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 2800
variable {p n m l : ℕ}
def Reg (p n : ℕ) := IsUnit (K p n).det

lemma reg (p : ℕ) (hn : ∃ k, 1≤k ∧ n=4*k) : Reg p n := by
  obtain ⟨k,hk,rfl⟩:=hn
  let d := (K p (4*k)).det
  have h : low p d ≠ 0 := by
    dsimp only [d]
    rw [RingHom.map_det]
    convert regularG 0 k hk 0 (4*k) (by decide) (.inr (by simp)) using 2
    ext i j
    simp [K,LUMoment.hankel,b]
  change IsUnit d
  rw [← ZMod.natCast_zmod_val d,ZMod.isUnit_iff_coprime,Nat.coprime_pow_right_iff (by omega : 0<p+1)]
  have he : (d.val:ZMod 2)≠0 := by rw [←map_natCast (low p),ZMod.natCast_zmod_val]; exact h
  exact (ZMod.isUnit_iff_coprime _ _).mp (isUnit_iff_ne_zero.mpr he)

lemma Reg.inv (h : Reg p n) (x : V p n) : solve (K p n *ᵥ x)=x := by
  rw [solve,mulVec_mulVec,nonsing_inv_mul _ h,one_mulVec]
lemma Reg.mul (h : Reg p n) (x : V p n) : K p n *ᵥ solve x=x := by
  rw [solve,mulVec_mulVec,mul_nonsing_inv _ h,one_mulVec]
lemma Reg.inj (h : Reg p n) : Function.Injective (solve (n:=n) (p:=p)) :=
  Function.LeftInverse.injective h.mul
lemma Reg.kinj (h : Reg p n) : Function.Injective ((K p n).mulVec) :=
  Function.LeftInverse.injective h.inv

abbrev Rel (p n m : ℕ) := V p n → V p m → Prop
structure Closed (r : Rel p n m) : Prop where
  zero : r 0 0
  add : ∀ {x y z w}, r x y → r z w → r (x+z) (y+w)
  scale : ∀ (a : Z p) {x y}, r x y → r (a • x) (a • y)

def edge (l : ℕ) (i : Fin n) (j : Fin m) :=
  (i.val=j.val ∧ i.val < l) ∨ (n-i.val=m-j.val ∧ n-i.val ≤ l)
def rows (r : Rel p n m) : Rel p n m := fun x y => r (solve x) (solve y)

structure Good (l : ℕ) (r : Rel p n m) : Prop extends Closed r where
  obs : ∀ {x y} {i : Fin n} {j : Fin m}, r x y → edge l i j → x i=y j
  seed : ∀ {i : Fin n} {j : Fin m}, edge l i j → rows r (unitV p i) (unitV p j)
  lift : ∀ (d : ℕ), d≤1 → ∀ {x y}, r x y → rows r (A p n d *ᵥ x) (A p m d *ᵥ y)

lemma Closed.minus {r : Rel p n m} (h : Closed r) {x y z w} (a : r x y) (b : r z w) :
    r (x-z) (y-w) := by simpa [sub_eq_add_neg] using h.add a (h.scale (-1) b)
lemma Closed.sum {r : Rel p n m} (h : Closed r) {ι : Type} [Fintype ι]
    (x : ι → V p n) (y : ι → V p m) (hxy : ∀ i, r (x i) (y i)) :
    r (∑ i, x i) (∑ i, y i) := by
  classical
  suffices ∀ s : Finset ι, r (∑ i ∈ s, x i) (∑ i ∈ s, y i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using h.zero
  | @insert a s ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha];exact h.add (hxy a) ih
lemma Closed.row {r : Rel p n m} (h : Closed r) : Closed (rows r) := by
  constructor
  · simpa [rows,solve] using h.zero
  · intro x y z w a b
    unfold rows solve at *
    rw [mulVec_add,mulVec_add]
    exact h.add a b
  · intro a x y e
    unfold rows solve at *
    rw [mulVec_smul,mulVec_smul]
    exact h.scale a e

def traceRel (p l n m : ℕ) : Rel p n m := fun x y =>
  ∀ (i : Fin n) (j : Fin m), edge l i j → ∀ w, same i j x y w
abbrev Port (l : ℕ) := Fin l ⊕ Fin l
def port (hn : l ≤ n) : Port l → Fin n
  | .inl i => ⟨i.val,by omega⟩
  | .inr i => ⟨n-1-i.val,by omega⟩
lemma ports (hn : l ≤ n) (hm : l ≤ m) (a : Port l) : edge l (port hn a) (port hm a) := by
  cases a with
  | inl i => exact Or.inl ⟨rfl,i.isLt⟩
  | inr i => right; simp only [port];omega
lemma portOf (hn : l ≤ n) (hm : l ≤ m) {i : Fin n} {j : Fin m} (h : edge l i j) :
    ∃ a, i=port hn a ∧ j=port hm a := by
  rcases h with ⟨e,b⟩|⟨e,b⟩
  · exact ⟨.inl ⟨i.val,b⟩,rfl,Fin.ext e.symm⟩
  · refine ⟨.inr ⟨n-1-i.val,by omega⟩,?_,?_⟩ <;> apply Fin.ext <;> simp only [port] <;> omega

def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | k+1 => insert [] (((words k).image (List.cons false)) ∪ ((words k).image (List.cons true)))
lemma inWords {w : List Bool} (h : w.length ≤ l) : w ∈ words l := by
  induction l generalizing w with
  | zero => simp_all [words]
  | succ l ih =>
    cases w with
    | nil => simp [words]
    | cons c w =>
      have hw := ih (w:=w) (by simp only [List.length_cons] at h;omega)
      cases c <;> simp [words,hw]

abbrev State (p l : ℕ) := Port l → Port l → ↥(words (17*(p+1))) → Z p
def signature (p : ℕ) (hn : l ≤ n) : State p l :=
  fun a b w => run w.val (solve (unitV p (port hn a))) (port hn b)
lemma matchSig (hn : l ≤ n) (hm : l ≤ m) (e : signature p hn=signature p hm) :
    Good l (traceRel p l n m) := by
  constructor
  · constructor
    · intro i j he w
      have h (k : ℕ) : run w (0:V p k) = 0 := by
        simpa using run_scale w (0:Z p) (0:V p k)
      simp [same,h]
    · intro x y z t h g i j he w
      simp only [same,run_add,Pi.add_apply]
      exact congrArg₂ (· + ·) (h i j he w) (g i j he w)
    · intro a x y h i j he w
      simp only [same,run_scale,Pi.smul_apply,smul_eq_mul]
      exact congrArg (a * ·) (h i j he w)
  · intro x y i j h he
    exact h i j he []
  · intro i j h u v g w
    obtain ⟨a,rfl,rfl⟩:=portOf hn hm h
    obtain ⟨b,rfl,rfl⟩:=portOf hn hm g
    have hw := enough (port hn b) (port hm b) (p+1) 1
      (by simpa only [Nat.cast_pow,Nat.cast_ofNat,one_mul] using (CharP.cast_eq_zero (Z p) (2^(p+1))))
      (solve (unitV p (port hn a))) (solve (unitV p (port hm a)))
    simp only [one_smul] at hw
    exact hw (fun u hu => congrFun (congrFun (congrFun e a) b) ⟨u,inWords hu⟩) w
  · intro d hd x y h i j he w
    interval_cases d
    · exact h i j he (false::w)
    · exact h i j he (true::w)

lemma signatureEq {r : Rel p n m} (g : Good l r) (hn : l ≤ n) (hm : l ≤ m) :
    signature p hn=signature p hm := by
  funext a b w
  have preserve (u : List Bool) {x y} (e : r x y) : r (run u x) (run u y) := by
    induction u generalizing x y with
    | nil => exact e
    | cons c u ih =>
      exact ih (g.lift c.toNat (by cases c <;> decide) e)
  exact g.obs (preserve w.val (g.seed (ports hn hm a))) (ports hn hm b)
end
end DiatomicState
namespace DiatomicState
open Matrix DiatomicBinary
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 2800
variable {p n m L : ℕ}

def ev (i : Fin n) : Fin (2*n) := DiatomicBlocks.perm n (.inl i)
def od (i : Fin n) : Fin (2*n) := DiatomicBlocks.perm n (.inr i)
def l (x : V p (2*n)) : V p n := fun i => x (ev i)
def r (x : V p (2*n)) : V p n := fun i => x (od i)
lemma part (i : Fin (2*n)) : ∃ j : Fin n, i=ev j ∨ i=od j := by
  obtain ⟨j,rfl⟩ := (DiatomicBlocks.perm n).surjective i
  cases j with
  | inl j => exact ⟨j,Or.inl rfl⟩
  | inr j => exact ⟨j,Or.inr rfl⟩
lemma splitMv (f : Fin n → Fin (2*n)) (M : Matrix (Fin (2*n)) (Fin (2*n)) (Z p))
    (x : V p (2*n)) :
    (fun i => (M *ᵥ x) (f i)) = M.submatrix f ev *ᵥ l x + M.submatrix f od *ᵥ r x := by
  funext i
  rw [mulVec,dotProduct,← (DiatomicBlocks.perm n).sum_comp (fun j => M (f i) j*x j),
    Fintype.sum_sum_type]
  rfl
lemma lMv (M : Matrix (Fin (2*n)) (Fin (2*n)) (Z p)) (x : V p (2*n)) :
    l (M *ᵥ x) = M.submatrix ev ev *ᵥ l x + M.submatrix ev od *ᵥ r x := splitMv ev M x
lemma rMv (M : Matrix (Fin (2*n)) (Fin (2*n)) (Z p)) (x : V p (2*n)) :
    r (M *ᵥ x) = M.submatrix od ev *ᵥ l x + M.submatrix od od *ᵥ r x := splitMv od M x
lemma full (p n : ℕ) : A p n 2 = (2:Z p) • K p n - A p n 0 - A p n 1 := by
  ext i j
  simp only [A,K,of_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Nat.add_zero]
  have h := congrArg (fun t : ℕ => (t:Z p)) (twice (i.val+j.val))
  push_cast at h
  linear_combination h

lemma dec (p n : ℕ) :
    (K p (2*n)).submatrix ev ev = A p n 0 + A p n 1 ∧
    (K p (2*n)).submatrix ev od = K p n + A p n 1 ∧
    (K p (2*n)).submatrix od ev = K p n + A p n 1 ∧
    (K p (2*n)).submatrix od od = (2:Z p) • K p n - A p n 0 ∧
    (A p (2*n) 0).submatrix ev ev = A p n 0 ∧
    (A p (2*n) 0).submatrix ev od = A p n 0 + A p n 1 ∧
    (A p (2*n) 0).submatrix od ev = A p n 0 + A p n 1 ∧
    (A p (2*n) 0).submatrix od od = A p n 1 ∧
    (A p (2*n) 1).submatrix ev ev = A p n 0 + A p n 1 ∧
    (A p (2*n) 1).submatrix ev od = A p n 1 ∧
    (A p (2*n) 1).submatrix od ev = A p n 1 ∧
    (A p (2*n) 1).submatrix od od = A p n 1 + A p n 2 := by
  have e (i : Fin n) : (ev i).val=2*i.val := rfl
  have o (i : Fin n) : (od i).val=2*i.val+1 := rfl
  have se (i : ℕ) := (stern_diatomic_double_pair i).1
  have so (i : ℕ) := (stern_diatomic_double_pair i).2
  repeat' apply And.intro
  all_goals
    ext i j
    simp only [A,K,submatrix_apply,of_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,e,o,Nat.add_zero]
    have h := congrArg (fun t : ℕ => (t:Z p)) (twice (i.val+j.val))
    push_cast at h
    simp only [show 2*i.val+2*j.val=2*(i.val+j.val) by omega,
      show 2*i.val+(2*j.val+1)=2*(i.val+j.val)+1 by omega,
      show 2*i.val+1+2*j.val=2*(i.val+j.val)+1 by omega,
      show 2*i.val+1+(2*j.val+1)=2*(i.val+j.val+1) by omega,
      show 2*(i.val+j.val)+1+1=2*(i.val+j.val+1) by omega,
      half_even,half_odd,se,so,Nat.cast_add,show i.val+j.val+1+1=i.val+j.val+2 by omega]
  all_goals first | ring1 | linear_combination h | linear_combination -h

def pair (q : Rel p n m) : Rel p (2*n) (2*m) := fun x y => q (l x) (l y) ∧ q (r x) (r y)
lemma paired {q : Rel p n m} (h : Closed q) : Closed (pair q) where
  zero := ⟨h.zero,h.zero⟩
  add := by
    intro x y z w u v
    exact ⟨h.add u.1 v.1,h.add u.2 v.2⟩
  scale := by
    intro a x y u
    exact ⟨h.scale a u.1,h.scale a u.2⟩
lemma decK {q : Rel p n m} (g : Good L q) (hn : Reg p n) (hm : Reg p m)
    {x : V p (2*n)} {y : V p (2*m)} (h : pair q x y) :
    pair (rows q) (K p (2*n) *ᵥ x) (K p (2*m) *ᵥ y) := by
  have a := g.toClosed.row
  have kk {u v} (hh : q u v) : rows q (K p n *ᵥ u) (K p m *ᵥ v) := by
    rwa [rows,hn.inv,hm.inv]
  obtain ⟨e,f,t,u,_⟩:=dec p n
  obtain ⟨e',f',t',u',_⟩:=dec p m
  simp only [pair,lMv,rMv,e,f,t,u,e',f',t',u',add_mulVec,sub_mulVec,smul_mulVec]
  exact ⟨a.add (a.add (g.lift 0 (by decide) h.1) (g.lift 1 le_rfl h.1))
    (a.add (kk h.2) (g.lift 1 le_rfl h.2)),
    a.add (a.add (kk h.1) (g.lift 1 le_rfl h.1))
    (a.minus (a.scale 2 (kk h.2)) (g.lift 0 (by decide) h.2))⟩

lemma decA {q : Rel p n m} (g : Good L q) (hn : Reg p n) (hm : Reg p m)
    {x : V p (2*n)} {y : V p (2*m)} (h : pair q x y) (d : ℕ) (hd : d≤1) :
    pair (rows q) (A p (2*n) d *ᵥ x) (A p (2*m) d *ᵥ y) := by
  have a := g.toClosed.row
  have kk : rows q (K p n *ᵥ r x) (K p m *ᵥ r y) := by rw [rows,hn.inv,hm.inv];exact h.2
  obtain ⟨_,_,_,_,e,f,t,u,i,j,b,c⟩:=dec p n
  obtain ⟨_,_,_,_,e',f',t',u',i',j',b',c'⟩:=dec p m
  have l0:=g.lift 0 (by decide) h.1
  have l1:=g.lift 1 le_rfl h.1
  have r0:=g.lift 0 (by decide) h.2
  have r1:=g.lift 1 le_rfl h.2
  interval_cases d <;>
    simp only [pair,lMv,rMv,e,f,t,u,i,j,b,c,e',f',t',u',i',j',b',c',full,
      add_mulVec,sub_mulVec,smul_mulVec]
  · exact ⟨a.add l0 (a.add r0 r1), a.add (a.add l0 l1) r1⟩
  · exact ⟨a.add (a.add l0 l1) r1,a.add l1 (a.add r1 (a.minus (a.minus (a.scale 2 kk) r0) r1))⟩

def mix (x : V p (2*n)) : V p (2*n) :=
  fun i => Sum.elim (solve (l x)) (solve (r x)) ((DiatomicBlocks.perm n).symm i)
lemma mixL (x : V p (2*n)) : l (mix x)=solve (l x) := by funext i; simp [l,mix,ev]
lemma mixR (x : V p (2*n)) : r (mix x)=solve (r x) := by funext i; simp [r,mix,od]
lemma mixInj (hn : Reg p n) : Function.Injective (mix (n:=n) (p:=p)) := by
  intro x y h
  have a : l x=l y := hn.inj (by rw [←mixL,←mixL,h])
  have b : r x=r y := hn.inj (by rw [←mixR,←mixR,h])
  funext i
  obtain ⟨j,rfl|rfl⟩:=part i
  · exact congrFun a j
  · exact congrFun b j
lemma mixPair {q : Rel p n m} {x y} (e : pair (rows q) x y) : pair q (mix x) (mix y) := by
  rw [pair,mixL,mixL,mixR,mixR]
  exact e
lemma up {q : Rel p n m} (g : Good L q) (hn : Reg p n) (hm : Reg p m)
    (hn' : Reg p (2*n)) (hm' : Reg p (2*m)) {x y}
    (h : pair (rows q) x y) : rows (pair q) x y := by
  let P := {z : V p (2*n) × V p (2*m) // pair q z.1 z.2}
  let f : P → P := fun z => ⟨(mix (K p (2*n) *ᵥ z.val.1),mix (K p (2*m) *ᵥ z.val.2)),
    mixPair (decK g hn hm z.property)⟩
  have fi : Function.Injective f := by
    intro a b e
    have eq := congrArg Subtype.val e
    exact Subtype.ext (Prod.ext (hn'.kinj (mixInj hn (congrArg Prod.fst eq)))
      (hm'.kinj (mixInj hm (congrArg Prod.snd eq))))
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective fi (⟨(mix x,mix y),mixPair h⟩ : P)
  have eq := congrArg Subtype.val hz
  have a : K p (2*n) *ᵥ z.val.1=x := mixInj hn (congrArg Prod.fst eq)
  have b : K p (2*m) *ᵥ z.val.2=y := mixInj hm (congrArg Prod.snd eq)
  rw [rows,←a,←b,hn'.inv,hm'.inv]
  exact z.property

lemma doubling {q : Rel p n m} (g : Good L q) (hn : Reg p n) (hm : Reg p m)
    (hn' : Reg p (2*n)) (hm' : Reg p (2*m)) : Good (2*L) (pair q) := by
  have co (i : Fin (2*n)) (j : Fin (2*m)) (h : edge (2*L) i j) :
      ∃ a b, edge L a b ∧ ((i=ev a ∧ j=ev b) ∨ (i=od a ∧ j=od b)) := by
    obtain ⟨a,rfl|rfl⟩ := part i <;> obtain ⟨b,rfl|rfl⟩ := part j
    all_goals
      unfold edge at h
      have fe (i : Fin n) : (ev i).val=2*i.val:=rfl
      have fo (i : Fin n) : (od i).val=2*i.val+1:=rfl
      have ge (i : Fin m) : (ev i).val=2*i.val:=rfl
      have go (i : Fin m) : (od i).val=2*i.val+1:=rfl
      simp only [fe,fo,ge,go] at h
    · exact ⟨a,b,by unfold edge;omega,Or.inl ⟨rfl,rfl⟩⟩
    · omega
    · omega
    · exact ⟨a,b,by unfold edge;omega,Or.inr ⟨rfl,rfl⟩⟩
  constructor
  · exact paired g.toClosed
  · intro x y i j h e
    obtain ⟨a,b,t,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩:=co i j e
    · exact g.obs h.1 t
    · exact g.obs h.2 t
  · intro i j e
    apply up g hn hm hn' hm'
    obtain ⟨a,b,t,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩:=co i j e
    · have c {k} (u : Fin k) : l (unitV p (ev u))=unitV p u ∧ r (unitV p (ev u))=0 := by
        constructor <;> funext v <;> simp [l,r,unitV,ev,od]
      rw [pair,(c a).1,(c b).1,(c a).2,(c b).2]
      exact ⟨g.seed t,g.toClosed.row.zero⟩
    · have c {k} (u : Fin k) : l (unitV p (od u))=0 ∧ r (unitV p (od u))=unitV p u := by
        constructor <;> funext v <;> simp [l,r,unitV,ev,od]
      rw [pair,(c a).1,(c b).1,(c a).2,(c b).2]
      exact ⟨g.toClosed.row.zero,g.seed t⟩
  · intro d hd x y h
    exact up g hn hm hn' hm' (decA g hn hm h d hd)
end
end DiatomicState
namespace DiatomicState
open Matrix DiatomicBinary
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 2800
variable {p n m L d : ℕ}
def pre (d : ℕ) (i : Fin n) : Fin (n+d) := Fin.castAdd d i
def post (n : ℕ) (i : Fin d) := Fin.natAdd n i
def cut (d : ℕ) (x : V p (n+d)) : V p n := fun i => x (pre d i)
def pad (d : ℕ) (x : V p n) : V p (n+d) := fun i => if h : i.val < n then x ⟨i.val,h⟩ else 0
lemma padPre (x : V p n) (i : Fin n) : pad d x (pre d i)=x i := by simp [pad,pre]
lemma padPost (x : V p n) (i : Fin d) : pad d x (post n i)=0 := by simp [pad,post]
lemma precases (i : Fin (n+d)) : (∃ j, i=pre d j) ∨ ∃ j, i=post n j := by
  by_cases h : i.val < n
  · exact Or.inl ⟨⟨i.val,h⟩,rfl⟩
  · exact Or.inr ⟨⟨i.val-n,by omega⟩,Fin.ext (by simp only [post,Fin.val_natAdd];omega)⟩
lemma repad {x : V p (n+d)} (h : ∀ i, x (post n i)=0) : pad d (cut d x)=x := by
  funext i
  rcases precases i with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [padPre];rfl
  · rw [padPost,h]
lemma padMv (M : Matrix (Fin (n+d)) (Fin (n+d)) (Z p)) (x : V p n) :
    cut d (M *ᵥ pad d x)=M.submatrix (pre d) (pre d) *ᵥ x := by
  funext i
  rw [cut,mulVec,dotProduct,← finSumFinEquiv.sum_comp (fun j => M (pre d i) j * pad d x j),
    Fintype.sum_sum_type]
  change (∑ j, M (pre d i) (pre d j) * pad d x (pre d j)) +
    (∑ j, M (pre d i) (post n j) * pad d x (post n j)) = _
  simp only [padPre,padPost,mul_zero,Finset.sum_const_zero,add_zero]
  rfl
lemma padK (x : V p n) : cut d (K p (n+d) *ᵥ pad d x)=K p n *ᵥ x := by rw [padMv];rfl
lemma padA (x : V p n) (a : ℕ) : cut d (A p (n+d) a *ᵥ pad d x)=A p n a *ᵥ x := by rw [padMv];rfl

def alter (x : V p (n+d)) (a : Fin d → Z p) :=
  x + ∑ i, a i • unitV p (post n i)
lemma cutAlter (x : V p (n+d)) (a : Fin d → Z p) : cut d (alter x a)=cut d x := by
  funext j
  have h (i : Fin d) : pre d j ≠ post n i := by
    intro e
    have := congrArg Fin.val e
    simp only [pre,post,Fin.val_castAdd,Fin.val_natAdd] at this
    omega
  simp [cut,alter,unitV,Finset.sum_apply,h]
lemma changeEnd (x z : V p (n+d)) (h : cut d z=cut d x) :
    ∃ a, alter x a=z := by
  use fun i => z (post n i)-x (post n i)
  funext j
  rcases precases j with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact congrFun ((cutAlter _ _).trans h.symm) j
  · have ep (i k : Fin d) : post n i=post n k ↔ i=k := by
      simp [post,Fin.ext_iff]
    simp [alter,unitV,Finset.sum_apply,ep]

def sub (q : Rel p (n+d) (m+d)) : Rel p n m := fun x y => q (pad d x) (pad d y)
lemma trimInv (hdle : d≤L) {q : Rel p (n+d) (m+d)} (g : Good (2*L) q) (hn : Reg p n) (hm : Reg p m)
    (hn' : Reg p (n+d)) (hm' : Reg p (m+d)) {x y} (h : rows q x y) :
    rows (sub q) (cut d x) (cut d y) := by
  have tail (i : Fin d) : edge (2*L) (post n i) (post m i) := by
    simp only [edge,post,Fin.val_natAdd];omega
  obtain ⟨a,ha⟩ := changeEnd x (K p (n+d) *ᵥ pad d (solve (cut d x))) (by rw [padK,hn.mul])
  have cl:=g.toClosed.row
  have e : rows q (alter x a) (alter y a) :=
    cl.add h (cl.sum _ _ (fun i => cl.scale _ (g.seed (tail i))))
  rw [rows,ha,hn'.inv] at e
  have hy (i : Fin d) : solve (alter y a) (post m i)=0 := (g.obs e (tail i)).symm.trans (padPost _ _)
  have eq := congrArg (fun v => cut (d:=d) (K p (m+d) *ᵥ v)) (repad hy)
  rw [padK,hm'.mul,cutAlter] at eq
  have he : pad d (solve (cut d y))=solve (alter y a) := by
    rw [←eq,hm.inv,repad hy]
  rw [rows,sub,he]
  exact e

lemma trimming (hdle : d≤L) {q : Rel p (n+d) (m+d)} (g : Good (2*L) q) (hn : Reg p n) (hm : Reg p m)
    (hn' : Reg p (n+d)) (hm' : Reg p (m+d)) : Good L (sub q) := by
  have edgeUp {i : Fin n} {j : Fin m} (e : edge L i j) : edge (2*L) (pre d i) (pre d j) := by
    simp only [edge,pre,Fin.val_castAdd] at *;omega
  constructor
  · constructor
    · have e (k : ℕ) : pad d (0:V p k)=0 := by funext i; simp [pad]
      rw [sub,e,e];exact g.zero
    · intro x y u v a b
      have e {k : ℕ} (z w : V p k) : pad d (z+w)=pad d z+pad d w := by
        funext i; simp [pad];split <;> simp
      rw [sub,e,e];exact g.add a b
    · intro a x y h
      have e {k : ℕ} (z : V p k) : pad d (a • z)=a • pad d z := by
        funext i; simp [pad]
      rw [sub,e,e];exact g.scale a h
  · intro x y i j h e
    simpa only [padPre] using g.obs h (edgeUp e)
  · intro i j e
    have eq {k : ℕ} (i : Fin k) : cut d (unitV p (pre d i))=unitV p i := by
      funext j;simp [cut,unitV,pre]
    simpa only [eq] using trimInv hdle g hn hm hn' hm' (g.seed (edgeUp e))
  · intro k hk x y h
    simpa only [padA] using trimInv hdle g hn hm hn' hm' (g.lift k hk h)


end
end DiatomicState
namespace DiatomicState
open Matrix DiatomicBinary
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 2800
variable {p n m c : ℕ}

lemma cornerAux (P Q : Matrix (Fin c ⊕ Fin n) (Fin c ⊕ Fin n) (Z p))
    (h : P*Q=1) : P.toBlocks₂₂.det=P.det*Q.toBlocks₁₁.det := by
  let M := fromBlocks Q.toBlocks₁₁ (0 : Matrix (Fin c) (Fin n) (Z p)) Q.toBlocks₂₁ (1 : Matrix (Fin n) (Fin n) (Z p))
  have e : P*M=fromBlocks 1 P.toBlocks₁₂ 0 P.toBlocks₂₂ := by
    have f := congrArg Matrix.toBlocks₁₁ h
    have g := congrArg Matrix.toBlocks₂₁ h
    rw [←fromBlocks_toBlocks P,←fromBlocks_toBlocks Q,fromBlocks_multiply,toBlocks_fromBlocks₁₁] at f
    rw [←fromBlocks_toBlocks P,←fromBlocks_toBlocks Q,fromBlocks_multiply,toBlocks_fromBlocks₂₁] at g
    rw [show (1 : Matrix (Fin c ⊕ Fin n) (Fin c ⊕ Fin n) (Z p)).toBlocks₁₁=1 by
      ext i j;simp [toBlocks₁₁,one_apply]] at f
    rw [show (1 : Matrix (Fin c ⊕ Fin n) (Fin c ⊕ Fin n) (Z p)).toBlocks₂₁=0 by
      ext i j;simp [toBlocks₂₁,one_apply]] at g
    unfold M
    conv_lhs => lhs;rw [←fromBlocks_toBlocks P]
    rw [fromBlocks_multiply,f,g];simp only [Matrix.mul_zero,Matrix.mul_one,zero_add]
  have he:=congrArg Matrix.det e
  rw [det_mul,det_fromBlocks_zero₂₁,det_one,one_mul] at he
  rw [←he]
  unfold M
  rw [det_fromBlocks_zero₁₂,det_one,mul_one]


def rot (k h : ℕ) := (finRotate k)^h
lemma rotVal (i : Fin n) (h : ℕ) : (rot n h i).val=(i.val+h)%n := by
  induction h with
  | zero => simp [rot,Nat.mod_eq_of_lt i.isLt]
  | succ h ih =>
    haveI := i.neZero
    unfold rot at *
    rw [pow_succ',Equiv.Perm.mul_apply,finRotate_apply,Fin.val_add,ih,Fin.val_one',
      ← Nat.add_mod,Nat.add_assoc]
lemma rotSign (a b h : ℕ) (ha : 0<a) (hb : 0<b) (he : a%2=b%2) :
    Equiv.Perm.sign (rot a h)=Equiv.Perm.sign (rot b h) := by
  simp only [rot,map_pow,sign_finRotate]
  have e (i : ℕ) : (-1:ℤˣ)^(i-1)=(-1:ℤˣ)^((i-1)%2) := by
    conv_lhs => rhs;rw [←Nat.mod_add_div (i-1) 2]
    rw [pow_add,pow_mul,neg_one_sq,one_pow,mul_one]
  rw [e a,e b,show (a-1)%2=(b-1)%2 by omega]

def target (p h n : ℕ) : Z p :=
  (Matrix.of (fun i j : Fin n => (half (i.val+j.val+h):Z p))).det
def miss (n c h : ℕ) (i : Fin c) := rot (n+c) h (post n i)
def remdet (p n c h : ℕ) :=
  (((K p (n+c))⁻¹).submatrix (miss n c h) (post n)).det
lemma corner (h : ℕ) (hc : h≤c) (hn : Reg p (n+c)) :
    target p h n=(Equiv.Perm.sign (rot (n+c) h) * (K p (n+c)).det) * remdet p n c h := by
  let e : Fin c ⊕ Fin n ≃ Fin (n+c) := (Equiv.sumComm _ _).trans finSumFinEquiv
  let f := rot (n+c) h
  let P := (K p (n+c)).submatrix id f
  let Q := ((K p (n+c))⁻¹).submatrix f id
  have inv : P*Q=1 := by
    unfold P Q
    rw [submatrix_mul_equiv,mul_nonsing_inv _ hn,submatrix_id_id]
  have hh : P.submatrix e e * Q.submatrix e e=1 := by
    rw [submatrix_mul_equiv,inv,submatrix_one_equiv]
  have he:=cornerAux _ _ hh
  rw [det_submatrix_equiv_self] at he
  have hd : (P.submatrix e e).toBlocks₂₂ =
      Matrix.of (fun i j : Fin n => (half (i.val+j.val+h):Z p)) := by
    ext i j
    change (half (i.val+(rot (n+c) h (pre c j)).val):Z p)=(half (i.val+j.val+h):Z p)
    rw [rotVal,show (pre c j).val=j.val by rfl,Nat.mod_eq_of_lt (by omega),Nat.add_assoc]
  rw [hd,show P.det= _ from det_permute' f (K p (n+c))] at he
  exact he

lemma eqAt {L : ℕ} {q : Rel p n m} (g : Good L q) {i u : Fin n} {j v : Fin m}
    (a : edge L i j) (b : edge L u v) : (K p n)⁻¹ i u=(K p m)⁻¹ j v := by
  have val {k : ℕ} (i j : Fin k) : solve (unitV p j) i=(K p k)⁻¹ i j := by
    simp [solve,unitV,mulVec,dotProduct]
  rw [←val,←val]
  exact g.obs (g.seed b) a
lemma remEq {h L : ℕ} (hc : h≤c) (hl : c≤L) {q : Rel p (n+c) (m+c)} (g : Good L q) :
    remdet p n c h=remdet p m c h := by
  have postE (i : Fin c) : edge L (post n i) (post m i) := by
    simp only [edge,post,Fin.val_natAdd];omega
  have missE (i : Fin c) : edge L (miss n c h i) (miss m c h i) := by
    simp only [edge,miss,rotVal,post,Fin.val_natAdd]
    by_cases e : i.val+h<c
    · rw [Nat.mod_eq_of_lt (by omega : n+i.val+h < n+c),
        Nat.mod_eq_of_lt (by omega : m+i.val+h < m+c)]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : n+c ≤ n+i.val+h),
        Nat.mod_eq_sub_mod (by omega : m+c ≤ m+i.val+h),
        Nat.mod_eq_of_lt (by omega : n+i.val+h-(n+c) < n+c),
        Nat.mod_eq_of_lt (by omega : m+i.val+h-(m+c) < m+c)]
      omega
  apply congrArg Matrix.det
  ext i j
  exact eqAt g (missE i) (postE j)
end
end DiatomicState
namespace DiatomicState
open Matrix DiatomicBinary
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 2800
variable {p n m h : ℕ}

def W (h : ℕ) := 8*h+16
def N (h k : ℕ) := 8*k+W h
lemma size (h k : ℕ) : W h≤N h k := by unfold N;omega
lemma ok (p h k : ℕ) : Reg p (N h k) :=
  reg p ⟨2*k+2*h+4,by omega,by unfold N W;omega⟩
lemma okD (p h k : ℕ) : Reg p (2*N h k) :=
  reg p ⟨4*k+4*h+8,by omega,by unfold N W;omega⟩
def sig (p h k : ℕ) : State p (W h) := signature p (size h k)

lemma transport {u v l d : ℕ} (e : n=u+d) (f : m=v+d) (hd : d ≤ l)
    (hu : l≤u) (hv : l≤v) (x : Reg p n) (y : Reg p m) (z : Reg p u) (t : Reg p v)
    {q : Rel p n m} (g : Good (2*l) q) : signature p hu=signature p hv := by
  subst n;subst m
  exact signatureEq (trimming hd g z t x y) hu hv

lemma branch (p h a b : ℕ) (e : sig p h a=sig p h b) (t : ℕ) (ht : t≤1) :
    sig p h (2*a+t)=sig p h (2*b+t) := by
  have g:=doubling (matchSig (size h a) (size h b) e)
    (ok p h a) (ok p h b) (okD p h a) (okD p h b)
  exact transport (d:=W h-8*t) (by unfold N W;omega) (by unfold N W;omega) (by omega)
    (size h (2*a+t)) (size h (2*b+t)) (okD p h a) (okD p h b) (ok p h _) (ok p h _) g

def U (p n : ℕ) := (K p n).det
def loss (p n : ℕ) := remdet p (n-8) 8 0
lemma lossEq {l : ℕ} (hl : 8 ≤ l) (hn : l ≤ n) (hm : l ≤ m) (e : signature p hn=signature p hm) :
    loss p n=loss p m := by
  obtain ⟨a,rfl⟩ : ∃ a,n=a+8 := ⟨n-8,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b,m=b+8 := ⟨m-8,by omega⟩
  simp only [loss,Nat.add_sub_cancel]
  exact remEq (by decide) hl (matchSig hn hm e)
lemma lossMul (hn : 8 ≤ n) (okn : Reg p n) :
    U p n * loss p n=U p (n-8) := by
  obtain ⟨a,rfl⟩ : ∃ a,n=a+8 := ⟨n-8,by omega⟩
  have e:=corner 0 (by decide : 0≤8) okn
  simp only [rot,pow_zero,map_one,Units.val_one,Int.cast_one,one_mul] at e
  simp only [loss,Nat.add_sub_cancel]
  exact e.symm

abbrev Labels (p h : ℕ) := State p (W h) → Z p
def pref (p h k : ℕ) (u : Labels p h) : Z p := ∏ i ∈ Finset.range k, u (sig p h i)
lemma prefSucc (k : ℕ) (u : Labels p h) :
    pref p h (k+1) u=pref p h k u * u (sig p h k) := Finset.prod_range_succ _ _

lemma descend {S T : Type} [Inhabited T] (s : ℕ → S) (v : ℕ → T)
    (h : ∀ a b, s a=s b → v a=v b) : ∃ g : S → T, ∀ k, g (s k)=v k := by
  classical
  refine ⟨fun x => if e : ∃ k, s k=x then v e.choose else default,?_⟩
  intro k
  dsimp only
  rw [dif_pos (show ∃ n,s n=s k from ⟨k,rfl⟩)]
  exact h _ _ ((show ∃ n,s n=s k from ⟨k,rfl⟩).choose_spec)

lemma prefDbl (a b : ℕ) (e : pref p h a=pref p h b) :
    pref p h (2*a)=pref p h (2*b) := by
  funext u
  obtain ⟨v,hv⟩:=descend (sig p h) (fun k => u (sig p h (2*k))*u (sig p h (2*k+1)))
    (by intro i j g; rw [show sig p h (2*i)=sig p h (2*j) from branch p h i j g 0 (by decide),
      branch p h i j g 1 le_rfl])
  have eq (k : ℕ) : pref p h (2*k) u=pref p h k v := by
    induction k with
    | zero => simp [pref]
    | succ k ih =>
      rw [show 2*(k+1)=2*k+1+1 by omega,prefSucc,prefSucc,ih,prefSucc,hv,mul_assoc]
  rw [eq,eq,e]

abbrev Store (p h : ℕ) := State p (W h) × (Labels p h → Z p)
def memory (p h k : ℕ) : Store p h := (sig p h k,pref p h k)
lemma memNext (a b : ℕ) (e : memory p h a=memory p h b) (t : ℕ) (ht : t≤1) :
    memory p h (2*a+t)=memory p h (2*b+t) := by
  obtain ⟨s,g⟩ := Prod.mk.inj e
  apply Prod.ext
  · exact branch p h a b s t ht
  · change pref p h (2*a+t)=pref p h (2*b+t)
    interval_cases t
    · exact prefDbl a b g
    · funext u
      rw [prefSucc,prefSucc,prefDbl a b g,
        show sig p h (2*a)=sig p h (2*b) from branch p h a b s 0 (by decide)]

lemma sameU (a b : ℕ) (e : memory p h a=memory p h b) :
    U p (N h a)=U p (N h b) := by
  obtain ⟨f,hf⟩:=descend (sig p h) (fun k => loss p (N h k))
    (fun i j g => lossEq (by unfold W;omega) (size h i) (size h j) g)
  have tel (k : ℕ) : U p (N h k) * pref p h (k+1) f=U p (W h-8) := by
    have hh:=lossMul (by unfold N W;omega : 8≤N h k) (ok p h k)
    induction k with
    | zero => simpa [pref,hf,N] using hh
    | succ k ih =>
      rw [prefSucc,hf,mul_comm (pref p h (k+1) f),←mul_assoc,hh,
        show N h (k+1)-8=N h k by unfold N;omega]
      exact ih (lossMul (by unfold N W;omega) (ok p h k))
  have u : IsUnit (U p (W h-8)) :=
    reg p ⟨2*h+2,by omega,by unfold W;omega⟩
  have hu : IsUnit (pref p h (a+1) f) := isUnit_of_mul_isUnit_right ((tel a).symm ▸ u)
  apply hu.mul_right_cancel
  obtain ⟨s,g⟩:=Prod.mk.inj e
  rw [tel a,prefSucc,g,s,←prefSucc,tel b]
end
end DiatomicState
namespace DiatomicState
open Matrix DiatomicBinary
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 2800
variable {p h n m : ℕ}
lemma compareOut {u v c L : ℕ} (hc : h≤c) (hl : c≤L)
    (e : u=n+c) (f : v=m+c) (hu : L≤u) (hv : L≤v) (hp : 0<u) (hq : 0<v)
    (par : u%2=v%2) (ru : Reg p u) (rv : Reg p v)
    (s : signature p hu=signature p hv) (t : U p u=U p v) :
    target p h n=target p h m := by
  subst u;subst v
  unfold U at t
  rw [corner h hc ru,corner h hc rv,rotSign _ _ h hp hq par,t,remEq hc hl (matchSig hu hv s)]

abbrev Box (p h : ℕ) := Fin 8 × Store p h
def box (p h n : ℕ) : Box p h := (⟨n%8,by omega⟩,memory p h (n/8))
lemma output (e : box p h n=box p h m) : target p h n=target p h m := by
  have em : n%8=m%8:=congrArg (fun b => b.1.val) e
  have eg : memory p h (n/8)=memory p h (m/8):=congrArg Prod.snd e
  exact compareOut (c:=W h-n%8) (by unfold W;omega) (by omega)
    (by unfold N W;omega)
    (by unfold N W;omega)
    (size h (n/8)) (size h (m/8)) (by unfold N W;omega) (by unfold N W;omega)
    (by unfold N W;omega) (ok p h _) (ok p h _) (congrArg Prod.fst eg) (sameU _ _ eg)
lemma transBox (e : box p h n=box p h m) (t : ℕ) (ht : t≤1) :
    box p h (2*n+t)=box p h (2*m+t) := by
  have em : n%8=m%8:=congrArg (fun b => b.1.val) e
  have eg : memory p h (n/8)=memory p h (m/8):=congrArg Prod.snd e
  apply Prod.ext
  · exact Fin.ext (show (2*n+t)%8=(2*m+t)%8 by omega)
  · change memory p h ((2*n+t)/8)=memory p h ((2*m+t)/8)
    let d := (2*(n%8)+t)/8
    rw [show (2*n+t)/8=2*(n/8)+d by unfold d;omega,
      show (2*m+t)/8=2*(m/8)+d by unfold d;omega]
    exact memNext _ _ eg d (by unfold d;omega)
end
end DiatomicState

open DiatomicState

theorem stern_diatomic_filtered_automatic (p h : ℕ) :
    let t := fun i : ℕ =>
      (((sternDiatomic i+sternDiatomic (i+1)+sternDiatomic (i+2))/2 : ℕ) : ZMod (2^(p+1)))
    let f := fun n : ℕ => (Matrix.of (fun i j : Fin n => t (i.val+j.val+h))).det
    ∃ d : ℕ, ∃ s : ℕ → Fin d, ∀ a b, s a=s b →
      s (2*a)=s (2*b) ∧ s (2*a+1)=s (2*b+1) ∧ f a=f b := by
  classical
  letI : Fintype (State p (W h)) := inferInstance
  letI : Fintype (Labels p h) := inferInstance
  letI : Fintype (Store p h) := inferInstance
  refine ⟨Fintype.card (Box p h),fun n => Fintype.equivFin _ (box p h n),?_⟩
  intro a b e
  have g : box p h a=box p h b := (Fintype.equivFin _).injective e
  exact ⟨congrArg (Fintype.equivFin _) (transBox g 0 (by decide)),congrArg (Fintype.equivFin _) (transBox g 1 le_rfl),output g⟩
