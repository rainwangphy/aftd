import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity

/-!
# ef1_four_cycle_weights

Topic: fair_division   Node: 89ea83dece65

Provenance: helper lemma. OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf . AFTD campaign on four agents, parity method for three common rankings and a two-level observer. Use diagonal matrix units and their commutators with a square-zero translation matrix in characteristic two.

On n+7 items the trace coefficient is translation invariant, sums to zero along each marked coordinate and has zero sum over all one-marker extensions. The normalized initial test has value one. For at least 28 items every assignment with nonzero coefficient and at most six markers has all four physical colors on unmarked items among the first 28.
-/

namespace EfCycle
open EfBox Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000

/-- Two-bit translations, in the slot order 0,1,2,3. -/
def move : Col → Col → Col :=
  ![![0,1,2,3],![1,0,3,2],![2,3,0,1],![3,2,1,0]]
theorem invol : ∀ g x, move g (move g x) = x := by decide +kernel
theorem stepZero : ∀ g, move g 0 = g := by decide +kernel
theorem compose : ∀ g h x, move g (move h x) = move (move g h) x := by decide +kernel
theorem cancel : ∀ g, move g g = 0 := by decide +kernel
def perm (g : Col) : Equiv.Perm Col :=
  ⟨move g, move g, invol g, invol g⟩

/-- Arithmetic with ω² = 1 + ω over the two-element field. -/
abbrev K := QuadraticAlgebra Bit 1 1
abbrev M := Matrix Col Col K
def val : Col → K := ![0,1,⟨0,1⟩,⟨1,1⟩]
def D : M := Matrix.of fun i j => val (move i j)
def E (x : Col) : M := Matrix.single x x 1
def diff (A : M) : M := D * A + A * D
def J (x : Col) := diff (E x)
def re : K →+ Bit where
  toFun x := x.re
  map_zero' := rfl
  map_add' _ _ := rfl
def readBit : M →+ Bit := re.comp (Matrix.traceAddMonoidHom Col K)

lemma twiceK (x : K) : x + x = 0 :=
  QuadraticAlgebra.ext (twice x.re) (twice x.im)
lemma twiceM (A : M) : A + A = 0 := by
  apply Matrix.ext
  exact fun i j => twiceK (A i j)
lemma sq : D * D = 0 := by
  apply Matrix.ext
  change ∀ i j : Col, (D * D) i j = (0 : K)
  decide +kernel
lemma leib (A B : M) : diff (A * B) = diff A * B + A * diff B := by
  unfold diff
  simp only [add_mul,mul_add,mul_assoc]
  rw [add_assoc,← add_assoc (A * (D * B)),twiceM,zero_add]
lemma diff_twice (A : M) : diff (diff A) = 0 := by
  unfold diff
  rw [mul_add,add_mul,← mul_assoc D D,sq,zero_mul,mul_assoc A D D,sq,mul_zero,
    zero_add,add_zero,mul_assoc,twiceM]
lemma sumE : ∑ x, E x = 1 := Matrix.sum_single_one
lemma sumJ : ∑ x, J x = 0 := by
  unfold J diff
  rw [sum_add_distrib,← mul_sum,← sum_mul,sumE,mul_one,one_mul,twiceM]
lemma read_diff (A : M) : readBit (diff A) = 0 := by
  change re (Matrix.trace (D * A + A * D)) = 0
  rw [Matrix.trace_add, Matrix.trace_mul_comm D A, twiceK,map_zero]

/-- Product in item order. -/
def word : {m : ℕ} → (Fin m → M) → M
  | 0, _ => 1
  | n+1, f => f 0 * word (fun i : Fin n => f i.succ)

variable {m : ℕ}
lemma wordStep (f : Fin (m+1) → M) :
    word f = f 0 * word (fun i : Fin m => f i.succ) := by rw [word]
lemma putZero (f : Fin (m+1) → M) (X : M) :
    word (Function.update f 0 X) = X * word (fun i : Fin m => f i.succ) := by
  rw [wordStep,Function.update_self]
  simp only [Function.update_of_ne (Fin.succ_ne_zero _)]
lemma putSucc (f : Fin (m+1) → M) (i : Fin m) (X : M) :
    word (Function.update f i.succ X) =
      f 0 * word (Function.update (fun j => f j.succ) i X) := by
  rw [wordStep,Function.update_of_ne (Fin.succ_ne_zero i).symm]
  have h : (fun j : Fin m => Function.update f i.succ X j.succ) =
      Function.update (fun j => f j.succ) i X := by
    funext j
    simp [Function.update_apply]
  rw [h]

lemma lineWord (f : Fin m → M) (i : Fin m) :
    ∑ x, word (Function.update f i (J x)) = 0 := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [putZero,← sum_mul,sumJ,zero_mul]
    | succ i =>
      simp only [putSucc,← mul_sum,ih,mul_zero]

lemma derivWord (f : Fin m → M) :
    ∑ i, word (Function.update f i (diff (f i))) = diff (word f) := by
  induction m with
  | zero => simp [word,diff,twiceM]
  | succ m ih =>
    rw [Fin.sum_univ_succ,putZero]
    simp only [putSucc,← mul_sum]
    rw [wordStep f,leib]
    rw [← ih (fun j : Fin m => f j.succ)]

def letters (F : Fin m → Col) (T : Finset (Fin m)) (i : Fin m) :=
  if i ∈ T then J (F i) else E (F i)
def coeff (F : Fin m → Col) (T : Finset (Fin m)) : Bit :=
  readBit (word (letters F T))

theorem lineSum (F : Fin m → Col) (T : Finset (Fin m)) (i : Fin m) (hi : i ∈ T) :
    ∑ x : Col, coeff (Function.update F i x) T = 0 := by
  have h (x : Col) : letters (Function.update F i x) T =
      Function.update (letters F T) i (J x) := by
    funext j
    by_cases e : j = i
    · subst j; simp [letters,hi]
    simp [letters,e]
  simp only [coeff,h,← map_sum,lineWord,map_zero]

lemma wt (B : Fin m → M) (k : Fin m) : word (Function.update B k 0) = 0 := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    cases k using Fin.cases with
    | zero => rw [putZero,zero_mul]
    | succ k => rw [putSucc,ih,mul_zero]

theorem tailSum (F : Fin m → Col) (T : Finset (Fin m)) :
    ∑ i ∈ univ \ T, coeff F (insert i T) = 0 := by
  let f := letters F T
  have derivative := congrArg readBit (derivWord f)
  rw [read_diff,map_sum] at derivative
  rw [show univ \ T = univ.filter fun i => i ∉ T by ext; simp, sum_filter]
  refine Eq.trans (sum_congr rfl ?_) derivative
  intro i _
  by_cases hi : i ∈ T
  · have h : diff (f i) = 0 := by simp [f,letters,hi,J,diff_twice]
    rw [if_neg (not_not.mpr hi),h,wt,map_zero]
  have h : letters F (insert i T) = Function.update f i (diff (f i)) := by
    funext j
    by_cases e : j = i
    · subst j; simp [f,letters,hi,J]
    simp [f,letters,e]
  rw [if_pos hi,coeff,h]

lemma shiftLetter (g : Col) (x : Col) (b : Bool) :
    (if b then J (move g x) else E (move g x)).submatrix (perm g) (perm g) =
      (if b then J x else E x) := by
  have hd : D.submatrix (perm g) (perm g) = D := by
    apply Matrix.ext
    intro i j
    have t : ∀ g i j : Col, move (move g i) (move g j) = move i j := by decide +kernel
    exact congrArg val (t g i j)
  have he : (E (move g x)).submatrix (perm g) (perm g) = E x := by
    apply Matrix.ext
    intro i j
    have inj : Function.Injective (move g) := (perm g).injective
    change E (move g x) (move g i) (move g j) = E x i j
    simp only [E,Matrix.single_apply,inj.eq_iff]
  cases b
  · exact he
  change (D * E (move g x)).submatrix (perm g) (perm g) +
    (E (move g x) * D).submatrix (perm g) (perm g) = D * E x + E x * D
  rw [← Matrix.submatrix_mul_equiv _ _ _ (perm g),
    ← Matrix.submatrix_mul_equiv _ _ _ (perm g), hd,he]

lemma shiftWord (g : Col) (f h : Fin m → M)
    (eq : ∀ i, (f i).submatrix (perm g) (perm g) = h i) :
    (word f).submatrix (perm g) (perm g) = word h := by
  induction m with
  | zero => exact Matrix.submatrix_one_equiv (perm g)
  | succ m ih =>
    rw [wordStep f,wordStep h,← Matrix.submatrix_mul_equiv _ _ _ (perm g),eq,
      ih (fun i : Fin m => f i.succ) (fun i : Fin m => h i.succ) (fun i => eq i.succ)]

theorem translate (g : Col) (F : Fin m → Col) (T : Finset (Fin m)) :
    coeff (move g ∘ F) T = coeff F T := by
  have h := shiftWord g (letters (move g ∘ F) T) (letters F T) (fun i => by
    simpa [letters] using shiftLetter g (F i) (decide (i ∈ T)))
  change re (Matrix.trace (word (letters (move g ∘ F) T))) =
    re (Matrix.trace (word (letters F T)))
  rw [← h]
  apply congrArg re
  exact (Equiv.sum_comp (perm g) (fun i => (word (letters (move g ∘ F) T)) i i)).symm

/-- A block of three consecutive erasures with a prescribed pair of endpoint colors. -/
def piece (a b c d : Col) : K :=
  if full a b c d = 0 then 0 else D a b * D b c * D c d

lemma oneBlock : ∀ a d : Col, ∑ b, ∑ c, piece a b c d = if a = d then 0 else 1 := by
  decide +kernel

lemma advance (a b c : Col) (h : a ≠ b) (k : K) :
    J a * Matrix.single b c k = Matrix.single a c (D a b * k) := by
  unfold J diff E
  rw [add_mul,mul_assoc,Matrix.single_mul_single_of_ne _ _ _ _ h,
    mul_zero,zero_add,Matrix.single_mul_mul_single,one_mul]

lemma one_of_full : ∀ a b c d, full a b c d ≠ 0 →
    full a b c d = 1 ∧ a ≠ b ∧ b ≠ c ∧ c ≠ d := by decide +kernel

lemma evalPath (a b c d e f g : Col) :
    full a b c d * full d e f g *
      readBit (J a * (J b * (J c * (J d * (J e * (J f * E g)))))) =
      if g = a then re (piece a b c d * piece d e f g) else 0 := by
  by_cases h : full a b c d = 0
  · simp [h,piece]
  by_cases k : full d e f g = 0
  · simp [k,piece]
  obtain ⟨h1,ab,bc,cd⟩ := one_of_full _ _ _ _ h
  obtain ⟨k1,de,ef,fg⟩ := one_of_full _ _ _ _ k
  rw [h1,k1,one_mul,one_mul,piece,piece,if_neg h,if_neg k,E,
    advance f g g fg,advance e f g ef,advance d e g de,
    advance c d g cd,advance b c g bc,advance a b g ab]
  change re (Matrix.trace _) = _
  by_cases ga : g = a
  · subst g
    simp only [Matrix.trace_single_eq_same,if_true,mul_assoc,mul_one]
  rw [Matrix.trace_single_eq_of_ne _ _ _ (Ne.symm ga),map_zero,if_neg ga]

def push (a : Col) (f : Fin m → Col) : Fin (m+1) → Col := Fin.cons a f
lemma pushZ (a : Col) (f : Fin m → Col) : push a f 0 = a := Fin.cons_zero _ _
lemma pushS (a : Col) (f : Fin m → Col) (i : Fin m) : push a f i.succ = f i :=
  Fin.cons_succ _ _ _

lemma splitSum {B : Type} [AddCommMonoid B] (H : (Fin (m+1) → Col) → B) :
    ∑ F, H F = ∑ a : Col, ∑ f : Fin m → Col, H (push a f) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Col)).sum_comp H, Fintype.sum_prod_type]
  rfl

def initial (k m : ℕ) := univ.filter fun i : Fin m => i.val < k
def stage (k : ℕ) (F : Fin m → Col) := word (letters F (initial k m))

lemma stageStep (k : ℕ) (x : Col) (F : Fin m → Col) :
    stage (k+1) (push x F) = J x * stage k F := by
  unfold stage
  rw [wordStep]
  simp [letters,initial,pushZ,pushS]
  apply congrArg (fun H : Fin m → M => J x * word H)
  funext i
  simp [letters]

lemma stageStart (x : Col) (F : Fin m → Col) :
    stage 0 (push x F) = E x * stage 0 F := by
  unfold stage
  rw [wordStep]
  simp [letters,initial,pushZ,pushS]
  apply congrArg (fun H : Fin m → M => E x * word H)
  funext i
  simp [letters]

lemma totalStage (n : ℕ) : ∑ F : Fin n → Col, stage 0 F = 1 := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique]
    rfl
  | succ n ih =>
    rw [splitSum]
    simp only [stageStart,← mul_sum,ih,mul_one,sumE]

lemma tailEval (n : ℕ) (a b c d e f g : Col) :
    ∑ F : Fin n → Col, full a b c d * full d e f g *
      readBit (J a * (J b * (J c * (J d * (J e * (J f * (E g * stage 0 F))))))) =
      if g = a then re (piece a b c d * piece d e f g) else 0 := by
  simp only [← mul_sum,← map_sum,totalStage,mul_one]
  exact evalPath a b c d e f g

lemma halfEval (A : K) (d a : Col) :
    ∑ e, ∑ f, re (A * piece d e f a) = re (A * (if d = a then 0 else 1)) := by
  simp only [← map_sum,← mul_sum,oneBlock]

/-- Color each board by the first item still present. A rainbow in each of the
two blocks then requires removing the first six items in their natural order.
Pin the initial color at zero to count one representative per orbit. -/
def test (F : Fin (m+7) → Col) :=
  full (F 0) (F (Fin.succ 0)) (F (Fin.succ (Fin.succ 0)))
    (F (Fin.succ (Fin.succ (Fin.succ 0)))) *
  full (F (Fin.succ (Fin.succ (Fin.succ 0))))
    (F (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))))
    (F (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))))
    (F (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))))))

theorem detect (n : ℕ) :
    ∑ F : Fin (n+7) → Col, (if F 0 = 0 then test F * coeff F (initial 6 (n+7)) else 0) = 1 := by
  change (∑ F : Fin (n+7) → Col, if F 0 = 0 then test F * readBit (stage 6 F) else 0) = 1
  rw [splitSum, sum_eq_single (0 : Col)]
  · simp only [test,pushZ,pushS,if_true,splitSum,stageStep,stageStart]
    simp only [tailEval,sum_ite_eq',mem_univ,if_true,halfEval]
    decide +kernel
  · intro a _ h
    simp [pushZ,h]
  simp

end EfCycle
namespace EfCycle
open EfBox Finset
variable {m : ℕ}

lemma adjacentZero (f : Fin m → M) (i j : Fin m) (e : j.val = i.val + 1)
    (h : f i * f j = 0) : word f = 0 := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases j using Fin.cases with
    | zero => simp at e
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        cases n with
        | zero => exact Fin.elim0 j
        | succ n =>
          have eq : j = 0 := by simpa using e
          subst j
          rw [wordStep,wordStep,← mul_assoc,h,zero_mul]
      | succ i =>
        have q : j.val = i.val + 1 := by simpa using e
        rw [wordStep,ih (fun k => f k.succ) i j q h,mul_zero]

lemma adjacent (F : Fin m → Col) (T : Finset (Fin m)) (hn : coeff F T ≠ 0)
    {i j : Fin m} (e : j.val = i.val + 1) (hi : i ∉ T) (hj : j ∉ T) :
    F i = F j := by
  by_contra ne
  have h : letters F T i * letters F T j = 0 := by
    simp only [letters,hi,hj,if_false,E]
    rw [Matrix.single_mul_single_of_ne _ _ _ _ ne]
  apply hn
  rw [coeff,adjacentZero _ _ _ e h,map_zero]

def physical (F : Fin m → Col) (i : Fin m) : Col :=
  move (F i) ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩

lemma physical_translate (g : Col) (F : Fin m → Col) (i : Fin m) :
    physical (move g ∘ F) i = move g (physical F i) := by
  simp only [physical,Function.comp_apply,compose]

lemma intact (T : Finset (Fin m)) (card : T.card ≤ 6) :
    ∃ k ∈ range 7, ∀ i ∈ T, i.val / 4 ≠ k := by
  by_contra! h
  have sub : range 7 ⊆ T.image (fun i => i.val / 4) := by
    intro k hk
    obtain ⟨i,hi,eq⟩ := h k hk
    exact mem_image.mpr ⟨i,hi,eq⟩
  have bad := (card_le_card sub).trans (card_image_le.trans card)
  simp at bad

/-- Fixed cyclic shifts ensure that the first 28 items supply an untouched
representative of each slot for every term of nonzero weight. -/
theorem guard (hm : 28 ≤ m) (F : Fin m → Col) (T : Finset (Fin m))
    (card : T.card ≤ 6) (hn : coeff F T ≠ 0) (s : Col) :
    ∃ i : Fin m, i.val < 28 ∧ i ∉ T ∧ physical F i = s := by
  obtain ⟨k,hk,r⟩ := intact T card
  replace hk := mem_range.mp hk
  let a (j : Col) : Fin m := ⟨4*k+j.val,by omega⟩
  have safe (j : Col) : a j ∉ T := by
    intro e
    apply r _ e
    change (4*k+j.val)/4 = k
    omega
  have he (j : Col) : F (a j) = F (a 0) := by
    have h1 := adjacent F T hn (i:=a 0) (j:=a 1) (by simp [a]) (safe _) (safe _)
    have h2 := adjacent F T hn (i:=a 1) (j:=a 2) (by simp [a]) (safe _) (safe _)
    have h3 := adjacent F T hn (i:=a 2) (j:=a 3) (by simp [a]) (safe _) (safe _)
    fin_cases j
    · rfl
    · exact h1.symm
    · exact (h1.trans h2).symm
    · exact (h1.trans (h2.trans h3)).symm
  let j := move (F (a 0)) s
  refine ⟨a j,by change 4*k+j.val < 28;omega,safe j,?_⟩
  have hj : (⟨(a j).val % 4, Nat.mod_lt _ (by decide)⟩ : Col) = j := by
    apply Fin.ext
    change (4*k+j.val)%4 = j.val
    omega
  rw [physical,he,hj]
  exact invol _ _

end EfCycle

open EfBox EfCycle Finset

theorem ef1_four_cycle_weights (n : ℕ) :
    (∀ (F : Fin (n+7) → Col) (T : Finset (Fin (n+7))) g, coeff (move g ∘ F) T = coeff F T) ∧
    (∀ (F : Fin (n+7) → Col) (T : Finset (Fin (n+7))) i, i ∈ T →
      ∑ x, coeff (Function.update F i x) T = 0) ∧
    (∀ (F : Fin (n+7) → Col) (T : Finset (Fin (n+7))), ∑ i ∈ univ \ T, coeff F (insert i T) = 0) ∧
    (∑ F : Fin (n+7) → Col, (if F 0 = 0 then test F * coeff F (initial 6 (n+7)) else 0) = 1) ∧
    (28 ≤ n+7 → ∀ (F : Fin (n+7) → Col) (T : Finset (Fin (n+7))), T.card ≤ 6 → coeff F T ≠ 0 →
      ∀ s, ∃ i : Fin (n+7), i.val < 28 ∧ i ∉ T ∧ physical F i = s) := by
  exact ⟨fun F T g => translate g F T,lineSum,tailSum,detect n,EfCycle.guard⟩
