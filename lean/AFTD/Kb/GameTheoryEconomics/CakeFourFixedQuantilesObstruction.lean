import AFTD.Prelude

/-!
# cake_four_fixed_quantiles_obstruction

Topic: fair_division   Node: f2bf6e49091c

Provenance: original. Related work: OP-4191, experiment 74240. This tests a restriction of the query model to an arbitrary finite menu of predetermined prefix fractions, using the union of those marks as the grid of allowable allocation endpoints.

Fix any natural m and any real sequence r strictly increasing from r(0)=0 through r(m+1)=1. There exist real cumulative sequences X and Y, each strictly increasing from zero at index 0 to one at index 2m+1, such that for every i from 0 through m, X(2i)=r(i) and Y(2i+1)=r(i+1). No assignment of the 2m+1 consecutive cells to four agents is envy-free. Here agents 0 and 1 value cell l by X(l+1) minus X(l), and agents 2 and 3 value it by Y(l+1) minus Y(l). Each agent values a bundle by the sum of its cell values, and envy-freeness requires every agent to value its own bundle at least as much as every other bundle. There is no restriction on the number of cells per owner.
-/

namespace CakeGrid
open Finset
noncomputable section
variable {k : ℕ}
def score (X : ℕ → ℝ) (f : Fin k → ℝ) : ℝ :=
  ∑ i, f i * (X (i.val+1) - X i.val)

def move (X : ℕ → ℝ) (j : ℕ) (t : ℝ) (u : ℕ) := X u + if u=j+1 then t else 0

lemma effect (X : ℕ → ℝ) (f : Fin k → ℝ) (j : ℕ) (h : j+1 < k) (t : ℝ) :
    score (move X j t) f = score X f +
      t*(f ⟨j,by omega⟩ - f ⟨j+1,h⟩) := by
  let a : Fin k := ⟨j,by omega⟩
  let b : Fin k := ⟨j+1,h⟩
  have e : f a - f b = ∑ i, ((if i=a then f i else 0) - (if i=b then f i else 0)) := by
    rw [sum_sub_distrib]
    simp
  change _ = score X f + t*(f a - f b)
  unfold score
  rw [e,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have u : i.val+1 = j+1 ↔ i=a := by simp [Fin.ext_iff,a]
  have v : i.val = j+1 ↔ i=b := by rw [Fin.ext_iff]
  simp only [move,u,v]
  split_ifs <;> ring

def Rise (k : ℕ) (X : ℕ → ℝ) := ∀ l < k, X l < X (l+1)

lemma generic {ι : Type} [Fintype ι] (f : ι → Fin k → ℝ)
    (X : ℕ → ℝ) (rise : Rise k X) (J : Finset ℕ)
    (hi : ∀ j ∈ J, j+1 < k) :
    ∃ Y, Rise k Y ∧ (∀ u, (∀ j ∈ J, u ≠ j+1) → Y u = X u) ∧
      ∀ i, score Y (f i) = 0 → ∀ j, ∀ hj : j+1 < k, j ∈ J →
        f i ⟨j,by omega⟩ = f i ⟨j+1,hj⟩ := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨X,rise,fun _ _ => rfl,by simp⟩
  | @insert j J hj ih =>
    obtain ⟨Y,hy,eq,g⟩ := ih (fun u hu => hi u (mem_insert_of_mem hu))
    have h := hi j (mem_insert_self _ _)
    let d (i : ι) := f i ⟨j,by omega⟩ - f i ⟨j+1,h⟩
    let bad : Finset ℝ := univ.image (fun i => - score Y (f i) / d i)
    obtain ⟨t,ht,ok⟩ := (Set.Ioo_infinite (sub_pos.mpr (hy (j+1) h))).exists_notMem_finset bad
    refine ⟨move Y j t,?_,?_,?_⟩
    · intro l hl
      have a := hy l hl
      unfold move
      by_cases w : l=j+1
      · subst l
        rw [if_pos rfl,if_neg (by omega : j+1+1 ≠ j+1)]
        linarith [ht.2]
      rw [if_neg w]
      split <;> linarith [ht.1]
    · intro u hu
      unfold move
      rw [if_neg (hu _ (mem_insert_self _ _)),add_zero,eq u (fun v hv => hu v (mem_insert_of_mem hv))]
    intro i a
    rw [effect Y (f i) j h t] at a
    change score Y (f i) + t*d i = 0 at a
    have z : d i = 0 := by
      by_contra ne
      apply ok
      exact mem_image.mpr ⟨i,mem_univ _,(div_eq_iff ne).mpr (by linarith)⟩
    rw [z,mul_zero,add_zero] at a
    intro l hl hmem
    rcases mem_insert.mp hmem with rfl|hl'
    · exact sub_eq_zero.mp z
    exact g i a l hl hl'

abbrev I := Fin 4
def side (i : I) : Bool := decide (i.val < 2)
def sign (a b : I) (o : Fin k → I) (i : Fin k) : ℝ :=
  (if o i=a then 1 else 0) - (if o i=b then 1 else 0)
def value (X : ℕ → ℝ) (o : Fin k → I) (a : I) :=
  ∑ i, if o i=a then X (i.val+1) - X i.val else 0

lemma sign_score (X : ℕ → ℝ) (o : Fin k → I) (a b : I) :
    score X (sign a b o) = value X o a - value X o b := by
  unfold score value
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold sign
  split_ifs <;> ring

lemma side_eq {o : Fin k → I} {i j : Fin k} (h :
    sign 0 1 o i = sign 0 1 o j ∨ sign 2 3 o i = sign 2 3 o j) :
    side (o i) = side (o j) := by
  unfold sign at h
  generalize o i = x at h ⊢
  generalize o j = y at h ⊢
  fin_cases x <;> fin_cases y <;> simp (config := {decide := true}) at h ⊢

lemma wins (X : ℕ → ℝ) (rise : Rise k X) (o : Fin k → I)
    (i : I) (e : ∀ j, value X o j ≤ value X o i) (hk : 0 < k) :
    ∃ l, o l = i := by
  by_contra! bad
  have z : value X o i = 0 := sum_eq_zero fun l _ => if_neg (bad l)
  let u : Fin k := ⟨0,hk⟩
  have p : 0 < value X o (o u) := by
    apply sum_pos'
    · intro l _
      split
      · exact (sub_pos.mpr (rise l.val l.isLt)).le
      exact le_rfl
    exact ⟨u,mem_univ _,by rw [if_pos rfl]; exact sub_pos.mpr (rise _ u.isLt)⟩
  exact p.not_ge ((e _).trans_eq z)

lemma interleave (m : ℕ) (r : ℕ → ℝ) (r0 : r 0 = 0) (r1 : r (m+1) = 1)
    (hr : Rise (m+1) r) :
    ∃ X Y, Rise (2*m+1) X ∧ Rise (2*m+1) Y ∧
      X 0 = 0 ∧ Y 0 = 0 ∧ X (2*m+1) = 1 ∧ Y (2*m+1) = 1 ∧
      (∀ i ≤ m, X (2*i) = r i ∧ Y (2*i+1) = r (i+1)) := by
  let X (j : ℕ) := if j=2*m+1 then 1 else if j%2=0 then r (j/2)
    else (r (j/2) + r (j/2+1))/2
  let Y (j : ℕ) := if j=0 then 0 else if j%2=1 then r (j/2+1)
    else (r (j/2) + r (j/2+1))/2
  have a (i : ℕ) (hi : i ≤ m) : X (2*i) = r i := by
    simp [X,show 2*i ≠ 2*m+1 by omega]
  have b (i : ℕ) : Y (2*i+1) = r (i+1) := by
    rw [show Y (2*i+1) = r ((2*i+1)/2+1) from
      (if_neg (by omega : 2*i+1 ≠ 0)).trans (if_pos (by omega : (2*i+1)%2=1))]
    rw [show (2*i+1)/2 = i by omega]
  have c (i : ℕ) (hi : i < m) : X (2*i+1) = (r i+r (i+1))/2 := by
    unfold X
    rw [if_neg (by omega),if_neg (by omega),show (2*i+1)/2 = i by omega]
  have d (i : ℕ) (hi : 0 < i) : Y (2*i) = (r i+r (i+1))/2 := by
    unfold Y
    rw [if_neg (by omega),if_neg (by omega),show (2*i)/2 = i by omega]
  have X0 : X 0 = 0 := (a 0 (by omega)).trans r0
  have Y0 : Y 0 = 0 := if_pos rfl
  have X1 : X (2*m+1) = 1 := if_pos rfl
  have Y1 : Y (2*m+1) = 1 := (b m).trans r1
  refine ⟨X,Y,?_,?_,X0,Y0,X1,Y1,fun i hi => ⟨a i hi,b i⟩⟩
  · intro j hj
    obtain ⟨i,e⟩ : ∃ i, j=2*i ∨ j=2*i+1 := ⟨j/2,by omega⟩
    rcases e with rfl|rfl
    · rw [a i (by omega)]
      rcases lt_or_eq_of_le (by omega : i ≤ m) with l|l
      · rw [c i l]
        linarith [hr i (by omega)]
      subst i
      rw [X1,← r1]
      exact hr m (by omega)
    rw [c i (by omega),show 2*i+1+1 = 2*(i+1) by omega,a _ (by omega)]
    linarith [hr i (by omega)]
  intro j hj
  obtain ⟨i,e⟩ : ∃ i, j=2*i ∨ j=2*i+1 := ⟨j/2,by omega⟩
  rcases e with rfl|rfl
  · rw [b i]
    by_cases z : i=0
    · subst i
      change Y 0 < r (0+1)
      rw [Y0,← r0]
      exact hr 0 (by omega)
    rw [d i (by omega)]
    linarith [hr i (by omega)]
  rw [b i,show 2*i+1+1 = 2*(i+1) by omega,d _ (by omega)]
  linarith [hr (i+1) (by omega)]

lemma impossible (m : ℕ) (r : ℕ → ℝ) (r0 : r 0 = 0) (r1 : r (m+1) = 1)
    (hr : Rise (m+1) r) :
    ∃ X Y, Rise (2*m+1) X ∧ Rise (2*m+1) Y ∧
      X 0 = 0 ∧ Y 0 = 0 ∧ X (2*m+1) = 1 ∧ Y (2*m+1) = 1 ∧
      (∀ i ≤ m, X (2*i) = r i ∧ Y (2*i+1) = r (i+1)) ∧
      ∀ o : Fin (2*m+1) → I,
      ¬ ∀ i j, value (if side i then X else Y) o j ≤ value (if side i then X else Y) o i := by
  obtain ⟨x,y,hx,hy,x0,y0,x1,y1,f⟩ := interleave m r r0 r1 hr
  let A := (range (2*m)).filter (fun j => j%2 = 0)
  let B := (range (2*m)).filter (fun j => j%2 = 1)
  obtain ⟨X,hX,eX,gX⟩ := generic (sign 0 1) x hx A
    (by intro j hj; simp [A] at hj; omega)
  obtain ⟨Y,hY,eY,gY⟩ := generic (sign 2 3) y hy B
    (by intro j hj; simp [B] at hj; omega)
  have a i : X (2*i) = x (2*i) := eX _ (by intro j hj; simp [A] at hj; omega)
  have b i : Y (2*i+1) = y (2*i+1) := eY _ (by intro j hj; simp [B] at hj; omega)
  refine ⟨X,Y,hX,hY,(a 0).trans x0,(eY _ (by intros; omega)).trans y0,
    (eX _ (by intro j hj; simp [A] at hj; omega)).trans x1,(b m).trans y1,
    fun i hi => ⟨(a i).trans (f i hi).1,(b i).trans (f i hi).2⟩,?_⟩
  intro o ef
  have fa : score X (sign 0 1 o) = 0 := by
    rw [sign_score,sub_eq_zero]
    exact le_antisymm (ef 1 0) (ef 0 1)
  have fb : score Y (sign 2 3 o) = 0 := by
    rw [sign_score,sub_eq_zero]
    exact le_antisymm (ef 3 2) (ef 2 3)
  have same (j : ℕ) (h : j < 2*m+1) : side (o ⟨j,h⟩) = side (o 0) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      refine Eq.trans (Eq.symm (side_eq ?_)) (ih (by omega))
      by_cases u : j%2=0
      · exact Or.inl (gX o fa j h (by simp [A]; omega))
      exact Or.inr (gY o fb j h (by simp [B]; omega))
  obtain ⟨i,hi⟩ := wins X hX o 0 (ef 0) (by omega)
  obtain ⟨j,hj⟩ := wins Y hY o 2 (ef 2) (by omega)
  have u : side (o i) = side (o j) := (same i i.isLt).trans (same j j.isLt).symm
  rw [hi,hj] at u
  contradiction

end
end CakeGrid

theorem cake_four_fixed_quantiles_obstruction (m : ℕ) (r : ℕ → ℝ)
    (r0 : r 0 = 0) (r1 : r (m+1) = 1)
    (hr : ∀ i < m+1, r i < r (i+1)) :
    ∃ X Y : ℕ → ℝ,
      (∀ j < 2*m+1, X j < X (j+1)) ∧ (∀ j < 2*m+1, Y j < Y (j+1)) ∧
      X 0 = 0 ∧ Y 0 = 0 ∧ X (2*m+1) = 1 ∧ Y (2*m+1) = 1 ∧
      (∀ i ≤ m, X (2*i) = r i ∧ Y (2*i+1) = r (i+1)) ∧
      ∀ o : Fin (2*m+1) → Fin 4,
      let v := fun (i j : Fin 4) =>
        let f := if i.val < 2 then X else Y
        ∑ l : Fin (2*m+1), if o l = j then f (l.val+1) - f l.val else 0
      ¬ ∀ i j, v i j ≤ v i i := by
  obtain ⟨X,Y,hX,hY,a,b,c,d,e,f⟩ := CakeGrid.impossible m r r0 r1 hr
  refine ⟨X,Y,hX,hY,a,b,c,d,e,?_⟩
  intro o
  simpa [CakeGrid.value,CakeGrid.side] using f o
