import AFTD.Prelude
import AFTD.Kb.Tcs.StarStripGraph
import AFTD.Kb.Tcs.IsExternalBisection
import AFTD.Kb.Tcs.C

/-!
# star_strip_external_bisection_packing

Topic: graphs   Node: 7ac792e38707

Provenance: original. Related work: OP-3848. Compare arXiv:2612.24444, Theorem 1.12 on existence of a single 2-bisection. Experiments 67603–67605 on edge coverage by many external bisections.

For any odd natural n, any natural b with 9b ≤ n, and any relation R on Fin 4, the star strip graph with those end links admits a family indexed by Fin b × Fin 3 of external bisections. Each labeling has equally many true and false vertices and at most one same-labeled neighbour at each vertex. For every edge at most one index gives the same label at its two ends. Repetitions are allowed.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
namespace StarStrip
open Finset

def masks : Fin 9 → Fin 4 → ℕ :=
  ![![7,0,0,0], ![1,7,6,6], ![2,4,5,5], ![7,1,0,0], ![5,2,3,6],
    ![0,5,6,3], ![6,3,1,5], ![5,0,2,2], ![0,7,7,7]]

def paint (j : Fin 3) (p : Fin 9 × Fin 4) := (masks p.1 p.2).testBit j.val

def seed := star_strip_graph 9 (fun _ _ => False)

local instance  aftdLocal_085906b803dea453_0 : DecidableRel seed.Adj := by unfold seed star_strip_graph; infer_instance

lemma local_ok : ∀ x y z, seed.Adj x y → seed.Adj x z →
    ∀ j, paint j x = paint j y → paint j x = paint j z → y = z := by decide +kernel

lemma packing : ∀ x y, seed.Adj x y →
    ∀ j k, paint j x = paint j y → paint k x = paint k y → j = k := by decide +kernel

lemma opposite : ∀ i k : Fin 9, (i=0 ∧ k=8 ∨ i=8 ∧ k=0) →
    ∀ a b : Fin 4, (a=0 ↔ b=0) → ∀ j, paint j (i,a) ≠ paint j (k,b) := by decide +kernel

lemma arm : ∀ i : Fin 9, (i=0 ∨ i=8) →
    ∀ b : Fin 4, b ≠ 0 → ∀ j, paint j (i,0) ≠ paint j (i,b) := by decide +kernel

def idx (t i : ℕ) : Fin 9 :=
  if h : t ≤ i ∧ i < t+9 then ⟨i-t,by omega⟩
  else if (i<t ↔ (i+t)%2=0) then 0 else 8

def proj {n : ℕ} (t : ℕ) (x : Fin n × Fin 4) := (idx t x.1.val,x.2)

def within {n : ℕ} (t : ℕ) (x : Fin n × Fin 4) := t ≤ x.1.val ∧ x.1.val < t+9

lemma pin {n t : ℕ} {x y : Fin n × Fin 4} (hx : within t x) (hy : within t y)
    (e : proj t x = proj t y) : x = y := by
  simp only [proj,Prod.mk.injEq,idx,dif_pos (show t ≤ x.1.val ∧ x.1.val < t+9 from hx),
    dif_pos (show t ≤ y.1.val ∧ y.1.val < t+9 from hy),Fin.mk.injEq] at e
  unfold within at hx hy
  exact Prod.ext (Fin.ext (by omega)) e.2

lemma nearby {t i k : ℕ} (e : i+1=k) (o : ¬ (t ≤ i ∧ k < t+9)) :
    (idx t i=0 ∧ idx t k=8 ∨ idx t i=8 ∧ idx t k=0) := by
  unfold idx
  split_ifs <;> simp [Fin.ext_iff] <;> omega

lemma wrap {t n i : ℕ} (h : t+9 ≤ n) (odd : n%2=1) (e : i+1=n) :
    (idx t i=0 ∧ idx t 0=8 ∨ idx t i=8 ∧ idx t 0=0) := by
  have par : (i+t)%2=t%2 := by rw [Nat.add_mod,show i%2=0 by omega,Nat.zero_add,Nat.mod_mod]
  unfold idx
  simp only [par,Nat.zero_add]
  split_ifs <;> simp [Fin.ext_iff] <;> omega

def step {n : ℕ} (R : Fin 4 → Fin 4 → Prop) (x y : Fin n × Fin 4) : Prop :=
    (x.1 = y.1 ∧ x.2 = 0 ∧ y.2 ≠ 0) ∨
    (x.1.val + 1 = y.1.val ∧ x.2 = y.2 ∧ x.2 ≠ 0) ∨
    (x.1.val + 1 = n ∧ y.1.val = 0 ∧ x.2 ≠ 0 ∧ y.2 ≠ 0 ∧ R x.2 y.2)

lemma forward {n t : ℕ} {R : Fin 4 → Fin 4 → Prop} (h : t+9 ≤ n) (odd : n%2=1)
    {x y : Fin n × Fin 4} (e : step R x y)
    {j} (m : paint j (proj t x) = paint j (proj t y)) :
    within t x ∧ within t y ∧ seed.Adj (proj t x) (proj t y) := by
  rcases e with ⟨e,a,b⟩|⟨e,a,b⟩|⟨e,z,a,b,_⟩
  · by_cases w : within t x
    · refine ⟨w,by simpa [within,← e] using w,?_,Or.inl (Or.inl ⟨?_,a,b⟩)⟩
      · intro eq
        exact b ((congrArg Prod.snd eq).symm.trans a)
      simp [proj,e]
    have u : idx t x.1.val = 0 ∨ idx t x.1.val = 8 := by
      unfold within at w
      rw [idx,dif_neg w]
      split <;> simp
    unfold proj at m
    rw [a,←e] at m
    exact False.elim (arm _ u _ b j m)
  · by_cases w : t ≤ x.1.val ∧ y.1.val < t+9
    · have wx : within t x := by unfold within; omega
      have wy : within t y := by unfold within; omega
      have r : (proj t x).1.val + 1 = (proj t y).1.val := by
        simp only [proj,idx,dif_pos (show t ≤ x.1.val ∧ x.1.val < t+9 from wx),
          dif_pos (show t ≤ y.1.val ∧ y.1.val < t+9 from wy)]
        omega
      refine ⟨wx,wy,?_,Or.inl (Or.inr (Or.inl ⟨r,a,b⟩))⟩
      intro eq
      rw [eq] at r
      omega
    exact False.elim (opposite _ _ (nearby e w) x.2 y.2 (by rw [a]) j m)
  unfold proj at m
  rw [z] at m
  exact False.elim (opposite _ _ (wrap h odd e) x.2 y.2 (by simp [a,b]) j m)

lemma restrict {n t : ℕ} {R : Fin 4 → Fin 4 → Prop} (h : t+9 ≤ n) (odd : n%2=1)
    {x y : Fin n × Fin 4} (e : (star_strip_graph n R).Adj x y)
    {j} (m : paint j (proj t x) = paint j (proj t y)) :
    within t x ∧ within t y ∧ seed.Adj (proj t x) (proj t y) := by
  rcases e.2 with a|a
  · exact forward (R:=R) h odd a m
  obtain ⟨u,v,w⟩ := forward (R:=R) h odd a m.symm
  exact ⟨v,u,w.symm⟩

def size (j : Fin 3) (r : Fin 9) : ℕ := ∑ i : Fin 4, if paint j (r,i) then 1 else 0

lemma totals : ∀ j, size j 0 = 1 ∧ size j 8 = 3 ∧
    (∑ i ∈ range 9, size j (⟨i%9,by omega⟩)) = 18 := by decide +kernel

def alt (i : ℕ) := if i%2=0 then 1 else 3

lemma before (t : ℕ) : (∑ i ∈ range t, alt (t-i)) = 2*t+t%2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,ih]
    unfold alt at *
    split <;> omega

lemma after (r : ℕ) : (∑ i ∈ range r, alt i) + r%2 = 2*r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ]
    unfold alt at *
    split <;> omega

lemma balanced {n t : ℕ} (h : t+9 ≤ n) (odd : n%2=1) (j : Fin 3) :
    2 * (univ.filter (fun x : Fin n × Fin 4 => paint j (proj t x) = true)).card =
      Fintype.card (Fin n × Fin 4) := by
  obtain ⟨a,b,c⟩ := totals j
  let f := fun i => size j (idx t i)
  have left : (∑ i ∈ range t, f i) = 2*t+t%2 := by
    rw [← before]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    unfold f idx alt
    split_ifs <;> omega
  have mid : (∑ i ∈ range 9, f (t+i)) = 18 := by
    rw [← c]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    unfold f idx
    rw [dif_pos (by omega)]
    congr 1
    ext
    simp [Nat.mod_eq_of_lt this]
  let r := n-(t+9)
  have right : (∑ i ∈ range r, f (t+9+i)) + r%2 = 2*r := by
    rw [← after r]
    congr 1
    apply sum_congr rfl
    intro i hi
    unfold f idx alt
    split_ifs <;> omega
  rw [card_filter,Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  change 2 * (∑ i : Fin n, f i.val) = n*4
  rw [Fin.sum_univ_eq_sum_range]
  have all : (∑ i ∈ range n, f i) =
      (∑ i ∈ range t, f i) + (∑ i ∈ range 9, f (t+i)) + ∑ i ∈ range r, f (t+9+i) := by
    conv => lhs; rw [show n=t+9+r by unfold r; omega,sum_range_add,sum_range_add]
  rw [all,left,mid]
  unfold r at *
  omega
end StarStrip

open StarStrip in
theorem star_strip_external_bisection_packing (n b : ℕ) (odd : n%2=1) (hb : 9*b ≤ n)
    (R : Fin 4 → Fin 4 → Prop) :
    ∃ f : Fin b × Fin 3 → Fin n × Fin 4 → Bool,
      (∀ i, is_external_bisection (star_strip_graph n R) (f i)) ∧
      ∀ x y, (star_strip_graph n R).Adj x y → ∀ i j, f i x = f i y → f j x = f j y → i = j := by
  have ht (i : Fin b) : 9*i.val+9 ≤ n := by omega
  refine ⟨fun i x => paint i.2 (proj (9*i.1.val) x), fun i => ⟨balanced (ht _) odd _,?_⟩,?_⟩
  · intro x y z a b u v
    obtain ⟨_,wy,e⟩ := restrict (ht i.1) odd a u
    obtain ⟨_,wz,g⟩ := restrict (ht i.1) odd b v
    exact pin wy wz (local_ok _ _ _ e g _ u v)
  intro x y a i j u v
  obtain ⟨wx,_,e⟩ := restrict (ht i.1) odd a u
  obtain ⟨vx,_,_⟩ := restrict (ht j.1) odd a v
  have ij : i.1 = j.1 := by unfold within at wx vx; exact Fin.ext (by omega)
  dsimp only at v
  rw [← ij] at v
  exact Prod.ext ij (packing _ _ e _ _ u v)
