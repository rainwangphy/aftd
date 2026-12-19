import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicExponentPencil
import AFTD.Kb.NumberTheory.SternDiatomicFilteredBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicEvenNeighbors
import AFTD.Kb.NumberTheory.SternDiatomicDyadicRelation
import AFTD.Kb.NumberTheory.SternDiatomicDoublePair
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C

/-!
# stern_diatomic_filtered_powers

Topic: elementary_number_theory   Node: 621a4dd099f5

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Intermediate reduction for the dyadic shift criterion.

At every shift 2^a the order 2^k rational Hankel determinant of the three-term filtered sequence t(j)=s(j)+s(j+1)+s(j+2) is nonzero. Here a and k are arbitrary natural numbers and s is the diatomic sequence.
-/

namespace DiatomicCycle
open Matrix LUMoment DiatomicBinary
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 2600
variable {n m h : ℕ}

def B (h : ℕ) (x : Fin n → F) (i : ℕ) := ∑ j, b (i+j.val+h)*x j
def Srow (x : Fin n → F) (i : ℕ) := ∑ j, s (i+j.val)*x j
def Cyc (n : ℕ) (y : ℕ → F) := ∀ i, i+2<n → y i + y (i+1) + y (i+2)=0
def Quiet (h n : ℕ) := ∀ x : Fin n → F, Cyc n (B h x) → ∀ i, Srow x i=0
def Regular (h n : ℕ) := ∀ x : Fin n → F, (∀ i<n, B h x i=0) → x=0
def Good (h n : ℕ) := Quiet h n ∧ Regular h n

lemma cycS (x : Fin n → F) (d : ℕ) : Cyc m (fun i => Srow x (i+d)) := by
  intro i _
  simp only [Srow,← Finset.sum_add_distrib,← add_mul]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [show i+1+d+j.val=i+d+j.val+1 by omega,
    show i+2+d+j.val=i+d+j.val+2 by omega,period,zero_mul]

lemma Cyc.add {y z : ℕ → F} (hy : Cyc n y) (hz : Cyc n z) :
    Cyc n (fun i => y i+z i) := by
  intro i hi
  dsimp only
  linear_combination hy i hi + hz i hi

lemma Cyc.remove {y z : ℕ → F} (h : Cyc n (fun i => y i+z i)) (hz : Cyc n z) :
    Cyc n y := by
  intro i hi
  have he:= h i hi
  dsimp only at he
  linear_combination he - hz i hi

lemma Cyc.halve {y : ℕ → F} (hy : Cyc (2*n) y) (d : ℕ) (hd : d≤1) :
    Cyc n (fun i => y (2*i+d)) := by
  intro i hi
  have h0:=hy (2*i+d) (by omega)
  have h1:=hy (2*i+d+1) (by omega)
  have h2:=hy (2*i+d+2) (by omega)
  dsimp only
  rw [show 2*(i+1)+d=2*i+d+2 by omega,show 2*(i+2)+d=2*i+d+2+2 by omega]
  rw [show 2*i+d+1+1=2*i+d+2 by omega,show 2*i+d+1+2=2*i+d+2+1 by omega] at h1
  linear_combination h0 - h1 + h2

def l (v : Fin (2*n) → F) (j : Fin n) := v (DiatomicBlocks.perm n (.inl j))
def r (v : Fin (2*n) → F) (j : Fin n) := v (DiatomicBlocks.perm n (.inr j))

lemma split (v : Fin (2*n) → F) (g : ℕ → F) :
    ∑ j, g j.val * v j = (∑ j : Fin n, g (2*j.val) * l v j) +
      ∑ j : Fin n, g (2*j.val+1) * r v j := by
  rw [← (DiatomicBlocks.perm n).sum_comp (fun j => g j.val * v j),Fintype.sum_sum_type]
  rfl

lemma se (j : ℕ) : s (2*j)=s j := by unfold s; rw [(stern_diatomic_double_pair _).1]
lemma so (j : ℕ) : s (2*j+1)=s j+s (j+1) := by
  unfold s; rw [(stern_diatomic_double_pair _).2,Nat.cast_add]
lemma be (j : ℕ) : b (2*j)=s j+s (j+1) := by
  unfold s b; rw [half_even,(stern_diatomic_double_pair _).2,Nat.cast_add]
lemma bo (j : ℕ) : b (2*j+1)=b j+s (j+1) := by
  unfold s b; rw [half_odd,Nat.cast_add]

lemma evenB (h : ℕ) (v : Fin (2*n) → F) (i : ℕ) :
    B (2*h) v (2*i) = B h (r v) i +
      ((Srow (l v) (i+h)+Srow (l v) (i+(h+1))) + Srow (r v) (i+(h+1))) := by
  rw [B,split v (fun j => b (2*i+j+2*h))]
  have e (j : ℕ) : b (2*i+2*j+2*h)=s (i+h+j)+s (i+(h+1)+j) := by
    rw [show 2*i+2*j+2*h=2*(i+h+j) by omega,be,show i+h+j+1=i+(h+1)+j by omega]
  have f (j : ℕ) : b (2*i+(2*j+1)+2*h)=b (i+j+h)+s (i+(h+1)+j) := by
    rw [show 2*i+(2*j+1)+2*h=2*(i+j+h)+1 by omega,bo,show i+j+h+1=i+(h+1)+j by omega]
  simp only [e,f,add_mul,Finset.sum_add_distrib,B,Srow]
  abel

lemma oddB (h : ℕ) (v : Fin (2*n) → F) (i : ℕ) :
    B (2*h) v (2*i+1) = B h (l v) i +
      (Srow (l v) (i+(h+1)) + (Srow (r v) (i+(h+1))+Srow (r v) (i+(h+2)))) := by
  rw [B,split v (fun j => b (2*i+1+j+2*h))]
  have e (j : ℕ) : b (2*i+1+2*j+2*h)=b (i+j+h)+s (i+(h+1)+j) := by
    rw [show 2*i+1+2*j+2*h=2*(i+j+h)+1 by omega,bo,show i+j+h+1=i+(h+1)+j by omega]
  have f (j : ℕ) : b (2*i+1+(2*j+1)+2*h)=s (i+(h+1)+j)+s (i+(h+2)+j) := by
    rw [show 2*i+1+(2*j+1)+2*h=2*(i+(h+1)+j) by omega,be,show i+(h+1)+j+1=i+(h+2)+j by omega]
  simp only [e,f,add_mul,Finset.sum_add_distrib,B,Srow]
  abel

lemma silent (v : Fin (2*n) → F) (hl : ∀ i,Srow (l v) i=0) (hr : ∀ i,Srow (r v) i=0) :
    ∀ i,Srow v i=0 := by
  intro i
  obtain ⟨k,rfl|rfl⟩ : ∃ k,i=2*k ∨ i=2*k+1 := ⟨i/2,by omega⟩
  · have he : Srow v (2*k) = Srow (l v) k + (Srow (r v) k + Srow (r v) (k+1)) := by
      rw [Srow,split v (fun j => s (2*k+j))]
      have e (j : ℕ) : s (2*k+2*j)=s (k+j) := by rw [← mul_add,se]
      have f (j : ℕ) : s (2*k+(2*j+1))=s (k+j)+s (k+1+j) := by
        rw [← Nat.add_assoc,← mul_add,so,show k+j+1=k+1+j by omega]
      simp only [e,f,add_mul,Finset.sum_add_distrib,Srow]
    rw [he,hl,hr,hr];simp
  · have he : Srow v (2*k+1) = (Srow (l v) k + Srow (l v) (k+1)) + Srow (r v) (k+1) := by
      rw [Srow,split v (fun j => s (2*k+1+j))]
      have e (j : ℕ) : s (2*k+1+2*j)=s (k+j)+s (k+1+j) := by
        rw [show 2*k+1+2*j=2*(k+j)+1 by omega,so,show k+j+1=k+1+j by omega]
      have f (j : ℕ) : s (2*k+1+(2*j+1))=s (k+1+j) := by
        rw [show 2*k+1+(2*j+1)=2*(k+1+j) by omega,se]
      simp only [e,f,add_mul,Finset.sum_add_distrib,Srow]
    rw [he,hl,hl,hr];simp

lemma project (q : Quiet h n) (v : Fin (2*n) → F) (hv : Cyc (2*n) (B (2*h) v)) :
    (∀ i,Srow (l v) i=0) ∧ (∀ i,Srow (r v) i=0) := by
  have ho := hv.halve 1 le_rfl
  have he := hv.halve 0 (by decide)
  simp only [oddB] at ho
  simp only [Nat.add_zero,evenB] at he
  exact ⟨q _ (ho.remove ((cycS _ _).add ((cycS _ _).add (cycS _ _)))),
    q _ (he.remove (((cycS _ _).add (cycS _ _)).add (cycS _ _)))⟩

lemma double (g : Good h n) : Good (2*h) (2*n) := by
  constructor
  · intro v hv
    exact silent _ (project g.1 v hv).1 (project g.1 v hv).2
  intro v hv
  have hc : Cyc (2*n) (B (2*h) v) := by
    intro i hi
    rw [hv _ (by omega),hv _ (by omega),hv _ hi];simp
  obtain ⟨hl,hr⟩:=project g.1 v hc
  have a : l v=0 := by
    apply g.2
    intro i hi
    have hh:=hv (2*i+1) (by omega)
    simpa only [oddB,hl,hr,add_zero] using hh
  have c : r v=0 := by
    apply g.2
    intro i hi
    have hh:=hv (2*i) (by omega)
    simpa only [evenB,hl,hr,add_zero] using hh
  funext i
  obtain ⟨j,rfl⟩ := (DiatomicBlocks.perm n).surjective i
  cases j with
  | inl j => exact congrFun a j
  | inr j => exact congrFun c j

lemma transfer (g : Regular h n) : (hankel DiatomicBlocks.t h n).det ≠ 0 := by
  apply DiatomicBinary.transferG
  intro hz
  obtain ⟨x,hx,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  apply hx
  apply g
  intro i hi
  exact congrFun he ⟨i,hi⟩


lemma quietCert (hh : 4 ≤ n)
    (p : ∀ j : Fin n, s j.val = b (0+j.val+h)+b (3+j.val+h))
    (q : ∀ j : Fin n, s (1+j.val) = b (0+j.val+h)+b (1+j.val+h)+b (2+j.val+h)) :
    Quiet h n := by
  intro x hx
  have A:=hx 0 (by omega)
  have C:=hx 1 (by omega)
  have u : Srow x 0=0 := by
    have e : Srow x 0 = B h x 0 + B h x 3 := by
      simp only [Srow,Nat.zero_add]
      rw [B,B,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by rw [p,add_mul])
    rw [e]
    change B h x 0+B h x 1+B h x 2=0 at A
    change B h x 1+B h x 2+B h x 3=0 at C
    have htwo : (2:F)=0 := by decide
    linear_combination A + C - (B h x 1+B h x 2)*htwo
  have v : Srow x 1=0 := by
    have e : Srow x 1 = B h x 0 + B h x 1 + B h x 2 := by
      rw [Srow,B,B,B,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by rw [q,add_mul,add_mul])
    rw [e]
    exact A
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => exact u
    | 1 => exact v
    | j+2 =>
      have he:=cycS (m:=j+3) x 0 j (by omega)
      simpa only [Nat.add_zero,ih j (by omega),ih (j+1) (by omega),zero_add] using he

lemma regularCert (w : Fin n → Finset ℕ) (hw : ∀ i, ∀ j∈w i, j<n)
    (hc : ∀ i j : Fin n, (∑ k ∈ w i, b (k+j.val+h)) = if i=j then 1 else 0) : Regular h n := by
  intro x hx
  funext i
  have he : (∑ k ∈ w i,B h x k)=0 := Finset.sum_eq_zero (fun k hk => hx k (hw i k hk))
  simp only [B] at he
  rw [Finset.sum_comm] at he
  simpa only [← Finset.sum_mul,hc,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
    if_true,Pi.zero_apply] using he

set_option maxHeartbeats 4800000
def digit (d j : ℕ) : F := ((d / 2^j)%2 : ℕ)
def Table (h n d : ℕ) := ∀ j, j+2 ≤ 2*n → b (j+h) = digit d j
lemma regTable {d : ℕ} (t : Table h n d) (w : Fin n → Finset ℕ) (hw : ∀ i, ∀ j∈w i, j<n)
    (hc : ∀ i j : Fin n, (∑ k ∈ w i, digit d (k+j.val)) = if i=j then 1 else 0) :
    Regular h n := by
  apply regularCert w hw
  intro i j
  rw [← hc i j]
  exact Finset.sum_congr rfl fun k hk => t _ (by have := hw i k hk; omega)
lemma quietTable {d : ℕ} (hn : 4 ≤ n) (h8 : n≤8) (t : Table h n d)
    (p : ∀ j : Fin n, digit 438 j.val = digit d (0+j.val)+digit d (3+j.val))
    (q : ∀ j : Fin n, digit 438 (1+j.val) =
       digit d (0+j.val)+digit d (1+j.val)+digit d (2+j.val)) :
    Quiet h n := by
  have hs (j : ℕ) (hj : j≤8) : s j=digit 438 j := by
    obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩:=DiatomicBlocks.small
    interval_cases j <;> simp only [s,v0,v1,v2,v3,v4,v5,v6,v7,v8] <;> decide
  apply quietCert hn
  · intro j
    rw [hs _ (by omega),t _ (by omega),t _ (by omega),p]
  · intro j
    rw [hs _ (by omega),t _ (by omega),t _ (by omega),t _ (by omega),q]

lemma tables : Table 8 4 20 ∧ Table 16 4 77 ∧ Table 32 8 19732 := by
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩:=DiatomicBlocks.small
  have v9 : sternDiatomic 9 = 4 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v4,v5] using (stern_diatomic_double_pair 4).2
  have v10 : sternDiatomic 10 = 3 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v5] using (stern_diatomic_double_pair 5).1
  have v11 : sternDiatomic 11 = 5 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v5,v6] using (stern_diatomic_double_pair 5).2
  have v12 : sternDiatomic 12 = 2 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v6] using (stern_diatomic_double_pair 6).1
  have v13 : sternDiatomic 13 = 5 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v6,v7] using (stern_diatomic_double_pair 6).2
  have v14 : sternDiatomic 14 = 3 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v7] using (stern_diatomic_double_pair 7).1
  have v15 : sternDiatomic 15 = 4 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v7,v8] using (stern_diatomic_double_pair 7).2
  have v16 : sternDiatomic 16 = 1 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v8] using (stern_diatomic_double_pair 8).1
  have v17 : sternDiatomic 17 = 5 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v8,v9] using (stern_diatomic_double_pair 8).2
  have v18 : sternDiatomic 18 = 4 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v9] using (stern_diatomic_double_pair 9).1
  have v19 : sternDiatomic 19 = 7 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v9,v10] using (stern_diatomic_double_pair 9).2
  have v20 : sternDiatomic 20 = 3 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v10] using (stern_diatomic_double_pair 10).1
  have v21 : sternDiatomic 21 = 8 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v10,v11] using (stern_diatomic_double_pair 10).2
  have v22 : sternDiatomic 22 = 5 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v11] using (stern_diatomic_double_pair 11).1
  have v23 : sternDiatomic 23 = 7 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v11,v12] using (stern_diatomic_double_pair 11).2
  have v24 : sternDiatomic 24 = 2 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v12] using (stern_diatomic_double_pair 12).1
  have v25 : sternDiatomic 25 = 7 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v12,v13] using (stern_diatomic_double_pair 12).2
  have v26 : sternDiatomic 26 = 5 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v13] using (stern_diatomic_double_pair 13).1
  have v27 : sternDiatomic 27 = 8 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v13,v14] using (stern_diatomic_double_pair 13).2
  have v28 : sternDiatomic 28 = 3 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v14] using (stern_diatomic_double_pair 14).1
  have v29 : sternDiatomic 29 = 7 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v14,v15] using (stern_diatomic_double_pair 14).2
  have v30 : sternDiatomic 30 = 4 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v15] using (stern_diatomic_double_pair 15).1
  have v31 : sternDiatomic 31 = 5 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v15,v16] using (stern_diatomic_double_pair 15).2
  have v32 : sternDiatomic 32 = 1 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v16] using (stern_diatomic_double_pair 16).1
  have v33 : sternDiatomic 33 = 6 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v16,v17] using (stern_diatomic_double_pair 16).2
  have v34 : sternDiatomic 34 = 5 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v17] using (stern_diatomic_double_pair 17).1
  have v35 : sternDiatomic 35 = 9 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v17,v18] using (stern_diatomic_double_pair 17).2
  have v36 : sternDiatomic 36 = 4 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v18] using (stern_diatomic_double_pair 18).1
  have v37 : sternDiatomic 37 = 11 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v18,v19] using (stern_diatomic_double_pair 18).2
  have v38 : sternDiatomic 38 = 7 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v19] using (stern_diatomic_double_pair 19).1
  have v39 : sternDiatomic 39 = 10 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v19,v20] using (stern_diatomic_double_pair 19).2
  have v40 : sternDiatomic 40 = 3 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v20] using (stern_diatomic_double_pair 20).1
  have v41 : sternDiatomic 41 = 11 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v20,v21] using (stern_diatomic_double_pair 20).2
  have v42 : sternDiatomic 42 = 8 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v21] using (stern_diatomic_double_pair 21).1
  have v43 : sternDiatomic 43 = 13 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v21,v22] using (stern_diatomic_double_pair 21).2
  have v44 : sternDiatomic 44 = 5 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v22] using (stern_diatomic_double_pair 22).1
  have v45 : sternDiatomic 45 = 12 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v22,v23] using (stern_diatomic_double_pair 22).2
  have v46 : sternDiatomic 46 = 7 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v23] using (stern_diatomic_double_pair 23).1
  have v47 : sternDiatomic 47 = 9 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v23,v24] using (stern_diatomic_double_pair 23).2
  have v48 : sternDiatomic 48 = 2 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v24] using (stern_diatomic_double_pair 24).1
  refine ⟨?_,?_,?_⟩ <;> intro j hj
  all_goals
    first | have hu : j ≤ 6 := by omega | have hu : j ≤ 14 := by omega
    interval_cases j <;> simp only [b,half,Nat.reduceAdd,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22,v23,v24,v32,v33,v34,v35,v36,v37,v38,v39,v40,v41,v42,v43,v44,v45,v46,v47,v48] <;> decide
lemma table8 : Table 8 4 20 := tables.1

lemma reg8 : Regular 8 4 := by
  apply regTable table8 ![{0,2}, {3}, {0}, {1,3}] <;> decide

lemma good8 : Good 8 4 := by
  exact ⟨quietTable (by decide) (by decide) table8 (by decide) (by decide),reg8⟩

lemma table16 : Table 16 4 77 := tables.2.1

lemma reg16 : Regular 16 4 := by
  apply regTable table16 ![{0,1,2,3}, {0,1,3}, {0,3}, {0,1,2}] <;> decide

lemma table32 : Table 32 8 19732 := tables.2.2

lemma reg32 : Regular 32 8 := by
  apply regTable table32 ![{0,2,3,5,7}, {2,3,4,6}, {0,1,7}, {0,1,3,6}, {1,7}, {0,6}, {1,3,5}, {0,2,4}] <;> decide

lemma good32 : Good 32 8 := by
  exact ⟨quietTable (by decide) (by decide) table32 (by decide) (by decide),reg32⟩


set_option maxHeartbeats 1200000
lemma jump (a j : ℕ) (hj : j+2≤2^a) :
    half (j+2^(a+1)) = half (j+2^a) + half j := by
  have f (d : ℕ) (hd : d≤2) : sternDiatomic (j+2^(a+1)+d) =
      sternDiatomic (j+2^a+d) + sternDiatomic (j+d) := by
    rw [Nat.add_right_comm, Nat.add_right_comm j (2^a), DiatomicWhole.step _ _ (by omega)]
  have e := twice (j+2^(a+1))
  rw [f 1 (by decide),f 2 (by decide),DiatomicWhole.step _ _ (by omega)] at e
  have g := twice (j+2^a)
  have r := twice j
  omega

lemma repeatB (a n : ℕ) (ha : 2*n≤2^a) (v : Fin n → F) :
    ∀ i<n, B (2^(a+2)) v i = B (2^a) v i := by
  intro i hi
  unfold B
  apply Finset.sum_congr rfl
  intro j _
  have hh : i+j.val+2 ≤ 2^a := by omega
  have hh' : i+j.val+2 ≤ 2^(a+1) := by rw [pow_succ];omega
  unfold b
  rw [jump _ _ hh',jump _ _ hh,Nat.cast_add,Nat.cast_add,add_assoc,← two_mul,
    show (2:F)=0 by decide,zero_mul,add_zero]

lemma regBack (a n : ℕ) (ha : 2*n≤2^a) (g : Regular (2^a) n) :
    Regular (2^(a+2)) n := by
  intro v hv
  apply g
  intro i hi
  rw [← repeatB a n ha _ i hi,hv _ hi]

lemma goodBack (a n : ℕ) (ha : 2*n≤2^a) (g : Good (2^a) n) :
    Good (2^(a+2)) n := by
  refine ⟨?_, regBack _ _ ha g.2⟩
  intro v hv
  apply g.1
  intro i hi
  rw [← repeatB a n ha _ _ (by omega),← repeatB a n ha _ (i+1) (by omega),
    ← repeatB a n ha _ (i+2) hi]
  exact hv i hi

lemma four (d : ℕ) : Regular (2^(d+3)) 4 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    match d with
    | 0 => exact reg8
    | 1 => exact reg16
    | k+2 =>
      rw [show k+2+3=k+3+2 by omega]
      apply regBack _ _ _ (ih k (by omega))
      exact Nat.pow_le_pow_right (n:=2) (by decide) (show 3≤k+3 by omega)

lemma eight (d : ℕ) : Good (2^(d+4)) 8 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    match d with
    | 0 => exact double good8
    | 1 => exact good32
    | k+2 =>
      rw [show k+2+4=k+4+2 by omega]
      apply goodBack _ _ _ (ih k (by omega))
      exact Nat.pow_le_pow_right (n:=2) (by decide) (show 4≤k+4 by omega)

lemma tower (d k : ℕ) : Good (2^(d+k+4)) (2^(k+3)) := by
  induction k with
  | zero => exact eight d
  | succ k ih =>
    rw [show d+k.succ+4=d+k+4+1 by omega,show k.succ+3=k+3+1 by omega,
      pow_succ',pow_succ' _ (k+3)]
    exact double ih

lemma wide (a k : ℕ) (hk : 2≤k) (ha : k<a) : Regular (2^a) (2^k) := by
  by_cases he : k=2
  · subst k
    obtain ⟨d,rfl⟩ : ∃ d,a=d+3 := ⟨a-3,by omega⟩
    exact four d
  obtain ⟨j,rfl⟩ : ∃ j,k=j+3 := ⟨k-3,by omega⟩
  obtain ⟨d,rfl⟩ : ∃ d,a=d+j+4 := ⟨a-j-4,by omega⟩
  exact (tower d j).2

lemma same (a k : ℕ) (hk : 1≤k) (ha : a≤k) :
    (hankel DiatomicBlocks.t (2^a) (2^k)).det ≠ 0 := by
  obtain ⟨j,rfl⟩ : ∃ j,k=j+1 := ⟨k-1,by omega⟩
  by_cases he : a=j+1
  · subst a
    apply stern_diatomic_filtered_binary_windows j 1 _ _ le_rfl le_rfl
    left
    rw [pow_succ]; ring
  cases j with
  | zero =>
    have : a=0 := by omega
    subst a
    obtain ⟨_,e1,e2,e3,e4,e5,_⟩:= DiatomicBlocks.small
    change (hankel DiatomicBlocks.t 1 2).det ≠ 0
    norm_num [Matrix.det_fin_two,hankel,DiatomicBlocks.t,DiatomicBlocks.s,e1,e2,e3,e4,e5]
  | succ j =>
    apply stern_diatomic_filtered_binary_windows j 1 _ _ le_rfl (Nat.pow_le_pow_right (by decide) (by omega))
    right
    rw [pow_succ,pow_succ]; ring

open DiatomicBlocks in
lemma first (a : ℕ) : DiatomicBlocks.s (2^a)=1 ∧
    DiatomicBlocks.s (1+2^a)=(a:ℚ)+1 := by
  induction a with
  | zero =>
    obtain ⟨_,e1,e2,_⟩:=DiatomicBlocks.small
    norm_num [DiatomicBlocks.s,e1,e2]
  | succ a ih =>
    rw [pow_succ',show 1+2*2^a=2*2^a+1 by omega,DiatomicBlocks.even,DiatomicBlocks.odd,
      Nat.add_comm (2^a) 1,ih.1,ih.2,Nat.cast_succ]
    constructor <;> ring

lemma second (a : ℕ) : DiatomicBlocks.s (2+2^(a+1))=(a:ℚ)+1 := by
  rw [pow_succ',show 2+2*2^a=2*(1+2^a) by omega,DiatomicBlocks.even,(first a).2]

lemma orderTwo (a : ℕ) : (hankel DiatomicBlocks.s (2^a) 2).det ≠ 0 := by
  cases a with
  | zero =>
    obtain ⟨_,e1,e2,e3,_⟩:=DiatomicBlocks.small
    norm_num [Matrix.det_fin_two,hankel,DiatomicBlocks.s,e1,e2,e3]
  | succ a =>
    simp only [Matrix.det_fin_two,hankel,Fin.val_zero,Fin.val_one,Nat.zero_add,Nat.add_zero,
      show 1+1=2 by rfl,(first (a+1)).1,(first (a+1)).2,second,Nat.cast_succ]
    nlinarith [sq_nonneg (a:ℚ)]

lemma tiny (a : ℕ) : (hankel DiatomicBlocks.t (2^a) 1).det ≠ 0 := by
  simp only [Matrix.det_fin_one,hankel,Fin.val_zero,Nat.zero_add,DiatomicBlocks.t,(first a).1]
  unfold DiatomicBlocks.s
  positivity

lemma smallTwo (a : ℕ) : (hankel DiatomicBlocks.t (2^(a+2)) 2).det ≠ 0 := by
  have e3 : DiatomicBlocks.s (3+2^(a+2))=(a:ℚ)*2+3 := by
    rw [pow_succ',show 3+2*2^(a+1)=2*(1+2^(a+1))+1 by omega,DiatomicBlocks.odd,
      show 1+2^(a+1)+1=2+2^(a+1) by omega,(first _).2,second,Nat.cast_succ]
    ring
  have e4 : DiatomicBlocks.s (4+2^(a+2))=(a:ℚ)+1 := by
    rw [pow_succ',show 4+2*2^(a+1)=2*(2+2^(a+1)) by omega,DiatomicBlocks.even,second]
  have e (i : ℕ) : DiatomicBlocks.t (i+2^(a+2)) =
      DiatomicBlocks.s (i+2^(a+2)) + DiatomicBlocks.s (i+1+2^(a+2)) +
        DiatomicBlocks.s (i+2+2^(a+2)) := by
    rw [DiatomicBlocks.t,Nat.add_right_comm i _ 1,Nat.add_right_comm i _ 2]
  rw [Matrix.det_fin_two]
  change (DiatomicBlocks.t (0+2^(a+2)) * DiatomicBlocks.t (2+2^(a+2)) -
    DiatomicBlocks.t (1+2^(a+2))*DiatomicBlocks.t (1+2^(a+2))) ≠ 0
  rw [e 0,e 1,e 2]
  norm_num only [Nat.zero_add,show (1:ℕ)+1=2 by rfl,show (1:ℕ)+2=3 by rfl,
    show (2:ℕ)+1=3 by rfl,show (2:ℕ)+2=4 by rfl,(first (a+2)).1,(first (a+2)).2,
    second (a+1),e3,e4,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  nlinarith [sq_nonneg (a:ℚ)]

lemma allT (a k : ℕ) : (hankel DiatomicBlocks.t (2^a) (2^k)).det ≠ 0 := by
  by_cases he : k=0
  · subst k; exact tiny a
  by_cases ha : a≤k
  · exact same a k (by omega) ha
  by_cases hk : k=1
  · subst k
    obtain ⟨j,rfl⟩ : ∃ j,a=j+2 := ⟨a-2,by omega⟩
    exact smallTwo j
  exact transfer (wide a k (by omega) (by omega))

end
end DiatomicCycle

theorem stern_diatomic_filtered_powers (a k : ℕ) :
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ) + sternDiatomic (j+1) +
      sternDiatomic (j+2)) (2^a) (2^k)).det ≠ 0 := DiatomicCycle.allT a k
