import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cake_four_forced_nonadjacent_trims

Topic: fair_division   Node: fd534b29dff9

Provenance: original. Related work: OP-4191. Session 2, IN-2604. Tests a restriction of the equal-cut and one-sided trimming step discussed in arXiv:2611.30002. Experiments 74877, 74881 and 74884, with separate repairs in 74887.

There are four continuous strictly increasing normalized cumulative valuations on the unit interval such that for every choice of cutter there are two specific nonadjacent slots of the unique equal-quarter partition that must both be shortened in any envy-free bijective assignment of the retained pieces. In each slot an arbitrary prefix or suffix, possibly empty or full, can be retained. This rules out always joining the scraps after at most two one-sided trims, even when the cutter and retained ends are chosen adaptively.
-/

namespace CakeBarrier
open Finset
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 3000
abbrev A := Fin 4
abbrev J := Fin 22
def grid (i : A) (j : J) : ℤ := (([[0, 18, 10272, 10278, 10284, 10290, 10296, 11998, 12852, 13676, 13694, 13712, 13718, 20496, 20532, 20538, 20544, 27406, 30774, 30792, 30816, 41088], [0, 6, 12, 10266, 10272, 13596, 13602, 13644, 13668, 13674, 13692, 13698, 13710, 13716, 20544, 20550, 27402, 27408, 30816, 30822, 34248, 41088], [0, 6, 108, 114, 126, 10272, 20538, 20544, 30816, 30822, 40458, 40464, 40668, 40674, 40818, 40842, 40866, 40872, 40956, 40962, 40968, 41088], [0, 6, 2613, 10230, 10236, 10242, 10248, 10254, 10260, 10266, 10272, 20538, 20544, 20616, 25734, 25740, 30810, 30816, 30846, 30852, 33417, 41088]] : List (List ℤ)).getD i.val []).getD j.val 0
def cuts : A → Fin 5 → J :=
  ![![0,2,16,20,21],![0,4,14,18,21],![0,5,7,8,21],![0,10,12,17,21]]
def pivot (c : A) (s : Bool) : J :=
  if s then ![3,6,11,9] c else ![15,13,19,1] c
def first : A → A := ![1,1,3,0]
def other : A → A := ![3,3,0,2]
def vl (c i j : A) : ℤ := grid i (cuts c j.succ) - grid i (cuts c j.castSucc)
def part (c : A) (s : Bool) (i : A) : ℤ :=
  if s then grid i (pivot c s) - grid i (cuts c (first c).castSucc)
  else grid i (cuts c (first c).succ) - grid i (pivot c s)
lemma numbers : (∀ i : A, grid i 0=0 ∧ grid i 21=41088) ∧
    (∀ i : A, ∀ j k : J, j < k → grid i j < grid i k) ∧
    (∀ c : A, cuts c 0=0 ∧ cuts c 4=21 ∧ ∀ j : Fin 5, grid c (cuts c j)=10272*j.val) := by
  decide +kernel
lemma top_pair (c : A) : ∃ a b : A, a ≠ b ∧
    (∀ j, j ≠ first c → vl c a j < vl c a (first c)) ∧
    (∀ j, j ≠ first c → vl c b j < vl c b (first c)) := by
  revert c
  decide +kernel
lemma gates (c : A) (s : Bool) : ∃ t a b : A, a ≠ b ∧ t ≠ a ∧ t ≠ b ∧
    (∀ j, j ≠ first c → vl c t j < part c s t) ∧
    (∀ i, i=a ∨ i=b → part c s i < vl c i (other c) ∧
      ∀ j, j ≠ first c → j ≠ other c → vl c i j < vl c i (other c)) := by
  revert c s
  decide +kernel

def pos (k : J) := (k.val:ℝ)/21
def ht (i : A) (k : J) := (grid i k:ℝ)-k.val
def ramp (i : A) (k : J) (x : ℝ) := ht i k - 50000 * max 0 ((k.val:ℝ)-21*x)
def value (i : A) (x : ℝ) :=
  (21*x + univ.sup' univ_nonempty (fun k => ramp i k x))/41088

lemma con (i : A) : Continuous (value i) := by
  unfold value
  have h : Continuous (fun x => univ.sup' univ_nonempty (fun k => ramp i k x)) := by
    apply Continuous.finset_sup'_apply (f:=ramp i)
    intro j _
    unfold ramp
    fun_prop
  fun_prop
lemma inc (i : A) : StrictMono (value i) := by
  intro x y lt
  unfold value
  apply div_lt_div_of_pos_right _ (by norm_num)
  apply add_lt_add_of_lt_of_le (by linarith : 21*x < 21*y)
  apply Finset.sup'_le
  intro k hk
  refine le_trans ?_ (Finset.le_sup' (fun k => ramp i k y) hk)
  unfold ramp
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) (by norm_num)) _
lemma height (i : A) (j k : J) :
    ht i k - 50000 * max (0:ℝ) ((k.val:ℝ)-j.val) ≤ ht i j := by
  have p : ∀ i : A, ∀ j k : J, grid i k - k.val - 50000 * max (0:ℤ) ((k.val:ℤ)-j.val) ≤ grid i j - j.val := by
    decide +kernel
  unfold ht
  exact_mod_cast p i j k
lemma interp (i : A) (k : J) : value i (pos k) = (grid i k:ℝ)/41088 := by
  have q : (21:ℝ)*pos k=k.val := by unfold pos; ring
  have m : univ.sup' univ_nonempty (fun j => ramp i j (pos k)) = ht i k := by
    apply le_antisymm
    · apply sup'_le
      intro j _
      simpa only [ramp,q] using (show ht i j - 50000 * max (0:ℝ) ((j.val:ℝ)-21*pos k) ≤ ht i k by rw [q]; exact height i k j)
    · refine le_trans ?_ (le_sup' (fun j => ramp i j (pos k)) (mem_univ k))
      simp [ramp,q]
  rw [value,m,q,ht]
  ring
end
end CakeBarrier
namespace CakeBarrier
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 3000
def quarter (c : A) (j : Fin 5) := pos (cuts c j)
def norm (z : ℤ) := (z:ℝ)/41088
lemma up {a b : ℤ} (h : a < b) : norm a < norm b :=
  div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num)

lemma full (c i j : A) : value i (quarter c j.succ) - value i (quarter c j.castSucc) =
    norm (vl c i j) := by
  simp only [quarter,interp,norm,vl,Int.cast_sub]
  ring

lemma barrier (c : A) (L R : A → ℝ)
    (edge : ∀ j, L j=quarter c j.castSucc ∨ R j=quarter c j.succ) :
    ∃ s : Bool,
      (∀ i, value i (R (first c))-value i (L (first c)) ≤ norm (part c s i)) ∨
      (∀ i, norm (part c s i) ≤ value i (R (first c))-value i (L (first c))) := by
  rcases edge (first c) with e|e
  · have id (i : A) : norm (part c true i) =
        value i (pos (pivot c true))-value i (L (first c)) := by
      simp only [e,quarter,norm,part,if_true,interp,Int.cast_sub]
      ring
    refine ⟨true,?_⟩
    simp only [id]
    rcases le_total (R (first c)) (pos (pivot c true)) with h|h
    · exact .inl fun i => sub_le_sub ((inc i).monotone h) le_rfl
    · exact .inr fun i => sub_le_sub ((inc i).monotone h) le_rfl
  · have id (i : A) : norm (part c false i) =
        value i (R (first c))-value i (pos (pivot c false)) := by
      simp [e,quarter,norm,part,interp]
      ring
    refine ⟨false,?_⟩
    simp only [id]
    rcases le_total (L (first c)) (pos (pivot c false)) with h|h
    · exact .inr fun i => sub_le_sub le_rfl ((inc i).monotone h)
    · exact .inl fun i => sub_le_sub le_rfl ((inc i).monotone h)

lemma need (c : A) (U : A → A → ℝ) (e : A → A) (inj : Function.Injective e)
    (le : ∀ i j, U i j ≤ norm (vl c i j))
    (envy : ∀ i j, U i j ≤ U i (e i))
    (sep : ∃ s : Bool, (∀ i, U i (first c) ≤ norm (part c s i)) ∨
         (∀ i, norm (part c s i) ≤ U i (first c))) :
    ¬(∀ i, U i (first c) = norm (vl c i (first c))) ∧
    ¬(∀ i, U i (other c) = norm (vl c i (other c))) := by
  constructor
  · intro h
    obtain ⟨a,b,ne,ha,hb⟩ := top_pair c
    have take (i : A) (k : ∀ j, j ≠ first c → vl c i j < vl c i (first c)) :
        e i = first c := by
      by_contra q
      exact (le i (e i) |>.trans_lt (up (k _ q))).not_ge ((h i).symm.trans_le (envy _ _))
    exact ne (inj ((take a ha).trans (take b hb).symm))
  intro h
  obtain ⟨s,q⟩ := sep
  obtain ⟨t,a,b,ne,ta,tb,win,pair⟩ := gates c s
  have no (i : A) (hi : i=a ∨ i=b) : e i ≠ first c := by
    intro eq
    rcases q with q|q
    · have p := (q i).trans_lt (up (pair i hi).1)
      exact p.not_ge ((h i).symm.trans_le (eq ▸ envy i (other c)))
    · have take : e t = first c := by
        by_contra z
        exact ((le t _).trans_lt ((up (win _ z)).trans_le (q t))).not_ge (envy t _)
      have d : t ≠ i := by rcases hi with rfl|rfl <;> assumption
      exact d (inj (take.trans eq.symm))
  have take (i : A) (hi : i=a ∨ i=b) : e i = other c := by
    by_contra d
    exact ((le i _).trans_lt (up ((pair i hi).2 _ (no i hi) d))).not_ge
      ((h i).symm.trans_le (envy _ _))
  exact ne (inj ((take a (.inl rfl)).trans (take b (.inr rfl)).symm))
end
end CakeBarrier
open CakeBarrier
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500

theorem cake_four_forced_nonadjacent_trims :
    ∃ E : Fin 4 → ℝ → ℝ, (∀ i, Continuous (E i) ∧ StrictMono (E i) ∧ E i 0=0 ∧ E i 1=1) ∧
    ∀ c : Fin 4, ∃ p : Fin 5 → ℝ, p 0=0 ∧ p 4=1 ∧ StrictMono p ∧
      (∀ j, E c (p j)=(j.val:ℝ)/4) ∧
      ∃ x y : Fin 4, (x.val+1<y.val ∨ y.val+1<x.val) ∧
        ∀ L R : Fin 4 → ℝ,
        (∀ j, p j.castSucc ≤ L j ∧ L j ≤ R j ∧ R j ≤ p j.succ ∧
          (L j=p j.castSucc ∨ R j=p j.succ)) →
        ∀ e : Fin 4 → Fin 4, Function.Injective e →
        (∀ i j, E i (R j) - E i (L j) ≤ E i (R (e i)) - E i (L (e i))) →
        (p x.castSucc < L x ∨ R x < p x.succ) ∧ (p y.castSucc < L y ∨ R y < p y.succ) := by
  refine ⟨value,?_,?_⟩
  · intro i
    refine ⟨con i,inc i,?_,?_⟩
    · have h := interp i 0
      rw [(numbers.1 i).1] at h
      norm_num [pos] at h
      exact h
    · have h := interp i 21
      rw [(numbers.1 i).2] at h
      norm_num [pos] at h
      exact h
  intro c
  obtain ⟨z,o,levels⟩ := numbers.2.2 c
  have level (j : Fin 5) : value c (quarter c j)=(j.val:ℝ)/4 := by
    rw [quarter,interp,levels]
    push_cast
    ring
  refine ⟨quarter c,?_,?_,?_,level,first c,other c,?_,?_⟩
  · norm_num [quarter,z,pos]
  · norm_num [quarter,o,pos]
  · intro j k lt
    apply (inc c).lt_iff_lt.mp
    rw [level,level]
    exact div_lt_div_of_pos_right (by exact_mod_cast Fin.lt_def.mp lt) (by norm_num)
  · have r : ∀ k : A, (first k).val+1 < (other k).val ∨ (other k).val+1 < (first k).val := by decide +kernel
    exact r c
  intro L R bounds e inj envy
  let U := fun i j => value i (R j)-value i (L j)
  have le (i j) : U i j ≤ CakeBarrier.norm (vl c i j) := by
    rw [←full]
    exact sub_le_sub ((inc i).monotone (bounds j).2.2.1) ((inc i).monotone (bounds j).1)
  have force (j : A) (h : ¬∀ i, U i j = CakeBarrier.norm (vl c i j)) :
      quarter c j.castSucc < L j ∨ R j < quarter c j.succ := by
    by_contra! f
    exact h (fun i => by
      dsimp only [U]
      rw [le_antisymm f.1 (bounds j).1,le_antisymm (bounds j).2.2.1 f.2,full])
  have k := need c U e inj le envy (barrier c L R (fun j => (bounds j).2.2.2))
  exact ⟨force _ k.1,force _ k.2⟩
