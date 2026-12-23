import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cake_four_stock_average_obstruction

Topic: fair_division   Node: e4b86db60ea0

Provenance: original. Related work: OP-4191, IN-2644. An attempted two-slot repair of equal-cut trimming. See https://www.cs.cmu.edu/~cpsomas/envy_free.pdf for the use of four equal quarters. Reuses the monotone grid construction in cake_four_forced_nonadjacent_trims. Experiments 76014, 76015, 76022.

For every real ε > 0 there are four real cumulative functions F i, each continuous and strictly increasing on the real line, fixing 0 and 1 and satisfying |F i z − z| ≤ ε for all real z. For every cutter c among the four agents there are strictly increasing marks p 0 through p 4, with endpoints 0,1 and F c (p j) = j/4. Write V(i,r) = F i (p (r+1)) − F i (p r) for the value of slot r (0 through 3). For every two distinct slots h,s there is an agent b such that for every agent i distinct from c and b there is a slot r other than h and s satisfying V(i,h)+V(i,s) < 2 V(i,r). Thus at most one agent other than the cutter can value the average of these two slots at least as much as both remaining slots.
-/

namespace CakeStock
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 3000
abbrev A := Fin 4
abbrev J := Fin 14
def grid (i : A) (k : J) : ℤ :=
  (([[0,1955,1964,2048,2072,4036,4042,4048,4096,6111,6120,6144,6150,8192],
     [0,2048,2072,2078,2084,4096,4174,4180,4186,6144,6150,6228,6234,8192],
     [0,1856,2036,2042,2048,3970,3976,4096,4102,6102,6108,6114,6144,8192],
     [0,2042,2048,2054,2060,4018,4096,4136,4142,6120,6144,6216,6222,8192]]
     : List (List ℤ)).getD i.val []).getD k.val 0
def cuts : A → Fin 5 → J :=
  ![![0,3,8,11,13],![0,1,5,9,13],![0,4,7,12,13],![0,2,6,10,13]]
def level (k : J) : ℤ := ((k.val + 3) / 4 : ℕ)
def mass (c i j : A) := grid i (cuts c j.succ) - grid i (cuts c j.castSucc)
lemma edges : (∀ i : A, grid i 0 = 0 ∧ grid i 13 = 8192) ∧
    (∀ c : A, cuts c 0 = 0 ∧ cuts c 4 = 13 ∧
    ∀ j : Fin 5, level (cuts c j) = j.val ∧ grid c (cuts c j) = 2048*j.val) ∧
    (∀ (i : A) (k : J), -8192 ≤ grid i k - grid 0 k ∧ grid i k - grid 0 k ≤ 8192) := by
  decide +kernel
lemma bounds : ∀ (i : A) (j k : J), j ≤ k →
    level j ≤ level k ∧ grid 0 j ≤ grid 0 k ∧
    grid 0 k - grid 0 j ≤ 100 * (grid i k - grid i j) ∧
    grid i k - grid i j ≤ 100 * (grid 0 k - grid 0 j) := by
  decide +kernel
lemma fail : ∀ (c h s : A), h ≠ s → ∃ b : A, ∀ i : A, i ≠ c → i ≠ b →
    ∃ r : A, r ≠ h ∧ r ≠ s ∧ mass c i h + mass c i s < 2 * mass c i r := by
  decide +kernel

def y (t : ℝ) (i : A) (k : J) :=
  (1-t) * (level k : ℝ)/4 + t * (grid i k : ℝ)/8192
def x (t : ℝ) := y t 0
lemma secants {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) (i : A) {j k : J} (hj : j ≤ k) :
    x t j ≤ x t k ∧ x t k - x t j ≤ 100 * (y t i k - y t i j) ∧
    y t i k - y t i j ≤ 100 * (x t k - x t j) := by
  obtain ⟨a,b,c,d⟩ := bounds i j k hj
  have p : (0:ℝ) ≤ (1-t)*((level k:ℝ)-level j) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr (by exact_mod_cast a))
  have q : (0:ℝ) ≤ t*((grid 0 k:ℝ)-grid 0 j) :=
    mul_nonneg ht.le (sub_nonneg.mpr (by exact_mod_cast b))
  have r := mul_le_mul_of_nonneg_left
    (show (grid 0 k:ℝ)-grid 0 j ≤ 100 * ((grid i k:ℝ)-grid i j) by exact_mod_cast c) ht.le
  have v := mul_le_mul_of_nonneg_left
    (show (grid i k:ℝ)-grid i j ≤ 100 * ((grid 0 k:ℝ)-grid 0 j) by exact_mod_cast d) ht.le
  unfold x y
  refine ⟨?_,?_,?_⟩ <;> linarith only [p,q,r,v]

def ramp (t : ℝ) (i : A) (k : J) (z : ℝ) :=
  y t i k - x t k / 100 - 100 * max 0 (x t k - z)
def raw (t : ℝ) (i : A) (z : ℝ) :=
  z/100 + Finset.univ.sup' Finset.univ_nonempty (fun k => ramp t i k z)
def value (t : ℝ) (i : A) (z : ℝ) :=
  max (z-t) (min (z+t) (raw t i z))

lemma interp {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) (i : A) (j : J) :
    value t i (x t j) = y t i j := by
  have m : Finset.univ.sup' Finset.univ_nonempty (fun k => ramp t i k (x t j)) =
      y t i j - x t j/100 := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro k _
      unfold ramp
      rcases le_total k j with h|h
      · obtain ⟨a,b,_⟩ := secants ht hu i h
        rw [max_eq_left (sub_nonpos.mpr a)]
        linarith only [b]
      · obtain ⟨a,_,d⟩ := secants ht hu i h
        rw [max_eq_right (sub_nonneg.mpr a)]
        linarith only [a,d]
    · refine le_trans ?_ (Finset.le_sup' (fun k => ramp t i k (x t j)) (Finset.mem_univ j))
      simp [ramp]
  have a : raw t i (x t j) = y t i j := by rw [raw,m]; ring
  obtain ⟨p,q⟩ := edges.2.2 i j
  have p' := mul_le_mul_of_nonneg_left
    (show (-8192:ℝ) ≤ (grid i j:ℝ)-grid 0 j by exact_mod_cast p) ht.le
  have q' := mul_le_mul_of_nonneg_left
    (show (grid i j:ℝ)-grid 0 j ≤ 8192 by exact_mod_cast q) ht.le
  have lo : x t j - t ≤ y t i j := by unfold x y; linarith only [p']
  have hi : y t i j ≤ x t j + t := by unfold x y; linarith only [q']
  rw [value,a,min_eq_right hi,max_eq_right lo]

lemma cont (t : ℝ) (i : A) : Continuous (value t i) := by
  have h : Continuous (fun z => Finset.univ.sup' Finset.univ_nonempty (fun k => ramp t i k z)) := by
    apply Continuous.finset_sup'_apply (f:=ramp t i)
    intro j _
    unfold ramp
    fun_prop
  have g : Continuous (raw t i) := (continuous_id.div_const 100).add h
  unfold value
  fun_prop
lemma inc (t : ℝ) (i : A) : StrictMono (value t i) := by
  intro a b h
  have w : raw t i a < raw t i b := by
    unfold raw
    apply add_lt_add_of_lt_of_le (by linarith : a/100 < b/100)
    apply Finset.sup'_le
    intro k hk
    refine le_trans ?_ (Finset.le_sup' (fun k => ramp t i k b) hk)
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (max_le_max le_rfl
      (by linarith : x t k-b ≤ x t k-a)) (by norm_num)) _
  unfold value
  exact max_lt_max (by linarith) (min_lt_min (by linarith) w)

end
end CakeStock

theorem cake_four_stock_average_obstruction :
    ∀ ε : ℝ, 0 < ε → ∃ F : Fin 4 → ℝ → ℝ,
    (∀ i, Continuous (F i) ∧ StrictMono (F i) ∧ F i 0 = 0 ∧ F i 1 = 1 ∧
      ∀ z, |F i z - z| ≤ ε) ∧
    ∀ c : Fin 4, ∃ p : Fin 5 → ℝ, p 0 = 0 ∧ p 4 = 1 ∧ StrictMono p ∧
      (∀ j, F c (p j) = (j.val:ℝ)/4) ∧
      ∀ h s : Fin 4, h ≠ s → ∃ b : Fin 4, ∀ i : Fin 4, i ≠ c → i ≠ b →
      ∃ r : Fin 4, r ≠ h ∧ r ≠ s ∧
      (F i (p h.succ) - F i (p h.castSucc)) + (F i (p s.succ) - F i (p s.castSucc)) <
        2 * (F i (p r.succ) - F i (p r.castSucc)) := by
  intro ε hε
  let t := min ε 1
  have ht : 0 < t := lt_min hε zero_lt_one
  have hu : t ≤ 1 := min_le_right _ _
  have he : t ≤ ε := min_le_left _ _
  have z (i : CakeStock.A) : CakeStock.y t i 0 = 0 := by
    rw [CakeStock.y,(CakeStock.edges.1 i).1]
    norm_num [show CakeStock.level 0 = 0 by decide]
  have o (i : CakeStock.A) : CakeStock.y t i 13 = 1 := by
    rw [CakeStock.y,(CakeStock.edges.1 i).2,show CakeStock.level 13 = 4 by decide]
    push_cast
    ring
  refine ⟨CakeStock.value t,?_,?_⟩
  · intro i
    refine ⟨CakeStock.cont t i,CakeStock.inc t i,?_,?_,?_⟩
    · simpa only [CakeStock.x,z] using CakeStock.interp ht hu i 0
    · simpa only [CakeStock.x,o] using CakeStock.interp ht hu i 13
    · intro u
      apply le_trans _ he
      rw [abs_le]
      change -t ≤ max (u-t) (min (u+t) (CakeStock.raw t i u)) - u ∧
          max (u-t) (min (u+t) (CakeStock.raw t i u)) - u ≤ t
      constructor
      · linarith only [le_max_left (u-t) (min (u+t) (CakeStock.raw t i u))]
      · have le : max (u-t) (min (u+t) (CakeStock.raw t i u)) ≤ u+t :=
          max_le (by linarith) (min_le_left _ _)
        linarith only [le]
  intro c
  obtain ⟨hc0,hc4,hc⟩ := CakeStock.edges.2.1 c
  let p := fun j => CakeStock.x t (CakeStock.cuts c j)
  have eq (j : Fin 5) : CakeStock.value t c (p j) = (j.val:ℝ)/4 := by
    dsimp only [p]
    rw [CakeStock.interp ht hu,CakeStock.y,(hc j).1,(hc j).2]
    push_cast
    ring
  refine ⟨p,?_,?_,?_,eq,?_⟩
  · dsimp only [p]; rw [hc0]; exact z _
  · dsimp only [p]; rw [hc4]; exact o _
  · intro j k hj
    apply (CakeStock.inc t c).lt_iff_lt.mp
    rw [eq,eq]
    exact div_lt_div_of_pos_right (by exact_mod_cast Fin.lt_def.mp hj) (by norm_num)
  intro h s hs
  obtain ⟨b,hb⟩ := CakeStock.fail c h s hs
  refine ⟨b,?_⟩
  intro i hi hib
  obtain ⟨r,rh,rs,hr⟩ := hb i hi hib
  refine ⟨r,rh,rs,?_⟩
  have seg (j : CakeStock.A) : CakeStock.value t i (p j.succ) - CakeStock.value t i (p j.castSucc) =
      (1-t)/4 + t*(CakeStock.mass c i j:ℝ)/8192 := by
    dsimp only [p]
    rw [CakeStock.interp ht hu,CakeStock.interp ht hu,CakeStock.y,CakeStock.y,(hc j.succ).1,(hc j.castSucc).1,CakeStock.mass]
    simp only [Fin.val_succ,Fin.val_castSucc]
    push_cast
    ring
  rw [seg,seg,seg]
  have hh : (CakeStock.mass c i h:ℝ) + CakeStock.mass c i s < 2 * (CakeStock.mass c i r:ℝ) := by exact_mod_cast hr
  linarith only [mul_lt_mul_of_pos_left hh ht]
