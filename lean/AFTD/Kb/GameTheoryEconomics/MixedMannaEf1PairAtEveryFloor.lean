import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaIsPo
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# mixed_manna_ef1_pair_at_every_floor

Topic: fair_division   Node: 5cddd2399ff4

Provenance: original. Related work: OP-13, arXiv:1807.10684, Theorem 2. With a utility floor on the remaining bundle the two-agent feasible set has a shared additive constraint. Compare individual knapsack constraints for goods at https://www.sciencedirect.com/science/article/pii/S0890540124001299 and a public subset at https://cdn.aaai.org/ojs/4022/4022-13-7081-1-10-20190704.pdf .

For three agents with arbitrary signed additive real values on any finite item set, fix any feasible real lower bound z for agent 2's own utility. There is a complete allocation meeting this floor that is Pareto optimal for all three, makes agents 0 and 1 EF1 toward one another (any envy can be removed by deleting one item in either compared bundle), and is Pareto optimal for those two among all allocations satisfying the floor. In particular even if agent 2's utility may fall to z, no other such allocation can weakly improve both 0 and 1 and strictly improve at least one of them.
-/

namespace MannaFloor
open MannaSplit MixedManna Finset
variable {m : ℕ}

noncomputable def clip (v : (Fin 3) → Fin m → ℝ) :=
  fun (i : (Fin 3)) (x : Fin m) =>
    if i = 2 ∨ (v 0 x ≤ 0 ∧ v 1 x ≤ 0) then v i x else max (v i x) 0

theorem clip_sign (v : (Fin 3) → Fin m → ℝ) :
    ∃ σ : Fin m → Bool, (∀ x, if σ x then 0 ≤ clip v 0 x else clip v 0 x ≤ 0) ∧
      (∀ x, if σ x then 0 ≤ clip v 1 x else clip v 1 x ≤ 0) := by
  refine ⟨fun x => if v 0 x ≤ 0 ∧ v 1 x ≤ 0 then false else true, ?_, ?_⟩
  all_goals
    intro x
    by_cases hp : v 0 x ≤ 0 ∧ v 1 x ≤ 0
    · simp [clip, hp.1, hp.2]
    · simp +decide [clip, hp]

theorem clip_point_le (v : (Fin 3) → Fin m → ℝ) (i : (Fin 3)) (x : Fin m) :
    v i x ≤ clip v i x := by
  unfold clip
  split
  · exact le_rfl
  exact le_max_left _ _

theorem clip_le (v : (Fin 3) → Fin m → ℝ) (A : Assignment m) (i : (Fin 3)) :
    value v A i i ≤ value (clip v) A i i :=
  sum_le_sum fun x _ => clip_point_le v i x

theorem clip_owned (v : (Fin 3) → Fin m → ℝ) (A : Assignment m) (h : efficient (clip v) A)
    (i : (Fin 3)) (x : Fin m) (hx : x ∈ allocation_bundle A i) :
    clip v i x = v i x := by
  by_cases hp : i = 2 ∨ (v 0 x ≤ 0 ∧ v 1 x ≤ 0)
  · simp only [clip, if_pos hp]
  by_cases hv : 0 ≤ v i x
  · simp only [clip, if_neg hp, max_eq_left hv]
  have hz : clip v i x = 0 := by
    simp only [clip, if_neg hp, max_eq_right (lt_of_not_ge hv).le]
  obtain ⟨j,hj⟩ : ∃ j, 0 < clip v j x := by
    by_contra! hn
    exact hp (Or.inr ⟨(clip_point_le v 0 x).trans (hn 0), (clip_point_le v 1 x).trans (hn 1)⟩)
  have hji : j ≠ i := by
    intro e
    subst j
    exact (ne_of_gt hj) hz
  obtain ⟨B,bj,bi,bk⟩ := MixedManna.transfer (clip v) A j i hji {x}
    (singleton_subset_iff.mpr hx)
  rw [sum_singleton] at bj
  rw [sum_singleton,hz,sub_zero] at bi
  have gain : value (clip v) A j j < value (clip v) B j j := by
    rw [bj]
    exact lt_add_of_pos_right _ hj
  exfalso
  refine h ⟨B,?_,j,gain⟩
  intro k
  by_cases kj : k = j
  · subst k
    exact gain.le
  by_cases ki : k = i
  · subst k
    exact bi.symm.le
  exact (bk k kj ki).symm.le

theorem clip_eq (v : (Fin 3) → Fin m → ℝ) (A : Assignment m) (h : efficient (clip v) A)
    (i : (Fin 3)) : value (clip v) A i i = value v A i i :=
  sum_congr rfl (clip_owned v A h i)

theorem clip_fail (v : (Fin 3) → Fin m → ℝ) (A : Assignment m) (h : efficient (clip v) A)
    (i j : (Fin 3)) (hv : fails v A i j) : fails (clip v) A i j := by
  constructor
  · rw [clip_eq v A h i]
    exact hv.1.trans_le (sum_le_sum fun x _ => clip_point_le v i x)
  intro x hx
  have he : (∑ y ∈ (allocation_bundle A i).erase x, clip v i y) =
      ∑ y ∈ (allocation_bundle A i).erase x, v i y :=
    sum_congr rfl fun y hy => clip_owned v A h i y (mem_of_mem_erase hy)
  rw [he]
  exact (hv.2 x hx).trans_le (sum_le_sum fun y _ => clip_point_le v i y)

end MannaFloor
namespace MannaFloor
open MannaSplit MixedManna Finset
variable {m : ℕ}

def front (v : (Fin 3) → Fin m → ℝ) (z : ℝ) (A : Assignment m) :=
  z ≤ value v A 2 2 ∧ efficient v A ∧
    ∀ B, z ≤ value v B 2 2 → value v A 0 0 ≤ value v B 0 0 →
      value v A 1 1 ≤ value v B 1 1 →
      value v A 0 0 = value v B 0 0 ∧ value v A 1 1 = value v B 1 1

theorem reach (v : (Fin 3) → Fin m → ℝ) (z : ℝ) (A : Assignment m) (ha : z ≤ value v A 2 2) :
    ∃ B, front v z B ∧ value v A 0 0 ≤ value v B 0 0 ∧ value v A 1 1 ≤ value v B 1 1 := by
  classical
  let S := univ.filter (fun B : Assignment m => z ≤ value v B 2 2 ∧
    value v A 0 0 ≤ value v B 0 0 ∧ value v A 1 1 ≤ value v B 1 1)
  have ma : A ∈ S := mem_filter.mpr ⟨mem_univ _,ha,le_rfl,le_rfl⟩
  obtain ⟨B,hb,top⟩ := exists_max_image S (fun a => value v a 0 0 + value v a 1 1) ⟨A,ma⟩
  obtain ⟨b2,b0,b1⟩ := (mem_filter.mp hb).2
  obtain ⟨C,hc,le⟩ := improve v B
  have c0 := b0.trans (le 0)
  have c1 := b1.trans (le 1)
  refine ⟨C,⟨b2.trans (le 2),hc,?_⟩,c0,c1⟩
  intro D hd h0 h1
  have h := top D (mem_filter.mpr ⟨mem_univ _,hd,c0.trans h0,c1.trans h1⟩)
  constructor <;> linarith only [le 0,le 1,h0,h1,h]

theorem maximal (v : (Fin 3) → Fin m → ℝ) (z : ℝ) (A : Assignment m)
    (ha : z ≤ value v A 2 2) (i j : (Fin 3)) (ne : i ≠ j) (ni : i ≠ 2) (nj : j ≠ 2) :
    ∃ B, front v z B ∧ ¬ fails v B i j := by
  classical
  let S := univ.filter (front v z)
  obtain ⟨X,hx,_⟩ := reach v z A ha
  have mx : X ∈ S := mem_filter.mpr ⟨mem_univ _,hx⟩
  obtain ⟨B,hb,top⟩ := exists_max_image S (fun a => value v a i i) ⟨X,mx⟩
  have h := (mem_filter.mp hb).2
  refine ⟨B,h,?_⟩
  intro bad
  let D := Equiv.swap i j ∘ B
  have eq (k : (Fin 3)) : allocation_bundle D (Equiv.swap i j k) = allocation_bundle B k := by
    ext x
    simp [D,allocation_bundle]
  have e2 := eq 2
  rw [Equiv.swap_apply_of_ne_of_ne ni.symm nj.symm] at e2
  have e1 := eq j
  rw [Equiv.swap_apply_right] at e1
  have hd : z ≤ value v D 2 2 := by simpa only [value,e2] using h.1
  obtain ⟨C,hc,c0,c1⟩ := reach v z D hd
  have hi : value v D i i ≤ value v C i i := by
    have t : i = 0 ∨ i = 1 := by omega
    rcases t with rfl|rfl
    · exact c0
    exact c1
  have pp : value v B i j = value v D i i := by simp only [value,e1]
  exact bad.1.not_ge (pp.trans_le (hi.trans (top _ (mem_filter.mpr ⟨mem_univ _,hc⟩))))

theorem pair (v : (Fin 3) → Fin m → ℝ) (z : ℝ) (A : Assignment m)
    (ha : z ≤ value v A 2 2) (σ : Fin m → Bool)
    (rs : ∀ x, if σ x then 0 ≤ v 0 x else v 0 x ≤ 0)
    (ss : ∀ x, if σ x then 0 ≤ v 1 x else v 1 x ≤ 0) :
    ∃ B, front v z B ∧ ¬ fails v B 0 1 ∧ ¬ fails v B 1 0 := by
  classical
  by_contra! no
  have disj (B) (hB : front v z B) : fails v B 0 1 ∨ fails v B 1 0 := by
    by_cases h : fails v B 0 1
    · exact Or.inl h
    exact Or.inr (no B hB h)
  let S := univ.filter (fun B => front v z B ∧ fails v B 0 1)
  let T := univ.filter (fun B => front v z B ∧ fails v B 1 0)
  obtain ⟨X,hx,fx⟩ := maximal v z A ha 1 0 (by decide) (by decide) (by decide)
  obtain ⟨Y,hy,fy⟩ := maximal v z A ha 0 1 (by decide) (by decide) (by decide)
  have mx : X ∈ S := mem_filter.mpr ⟨mem_univ _,hx,(disj _ hx).resolve_right fx⟩
  have my : Y ∈ T := mem_filter.mpr ⟨mem_univ _,hy,(disj _ hy).resolve_left fy⟩
  obtain ⟨L,hl,hi⟩ := exists_max_image S (fun B => value v B 0 0) ⟨X,mx⟩
  obtain ⟨R,hr,hj⟩ := exists_max_image T (fun B => value v B 1 1) ⟨Y,my⟩
  obtain ⟨l,lf⟩ := (mem_filter.mp hl).2
  obtain ⟨r,rf⟩ := (mem_filter.mp hr).2
  obtain ⟨C,h0,h1,h2⟩ := mixed_manna_opposite_violations m v σ L R rs ss lf rf
  obtain ⟨D,hd,d0,d1⟩ := reach v z C ((le_min l.1 r.1).trans h2)
  rcases disj D hd with g|g
  · exact h0.not_ge (d0.trans (hi _ (mem_filter.mpr ⟨mem_univ _,hd,g⟩)))
  exact h1.not_ge (d1.trans (hj _ (mem_filter.mpr ⟨mem_univ _,hd,g⟩)))
end MannaFloor
open MannaFloor MannaSplit Finset MixedManna

theorem mixed_manna_ef1_pair_at_every_floor (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (z : ℝ) (ha : ∃ A : Fin m → Fin 3, z ≤ MixedManna.value v A 2 2) :
    ∃ B : Fin m → Fin 3, z ≤ MixedManna.value v B 2 2 ∧
      ef1_po_mixed_manna_is_po v B ∧
      (∀ D, z ≤ MixedManna.value v D 2 2 →
        MixedManna.value v B 0 0 ≤ MixedManna.value v D 0 0 →
        MixedManna.value v B 1 1 ≤ MixedManna.value v D 1 1 →
        MixedManna.value v B 0 0 = MixedManna.value v D 0 0 ∧
          MixedManna.value v B 1 1 = MixedManna.value v D 1 1) ∧
      ∀ i j : Fin 3, i ≠ 2 → j ≠ 2 →
        MixedManna.value v B i j ≤ MixedManna.value v B i i ∨
          ∃ x ∈ allocation_bundle B i ∪ allocation_bundle B j,
            (∑ y ∈ (allocation_bundle B j).erase x, v i y) ≤
              ∑ y ∈ (allocation_bundle B i).erase x, v i y := by
  obtain ⟨A,ha⟩ := ha
  obtain ⟨σ,r,s⟩ := clip_sign v
  obtain ⟨B,⟨hz,hp,fr⟩,h0,h1⟩ := MannaFloor.pair (clip v) z A
    (ha.trans (clip_le v A 2)) σ r s
  have eq := clip_eq v B hp
  refine ⟨B,hz.trans_eq (eq 2),?_,?_,?_⟩
  · rintro ⟨D,hd,i,hi⟩
    exact hp ⟨D,fun k => (eq k).trans_le ((hd k).trans (clip_le v D k)),i,
      (eq i).trans_lt (hi.trans_le (clip_le v D i))⟩
  · intro D hd b0 b1
    obtain ⟨e0,e1⟩ := fr D (hd.trans (clip_le v D 2))
      ((eq 0).trans_le (b0.trans (clip_le v D 0))) ((eq 1).trans_le (b1.trans (clip_le v D 1)))
    exact ⟨b0.antisymm ((clip_le v D 0).trans_eq (e0.symm.trans (eq 0))),
      b1.antisymm ((clip_le v D 1).trans_eq (e1.symm.trans (eq 1)))⟩
  · intro i j hi hj
    by_contra! bad
    have hb := clip_fail v B hp i j bad
    have ne : i ≠ j := by
      rintro rfl
      exact lt_irrefl _ bad.1
    have h : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h0 hb
    exact h1 hb
