import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BundleOfPermuteAgents
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationBundleLastCases
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationEraseOfMem

/-!
# efx_two_free_observers_obstruction

Topic: fair_division   Node: 6257cc9af5f5

Provenance: helper lemma. OP-7, limit of the permutation extension in efx_insert_two_except_one and efx_insert_except_one. A pair of conflicting agents with one additional pair of old goods per further agent.

For every n at least two there are positive valuations, 2n old goods with an EFX assignment, and two new goods. The first is no larger than any old good to every agent except possibly the first two, and the second satisfies that bound for everyone. There is no EFX extension by permuting the old bundles and distributing just the first new good, nor by doing so with both. This imposes no utility floors and says nothing about extensions that split an old bundle.
-/

set_option maxHeartbeats 800000
namespace EfxOpposite
open Finset
noncomputable section
variable {n : ℕ}
def l (i j : Fin n) : ℝ :=
  if i.val < 2 then (if j.val < 2 then (if i = j then 15 else 24) else 18)
  else if i = j then 20 else 1
def r (i j : Fin n) : ℝ :=
  if i.val < 2 then (if j.val < 2 then (if i = j then 15 else 3) else 18)
  else if i = j then 20 else 1
def x (i : Fin n) : ℝ := if i.val < 2 then 9 else 1
def a (i : Fin n) : Fin (n+n) → ℝ := Fin.addCases (l i) (r i)
def b (i : Fin n) : Fin (n+n+1) → ℝ := Fin.lastCases (x i) (a i)
def u (i : Fin n) : Fin (n+n+2) → ℝ := Fin.lastCases 1 (b i)
def old (n : ℕ) : Fin (n+n) → Fin n := Fin.addCases id id
def w (i j : Fin n) : ℝ := l i j + r i j
lemma low (i : Fin n) (g : Fin (n+n)) : 1 ≤ a i g := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) g
  · simp only [a,Fin.addCases_left];unfold l;split_ifs <;> norm_num
  simp only [a,Fin.addCases_right];unfold r;split_ifs <;> norm_num
lemma pos (i : Fin n) (g : Fin (n+n+2)) : 0 < u i g := by
  refine Fin.lastCases ?_ (fun j => ?_) g
  · simp [u]
  simp only [u,Fin.lastCases_castSucc]
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [b,Fin.lastCases_last];unfold x;split <;> norm_num
  simpa [b] using (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (low i k))

lemma value (i j : Fin n) : additive_valuation (a i) (bundle_of (old n) j) = w i j := by
  unfold additive_valuation bundle_of
  rw [Finset.sum_filter,Fin.sum_univ_add]
  simp only [old,a,
    Fin.addCases_left,Fin.addCases_right,id_eq]
  simp [w]

lemma start : is_efx_goods (a (n:=n)) (old n) := by
  intro i j hij g hg
  rw [additive_valuation_erase_of_mem _ _ _ hg, value, value]
  have hh : old n g = j := (Finset.mem_filter.mp hg).2
  subst j
  revert hij hg
  refine Fin.addCases (fun k => ?_) (fun k => ?_) g <;>
    simp only [old,a,Fin.addCases_left,Fin.addCases_right,id_eq] <;>
    intro h _ <;> unfold w l r <;> split_ifs <;> first | contradiction | norm_num

def first (p : Equiv.Perm (Fin n)) (s : Fin n) : Fin (n+n+1) → Fin n :=
    Fin.lastCases s (fun g => p.symm (old n g))
def second (p : Equiv.Perm (Fin n)) (s t : Fin n) : Fin (n+n+2) → Fin n :=
    Fin.lastCases t (first p s)
def U (p : Equiv.Perm (Fin n)) (s i j : Fin n) := w i (p j) + if s = j then x i else 0
lemma one (p : Equiv.Perm (Fin n)) (s i j : Fin n) :
    additive_valuation (b i) (bundle_of (first p s) j) = U p s i j := by
  unfold first
  rw [additive_valuation_bundle_last_cases,bundle_of_permute_agents]
  simp [b,U,value]
lemma two (p : Equiv.Perm (Fin n)) (s t i j : Fin n) :
    additive_valuation (u i) (bundle_of (second p s t) j) = U p s i j + if t = j then 1 else 0 := by
  unfold second
  rw [additive_valuation_bundle_last_cases]
  simp [u,one]

lemma conflict (hn : 2 ≤ n) (p : Equiv.Perm (Fin n)) (s : Fin n)
    (h : ∀ i j, i ≠ j → U p s i j ≤ U p s i i + 1 + r i (p j))
    (g : ∀ i, i ≠ s → w i (p s) ≤ w i (p i) + 1) : False := by
  have fix (j : Fin n) (hj : 2 ≤ (p j).val) : p j = j := by
    by_contra ne
    have k := h (p j) j ne
    have ne' : p j ≠ p (p j) := p.injective.ne (Ne.symm ne)
    simp only [U,w,l,r,x,if_neg (not_lt_of_ge hj),if_neg ne',ite_true] at k
    split_ifs at k <;> linarith
  obtain ⟨i,hi,hne⟩ : ∃ i : Fin n, i.val < 2 ∧ i ≠ s := by
    by_cases hs : s.val = 0
    · exact ⟨⟨1,by omega⟩,by simp,fun h => by have := congrArg Fin.val h; simp [hs] at this⟩
    exact ⟨⟨0,by omega⟩,by simp,fun h => hs (congrArg Fin.val h.symm)⟩
  have pi : (p i).val < 2 := by
    by_contra! hl
    exact (not_lt_of_ge hl) (by rwa [fix i hl])
  have bnd := g i hne
  have alt := h i s hne
  by_cases eq : i = p s
  · have hh : i ≠ p i := fun e => hne (p.injective (e.symm.trans eq))
    have ps : (p s).val < 2 := eq ▸ hi
    simp only [w,l,r,if_pos hi,if_pos pi,if_pos ps,if_pos eq,if_neg hh] at bnd
    linarith
  by_cases ps : (p s).val < 2
  · simp only [U,w,l,r,x,if_pos hi,if_pos pi,if_pos ps,if_neg eq,if_neg (Ne.symm hne),
      ite_true] at alt
    split_ifs at alt <;> linarith
  simp only [w,l,r,if_pos hi,if_pos pi,if_neg ps] at bnd
  split_ifs at bnd <;> linarith

lemma no1 (hn : 2 ≤ n) (p : Equiv.Perm (Fin n)) (s : Fin n) :
    ¬ is_efx_goods b (first p s) := by
  intro h
  apply conflict hn p s
  · intro i j ne
    let g := (Fin.natAdd n (p j)).castSucc
    have hg : g ∈ bundle_of (first p s) j := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      simp only [g,first,old,Fin.lastCases_castSucc,Fin.addCases_right,id_eq,Equiv.symm_apply_apply]
    have f := h i j ne g hg
    rw [additive_valuation_erase_of_mem _ _ _ hg,one,one,
      show b i g = r i (p j) by simp only [g,b,a,Fin.lastCases_castSucc,Fin.addCases_right]] at f
    linarith
  · intro i ne
    have hg : Fin.last (n+n) ∈ bundle_of (first p s) s := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [first]⟩
    have f := h i s ne _ hg
    rw [additive_valuation_erase_of_mem _ _ _ hg,one,one] at f
    simp only [U,ite_true,if_neg (Ne.symm ne),b,Fin.lastCases_last] at f
    linarith

lemma no2 (hn : 2 ≤ n) (p : Equiv.Perm (Fin n)) (s t : Fin n) :
    ¬ is_efx_goods u (second p s t) := by
  intro h
  apply conflict hn p s
  · intro i j ne
    let g := (Fin.natAdd n (p j)).castSucc.castSucc
    have hg : g ∈ bundle_of (second p s t) j := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      simp only [g,second,first,old,Fin.lastCases_castSucc,Fin.addCases_right,id_eq,Equiv.symm_apply_apply]
    have f := h i j ne g hg
    rw [additive_valuation_erase_of_mem _ _ _ hg,two,two,
      show u i g = r i (p j) by simp only [g,u,b,a,Fin.lastCases_castSucc,Fin.addCases_right]] at f
    split_ifs at f <;> linarith
  · intro i ne
    have hg : (Fin.last (n+n)).castSucc ∈ bundle_of (second p s t) s := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [second,first]⟩
    have f := h i s ne _ hg
    rw [additive_valuation_erase_of_mem _ _ _ hg,two,two] at f
    simp only [U,ite_true,if_neg (Ne.symm ne),u,b,Fin.lastCases_last,Fin.lastCases_castSucc] at f
    split_ifs at f <;> linarith
end
end EfxOpposite

theorem efx_two_free_observers_obstruction {n : ℕ} (hn : 2 ≤ n) :
    ∃ (u : Fin n → Fin (n+n+2) → ℝ) (σ : Fin (n+n) → Fin n),
      (∀ i g, 0 < u i g) ∧
      (∀ (i : Fin n) (g : Fin (n+n)), 2 ≤ i.val →
        u i (Fin.last (n+n)).castSucc ≤ u i g.castSucc.castSucc) ∧
      (∀ (i : Fin n) (g : Fin (n+n)), u i (Fin.last (n+n+1)) ≤ u i g.castSucc.castSucc) ∧
      is_efx_goods (fun i g => u i g.castSucc.castSucc) σ ∧
      (∀ (p : Equiv.Perm (Fin n)) (s : Fin n),
        ¬ is_efx_goods (fun i g => u i g.castSucc)
          (Fin.lastCases s (fun g => p.symm (σ g)))) ∧
      (∀ (p : Equiv.Perm (Fin n)) (s t : Fin n),
        ¬ is_efx_goods u (Fin.lastCases t (Fin.lastCases s (fun g => p.symm (σ g))))) := by
  refine ⟨EfxOpposite.u,EfxOpposite.old n,EfxOpposite.pos,?_,?_,?_,?_,EfxOpposite.no2 hn⟩
  · intro i g hi
    simpa [EfxOpposite.u,EfxOpposite.b,EfxOpposite.x,not_lt.mpr hi] using EfxOpposite.low i g
  · intro i g
    simpa [EfxOpposite.u,EfxOpposite.b] using EfxOpposite.low i g
  · simpa [EfxOpposite.u,EfxOpposite.b] using (EfxOpposite.start (n:=n))
  intro p s
  simp only [EfxOpposite.u,Fin.lastCases_castSucc]
  exact EfxOpposite.no1 hn p s
