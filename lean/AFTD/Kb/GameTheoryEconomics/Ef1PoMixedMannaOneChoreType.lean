import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.FiniteEnvyCycleImprovement

/-!
# ef1_po_mixed_manna_one_chore_type

Topic: fair_division   Node: 7d5e1efe2f20

Provenance: original. Related work: OP-13 from arXiv:1807.10684. Theorem 4 of The Surprising Frontier of Fairness and Efficiency for Mixed Manna covers integral nonnegative feasibility. This partial result addresses the remaining negative regime when universally negative items have one common valuation vector.

For n positive and m arbitrary, let v give arbitrary real additive values of m items for n agents. Suppose there are positive costs d_i such that every item that all agents strictly dislike has value −d_i to each agent i. All other items have unrestricted values. There is a complete allocation which is EF1 and Pareto optimal. For each ordered pair i,j, agent i weakly prefers her own bundle to the bundle of j either already or after deleting one item from their union from whichever bundle contains it. No complete allocation weakly improves all own utilities and strictly improves at least one.
-/

namespace MixedManna
open Finset
variable {N M : Type} [Fintype M] [DecidableEq M] [DecidableEq N]
def mute (v : N → M → ℝ) (o : M) (i : N) (g : M) : ℝ :=
  if g = o then 0 else v i g

theorem mute_value (v : N → M → ℝ) (o : M) (a : M → N) (i j : N) :
    value (mute v o) a i j = value v a i j - (if a o = j then v i o else 0) := by
  have he (g : M) : mute v o i g = v i g - (if g = o then v i g else 0) := by
    by_cases e : g = o <;> simp [mute,e]
  simp only [value,he,sum_sub_distrib,sum_ite_eq']
  simp [allocation_bundle]

theorem change_owner (v : N → M → ℝ) (o : M) (a : M → N) (h i j : N) :
    value v (Function.update a o h) i j =
      value (mute v o) a i j + (if h = j then v i o else 0) := by
  have hh : value (mute v o) (Function.update a o h) i j = value (mute v o) a i j := by
    simp only [value, allocation_bundle, sum_filter]
    apply sum_congr rfl
    intro g _
    by_cases hg : g = o <;> simp [mute,hg]
  rw [← hh, mute_value, Function.update_self, sub_add_cancel]

theorem swap_values (v : N → M → ℝ) (o x : M) (h : ∀ i, v i x = v i o)
    (a : M → N) (i j : N) :
    value (mute v o) (a ∘ Equiv.swap o x) i j =
      value v a i j - (if a x = j then v i o else 0) := by
  have hv (g : M) : v i (Equiv.swap o x g) = v i g := by
    by_cases ho : g = o
    · simpa [ho] using h i
    by_cases hx : g = x
    · simpa [hx] using (h i).symm
    simp [Equiv.swap_apply_def,ho,hx]
  have he : value v (a ∘ Equiv.swap o x) i j = value v a i j := by
    simp only [value,allocation_bundle,sum_filter,Function.comp_apply]
    exact Fintype.sum_equiv (Equiv.swap o x) _ _ (fun g => by rw [hv])
  rw [mute_value, he, Function.comp_apply, Equiv.swap_apply_left]

theorem erase_value (v : N → M → ℝ) (a : M → N) (i j : N) (x : M) :
    (∑ g ∈ (allocation_bundle a j).erase x, v i g) =
      value v a i j - (if a x = j then v i x else 0) := by
  by_cases hx : a x = j
  · rw [sum_erase_eq_sub (show x ∈ allocation_bundle a j by simp [allocation_bundle,hx]), if_pos hx]
  · rw [erase_eq_of_notMem (show x ∉ allocation_bundle a j by simp [allocation_bundle,hx]),
      if_neg hx, sub_zero]

def fair (v : N → M → ℝ) (a : M → N) : Prop :=
  ∀ i j, value v a i j ≤ value v a i i ∨
    ∃ x ∈ allocation_bundle a i ∪ allocation_bundle a j,
      (∑ g ∈ (allocation_bundle a j).erase x, v i g) ≤
        ∑ g ∈ (allocation_bundle a i).erase x, v i g

theorem add_fair (v : N → M → ℝ) (o : M) (ho : ∀ i, v i o < 0)
    (a : M → N) (h : N) (hf : fair (mute v o) a)
    (hs : ∀ j, value (mute v o) a h j ≤ value (mute v o) a h h) :
    fair v (Function.update a o h) := by
  intro i j
  by_cases hij : i = j
  · subst j
    exact Or.inl le_rfl
  by_cases hi : h = i
  · subst i
    refine Or.inr ⟨o,mem_union_left _ (by simp [allocation_bundle]),?_⟩
    rw [erase_value,erase_value,change_owner,change_owner,Function.update_self,
      add_sub_cancel_right,add_sub_cancel_right]
    exact hs j
  have hj : (if h = j then v i o else 0) ≤ 0 := by split <;> [exact (ho i).le; exact le_rfl]
  rcases hf i j with e | ⟨x,hx,e⟩
  · left
    rw [change_owner,change_owner,if_neg hi,add_zero]
    exact (add_le_of_nonpos_right hj).trans e
  rw [erase_value, erase_value] at e
  by_cases hxo : x = o
  · subst x
    simp only [mute, if_true, ite_self, sub_zero] at e
    left
    rw [change_owner,change_owner,if_neg hi,add_zero]
    exact (add_le_of_nonpos_right hj).trans e
  · right
    refine ⟨x,by simpa [allocation_bundle,hxo] using hx,?_⟩
    simp only [mute,hxo,if_false] at e
    rw [erase_value,erase_value,change_owner,change_owner,Function.update_of_ne hxo,if_neg hi,add_zero]
    exact (sub_le_sub (add_le_of_nonpos_right hj) le_rfl).trans e

end MixedManna

namespace MixedManna
open Finset
variable {N M : Type} [Fintype M] [DecidableEq M] [DecidableEq N] [Fintype N]

def efficient (v : N → M → ℝ) (a : M → N) : Prop :=
  ¬ ∃ b : M → N, (∀ i, value v a i i ≤ value v b i i) ∧
      ∃ i, value v a i i < value v b i i

theorem improve (v : N → M → ℝ) (a : M → N) :
    ∃ b, efficient v b ∧ ∀ i, value v a i i ≤ value v b i i := by
  obtain ⟨b, hv, hp, _⟩ := MixedManna.select (fun b i => value v b i i - value v a i i)
    ⟨a,fun i => sub_nonneg.mpr le_rfl⟩
  refine ⟨b, ?_, fun i => sub_nonneg.mp (hv i)⟩
  rintro ⟨c, hc, i, hi⟩
  exact hp ⟨c, fun j => sub_le_sub (hc j) le_rfl, i, by linarith only [hi]⟩

omit [Fintype N] in
theorem neg_item (v : N → M → ℝ) (a : M → N) (hp : efficient v a)
    (i : N) (hi : value v a i i < 0) :
    ∃ x, a x = i ∧ ∀ j, v j x < 0 := by
  have ex : ∃ x ∈ allocation_bundle a i, v i x < 0 := by
    by_contra! he
    exact hi.not_ge (sum_nonneg he)
  obtain ⟨x,hx,hv⟩ := ex
  refine ⟨x,(mem_filter.mp hx).2,?_⟩
  intro j
  by_contra! hj
  have hji : j ≠ i := fun h => by subst j; exact hv.not_ge hj
  obtain ⟨b,hb,hi',hk⟩ := transfer v a j i hji {x} (singleton_subset_iff.mpr hx)
  simp only [sum_singleton] at hb hi'
  have he : value v a i i < value v b i i := by linarith only [hi',hv]
  refine hp ⟨b,?_,i,he⟩
  intro k
  by_cases hkj : k = j
  · subst k
    rw [hb]
    exact le_add_of_nonneg_right hj
  by_cases hki : k = i
  · subst k
    exact he.le
  exact (hk k hkj hki).symm.le

end MixedManna

namespace MixedManna
open Finset
variable {N M : Type} [Fintype M] [DecidableEq M] [DecidableEq N] [Fintype N]

def covered (d : N → ℝ) (v : N → M → ℝ) (a : M → N) (r : N → ℕ) : Prop :=
  ∀ i, 0 ≤ value v a i i + r i * d i

theorem remove_credit (d : N → ℝ) (v : N → M → ℝ) (a : M → N)
    (r : N → ℕ) (ha : covered d v a r) (h : N) (hh : value v a h h < 0)
    (o : M) (ho : ∀ i, v i o = -d i) (hao : a o = h) :
    ∃ t : N → ℕ, covered d (mute v o) a t ∧ ∑ i, t i < ∑ i, r i := by
  have hn : r h ≠ 0 := by
    intro e
    have hx := ha h
    rw [e, Nat.cast_zero, zero_mul, add_zero] at hx
    exact hh.not_ge hx
  let t := fun i => if h = i then r i - 1 else r i
  have ht (i) : r i = t i + if h = i then 1 else 0 := by
    by_cases e : h = i
    · subst i
      simp [t, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
    simp [t,e]
  refine ⟨t, ?_, ?_⟩
  · intro i
    have hc := ha i
    rw [ht i,Nat.cast_add] at hc
    rw [mute_value,hao,ho]
    by_cases e : h = i
    · rw [if_pos e,Nat.cast_one] at hc
      rw [if_pos e]
      linarith only [hc]
    · simpa [e] using hc
  · have he : ∑ i, r i = ∑ i, (t i + if h = i then 1 else 0) :=
      sum_congr rfl (fun i _ => ht i)
    rw [he,sum_add_distrib]
    simp

theorem add_credit (d : N → ℝ) (v : N → M → ℝ) (o : M) (ho : ∀ i, v i o = -d i)
    (a : M → N) (h : N) (r : N → ℕ) (ha : covered d (mute v o) a r) :
    ∃ t : N → ℕ, covered d v (Function.update a o h) t ∧ ∑ i, t i = (∑ i, r i) + 1 := by
  refine ⟨fun i => r i + if h = i then 1 else 0, ?_, ?_⟩
  · intro i
    rw [change_owner,ho,Nat.cast_add]
    by_cases e : h = i
    · rw [if_pos e,if_pos e,Nat.cast_one]
      linarith only [ha i]
    · simpa [e] using ha i
  · rw [sum_add_distrib]
    simp

theorem lift_efficient (d : N → ℝ) (hdpos : ∀ i, 0 < d i) (v : N → M → ℝ)
    (hun : ∀ g, (∀ i, v i g < 0) → ∀ i, v i g = -d i)
    (o : M) (ho : ∀ i, v i o = -d i)
    (a : M → N) (hp : efficient (mute v o) a) (h : N)
    (r : N → ℕ) (ha : covered d (mute v o) a r)
    (hmin : ¬ ∃ b t, covered d v b t ∧ (∑ i, t i) ≤ ∑ i, r i) :
    efficient v (Function.update a o h) := by
  rintro ⟨b, hb, k, hk⟩
  obtain ⟨c, hc, hbc⟩ := improve v b
  have hd (i) : value (mute v o) a i i + (if h = i then v i o else 0) ≤ value v c i i := by
    rw [← change_owner]
    exact (hb i).trans (hbc i)
  have hn : value v c h h < 0 := by
    by_contra! he
    apply hmin
    refine ⟨c,r,?_,le_rfl⟩
    intro i
    by_cases e : h = i
    · subst i
      exact add_nonneg he (mul_nonneg (by positivity) (hdpos h).le)
    · have hl := hd i
      rw [if_neg e, add_zero] at hl
      exact (ha i).trans (add_le_add hl le_rfl)
  obtain ⟨x,hx,hneg⟩ := neg_item v c hc h hn
  have hs (i) : v i x = v i o := (hun x hneg i).trans (ho i).symm
  apply hp
  refine ⟨c ∘ Equiv.swap o x,?_,k,?_⟩
  · intro i
    rw [swap_values v o x hs, hx]
    exact le_sub_iff_add_le.mpr (hd i)
  · rw [swap_values v o x hs, hx, lt_sub_iff_add_lt, ← change_owner]
    exact hk.trans_le (hbc k)

end MixedManna

namespace MixedManna
open Finset
variable {N M : Type} [Fintype M] [DecidableEq M] [DecidableEq N] [Fintype N] [Nonempty N]

theorem solve (d : N → ℝ) (hd : ∀ i, 0 < d i) (k : ℕ) (v : N → M → ℝ)
    (hun : ∀ g, (∀ i, v i g < 0) → ∀ i, v i g = -d i)
    (hw : ∃ a r, covered d v a r ∧ ∑ i, r i = k) :
    ∃ a r, fair v a ∧ efficient v a ∧ covered d v a r ∧ (∑ i, r i) ≤ k := by
  classical
  induction k using Nat.strong_induction_on generalizing v with
  | h k ih =>
    by_cases hs : ∃ b t, covered d v b t ∧ (∑ i, t i) < k
    · obtain ⟨b,t,hc,ht⟩ := hs
      obtain ⟨a,r,hf,hp,ha,hr⟩ := ih _ ht v hun ⟨b,t,hc,rfl⟩
      exact ⟨a,r,hf,hp,ha,hr.trans ht.le⟩
    by_cases hn : ∃ a : M → N, ∀ i, 0 ≤ value v a i i
    · obtain ⟨a,ha,hf,hp⟩ := ef1_po_mixed_manna_nonnegative v hn
      refine ⟨a,fun _ => 0,?_,hp,fun i => by simpa [value] using ha i,by simp⟩
      intro i j
      by_cases hij : i = j
      · subst j
        exact Or.inl le_rfl
      rcases hf i j with e|⟨x,hx,he⟩
      · exact Or.inl e
      have hx' : x ∉ allocation_bundle a i :=
        fun hxi => hij ((mem_filter.mp hxi).2.symm.trans (mem_filter.mp hx).2)
      exact Or.inr ⟨x, mem_union_right _ hx, by rwa [erase_eq_of_notMem hx']⟩
    obtain ⟨b,t,hb,ht⟩ := hw
    obtain ⟨c,hc,hbc⟩ := improve v b
    have cov : covered d v c t := fun i => (hb i).trans (add_le_add (hbc i) le_rfl)
    push Not at hn
    obtain ⟨i,hi⟩ := hn c
    obtain ⟨o,hao,ho⟩ := neg_item v c hc i hi
    have he := hun o ho
    obtain ⟨u,hu,hlt⟩ := remove_credit d v c t cov i hi o he hao
    rw [ht] at hlt
    have hun' : ∀ g, (∀ i, mute v o i g < 0) → ∀ i, mute v o i g = -d i := by
      intro g hg
      by_cases e : g = o
      · simpa [mute,e] using hg i
      · simpa [mute,e] using hun g (by simpa [mute,e] using hg)
    obtain ⟨a,r,hf,hp,ha,hr⟩ := ih _ hlt (mute v o) hun' ⟨c,u,hu,rfl⟩
    obtain ⟨h,hh⟩ := sink (mute v o) a hp
    obtain ⟨s,hcov,heq⟩ := add_credit d v o he a h r ha
    refine ⟨Function.update a o h,s,add_fair v o ho a h hf hh,
      lift_efficient d hd v hun o he a hp h r ha ?_,hcov,?_⟩
    · rintro ⟨a',r',hc',hr'⟩
      exact hs ⟨a',r',hc',hr'.trans_lt (hr.trans_lt hlt)⟩
    · rw [heq]
      exact Nat.succ_le_of_lt (hr.trans_lt hlt)

end MixedManna

theorem ef1_po_mixed_manna_one_chore_type (n m : ℕ) (hn : 0 < n) (v : Fin n → Fin m → ℝ)
    (d : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    (hun : ∀ g, (∀ i, v i g < 0) → ∀ i, v i g = -d i) :
    ∃ a : Fin m → Fin n,
      let A : (Fin m → Fin n) → Fin n → Finset (Fin m) :=
        fun x k => Finset.univ.filter (fun g => x g = k)
      let val : Fin n → Finset (Fin m) → ℝ := fun i S => ∑ g ∈ S, v i g
      (∀ i j : Fin n, val i (A a j) ≤ val i (A a i) ∨
        ∃ g ∈ A a i ∪ A a j, val i ((A a j).erase g) ≤ val i ((A a i).erase g)) ∧
      ¬ ∃ b : Fin m → Fin n, (∀ i, val i (A a i) ≤ val i (A b i)) ∧
        ∃ i, val i (A a i) < val i (A b i) := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let a : Fin m → Fin n := fun _ => ⟨0,hn⟩
  choose r hr using fun i => exists_nat_gt (-MixedManna.value v a i i / d i)
  have hc : MixedManna.covered d v a r := by
    intro i
    have he := (div_lt_iff₀ (hd i)).mp (hr i)
    linarith only [he]
  obtain ⟨b,_,hf,hp,_⟩ := MixedManna.solve d hd (∑ i, r i) v hun ⟨a,r,hc,rfl⟩
  exact ⟨b,hf,hp⟩
