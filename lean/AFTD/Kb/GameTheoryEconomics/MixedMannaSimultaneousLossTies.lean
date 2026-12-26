import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaIsEf1
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaIsPo
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# mixed_manna_simultaneous_loss_ties

Topic: fair_division   Node: 58f8787ababf

Provenance: original. Related work: OP-13, arXiv:1807.10684. Refines the reduction in ef1_po_mixed_manna_three_of_tied_restoration to simultaneous critical costs using the finite gap search from mixed_chore_extension.

Consider any three signed real additive rows on m old items admitting a complete EF1 Pareto-optimal allocation. A candidate (i,a) is such an allocation where i envies nobody. For positive costs c, a blocker (j,b) gives everyone weakly more and someone strictly more when comparing old assignments b and a after charging the extra chore to j and i respectively at each recipient's own cost. If every candidate has a blocker, there are positive costs d no greater than c in each coordinate for which every candidate still has a blocker and the following properties hold. Call i an endpoint if d(i) equals a difference of i's own utilities in two old assignments. At least one agent is an endpoint. For every i that is an endpoint or appears in a candidate, there is a candidate (i,a) such that every blocker (j,b) at costs d satisfies the following. If i is an endpoint, i loses exactly d(i) in old utility from a to b. Otherwise j gains exactly d(j) in old utility and every agent distinct from i and j has unchanged old utility.
-/

namespace MannaCorners
open Finset
variable {A : Type} [Fintype A] [Nonempty A]
abbrev Agent := Fin 3
abbrev Costs := Agent → ℝ
noncomputable def payoff (U : A → Costs) (d : Costs) (a : A) (h i : Agent) :=
  U a i - if h = i then d i else 0
def block (U : A → Costs) (d : Costs) (a : A) (h : Agent) (b : A) (j : Agent) : Prop :=
  (∀ i, payoff U d a h i ≤ payoff U d b j i) ∧ ∃ i, payoff U d a h i < payoff U d b j i
def fail (U : A → Costs) (Q : Agent → A → Prop) (d : Costs) : Prop :=
  ∀ i a, Q i a → ∃ b j, block U d a i b j
noncomputable def cuts (U : A → Costs) (i : Agent) :=
  univ.image (fun p : A × A => U p.1 i - U p.2 i)
noncomputable def rank (U : A → Costs) (i : Agent) (x : ℝ) :=
  ((cuts U i).filter (· < x)).card + ((cuts U i).filter (· ≤ x)).card

omit [Nonempty A] in
theorem member (U : A → Costs) (i : Agent) (a b : A) :
    U a i - U b i ∈ cuts U i :=
  mem_image.mpr ⟨(a,b),mem_univ _,rfl⟩

omit [Fintype A] [Nonempty A] in
theorem bounds (U : A → Costs) (d : Costs) (a : A) (i : Agent) (b : A) (j : Agent)
    (ha : ¬ ∃ x, (∀ k, U a k ≤ U x k) ∧ ∃ k, U a k < U x k)
    (pos : ∀ k, 0 < d k) (h : block U d a i b j) :
    i ≠ j ∧ 0 < U a i - U b i ∧ U a i - U b i ≤ d i ∧ d j ≤ U b j - U a j := by
  have hij : i ≠ j := by
    rintro rfl
    exact ha ⟨b,by simpa only [block,payoff,sub_le_sub_iff_right,sub_lt_sub_iff_right] using h⟩
  have hj := h.1 j
  simp only [payoff,if_neg hij,if_true,sub_zero] at hj
  have hi := h.1 i
  simp only [payoff,if_neg hij.symm,if_true,sub_zero] at hi
  refine ⟨hij,?_,by linarith only [hi],by linarith only [hj]⟩
  by_contra! hn
  apply ha
  refine ⟨b,fun k => ?_,j,by linarith only [hj,pos j]⟩
  by_cases e : i = k
  · subst k; linarith only [hn]
  have hk := h.1 k
  simp only [payoff,if_neg e,sub_zero] at hk
  split at hk <;> linarith only [hk,pos k]

omit [Fintype A] [Nonempty A] in
theorem cheaper (U : A → Costs) (d : Costs) (x : ℝ) (i : Agent)
    (hx : x < d i) (a : A) (h : Agent) (e : h ≠ i) (b : A) (j : Agent)
    (hb : block U d a h b j) : block U (Function.update d i x) a h b j := by
  have wa (k) : payoff U (Function.update d i x) a h k = payoff U d a h k := by
    by_cases eq : k = i
    · subst k; simp [payoff,e]
    simp [payoff,eq]
  have wb (k) : payoff U d b j k ≤ payoff U (Function.update d i x) b j k := by
    by_cases eq : k = i
    · subst k
      simp only [payoff,Function.update_self]
      split <;> linarith only [hx]
    simp [payoff,eq]
  obtain ⟨hl,k,hk⟩ := hb
  exact ⟨fun k => by rw [wa]; exact (hl k).trans (wb k),
    k,by rw [wa]; exact hk.trans_le (wb k)⟩

theorem descend (U : A → Costs) (i : Agent) (y : ℝ) (hy : 0 < y)
    (hr : ∃ w ∈ cuts U i, 0 < w ∧ w ≤ y) :
    ∃ x, 0 < x ∧ x < y ∧ rank U i x < rank U i y ∧
      ∀ z ∈ cuts U i, z < y → z ≤ x ∧ (y ∈ cuts U i → z < x) := by
  let C := cuts U i
  let B := C.filter (· < y)
  let a := Classical.choice (inferInstance : Nonempty A)
  have h0 : (0 : ℝ) ∈ B := mem_filter.mpr ⟨by simpa [C] using member U i a a,hy⟩
  obtain ⟨r,hrB,hmax⟩ := exists_max_image B id ⟨0,h0⟩
  have r0 : 0 ≤ r := hmax _ h0
  obtain ⟨hrc,hry⟩ := mem_filter.mp hrB
  have bound (z) (hz : z ∈ C) (hz' : z < y) : z ≤ r := hmax z (mem_filter.mpr ⟨hz,hz'⟩)
  by_cases h : y ∈ C
  · let x := (r+y)/2
    have xl : r < x := by dsimp [x]; linarith
    have xu : x < y := by dsimp [x]; linarith
    refine ⟨x,r0.trans_lt xl,xu,?_,fun z hz hz' =>
      ⟨(bound z hz hz').trans xl.le,fun _ => (bound z hz hz').trans_lt xl⟩⟩
    have sub : C.filter (· ≤ x) ⊂ C.filter (· ≤ y) := by
      constructor
      · exact monotone_filter_right C (fun _ _ e => e.trans xu.le)
      · intro hw
        exact xu.not_ge (mem_filter.mp (hw (mem_filter.mpr ⟨h,le_rfl⟩))).2
    exact Nat.add_lt_add_of_le_of_lt (card_le_card (monotone_filter_right C (fun _ _ e => e.trans xu)))
      (card_lt_card sub)
  · obtain ⟨w,hw,hwp,hwy⟩ := hr
    have rp := hwp.trans_le (bound _ hw (lt_of_le_of_ne hwy (by rintro rfl; contradiction)))
    refine ⟨r,rp,hry,?_,fun z hz hz' => ⟨bound z hz hz',fun e => (h e).elim⟩⟩
    have sub : C.filter (· < r) ⊂ C.filter (· < y) := by
      constructor
      · exact monotone_filter_right C (fun _ _ e => e.trans hry)
      · intro hw
        exact (lt_irrefl r) (mem_filter.mp (hw hrB)).2
    exact Nat.add_lt_add_of_lt_of_le (card_lt_card sub)
      (card_le_card (monotone_filter_right C (fun _ _ e => e.trans hry.le)))

theorem pivot (U : A → Costs) (Q : Agent → A → Prop)
    (eff : ∀ i a, Q i a → ¬ ∃ x, (∀ k, U a k ≤ U x k) ∧ ∃ k, U a k < U x k)
    (d : Costs) (pos : ∀ k, 0 < d k) (hb : fail U Q d)
    (smaller : ∀ i x, 0 < x → x < d i → rank U i x < rank U i (d i) →
      ¬ fail U Q (Function.update d i x))
    (i : Agent) (hi : (∃ a, Q i a) ∨ d i ∈ cuts U i) :
    ∃ a, Q i a ∧ ∀ b j, block U d a i b j →
      (d i ∈ cuts U i → U a i - U b i = d i) ∧
      (d i ∉ cuts U i → U b j - U a j = d j ∧ ∀ k, k ≠ i → k ≠ j → U a k = U b k) := by
  have hr : ∃ w ∈ cuts U i, 0 < w ∧ w ≤ d i := by
    rcases hi with ⟨a,ha⟩|h
    · obtain ⟨b,j,hb⟩ := hb i a ha
      obtain ⟨_,hp,hle,_⟩ := bounds U d a i b j (eff i a ha) pos hb
      exact ⟨_,member U i a b,hp,hle⟩
    exact ⟨d i,h,pos i,le_rfl⟩
  obtain ⟨x,hx,lt,rk,top⟩ := descend U i (d i) (pos i) hr
  have h := smaller i x hx lt rk
  unfold fail at h
  push Not at h
  obtain ⟨l,a,ha,clear⟩ := h
  have hl : l = i := by
    by_contra e
    obtain ⟨b,j,hb⟩ := hb l a ha
    exact clear b j (cheaper U d x i lt a l e b j hb)
  subst l
  refine ⟨a,ha,?_⟩
  intro b j H
  obtain ⟨ne,hp,le,g⟩ := bounds U d a i b j (eff i a ha) pos H
  have weak (k : Agent) (e : i ≠ k) :
      payoff U (Function.update d i x) a i k ≤ payoff U (Function.update d i x) b j k := by
    simpa only [payoff,Function.update_of_ne e.symm] using H.1 k
  have essential (small : U a i - U b i < d i) :
      d i ∉ cuts U i ∧ U b j - U a j = d j ∧ ∀ k, k ≠ i → k ≠ j → U a k = U b k := by
    obtain ⟨lle,lstrict⟩ := top _ (member U i a b) small
    have all (k) : payoff U (Function.update d i x) a i k ≤
        payoff U (Function.update d i x) b j k := by
      by_cases e : i = k
      · subst k
        simp only [payoff,Function.update_self,if_true,if_neg ne.symm,sub_zero]
        linarith only [lle]
      exact weak k e
    have eq (k) : payoff U (Function.update d i x) a i k =
        payoff U (Function.update d i x) b j k := by
      exact (all k).eq_or_lt.resolve_right fun hlt => clear b j ⟨all,k,hlt⟩
    refine ⟨?_,?_,?_⟩
    · intro hit
      have e := eq i
      simp only [payoff,Function.update_self,if_true,if_neg ne.symm,sub_zero] at e
      linarith only [lstrict hit,e]
    · have e := eq j
      simp only [payoff,Function.update_of_ne ne.symm,if_neg ne,if_true,sub_zero] at e
      linarith only [e]
    · intro k ki kj
      simpa only [payoff,if_neg ki.symm,if_neg kj.symm,sub_zero] using eq k
  constructor
  · exact fun hit => le.eq_or_lt.resolve_right (fun l => (essential l).1 hit)
  intro h
  exact (essential (lt_of_le_of_ne le (fun e => h (e ▸ member U i a b)))).2

theorem minimal (U : A → Costs) (Q : Agent → A → Prop)
    (d₀ : Costs) (pos : ∀ k, 0 < d₀ k) (hb : fail U Q d₀) :
    ∃ d, (∀ k, 0 < d k ∧ d k ≤ d₀ k) ∧ fail U Q d ∧
      ∀ i x, 0 < x → x < d i → rank U i x < rank U i (d i) →
        ¬ fail U Q (Function.update d i x) := by
  classical
  let T (d : Costs) := ∑ i, rank U i (d i)
  let W (n : ℕ) := ∃ d : Costs, (∀ k, 0 < d k ∧ d k ≤ d₀ k) ∧ fail U Q d ∧ T d = n
  have ex : ∃ n, W n := ⟨_,d₀,fun k => ⟨pos k,le_rfl⟩,hb,rfl⟩
  obtain ⟨d,hd,hf,he⟩ := Nat.find_spec ex
  refine ⟨d,hd,hf,?_⟩
  intro i x hx lt hr bad
  have up (k) : 0 < Function.update d i x k ∧ Function.update d i x k ≤ d₀ k := by
    by_cases e : k = i
    · subst k; simpa using And.intro hx (lt.le.trans (hd i).2)
    simpa [e] using hd k
  have hlt : T (Function.update d i x) < T d := by
    apply sum_lt_sum _ ⟨i,mem_univ _,by simpa using hr⟩
    intro k _
    by_cases e : k = i
    · subst k; simpa using hr.le
    simp [e]
  exact hlt.not_ge (he.trans_le (Nat.find_min' ex ⟨_,up,bad,rfl⟩))

end MannaCorners

namespace MannaCorners
open Finset
variable {A : Type} [Fintype A] [Nonempty A]

theorem simultaneous (U : A → Costs) (Q : Agent → A → Prop)
    (eff : ∀ i a, Q i a → ¬ ∃ x, (∀ k, U a k ≤ U x k) ∧ ∃ k, U a k < U x k)
    (ex : ∃ i a, Q i a)
    (d₀ : Costs) (pos : ∀ k, 0 < d₀ k) (hb : fail U Q d₀) :
    ∃ d : Costs, (∀ k, 0 < d k ∧ d k ≤ d₀ k) ∧ fail U Q d ∧
      (∃ i, d i ∈ cuts U i) ∧
      ∀ i, ((∃ a, Q i a) ∨ d i ∈ cuts U i) →
        ∃ a, Q i a ∧ ∀ b j, block U d a i b j →
          (d i ∈ cuts U i → U a i - U b i = d i) ∧
          (d i ∉ cuts U i → U b j - U a j = d j ∧ ∀ k, k ≠ i → k ≠ j → U a k = U b k) := by
  obtain ⟨d,hd,hf,hmin⟩ := minimal U Q d₀ pos hb
  have all := pivot U Q eff d (fun k => (hd k).1) hf hmin
  refine ⟨d,hd,hf,?_,all⟩
  obtain ⟨i,hi⟩ := ex
  by_cases h : d i ∈ cuts U i
  · exact ⟨i,h⟩
  obtain ⟨a,ha,hw⟩ := all i (Or.inl hi)
  obtain ⟨b,j,hb⟩ := hf i a ha
  exact ⟨j,((hw b j hb).2 h).1 ▸ member U j b a⟩

end MannaCorners
open MannaCorners

theorem mixed_manna_simultaneous_loss_ties (m : ℕ) (w : Fin 3 → Fin m → ℝ)
    (ex : ∃ a, ef1_po_mixed_manna_is_ef1 w a ∧ ef1_po_mixed_manna_is_po w a)
    (c : Fin 3 → ℝ) (hc : ∀ i, 0 < c i) :
    let U := fun (a : Fin m → Fin 3) i => additive_valuation (w i) (bundle_of a i)
    let Q := fun i a => ef1_po_mixed_manna_is_ef1 w a ∧ ef1_po_mixed_manna_is_po w a ∧
      ∀ j, additive_valuation (w i) (bundle_of a j) ≤ U a i
    let V := fun (d : Fin 3 → ℝ) a (h i : Fin 3) => U a i - if h = i then d i else 0
    let B := fun d a h b j => (∀ k, V d a h k ≤ V d b j k) ∧ ∃ k, V d a h k < V d b j k
    let E := fun (d : Fin 3 → ℝ) i => ∃ a b, U a i - U b i = d i
    (∀ i a, Q i a → ∃ b j, B c a i b j) →
      ∃ d : Fin 3 → ℝ, (∀ i, 0 < d i ∧ d i ≤ c i) ∧
        (∀ i a, Q i a → ∃ b j, B d a i b j) ∧ (∃ i, E d i) ∧
        ∀ i, ((∃ a, Q i a) ∨ E d i) →
          ∃ a, Q i a ∧ ∀ b j, B d a i b j →
            (E d i → U a i - U b i = d i) ∧
            (¬ E d i → U b j - U a j = d j ∧ ∀ k, k ≠ i → k ≠ j → U a k = U b k) := by
  intro U Q V B E bad
  obtain ⟨a,ha,ea⟩ := ex
  obtain ⟨h,hh⟩ := MixedManna.sink w a ea
  have good : Q h a := ⟨ha,ea,hh⟩
  have mem (d : Fin 3 → ℝ) (i : Fin 3) : d i ∈ cuts U i ↔ E d i := by
    constructor
    · intro hi
      obtain ⟨⟨x,y⟩,_,he⟩ := Finset.mem_image.mp hi
      exact ⟨x,y,he⟩
    rintro ⟨x,y,he⟩
    exact he ▸ member U i x y
  obtain ⟨d,hd,hf,⟨i,hit⟩,hall⟩ :=
    simultaneous U Q (fun _ _ q => q.2.1) ⟨h,a,good⟩ c hc bad
  refine ⟨d,hd,hf,⟨i,(mem d i).mp hit⟩,?_⟩
  intro k hk
  obtain ⟨p,hp,hhp⟩ := hall k (hk.imp_right (mem d k).mpr)
  refine ⟨p,hp,fun b j hb => ?_⟩
  simpa only [mem] using hhp b j hb
