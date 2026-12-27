import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.AllocationIsEfc
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.TwoAgentMonotoneEfcEnvyFreeable

/-!
# one_leftover_can_destroy_efc_subsidized_welfare

Topic: fair_division   Node: 8d33b4815b71

Provenance: original. Related work: OP-4563, IN-2947. Experiment 82669. An obstruction to completing the bounded charity construction in this session, related to arXiv:2610.14994, Sections 3 and 5, and arXiv:1907.04596.

For every positive natural number c and every real e strictly between zero and one third there are two monotone valuations on 2c+3 goods, each zero on the empty set and one on the full set, with the following properties. There are disjoint bundles X and Y leaving one good unallocated that both agents value at zero by itself. Agent 0 values X at one third and Y at zero, and agent 1 values Y at one third and X at zero. Some complete EF1 allocation gives each agent value one third. Some complete EFc allocation admits nonnegative envy-eliminating subsidies. Yet in every complete EFc allocation admitting such subsidies each agent values its own bundle at exactly e before payments.
-/

set_option maxHeartbeats 1500000
namespace LastItem
open Finset
variable {c : ℕ}
abbrev G (c : ℕ) := Fin (2*c+3)

noncomputable def val (e : ℝ) (X Y S : Finset (G c)) : ℝ :=
  if Y ⊂ S then 1 else if X ⊆ S then 1/3 else if (X ∩ S).Nonempty then e else 0

variable {X Y S T : Finset (G c)} {e : ℝ}

lemma mono (he : 0 < e) (hsmall : e < 1/3) (X Y : Finset (G c)) :
    is_monotone_valuation (val e X Y) := by
  constructor
  · unfold val
    split_ifs <;> linarith only [he]
  intro A B sub
  have t : Y ⊂ A → Y ⊂ B := fun h => ⟨h.1.trans sub,fun bad => h.2 (sub.trans bad)⟩
  have s : X ⊆ A → X ⊆ B := fun h => h.trans sub
  have m : (X ∩ A).Nonempty → (X ∩ B).Nonempty := fun h =>
    h.mono (inter_subset_inter (Subset.refl _) sub)
  unfold val
  split_ifs <;> first | (exfalso; solve_by_elim) | linarith only [he,hsmall]

lemma zero (X Y : Finset (G c)) (hx : X.card = c+1) (e : ℝ) :
    val e X Y ∅ = 0 := by
  have x : ¬ X ⊆ ∅ := by
    intro h
    have := card_le_card h
    simp [hx] at this
  simp [val,x]

lemma full (X Y : Finset (G c)) (hy : Y.card = c+1) (e : ℝ) :
    val e X Y univ = 1 := by
  have s : Y ⊂ univ := by
    refine ⟨subset_univ _,?_⟩
    intro h
    have := card_le_card h
    rw [card_univ,Fintype.card_fin,hy] at this
    omega
  simp [val,s]

lemma half (e : ℝ) (hx : X.card = c+1) (hy : Y.card = c+1) :
    val e X Y X = 1/3 := by
  have ne : ¬ Y ⊂ X := by
    intro h
    have := card_lt_card h
    omega
  simp [val,ne]

lemma none (e : ℝ) (hx : X.card = c+1) (hy : Y.card = c+1)
    (ds : Disjoint X S) (small : S.card ≤ c+1) :
    val e X Y S = 0 := by
  have t : ¬ Y ⊂ S := fun h => (card_lt_card h).not_ge (hy.symm ▸ small)
  have s : ¬ X ⊆ S := by
    intro bad
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < X.card by omega)
    exact disjoint_left.mp ds ha (bad ha)
  simp [val,t,s,disjoint_iff_inter_eq_empty.mp ds]

lemma leftover (hx : X.card = c+1) (sub : X ⊆ S) (R : Finset (G c)) (size : R.card ≤ c)
    (he : 0 < e) (Y : Finset (G c)) : 0 < val e X Y (S \ R) := by
  have miss : ¬ X ⊆ R := fun h => by have := card_le_card h; omega
  obtain ⟨g,hg,no⟩ := not_subset.mp miss
  have someGood : (X ∩ (S \ R)).Nonempty :=
    ⟨g,mem_inter.mpr ⟨hg,mem_sdiff.mpr ⟨sub hg,no⟩⟩⟩
  unfold val
  rw [if_pos someGood]
  split_ifs <;> linarith only [he]

lemma forbid (hx : X.card = c+1) (hy : Y.card = c+1)
    (he : 0 < e) (part : T = Sᶜ)
    (fair : ∃ R : Finset (G c), R ⊆ S ∧ R.card ≤ c ∧ val e X Y (S \ R) ≤ val e X Y T) :
    ¬ X ⊂ S := by
  intro h
  have big := card_lt_card h
  have small : T.card ≤ c+1 := by
    rw [part,card_compl,Fintype.card_fin]; omega
  have d : Disjoint X T := by
    rw [part]
    exact disjoint_left.mpr fun g hg ht => mem_compl.mp ht (h.1 hg)
  obtain ⟨R,_,size,bound⟩ := fair
  rw [none e hx hy d small] at bound
  exact (leftover hx h.1 R size he Y).not_ge bound

lemma gap (he : 0 < e) (ls : e < 1/3) (hx : X.card = c+1)
    (hy : Y.card = c+1) (sep : Disjoint X Y) (part : T = Sᶜ)
    (fair : ∃ R : Finset (G c), R ⊆ T ∧ R.card ≤ c ∧ val e X Y (T \ R) ≤ val e X Y S)
    (fair' : ∃ R : Finset (G c), R ⊆ S ∧ R.card ≤ c ∧ val e Y X (S \ R) ≤ val e Y X T)
    (paid : val e X Y T + val e Y X S ≤ val e X Y S + val e Y X T) :
    val e X Y S = e := by
  have cx : ¬ X ⊂ T := forbid hx hy he (by rw [part,compl_compl]) fair
  have cy : ¬ Y ⊂ S := forbid hy hx he part fair'
  have tx : val e X Y S ≤ 1/3 := by
    unfold val; rw [if_neg cy]; split_ifs <;> linarith only [ls]
  have ty : val e Y X T ≤ 1/3 := by
    unfold val; rw [if_neg cx]; split_ifs <;> linarith only [ls]
  have ax : ¬ X ⊂ S := by
    intro h
    have eq : val e Y X S = 1 := if_pos h
    have nn := (mono he ls X Y).1.trans ((mono he ls X Y).2 _ T (empty_subset _))
    linarith only [paid,eq,tx,ty,nn]
  have ay : ¬ Y ⊂ T := by
    intro h
    have eq : val e X Y T = 1 := if_pos h
    have nn := (mono he ls Y X).1.trans ((mono he ls Y X).2 _ S (empty_subset _))
    linarith only [paid,eq,tx,ty,nn]
  have notEq (U V A B : Finset (G c)) (ha : A.card = c+1) (hb : B.card = c+1)
      (d : Disjoint A B) (p : V = Uᶜ) (a : ¬ A ⊂ U) (b : ¬ B ⊂ V) : ¬ A ⊆ U := by
    intro sub
    have eq : A = U := Subset.antisymm sub (by by_contra h; exact a ⟨sub,h⟩)
    have t : B ⊆ V := by
      rw [p,← eq]
      intro g hg
      exact mem_compl.mpr fun h => disjoint_left.mp d h hg
    apply b
    refine ⟨t,?_⟩
    intro bad
    have size := card_le_card bad
    rw [p,← eq,card_compl,Fintype.card_fin] at size
    omega
  have sx := notEq S T X Y hx hy sep part ax ay
  have xt := notEq T S X Y hx hy sep (by rw [part,compl_compl]) cx cy
  obtain ⟨g,hg,ng⟩ := not_subset.mp xt
  rw [part,mem_compl,not_not] at ng
  have h : (X ∩ S).Nonempty := ⟨g,mem_inter.mpr ⟨hg,ng⟩⟩
  simp [val,cy,sx,h]

end LastItem

theorem one_leftover_can_destroy_efc_subsidized_welfare (c : ℕ) (hc : 0 < c)
    (e : ℝ) (he : 0 < e) (ls : e < 1/3) :
    ∃ (v : Fin 2 → Finset (Fin (2*c+3)) → ℝ) (X Y : Finset (Fin (2*c+3))),
      (∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧ v i Finset.univ = 1) ∧
      Disjoint X Y ∧ ((X ∪ Y)ᶜ).card = 1 ∧ (∀ i, v i (X ∪ Y)ᶜ = 0) ∧
      v 0 X = 1/3 ∧ v 1 Y = 1/3 ∧ v 0 Y = 0 ∧ v 1 X = 0 ∧
      (∃ A, allocation_is_efc 1 v A ∧ ∀ i, v i (allocation_bundle A i) = 1/3) ∧
      (∃ A, allocation_is_efc c v A ∧ allocation_is_envy_freeable v A) ∧
      ∀ A, allocation_is_efc c v A → allocation_is_envy_freeable v A →
        ∀ i, v i (allocation_bundle A i) = e := by
  classical
  obtain ⟨X,_,hx⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin (2*c+3)))) (n := c+1)
    (by rw [Finset.card_univ,Fintype.card_fin]; omega)
  obtain ⟨Y,ys,hy⟩ := Finset.exists_subset_card_eq (s := Xᶜ) (n := c+1)
    (by rw [Finset.card_compl,Fintype.card_fin]; omega)
  have xy : Disjoint X Y := Finset.disjoint_left.mpr
    (fun _ x y => Finset.mem_compl.mp (ys y) x)
  let v : Fin 2 → Finset (Fin (2*c+3)) → ℝ :=
    ![LastItem.val e X Y,LastItem.val e Y X]
  have hv (i) : v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧ v i Finset.univ = 1 := by
    fin_cases i
    · exact ⟨LastItem.zero X Y hx e,LastItem.mono he ls X Y,LastItem.full X Y hy e⟩
    · exact ⟨LastItem.zero Y X hy e,LastItem.mono he ls Y X,LastItem.full Y X hx e⟩
  let L := (X ∪ Y)ᶜ
  have one : L.card = 1 := by
    unfold L
    rw [Finset.card_compl,Fintype.card_fin,Finset.card_union_of_disjoint xy]; omega
  have dx : Disjoint X L := Finset.disjoint_left.mpr fun _ h l =>
    Finset.mem_compl.mp l (Finset.mem_union.mpr (Or.inl h))
  have dy : Disjoint Y L := Finset.disjoint_left.mpr fun _ h l =>
    Finset.mem_compl.mp l (Finset.mem_union.mpr (Or.inr h))
  have own (i) : v i L = 0 := by
    fin_cases i
    · exact LastItem.none e hx hy dx (by omega)
    · exact LastItem.none e hy hx dy (by omega)
  have paidX : v 0 X = 1/3 := LastItem.half e hx hy
  have paidY : v 1 Y = 1/3 := LastItem.half e hy hx
  have missX : v 0 Y = 0 := LastItem.none e hx hy xy hy.le
  have missY : v 1 X = 0 := LastItem.none e hy hx xy.symm hx.le
  refine ⟨v,X,Y,hv,xy,one,own,paidX,paidY,missX,missY,?_,?_,?_⟩
  · let A := fun g => if g ∈ Y then (1 : Fin 2) else 0
    have b : allocation_bundle A 1 = Y := by ext; simp [allocation_bundle,A]
    have a : allocation_bundle A 0 = Yᶜ := by ext; simp [allocation_bundle,A]
    have sub : X ⊆ Yᶜ := fun _ x => Finset.mem_compl.mpr
      (fun y => Finset.disjoint_left.mp xy x y)
    have extra : v 0 Yᶜ = 1/3 := by
      have bad : ¬ Y ⊂ Yᶜ := by
        intro h
        obtain ⟨g,hg⟩ := Finset.card_pos.mp (show 0 < Y.card by omega)
        exact Finset.mem_compl.mp (h.1 hg) hg
      change LastItem.val e X Y Yᶜ = _
      simp [LastItem.val,bad,sub]
    refine ⟨A,?_,?_⟩
    · intro i j
      by_cases eq : i = j
      · subst j; exact ⟨∅,Finset.empty_subset _,by simp,by simp⟩
      fin_cases i <;> fin_cases j
      · exact (eq rfl).elim
      · change ∃ R, R ⊆ allocation_bundle A 1 ∧ R.card ≤ 1 ∧
          v 0 (allocation_bundle A 1 \ R) ≤ v 0 (allocation_bundle A 0)
        rw [a,b]
        exact ⟨∅,Finset.empty_subset _,by simp,by rw [Finset.sdiff_empty,missX,extra]; norm_num⟩
      · change ∃ R, R ⊆ allocation_bundle A 0 ∧ R.card ≤ 1 ∧
          v 1 (allocation_bundle A 0 \ R) ≤ v 1 (allocation_bundle A 1)
        rw [a,b]
        have clean : Yᶜ \ L = X := by
          ext g
          simp only [L,Finset.mem_sdiff,Finset.mem_compl,Finset.mem_union,not_not]
          exact ⟨fun z => z.2.resolve_right z.1,
            fun x => ⟨Finset.mem_compl.mp (sub x),Or.inl x⟩⟩
        exact ⟨L,fun _ l => Finset.mem_compl.mpr fun y => Finset.disjoint_left.mp dy y l,
          one.le, by rw [clean,missY,paidY]; norm_num⟩
      · exact (eq rfl).elim
    · intro i
      fin_cases i
      · exact (congrArg (v 0) a).trans extra
      · exact (congrArg (v 1) b).trans paidY
  · obtain ⟨A,F,P⟩ := two_agent_monotone_efc_envy_freeable _ v
      (fun i => ⟨(hv i).1,(hv i).2.1⟩)
    refine ⟨A,?_,P⟩
    intro i j
    obtain ⟨R,s,h,t⟩ := F i j
    exact ⟨R,s,h.trans hc,t⟩
  · rintro A F ⟨p,_,paid⟩ i
    have part : allocation_bundle A 1 = (allocation_bundle A 0)ᶜ := by
      ext g
      simp only [allocation_bundle,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_compl]
      omega
    have tot : v 0 (allocation_bundle A 1) + v 1 (allocation_bundle A 0) ≤
        v 0 (allocation_bundle A 0) + v 1 (allocation_bundle A 1) := by
      linarith only [paid 0 1,paid 1 0]
    fin_cases i
    · exact LastItem.gap he ls hx hy xy part (F 0 1) (F 1 0) tot
    · rw [add_comm,add_comm (v 0 (allocation_bundle A 0))] at tot
      have rev : allocation_bundle A 0 = (allocation_bundle A 1)ᶜ := by rw [part,compl_compl]
      exact LastItem.gap he ls hy hx xy.symm rev (F 1 0) (F 0 1) tot
