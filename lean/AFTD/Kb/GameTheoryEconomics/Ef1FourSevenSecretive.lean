import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourLayerCriterion

/-!
# ef1_four_seven_secretive

Topic: fair_division   Node: ebda0a5f542b

Provenance: helper lemma. For ef1_four_equal_layer_secretive. OP-4560, Section 6 of https://hexagonmath.org/2612.03439v2. For the secretive guarantee with monotone goods see https://cdn.aaai.org/ojs/3995/3995-13-7054-1-10-20190704.pdf, pp. 6–7. The balanced construction uses the two-color matching bound discussed at https://web.math.princeton.edu/~nalon/PDFS/Publications/The%20chromatic%20number%20of%20Kneser%20hypergraphs.pdf#page=2.

Suppose each of three observers is indifferent among all singletons in a seven-item instance. The singleton level for observer i is u(i). There is a partition into four slots such that after any one is reserved, the observers can be assigned the others with EF1 against all four slots.
-/

namespace EfBalanced
open Finset

def NoTriple (c : Finset (Fin 7) → Bool) (b : Bool) :=
  ∀ B : Fin 3 → Finset (Fin 7), (∀ i, (B i).card = 2) →
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) → ¬ ∀ i, c (B i) = b

theorem seven_rest (c : Finset (Fin 7) → Bool) (P : Finset (Fin 7)) (hp : P.card = 2) :
    ∃ (b : Bool) (B : Fin 3 → Finset (Fin 7)), B 0 = P ∧ (∀ i, (B i).card = 2) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ ∀ i, i ≠ 0 → c (B i) = b := by
  have hsize : 2 * 2 + (2 - 1) ≤ Pᶜ.card := by
    rw [card_compl,Fintype.card_fin,hp]
  obtain ⟨b,A,ha,hdis⟩ := uniform_matching (t := 2) (r := 2) Pᶜ (by decide) hsize c
  have sep (i : Fin 2) : Disjoint (A i) P :=
    disjoint_left.mpr fun _ hg => mem_compl.mp ((ha i).1 hg)
  refine ⟨b,Fin.cons P A,rfl,?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hp
    | succ i => exact (ha i).2.1
  · intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (h rfl).elim
    · exact (sep _).symm
    · exact sep _
    · exact hdis _ _ (fun e => h (congrArg Fin.succ e))
  · intro i hi
    cases i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ i => exact (ha i).2.2

theorem seven_pack (c : Finset (Fin 7) → Bool) (h : NoTriple c false) (hh : NoTriple c true) :
    ∃ P Q : Finset (Fin 7), P.card = 2 ∧ Q.card = 2 ∧ Disjoint P Q ∧
      c P = false ∧ c Q = false := by
  obtain ⟨_,A,_,ha,hd,_⟩ := seven_rest c {0,1} (by decide)
  obtain ⟨i,hi⟩ := not_forall.mp (h A ha hd)
  obtain ⟨b,B,hb,hs,hsep,hc⟩ := seven_rest c (A i) (ha i)
  have e : b = false := by
    cases b
    · rfl
    exfalso
    apply hh B hs hsep
    intro j
    by_cases hj : j = 0
    · rw [hj,hb]
      exact Bool.eq_true_of_not_eq_false hi
    exact hc j hj
  exact ⟨B 1,B 2,hs 1,hs 2,hsep 1 2 (by decide),(hc 1 (by decide)).trans e,
    (hc 2 (by decide)).trans e⟩

lemma seven_conflict {c : Finset (Fin 7) → Bool} (h : NoTriple c false)
    (P S T : Finset (Fin 7)) (hp : P.card = 2) (hs : S.card = 2) (ht : T.card = 2)
    (hps : Disjoint P S) (hpt : Disjoint P T) (hst : Disjoint S T)
    (cp : c P = false) (cs : c S = false) (ct : c T = false) : False := by
  refine h ![P,S,T] ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact hp
    · exact hs
    · exact ht
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hps
    · exact hpt
    · exact hps.symm
    · exact (hij rfl).elim
    · exact hst
    · exact hpt.symm
    · exact hst.symm
    · exact (hij rfl).elim
  · intro i
    fin_cases i
    · exact cp
    · exact cs
    · exact ct

theorem seven_extend (c : Finset (Fin 7) → Bool) (h : NoTriple c false)
    (P Q : Finset (Fin 7)) (hp : P.card = 2) (hq : Q.card = 2) (hd : Disjoint P Q)
    (hc : c P = false) :
    ∃ T R : Finset (Fin 7), T.card = 3 ∧ Q ⊆ T ∧ Disjoint P T ∧ R.card = 2 ∧
      R ⊆ T ∧ c R = true := by
  have hsize : 1 < (P ∪ Q)ᶜ.card := by
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint hd,hp,hq]
    decide
  obtain ⟨z,hz,w,hw,hzw⟩ := one_lt_card.mp hsize
  obtain ⟨hzP,hzQ⟩ := not_or.mp (mt mem_union.mpr (mem_compl.mp hz))
  obtain ⟨hwP,hwQ⟩ := not_or.mp (mt mem_union.mpr (mem_compl.mp hw))
  by_contra hno
  have edge (a d : Fin 7) (ha : a ∈ Q) (hdP : d ∉ P) (hdQ : d ∉ Q) :
      c {d,a} = false := by
    cases e : c {d,a}
    · rfl
    exfalso
    refine hno ⟨insert d Q,{d,a},?_,subset_insert _ _,?_,?_,?_,e⟩
    · rw [card_insert_of_notMem hdQ,hq]
    · exact disjoint_insert_right.mpr ⟨hdP,hd⟩
    · exact card_eq_two.mpr ⟨d,a,fun he => hdQ (he.symm ▸ ha),rfl⟩
    · exact insert_subset_insert d (singleton_subset_iff.mpr ha)
  obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp hq
  have hx : x ∈ Q := by rw [he]; simp
  have hy : y ∈ Q := by rw [he]; simp
  have hzx : z ≠ x := fun h => hzQ (h.symm ▸ hx)
  have hwy : w ≠ y := fun h => hwQ (h.symm ▸ hy)
  refine seven_conflict h P {z,x} {w,y} hp (card_eq_two.mpr ⟨z,x,hzx,rfl⟩)
    (card_eq_two.mpr ⟨w,y,hwy,rfl⟩) ?_ ?_ ?_ hc (edge x z hx hzP hzQ) (edge y w hy hwP hwQ)
  · exact disjoint_insert_right.mpr ⟨hzP,disjoint_singleton_right.mpr
      (disjoint_right.mp hd hx)⟩
  · exact disjoint_insert_right.mpr ⟨hwP,disjoint_singleton_right.mpr
      (disjoint_right.mp hd hy)⟩
  · have hzy : z ≠ y := fun h => hzQ (h.symm ▸ hy)
    have hxw : x ≠ w := fun h => hwQ (h ▸ hx)
    simp [disjoint_insert_left,hzw.symm,hzy.symm,hxw.symm,hxy.symm,hzw,hzy,hxw,hxy]

end EfBalanced

namespace EfBalanced
open Finset
variable {v : Values 7} {u : Fin 3 → ℝ} {f : Vote 7}

lemma triples (ht : Test 1 v f) (B : Fin 3 → Finset (Fin 7))
    (hs : ∀ i, (B i).card = 2) (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hc : (∀ i, color f (B i) = false) ∨
      (1 ≤ (fans f (B 0)).card ∧ ∀ i, i ≠ 0 → color f (B i) = true)) :
    Supported v := by
  let V := univ.biUnion B
  let C : Slots 7 := Fin.cons Vᶜ B
  have hV : Vᶜ.card = 1 := by
    unfold V
    rw [card_compl,card_biUnion (fun i _ j _ ne => hd i j ne),
      sum_const_nat (fun i _ => hs i),card_univ,Fintype.card_fin,Fintype.card_fin]
  have H : Split C := by
    intro g
    by_cases hg : g ∈ V
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hg
      refine ⟨i.succ,hi,?_⟩
      intro p hp
      cases p using Fin.cases with
      | zero => exact (mem_compl.mp (show g ∈ Vᶜ from hp) hg).elim
      | succ j =>
        by_cases e : j = i
        · exact congrArg Fin.succ e
        exact (disjoint_left.mp (hd j i e) hp hi).elim
    refine ⟨0,mem_compl.mpr hg,?_⟩
    intro p hp
    cases p using Fin.cases with
    | zero => rfl
    | succ j => exact (hg (mem_biUnion.mpr ⟨j,mem_univ _,hp⟩)).elim
  let P := (univ : Finset (Fin 4)).erase 0
  have succ (p : Fin 4) (hp : p ∈ P) : ∃ i : Fin 3, p = i.succ := by
    cases p using Fin.cases with
    | zero => exact ((mem_erase.mp hp).1 rfl).elim
    | succ i => exact ⟨i,rfl⟩
  refine ⟨C,H,ready ht C H P (by simp [P]) ?_ ?_ ?_⟩
  · intro p hp
    obtain ⟨i,rfl⟩ := succ p hp
    exact hs i
  · intro p hp
    simp [P] at hp
    subst p
    exact hV
  rcases hc with low|⟨h0,hr⟩
  · right
    intro p hp
    obtain ⟨i,rfl⟩ := succ p hp
    exact blue (low i)
  left
  constructor
  · intro p hp
    obtain ⟨i,rfl⟩ := succ p hp
    by_cases h : i = 0
    · subst i; exact h0
    exact le_trans (by decide : 1 ≤ 2) (red (hr i h))
  refine ⟨(0 : Fin 3).succ, fun p hp hn => ?_⟩
  obtain ⟨i,rfl⟩ := succ p hp
  exact red (hr i (fun h => hn (congrArg Fin.succ h)))

lemma seven_owner (j : Fin 3) (hj : j ≠ 0) (s : Fin 4) :
    ∃ a : Fin 3 → Fin 4, Function.Injective a ∧ (∀ i, a i ≠ s) ∧
    (∀ i, a i = 0 → i = 0) ∧ (∀ i, a i = 1 → i = j) := by
  let a (i : Fin 3) : Fin 4 := Equiv.swap 3 s ((Equiv.swap 1 j i).castSucc)
  have he : ∀ j : Fin 3, j ≠ 0 → ∀ s : Fin 4, ∀ i : Fin 3,
      let p : Fin 4 := Equiv.swap 3 s ((Equiv.swap 1 j i).castSucc)
      p ≠ s ∧ (p = 0 → i = 0) ∧ (p = 1 → i = j) := by decide +kernel
  exact ⟨a,fun _ _ h => (Equiv.swap 1 j).injective
    (Fin.castSucc_injective _ ((Equiv.swap 3 s).injective h)),
    fun i => (he j hj s i).1,fun i => (he j hj s i).2.1,fun i => (he j hj s i).2.2⟩

lemma seven_shape (P T : Finset (Fin 7)) (hp : P.card = 2) (ht : T.card = 3)
    (hd : Disjoint P T) : ∃ B : Slots 7, Split B ∧ B 0 = P ∧ B 1 = T ∧
      ∀ p, p ≠ 0 → p ≠ 1 → (B p).card = 1 := by
  have hr : (P ∪ T)ᶜ.card = 2 := by
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint hd,hp,ht]
  obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp hr
  let B : Slots 7 := ![P,T,{x},{y}]
  refine ⟨B,?_,rfl,rfl,?_⟩
  · intro g
    have hg : g ∉ P ∧ g ∉ T ↔ g = x ∨ g = y := by
      have hx := congrArg (fun D : Finset (Fin 7) => g ∈ D) he
      simpa [not_or] using hx
    have ha : g ∈ P → g ∉ T := fun h => disjoint_left.mp hd h
    have hb : ∃! p : Fin 4, g ∈ B p := by
      by_cases h : g ∈ P
      · refine ⟨0,h,fun p h' => ?_⟩
        fin_cases p <;> simp [B] at h' ⊢ <;> grind
      by_cases t : g ∈ T
      · refine ⟨1,t,fun p h' => ?_⟩
        fin_cases p <;> simp [B] at h' ⊢ <;> grind
      rcases hg.mp ⟨h,t⟩ with ex|ey
      · refine ⟨2,by simp [B,ex],fun p h' => ?_⟩
        fin_cases p <;> simp [B] at h' ⊢ <;> grind
      · refine ⟨3,by simp [B,ey],fun p h' => ?_⟩
        fin_cases p <;> simp [B] at h' ⊢ <;> grind
    exact hb
  intro p h₀ h₁
  fin_cases p <;> simp_all [B]

lemma seven_finish (hv : Flat 1 v u) (P Q T R : Finset (Fin 7)) (hp : P.card = 2)
    (hq : Q.card = 2) (ht : T.card = 3) (hd : Disjoint P T) (hqt : Q ⊆ T)
    (hr : R.card = 2) (hrt : R ⊆ T) (hh : color (above v u) R = true)
    (lp : ∀ i, v i P < u i) (lq : ∀ i, v i Q < u i) (h0 : v 0 Q ≤ v 0 P) :
    Supported v := by
  obtain ⟨B,hs,hP,hT,he⟩ := seven_shape P T hp ht hd
  obtain ⟨j,hj,hal⟩ : ∃ j : Fin 3, j ≠ 0 ∧ u j ≤ v j R := by
    by_contra! h
    have hsub : fans (above v u) R ⊆ {0} := by
      intro i hi
      by_contra hn
      have hle : u i ≤ v i R := of_decide_eq_true (mem_filter.mp hi).2
      exact (h i (by simpa using hn)).not_ge hle
    have hcard := card_le_card hsub
    rw [card_singleton] at hcard
    have hh' := red hh
    omega
  refine ⟨B,hs,fun s => ?_⟩
  obtain ⟨a,hai,has,ha0,ha1⟩ := seven_owner j hj s
  refine ⟨a,hai,has,fun i p => ?_⟩
  by_cases eq : a i = p
  · rw [eq]; exact Or.inl le_rfl
  have sep := disj hs eq
  by_cases ho : a i = 0
  · have hi := ha0 i ho
    rw [ho,hP,hi]
    rw [ho,hP] at sep
    by_cases ht' : p = 1
    · rw [ht',hT] at sep ⊢
      exact drop_right _ sep hqt (by omega) h0
    obtain ⟨D,hD,hk⟩ := exists_subset_card_eq (show 1 ≤ P.card by omega)
    have hp' := he p (fun h => eq (ho.trans h.symm)) ht'
    exact drop_left _ sep hD (by omega) (by rw [hv _ _ hk,hv _ _ hp'])
  by_cases ho' : a i = 1
  · have hi := ha1 i ho'
    rw [ho',hT,hi]
    rw [ho',hT] at sep
    apply drop_left _ sep hrt (by omega)
    by_cases hp' : p = 0
    · rw [hp',hP]; exact (lp j).le.trans hal
    rw [hv j _ (he p hp' (fun h => eq (ho'.trans h.symm)))]
    exact hal
  have hown := hv i _ (he _ ho ho')
  by_cases hp' : p = 0
  · left; rw [hp',hP,hown]; exact (lp i).le
  by_cases ht' : p = 1
  · rw [ht',hT] at sep ⊢
    exact drop_right _ sep hqt (by omega) (by rw [hown]; exact (lq i).le)
  left
  rw [hown,hv i _ (he p hp' ht')]

theorem exceptional (hv : Flat 1 v u) : Supported v := by
  let F := above v u
  let c := color F
  have ht : Test 1 v F := flat_test hv
  by_contra hn
  have none (b : Bool) : NoTriple c b := by
    intro B hB hd hc
    apply hn
    apply triples ht B hB hd
    cases b
    · exact Or.inl hc
    exact Or.inr ⟨le_trans (by decide : 1 ≤ 2) (red (hc 0)),fun i _ => hc i⟩
  have low (P : Finset (Fin 7)) (hp : P.card = 2) (hc : c P = false) (i : Fin 3) : v i P < u i := by
    by_contra! h
    obtain ⟨b,B,h0,hs,hd,hh⟩ := seven_rest c P hp
    have eq : b = true := by
      cases b
      · exfalso
        apply none false B hs hd
        intro j
        by_cases e : j = 0
        · rw [e,h0,hc]
        exact hh j e
      rfl
    apply hn
    apply triples ht B hs hd
    right
    refine ⟨?_,fun j hj => (hh j hj).trans eq⟩
    rw [h0]
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,decide_eq_true h⟩⟩
  obtain ⟨P,Q,hp,hq,hd,cp,cq⟩ := seven_pack c (none false) (none true)
  rcases le_total (v 0 Q) (v 0 P) with h|h
  · obtain ⟨T,R,hT,hqt,hs,hr,hrt,hf⟩ := seven_extend c (none false) P Q hp hq hd cp
    exact hn (seven_finish hv P Q T R hp hq hT hs hqt hr hrt hf (low P hp cp) (low Q hq cq) h)
  obtain ⟨T,R,hT,hpt,hs,hr,hrt,hf⟩ := seven_extend c (none false) Q P hq hp hd.symm cq
  exact hn (seven_finish hv Q P T R hq hp hT hs hpt hr hrt hf (low Q hq cq) (low P hp cp) h)

end EfBalanced

open EfBalanced in
theorem ef1_four_seven_secretive (v : Values 7) (u : Fin 3 → ℝ) (h : Flat 1 v u) :
    Supported v := by
  exact exceptional h
