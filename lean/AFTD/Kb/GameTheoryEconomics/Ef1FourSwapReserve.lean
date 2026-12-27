import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourLayerCriterion

/-!
# ef1_four_swap_reserve

Topic: fair_division   Node: e45a8b11cd7a

Provenance: helper lemma. OP-4560, Section 6 of https://hexagonmath.org/2612.03439v2. Balancedness can obstruct ordinary EF1 even in additive mixed instances as observed on p. 2 of https://arxiv.org/pdf/2612.29275. See also https://cdn.aaai.org/ojs/3995/3995-13-7054-1-10-20190704.pdf on the secretive version with monotone goods.

For m = 4k+1 items let three agents have arbitrary real set valuations, with agents 1 and 2 each indifferent among all k-sets. There is a partition into four bundles of sizes k+1, k, k, k such that for every choice of one reserved slot, all three agents can be assigned distinct unreserved slots, with EF1 against all four bundles. Each comparison allows at most one item removed in total.
-/

namespace EfFlip
open Finset

def pile {m : ℕ} (r : Fin m → Fin 5) (p : Fin 5) :=
  Finset.univ.filter fun g => r g = p

def Level {m : ℕ} (k : ℕ) (r : Fin m → Fin 5) :=
  (pile r 0).card = 1 ∧ ∀ i : Fin 4, (pile r i.succ).card = k

lemma pile_perm {m : ℕ} (r : Fin m → Fin 5) (σ : Equiv.Perm (Fin m)) (p : Fin 5) :
    (pile (r ∘ σ) p).card = (pile r p).card := by
  exact Finset.card_equiv σ (fun i => by simp [pile])

lemma level_perm {m k : ℕ} (r : Fin m → Fin 5) (hr : Level k r) (σ : Equiv.Perm (Fin m)) :
    Level k (r ∘ σ) :=
  ⟨(pile_perm r σ 0).trans hr.1, fun i => (pile_perm r σ i.succ).trans (hr.2 i)⟩

lemma three_swaps {m : ℕ} (r : Fin m → Fin 5) {x y z : Fin m}
    (hxy : x ≠ y) (hx : z ≠ x) (hy : z ≠ y) :
    ((r ∘ Equiv.swap z x) ∘ Equiv.swap x y) ∘ Equiv.swap y z = r ∘ Equiv.swap x y := by
  funext i
  by_cases hi : i = z
  · subst i
    simp [Equiv.swap_apply_def,hxy,hxy.symm,hx,hx.symm,hy,hy.symm]
  by_cases hj : i = x
  · subst i
    simp [Equiv.swap_apply_def,hxy,hxy.symm,hx,hx.symm,hy,hy.symm]
  by_cases hk : i = y
  · subst i
    simp [Equiv.swap_apply_def,hxy,hxy.symm,hx,hx.symm,hy,hy.symm]
  simp [Equiv.swap_apply_def,hi,hj,hk]

lemma swap_preserves {m k : ℕ} (L : (Fin m → Fin 5) → Fin 4)
    (h : ∀ r, Level k r → ∀ x y : Fin m, r x = 0 → L r = L (r ∘ Equiv.swap x y))
    (r : Fin m → Fin 5) (hr : Level k r) (x y : Fin m) (hxy : x ≠ y) :
    L r = L (r ∘ Equiv.swap x y) := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (pile r 0).card by rw [hr.1]; decide)
  have hz0 : r z = 0 := (mem_filter.mp hz).2
  by_cases hx : z = x
  · subst z
    exact h r hr x y hz0
  by_cases hy : z = y
  · subst z
    rw [Equiv.swap_comm x y]
    exact h r hr y x hz0
  have h₁ := level_perm r hr (Equiv.swap z x)
  have hx0 : (r ∘ Equiv.swap z x) x = 0 := by
    rw [Function.comp_apply,Equiv.swap_apply_right,hz0]
  have h₂ := level_perm _ h₁ (Equiv.swap x y)
  have hy0 : ((r ∘ Equiv.swap z x) ∘ Equiv.swap x y) y = 0 := by
    rw [Function.comp_apply,Equiv.swap_apply_right,hx0]
  rw [← three_swaps r hxy hx hy]
  exact (h r hr z x hz0).trans ((h _ h₁ x y hx0).trans (h _ h₂ y z hy0))

theorem stable {m k : ℕ} (L : (Fin m → Fin 5) → Fin 4)
    (h : ∀ r, Level k r → ∀ x y : Fin m, r x = 0 → L r = L (r ∘ Equiv.swap x y))
    (r : Fin m → Fin 5) (hr : Level k r) (σ : Equiv.Perm (Fin m)) :
    L r = L (r ∘ σ) := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => rfl
  | mul_swap σ x y hxy ih =>
    exact ih.trans (swap_preserves L h (r ∘ σ) (level_perm r hr σ) x y hxy)

end EfFlip

namespace EfFlip
open Finset

theorem init {m k : ℕ} (h : m = 4*k+1) :
    ∃ r : Fin m → Fin 5, Level k r ∧
      ∃ σ : Equiv.Perm (Fin m), ∀ i : Fin 4, pile (r ∘ σ) i.succ = pile r (i+1).succ := by
  let e : Fin m ≃ Option (Fin 4 × Fin k) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
      exact h)
  let lab : Option (Fin 4 × Fin k) → Fin 5
    | none => 0
    | some z => z.1.succ
  let r := lab ∘ e
  refine ⟨r,⟨?_,?_⟩,?_⟩
  · have he : pile r 0 = {e.symm none} := by
      ext g
      simp only [pile,mem_filter,mem_univ,true_and,mem_singleton,r,Function.comp_apply]
      rw [e.eq_symm_apply]
      cases e g <;> simp [lab]
    rw [he,card_singleton]
  · intro i
    calc
      (pile r i.succ).card = (univ : Finset (Fin k)).card := by
        symm
        refine card_bij (fun j _ => e.symm (some (i,j))) ?_ ?_ ?_
        · intro j _
          simp [pile,r,lab]
        · intro j _ l _ he
          have eq := e.symm.injective he
          exact congrArg Prod.snd (Option.some.inj eq)
        · intro g hg
          have hv : lab (e g) = i.succ := (mem_filter.mp hg).2
          cases he : e g with
          | none =>
            rw [he] at hv
            exact (Fin.succ_ne_zero i hv.symm).elim
          | some z =>
            rw [he] at hv
            have hz : z.1 = i := Fin.succ_injective _ hv
            refine ⟨z.2,mem_univ _,e.symm_apply_eq.mpr ?_⟩
            rw [he,← hz]
      _ = k := by simp
  · let rot := Equiv.prodCongr (Equiv.subRight (1 : Fin 4)) (Equiv.refl (Fin k))
    let σ := (e.trans (Equiv.optionCongr rot)).trans e.symm
    refine ⟨σ,?_⟩
    intro i
    ext g
    simp only [pile,mem_filter,mem_univ,true_and,r,Function.comp_apply,σ,Equiv.trans_apply,
      Equiv.apply_symm_apply]
    cases e g with
    | none =>
      change (0 : Fin 5) = i.succ ↔ (0 : Fin 5) = (i+1).succ
      exact iff_of_false (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero (i+1)).symm
    | some z =>
      change (z.1 - 1).succ = i.succ ↔ z.1.succ = (i+1).succ
      rw [Fin.succ_inj,Fin.succ_inj,sub_eq_iff_eq_add]

end EfFlip

namespace EfFlip
open EfBalanced Finset
variable {m k : ℕ}

def EvenSlots (k : ℕ) (B : Slots m) :=
  ∃ p : Fin 4, (B p).card = k+1 ∧ ∀ q, q ≠ p → (B q).card = k

def Robust (k : ℕ) (v : Values m) :=
  ∃ B : Slots m, Split B ∧ EvenSlots k B ∧ Ready v B

def put (r : Fin m → Fin 5) (p : Fin 4) : Slots m :=
  fun i => univ.filter (fun g => r g = i.succ ∨ r g = 0 ∧ i = p)

lemma put_split (r : Fin m → Fin 5) (p : Fin 4) : Split (put r p) := by
  intro g
  cases hr : r g using Fin.cases with
  | zero =>
    refine ⟨p,by simp [put,hr],fun q hq => ?_⟩
    simpa [put,hr,(Fin.succ_ne_zero q).symm] using hq
  | succ i =>
    refine ⟨i,by simp [put,hr],fun q hq => ?_⟩
    exact (Fin.succ_injective _ (((mem_filter.mp hq).2.resolve_right
      (fun h => Fin.succ_ne_zero i (hr.symm.trans h.1))).symm.trans hr))

lemma put_even {r : Fin m → Fin 5} (hr : Level k r) (p : Fin 4) : EvenSlots k (put r p) := by
  have eq : put r p p = pile r p.succ ∪ pile r 0 := by
    ext g
    simp [put,pile]
  have dis : Disjoint (pile r p.succ) (pile r 0) := by
    refine disjoint_left.mpr (fun g h1 h2 => ?_)
    exact Fin.succ_ne_zero _ ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  refine ⟨p,by rw [eq,card_union_of_disjoint dis,hr.2,hr.1],fun q hq => ?_⟩
  simpa [put,pile,hq] using hr.2 q

lemma put_swap (r : Fin m → Fin 5) (x y : Fin m) (hx : r x = 0) (p : Fin 4) (hy : r y = p.succ) :
    put r p = put (r ∘ Equiv.swap x y) p := by
  funext i
  ext g
  by_cases h : g = x
  · subst g
    simp [put,hx,hy,eq_comm]
  by_cases h' : g = y
  · subst g
    simp [put,hx,hy,eq_comm]
  simp [put,Equiv.swap_apply_of_ne_of_ne h h']

def Top (v : Finset (Fin m) → ℝ) (r : Fin m → Fin 5) (i : Fin 4) :=
  ∀ j : Fin 4, v (pile r j.succ) ≤ v (pile r i.succ)

def Fits (v : Finset (Fin m) → ℝ) (B : Slots m) (i : Fin 4) :=
  ∀ j, Accept v (B i) (B j)

lemma top_fits {v : Finset (Fin m) → ℝ} {r : Fin m → Fin 5} {i : Fin 4}
    (hr : Level k r) (hi : Top v r i) (p : Fin 4) : Fits v (put r p) i := by
  obtain ⟨x,hx⟩ := card_eq_one.mp hr.1
  have h0 (g : Fin m) : r g = 0 ↔ g = x := by
    have : g ∈ pile r 0 ↔ g ∈ ({x} : Finset (Fin m)) := by rw [hx]
    simpa [pile] using this
  have he (j : Fin 4) : (put r p j).erase x = pile r j.succ := by
    ext g
    have hne : r g = j.succ → g ≠ x :=
      fun h e => Fin.succ_ne_zero _ (h.symm.trans ((h0 g).mpr e))
    simp only [mem_erase,put,pile,mem_filter,mem_univ,true_and,h0]
    tauto
  intro j
  have h : v ((put r p j).erase x) ≤ v ((put r p i).erase x) := by
    rw [he,he]; exact hi j
  by_cases hmem : x ∈ put r p i ∪ put r p j
  · exact Or.inr ⟨x,hmem,h⟩
  rw [mem_union,not_or] at hmem
  rw [erase_eq_of_notMem hmem.1,erase_eq_of_notMem hmem.2] at h
  exact Or.inl h

theorem two_choices (hm : m = 4*k+1) (v : Finset (Fin m) → ℝ) :
    ∃ B : Slots m, Split B ∧ EvenSlots k B ∧
      ∃ i j : Fin 4, i ≠ j ∧ Fits v B i ∧ Fits v B j := by
  by_contra hn
  have uniq (r : Fin m → Fin 5) (hr : Level k r) (p : Fin 4) (i j : Fin 4)
      (hi : Fits v (put r p) i) (hj : Fits v (put r p) j) : i = j := by
    by_contra e
    exact hn ⟨_,put_split r p,put_even hr p,i,j,e,hi,hj⟩
  have top (r : Fin m → Fin 5) : ∃ i, Top v r i := by
    obtain ⟨i,_,hi⟩ := exists_max_image (univ : Finset (Fin 4)) (fun i => v (pile r i.succ))
      ⟨0,mem_univ _⟩
    exact ⟨i,fun j => hi j (mem_univ _)⟩
  choose L hL using top
  have move (r : Fin m → Fin 5) (hr : Level k r) (x y : Fin m) (hx : r x = 0) :
      L r = L (r ∘ Equiv.swap x y) := by
    cases hy : r y using Fin.cases with
    | zero =>
      have he : x = y := by
        obtain ⟨g,hg⟩ := card_eq_one.mp hr.1
        have hxy (u) (hu : r u = 0) : u = g :=
          mem_singleton.mp (hg ▸ (show u ∈ pile r 0 from mem_filter.mpr ⟨mem_univ _,hu⟩))
        exact (hxy x hx).trans (hxy y hy).symm
      simp [he]
    | succ p =>
      apply uniq r hr p _ _ (top_fits hr (hL r) p)
      rw [put_swap r x y hx p hy]
      exact top_fits (level_perm r hr _) (hL _) p
  obtain ⟨r,hr,σ,he⟩ := init hm
  have same := stable L move r hr σ
  have moved : Top v r (L r + 1) := by
    intro j
    have h := hL (r ∘ σ) (j - 1)
    rw [he,he,sub_add_cancel,← same] at h
    exact h
  have h := uniq r hr 0 _ _ (top_fits hr (hL r) 0) (top_fits hr moved 0)
  exact (show ∀ i : Fin 4, i ≠ i+1 by decide) _ h

lemma flat_fits {w : Finset (Fin m) → ℝ} {u : ℝ} (h : ∀ D : Finset (Fin m), D.card = k → w D = u)
    {B : Slots m} (hb : Split B) (he : EvenSlots k B) (i : Fin 4) : Fits w B i := by
  obtain ⟨p,hp,hq⟩ := he
  have hall (q) : Layer k (B q) := by
    by_cases e : q = p
    · exact Or.inr (e.symm ▸ hp)
    exact Or.inl (hq q e)
  intro j
  by_cases e : i = j
  · rw [e]; exact Or.inl le_rfl
  by_contra hn
  have ht : Flat k (fun _ => w) (fun _ => u) := fun _ => h
  obtain ⟨a,b,_⟩ := flat_test ht 0 _ _ (disj hb e) (hall i) (hall j) hn
  by_cases hi : i = p
  · have := hq j (fun hj => e (hi.trans hj.symm))
    omega
  have := hq i hi
  omega

theorem flexible (hm : m = 4*k+1) (v : Values m)
    (hv : ∀ i : Fin 3, i ≠ 0 → ∃ u : ℝ, ∀ D : Finset (Fin m), D.card = k → v i D = u) :
    Robust k v := by
  obtain ⟨B,hb,he,x,y,hxy,hx,hy⟩ := two_choices hm (v 0)
  refine ⟨B,hb,he,fun s => ?_⟩
  obtain ⟨p,hp,hf⟩ : ∃ p, p ≠ s ∧ Fits (v 0) B p := by
    by_cases e : x = s
    · exact ⟨y,fun h => hxy (e.trans h.symm),hy⟩
    exact ⟨x,e,hx⟩
  let a (i : Fin 3) := Equiv.swap p ((Equiv.swap 0 s) 1) ((Equiv.swap 0 s) i.succ)
  refine ⟨a,fun _ _ h => Fin.succ_injective _ ((Equiv.swap 0 s).injective
    ((Equiv.swap p ((Equiv.swap 0 s) 1)).injective h)),?_,?_⟩
  · intro i
    have hs : s ≠ Equiv.swap 0 s (1 : Fin 4) := by
      intro eq
      have hh := (Equiv.swap 0 s).injective ((Equiv.swap_apply_left 0 s).trans eq)
      exact (by decide : (0 : Fin 4) ≠ 1) hh
    have fix := Equiv.swap_apply_of_ne_of_ne hp.symm hs
    intro eq
    have h := (Equiv.swap p ((Equiv.swap 0 s) 1)).injective (eq.trans fix.symm)
    exact Fin.succ_ne_zero i ((Equiv.swap 0 s).injective (h.trans (Equiv.swap_apply_left 0 s).symm))
  intro i
  by_cases h : i = 0
  · subst i
    have ha : a 0 = p := Equiv.swap_apply_right _ _
    rw [ha]
    exact hf
  obtain ⟨u,hu⟩ := hv i h
  exact flat_fits hu hb he _
end EfFlip

open EfBalanced EfFlip in
theorem ef1_four_swap_reserve {m k : ℕ} (hm : m = 4*k+1)
    (v : Fin 3 → Finset (Fin m) → ℝ)
    (hv : ∀ i : Fin 3, i ≠ 0 → ∃ u : ℝ, ∀ D : Finset (Fin m), D.card = k → v i D = u) :
    ∃ B : Fin 4 → Finset (Fin m), (∀ g : Fin m, ∃! p, g ∈ B p) ∧
      (∃ p, (B p).card = k+1 ∧ ∀ q, q ≠ p → (B q).card = k) ∧
      ∀ s : Fin 4, ∃ a : Fin 3 → Fin 4, Function.Injective a ∧ (∀ i, a i ≠ s) ∧
      ∀ i p, v i (B p) ≤ v i (B (a i)) ∨
        ∃ g ∈ B (a i) ∪ B p, v i ((B p).erase g) ≤ v i ((B (a i)).erase g) := by
  exact flexible hm v hv
