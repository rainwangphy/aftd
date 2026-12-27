import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BinaryMarginalsEf1UnitSubsidies
import AFTD.Kb.GameTheoryEconomics.PartialEfxEnvyFreeableFewLeftovers
import AFTD.Kb.GameTheoryEconomics.AllocationIsEf1
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.HasBinaryMarginals
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# binary_marginals_one_arbitrary_ef1_unit_subsidies

Topic: fair_division   Node: 04cb1b08b5d8

Provenance: original. Related work: OP-4563, IN-2942. Extends binary_marginals_ef1_unit_subsidies by allowing one agent any normalized monotone valuation. Related to arXiv:2201.07419 Section 5 and Appendix C on dichotomous marginal gains, arXiv:2610.14994 Sections 2 and 5, and arXiv:2612.40813 on subsidies.

For every positive natural number n of agents and natural number m of goods, fix any agent z. All n agents have real valuations on subsets of the m goods, monotone and zero on the empty set. Every agent other than z has marginal gain zero or one whenever one good is added. Then there is a complete allocation A that is envy-free up to one good before subsidies, together with a payment p_i equal to zero or one for each agent i, such that every i values every bundle A_j plus its recipient's payment p_j at most as much as A_i plus p_i. Moreover, from every nonempty bundle A_j one can remove a single good g depending only on j such that every agent i values the remaining bundle A_j minus g, plus one, at most as much as A_i plus p_i.
-/

set_option maxHeartbeats 2000000
namespace WideBuyer
open Finset BinaryMarket
variable {n m : ℕ} {v : BinaryMarket.Profile n m} {B : Menu n m} {u : Fin n → ℝ} {z : Fin n}

def Input (v : BinaryMarket.Profile n m) (z : Fin n) : Prop :=
  (∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i)) ∧ ∀ i, i ≠ z → has_binary_marginals (v i)

def Ready (v : BinaryMarket.Profile n m) (B : Menu n m) (u : Fin n → ℝ) (z : Fin n) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → (∀ j ∈ S, v j (B j) - u j ≠ 0) →
    (∀ j ∈ S, ∀ i, i ≠ z → u i < v i (B j) → i ∈ S) →
    z ∉ S ∧ ∃ j ∈ S, u z < v z (B j)

lemma bidEq (hv : Input v z) (ok : Legal v B u) (i) (hi : i ≠ z)
    (S : Finset (Fin m)) (lt : u i < v i S) (le : v i S - u i ≤ 1) :
    v i S - u i = 1 := by
  let w : BinaryMarket.Profile n m := fun _ => v i
  have h : ∀ k, w k ∅ = 0 ∧ has_binary_marginals (w k) := fun _ => ⟨(hv.1 i).1,hv.2 i hi⟩
  obtain ⟨a,e⟩ := integral h i S
  obtain ⟨d,f⟩ := integral h i (B i)
  change v i S = _ at e
  change v i (B i) = _ at f
  have step (x y : ℤ) (p : (x : ℝ) < y) : (x : ℝ) + 1 ≤ y := by
    have l : x < y := by exact_mod_cast p
    exact_mod_cast (show x + 1 ≤ y by omega)
  rcases ok.bit i with ha|ha
  · linarith only [step d a (by linarith only [lt,ha,e,f]),ha,e,f,le]
  · have t := step (d-1) a (by push_cast; linarith only [lt,ha,e,f])
    push_cast at t
    linarith only [t,ha,e,f,le]

lemma prepare (init : ∃ u, Legal v B u) (z : Fin n) :
    ∃ u, Legal v B u ∧ Ready v B u z := by
  classical
  let zeros := fun u : Fin n → ℝ => univ.filter fun j => v j (B j) - u j = 0
  let F := univ.filter fun S : Finset (Fin n) => ∃ u, Legal v B u ∧ zeros u = S
  have mem (u) (legal : Legal v B u) : zeros u ∈ F :=
    mem_filter.mpr ⟨mem_univ _,u,legal,rfl⟩
  obtain ⟨w,hw⟩ := init
  obtain ⟨Z,hZ,high⟩ := exists_max_image F card ⟨_,mem w hw⟩
  obtain ⟨u,ok,rfl⟩ := (mem_filter.mp hZ).2
  refine ⟨u,ok,?_⟩
  intro S non pos cl
  by_contra no
  let y := fun i => if i ∈ S then u i + 1 else u i
  have inc (i) : u i ≤ y i := by unfold y; split <;> linarith
  have one (j) (js : j ∈ S) : v j (B j) - u j = 1 :=
    (ok.bit j).resolve_left (pos j js)
  have zero (j) (js : j ∈ S) : v j (B j) - y j = 0 := by
    rw [show y j = u j + 1 from if_pos js]
    linarith only [one j js]
  have next : Legal v B y := by
    constructor
    · intro j
      by_cases e : j ∈ S
      · exact Or.inl (zero j e)
      simpa only [y,if_neg e] using ok.bit j
    · intro i j
      by_cases hj : j ∈ S
      · rw [zero j hj]
        by_cases hi : i ∈ S
        · rw [show y i = u i + 1 from if_pos hi]
          linarith only [ok.clears i j,one j hj]
        rw [show y i = u i from if_neg hi]
        by_cases iz : i = z
        · subst i
          exact sub_nonpos.mpr (le_of_not_gt fun g => no ⟨hi,j,hj,g⟩)
        exact sub_nonpos.mpr (le_of_not_gt fun g => hi (cl j hj i iz g))
      rw [show y j = u j from if_neg hj]
      linarith only [ok.clears i j,inc i]
    · intro j hj
      obtain ⟨g,hg,low⟩ := ok.hide j hj
      exact ⟨g,hg,fun i => (low i).trans (inc i)⟩
  have strict : zeros u ⊂ zeros y := by
    constructor
    · intro j hj
      have e := (mem_filter.mp hj).2
      have js : j ∉ S := fun a => pos j a e
      exact mem_filter.mpr ⟨mem_univ _,by simpa only [y,if_neg js] using e⟩
    · intro back
      obtain ⟨j,hj⟩ := non
      exact pos j hj (mem_filter.mp (back (mem_filter.mpr ⟨mem_univ _,zero j hj⟩))).2
  exact (card_lt_card strict).not_ge (high _ (mem y next))

lemma close {n : ℕ} (z : Fin n) (E : Fin n → Fin n → Prop) :
    ∃ S : Finset (Fin n), z ∈ S ∧ (∀ j ∈ S, ∀ i, E j i → i ∈ S) ∧
      (∀ P : Fin n → Prop, P z → (∀ j, P j → ∀ i, E j i → P i) → ∀ j ∈ S, P j) ∧
      ∀ j ∈ S, ∃ τ : Equiv.Perm (Fin n), τ j = z ∧ (∀ i, i ∉ S → τ i = i) ∧
        ∀ i, τ i ≠ z → τ i ≠ i → E i (τ i) := by
  classical
  let good (S : Finset (Fin n)) : Prop :=
    z ∈ S ∧
    (∀ P : Fin n → Prop, P z → (∀ j, P j → ∀ i, E j i → P i) → ∀ j ∈ S, P j) ∧
    ∀ j ∈ S, ∃ τ : Equiv.Perm (Fin n), τ j = z ∧ (∀ i, i ∉ S → τ i = i) ∧
      ∀ i, τ i ≠ z → τ i ≠ i → E i (τ i)
  let F := (univ : Finset (Finset (Fin n))).filter good
  have seed : good {z} := by
    refine ⟨mem_singleton_self _, ?_, ?_⟩
    · intro P p _ j hj
      exact (mem_singleton.mp hj).symm ▸ p
    · intro j hj
      refine ⟨Equiv.refl _, mem_singleton.mp hj, fun _ _ => rfl, ?_⟩
      exact fun _ _ ne => (ne rfl).elim
  obtain ⟨S, hs, top⟩ := exists_max_image F Finset.card
    ⟨{z}, mem_filter.mpr ⟨mem_univ _, seed⟩⟩
  obtain ⟨hz, least, path⟩ := (mem_filter.mp hs).2
  refine ⟨S, hz, ?_, least, path⟩
  intro j hj k edge
  by_contra hk
  obtain ⟨τ, endj, fixed, step⟩ := path j hj
  let σ : Equiv.Perm (Fin n) := (Equiv.swap j k).trans τ
  have endk : σ k = z := by
    change τ (Equiv.swap j k k) = z
    rw [Equiv.swap_apply_right, endj]
  have nextj : σ j = k := by
    change τ (Equiv.swap j k j) = k
    rw [Equiv.swap_apply_left, fixed k hk]
  have same (i) (ij : i ≠ j) (ik : i ≠ k) : σ i = τ i :=
    congrArg τ (Equiv.swap_apply_of_ne_of_ne ij ik)
  have larger : good (insert k S) := by
    refine ⟨mem_insert_of_mem hz, ?_, ?_⟩
    · intro P p move i hi
      rcases mem_insert.mp hi with rfl | h
      · exact move j (least P p move j hj) _ edge
      exact least P p move i h
    · intro t ht
      rcases mem_insert.mp ht with eq | h
      · subst t
        refine ⟨σ, endk, ?_, ?_⟩
        · intro i hi
          have outside : i ∉ S := fun h => hi (mem_insert_of_mem h)
          have ij : i ≠ j := fun e => outside (e.symm ▸ hj)
          have ik : i ≠ k := fun e => hi (mem_insert.mpr (.inl e))
          exact (same i ij ik).trans (fixed i outside)
        · intro i nz ne
          by_cases ij : i = j
          · subst i
            rw [nextj]
            exact edge
          have ik : i ≠ k := fun e => nz (e.symm ▸ endk)
          rw [same i ij ik] at nz ne ⊢
          exact step i nz ne
      obtain ⟨ρ, endt, fixes, walk⟩ := path t h
      exact ⟨ρ, endt, fun i hi => fixes i (fun h => hi (mem_insert_of_mem h)), walk⟩
  have bound := top (insert k S) (mem_filter.mpr ⟨mem_univ _, larger⟩)
  rw [card_insert_of_notMem hk] at bound
  exact (Nat.not_succ_le_self _) bound

lemma region {n : ℕ} (z : Fin n) (Z : Fin n → Prop) (E : Fin n → Fin n → Prop)
    (esc : ∀ S : Finset (Fin n), S.Nonempty → (∀ j ∈ S, ¬ Z j) →
      (∀ j ∈ S, ∀ i, i ≠ z → E j i → i ∈ S) → z ∉ S) :
    ∃ (P : Fin n → Prop) (r : Fin n → ℕ), ¬ P z ∧ (∀ j, P j → ¬ Z j) ∧
      (∀ j, P j → ∀ i, i ≠ z → E j i → P i) ∧
      ∀ j, ¬ P j → ¬ Z j → ∃ i, ¬ P i ∧ i ≠ z ∧ E j i ∧ r i < r j := by
  classical
  let P (j : Fin n) := ∃ S : Finset (Fin n), j ∈ S ∧ (∀ a ∈ S, ¬ Z a) ∧
    ∀ a ∈ S, ∀ i, i ≠ z → E a i → i ∈ S
  have outside : ¬ P z := by
    rintro ⟨S, hz, hZ, hc⟩
    exact esc S ⟨z, hz⟩ hZ hc hz
  have pos (j : Fin n) (hj : P j) : ¬ Z j := by
    obtain ⟨S, h, hZ, _⟩ := hj
    exact hZ j h
  have closed (j : Fin n) (hj : P j) (i : Fin n) (iz : i ≠ z) (e : E j i) : P i := by
    obtain ⟨S, h, hZ, hc⟩ := hj
    exact ⟨S, hc j h i iz e, hZ, hc⟩
  have leave (S : Finset (Fin n)) (ne : S.Nonempty)
      (avoid : ∀ j ∈ S, ¬ (Z j ∨ P j)) :
      ∃ j ∈ S, ∃ i, i ∉ S ∧ (¬ P i ∧ i ≠ z ∧ E j i) := by
    by_contra stuck
    let U := Finset.univ.filter fun i => i ∈ S ∨ P i
    have mem (i : Fin n) : i ∈ U ↔ i ∈ S ∨ P i := by simp [U]
    obtain ⟨a, ha⟩ := ne
    apply avoid a ha
    refine Or.inr ⟨U, (mem a).mpr (Or.inl ha), ?_, ?_⟩
    · intro j hj
      rcases (mem j).mp hj with h | h
      · exact fun hz => avoid j h (Or.inl hz)
      · exact pos j h
    · intro j hj i iz e
      apply (mem i).mpr
      rcases (mem j).mp hj with h | h
      · by_cases hi : i ∈ S
        · exact Or.inl hi
        · exact Or.inr (by
            by_contra hp
            exact stuck ⟨j, h, i, hi, hp, iz, e⟩)
      · exact Or.inr (closed j h i iz e)
  obtain ⟨r, hr⟩ := Charity.rank (fun j => Z j ∨ P j)
    (fun j i => ¬ P i ∧ i ≠ z ∧ E j i) leave
  refine ⟨P, r, outside, pos, closed, ?_⟩
  intro j hp hz
  obtain ⟨i, ⟨hi, iz, e⟩, lt⟩ := hr j (fun h => h.elim hz hp)
  exact ⟨i, hi, iz, e, lt⟩

def Clear (v : BinaryMarket.Profile n m) (u : Fin n → ℝ) (S : Finset (Fin m)) (j : Fin n) :=
  Bit (v j S - u j) ∧ ∀ i, v i S - u i ≤ v j S - u j

def Hidden (v : BinaryMarket.Profile n m) (u : Fin n → ℝ) (S : Finset (Fin m)) :=
  S.Nonempty → ∃ g ∈ S, ∀ i, v i (S.erase g) ≤ u i

def Alt (v : BinaryMarket.Profile n m) (u : Fin n → ℝ) (z : Fin n) (P : Fin n → Prop)
    (S : Finset (Fin m)) :=
  u z + 1 ≤ v z S ∨ ((∀ i, i ≠ z → u i < v i S → P i) ∧
    (u z ≤ v z S ∨ ∃ i, i ≠ z ∧ u i < v i S))

lemma bound (ok : Legal v B u) (i j) : v i (B j) - u i ≤ 1 := by
  apply (ok.clears i j).trans
  rcases ok.bit j with h|h <;> linarith

lemma offer (hv : Input v z) (ok : Legal v B u) (P : Fin n → Prop) (out : ¬ P z)
    (j : Fin n) (hj : v j (B j) - u j = 0) (nj : ¬ P j) (g : Fin m) (free : g ∉ B j) :
    ∃ a, ¬ P a ∧ (a ≠ z → v a (B j) - u a = 0 ∧ Clear v u (insert g (B j)) a) ∧
      (a = z → Alt v u z P (insert g (B j))) := by
  classical
  let S := insert g (B j)
  have low (i) : v i (B j) - u i ≤ 0 := (ok.clears i j).trans hj.le
  by_cases big : u z + 1 ≤ v z S
  · exact ⟨z,out,fun ne => (ne rfl).elim,fun _ => Or.inl big⟩
  have le (i) : v i S - u i ≤ 1 := by
    by_cases h : i = z
    · subst i; linarith
    unfold S
    rcases hv.2 i h (B j) g free with e|e <;> linarith only [low i,e]
  by_cases good : ∃ i, i ≠ z ∧ ¬ P i ∧ u i < v i S
  · obtain ⟨i,iz,ni,win⟩ := good
    have h := bidEq hv ok i iz S win (le i)
    have prev : v i (B j) - u i = 0 := by
      unfold S at h
      rcases hv.2 i iz (B j) g free with e|e <;> linarith only [h,e,low i]
    exact ⟨i,ni,fun _ => ⟨prev,Or.inr h,fun k => (le k).trans h.ge⟩,fun e => (iz e).elim⟩
  have allP (i) (iz : i ≠ z) (w : u i < v i S) : P i :=
    Classical.byContradiction fun p => good ⟨i,iz,p,w⟩
  by_cases opt : u z ≤ v z S ∨ ∃ i, i ≠ z ∧ u i < v i S
  · exact ⟨z,out,fun ne => (ne rfl).elim,fun _ => Or.inr ⟨allP,opt⟩⟩
  have upper (i) : v i S ≤ u i := by
    by_contra! h
    by_cases e : i = z
    · subst i; exact opt (Or.inl h.le)
    exact opt (Or.inr ⟨i,e,h⟩)
  have eq : v j S - u j = 0 := by
    have mo : v j (B j) ≤ v j S := (hv.1 j).2.2 _ _ (subset_insert _ _)
    linarith only [upper j,mo,hj]
  refine ⟨j,nj,fun _ => ⟨hj,Or.inl eq,fun i => (sub_nonpos.mpr (upper i)).trans eq.ge⟩,?_⟩
  intro e
  subst j
  exact (opt (Or.inl (sub_eq_zero.mp eq).ge)).elim

lemma chooseInsert (hn : 0 < n) (hv : Input v z) (ok : Legal v B u)
    {P : Fin n → Prop} (out : ¬ P z) (pos : ∀ i, P i → v i (B i) - u i ≠ 0)
    (r : Fin n → ℕ)
    (desc : ∀ j, ¬ P j → v j (B j) - u j ≠ 0 → ∃ i, ¬ P i ∧ i ≠ z ∧
      u i < v i (B j) ∧ r i < r j)
    (g : Fin m) (free : ∀ j, g ∉ B j) :
    ∃ (b : Fin n) (π : Equiv.Perm (Fin n)), v b (B b) - u b = 0 ∧
      (∀ j, P j → π j = j) ∧
      (∀ j, j ≠ b → v (π j) (B j) - u (π j) = v j (B j) - u j) ∧
      (π b ≠ z → Clear v u (insert g (B b)) (π b)) ∧
      (π b = z → Alt v u z P (insert g (B b))) := by
  classical
  let Z := fun j => v j (B j) - u j = 0
  let R := fun j => if P j then r z + 1 else r j
  have arr (j) : ∃ a, ¬ P a ∧ (¬ Z j → R a < R j) ∧
      (¬ P j → ¬ Z j → a ≠ z ∧ v a (B j) - u a = v j (B j) - u j) ∧
      (Z j → (a ≠ z → v a (B j) - u a = 0 ∧ Clear v u (insert g (B j)) a) ∧
        (a = z → Alt v u z P (insert g (B j)))) := by
    by_cases h : Z j
    · obtain ⟨a,x,y⟩ := offer hv ok P out j h (fun p => pos j p h) g (free j)
      exact ⟨a,x,fun w => (w h).elim,fun _ w => (w h).elim,fun _ => y⟩
    by_cases p : P j
    · exact ⟨z,out,fun _ => by simp [R,out,p],fun np => (np p).elim,fun w => (h w).elim⟩
    obtain ⟨i,ip,iz,win,lt⟩ := desc j p h
    exact ⟨i,ip,fun _ => by simpa only [R,if_neg ip,if_neg p] using lt,
      fun _ _ => ⟨iz,(bidEq hv ok i iz _ win (bound ok i j)).trans
        ((ok.bit j).resolve_left h).symm⟩, fun w => (h w).elim⟩
  choose f fp lo act zero using arr
  obtain ⟨s,π,⟨w,ws,wz⟩,yes,no⟩ := Charity.rotate hn Z R f lo
  have back (j) (h : j ∈ s) : π.symm j ∈ s := by
    by_contra e
    have t := no _ e
    rw [π.apply_symm_apply] at t
    exact e (t ▸ h)
  have pub (j) (h : j ∈ s) : ¬ P j := by
    have a := yes _ (back j h)
    rw [π.apply_symm_apply] at a
    rw [a]
    exact fp _
  have pick : ∃ b ∈ s, Z b ∧ ∀ j ∈ s, j ≠ b → π j ≠ z := by
    by_cases e : z ∈ s
    · refine ⟨π.symm z,back z e,?_,fun j _ ne h => ne (π.eq_symm_apply.mpr h)⟩
      by_contra h
      exact (act _ (pub _ (back z e)) h).1 ((yes _ (back z e)).symm.trans (π.apply_symm_apply _))
    exact ⟨w,ws,wz,fun j h _ a => e ((π.injective (a.trans (no _ e).symm)) ▸ h)⟩
  obtain ⟨b,bs,bz,other⟩ := pick
  refine ⟨b,π,bz,fun j p => no _ (fun h => pub j h p),?_,?_,?_⟩
  · intro j ne
    by_cases js : j ∈ s
    · have nz : f j ≠ z := (yes j js) ▸ other j js ne
      rw [yes j js]
      by_cases e : Z j
      · exact ((zero j e).1 nz).1.trans (Eq.symm e)
      exact (act j (pub j js) e).2
    rw [no j js]
  · rw [yes b bs]
    exact fun ne => ((zero b bz).1 ne).2
  · rw [yes b bs]
    exact (zero b bz).2

lemma fromClear (E : Menu n m) (v : BinaryMarket.Profile n m) (u : Fin n → ℝ)
    (pr : ∀ i, Clear v u (E i) i) (hid : ∀ i, Hidden v u (E i)) : Legal v E u :=
  ⟨fun i => (pr i).1,fun i j => (pr j).2 i,hid⟩

lemma repair (hv : Input v z) (ok : Legal v B u) (rd : Ready v B u z)
    {P : Fin n → Prop} (out : ¬ P z) (pos : ∀ i, P i → v i (B i) - u i ≠ 0)
    (closed : ∀ j, P j → ∀ i, i ≠ z → u i < v i (B j) → P i)
    (E : Menu n m) (hold : ∀ j, P j → E j = B j)
    (pr : ∀ j, j ≠ z → Clear v u (E j) j)
    (hid : ∀ j, Hidden v u (E j))
    (base : ∀ i, i ≠ z → v i (E z) - u i ≤ 1) (alt : Alt v u z P (E z)) :
    ∃ (τ : Equiv.Perm (Fin n)) (C : Menu n m), (∀ j, C (τ j) = E j) ∧ ∃ y, Legal v C y := by
  classical
  rcases alt with big|⟨inside,room⟩
  · let y := Function.update u z (v z (E z) - 1)
    have yz : v z (E z) - y z = 1 := by simp [y]
    have same (j) (ne : j ≠ z) : y j = u j := Function.update_of_ne ne _ _
    have inc (i) : u i ≤ y i := by
      by_cases e : i = z
      · subst i; linarith only [yz,big]
      exact (same i e).ge
    refine ⟨Equiv.refl _,E,fun _ => rfl,y,fromClear E v y ?_ ?_⟩
    · intro j
      by_cases e : j = z
      · subst j
        refine ⟨Or.inr yz,fun i => ?_⟩
        by_cases iz : i = z
        · subst i; exact le_rfl
        linarith only [base i iz,yz,inc i]
      unfold Clear
      rw [same j e]
      exact ⟨(pr j e).1,fun i => (sub_le_sub_left (inc i) _).trans ((pr j e).2 i)⟩
    intro j h
    obtain ⟨g,mem,x⟩ := hid j h
    exact ⟨g,mem,fun i => (x i).trans (inc i)⟩
  let R := fun j i => i ≠ z ∧ u i < v i (E j)
  obtain ⟨S,zs,cl,least,route⟩ := close z R
  have scope (j) (hj : j ∈ S) (ne : j ≠ z) : P j := by
    have h : ∀ i ∈ S, i = z ∨ P i := by
      apply least (fun i => i = z ∨ P i) (Or.inl rfl)
      rintro a (rfl|ap) i ⟨iz,win⟩
      · exact Or.inr (inside i iz win)
      · rw [hold a ap] at win
        exact Or.inr (closed a ap i iz win)
    exact (h j hj).resolve_left ne
  have high (j) (hj : j ∈ S) (ne : j ≠ z) : v j (E j) - u j = 1 := by
    rw [hold j (scope j hj ne)]
    exact (ok.bit j).resolve_left (pos j (scope j hj ne))
  have cap (i) (iz : i ≠ z) (j) (hj : j ∈ S) : v i (E j) - u i ≤ 1 := by
    by_cases e : j = z
    · exact e.symm ▸ base i iz
    rw [hold j (scope j hj e)]
    exact bound ok i j
  obtain ⟨a,as',fav⟩ := exists_max_image S (fun j => v z (E j)) ⟨z,zs⟩
  have bigger : u z ≤ v z (E a) := by
    rcases room with good|⟨i,iz,win⟩
    · exact good.trans (fav z zs)
    have ne : (S.erase z).Nonempty := ⟨i,mem_erase.mpr ⟨iz,cl _ zs _ ⟨iz,win⟩⟩⟩
    have pp (j) (hj : j ∈ S.erase z) : P j :=
      scope j (mem_erase.mp hj).2 (mem_erase.mp hj).1
    obtain ⟨_,j,hj,lt⟩ := rd (S.erase z) ne (fun j h => pos j (pp j h))
      (fun j h k kz g => mem_erase.mpr ⟨kz,cl _ (mem_erase.mp h).2 k
        ⟨kz,by rw [hold _ (pp j h)]; exact g⟩⟩)
    rw [← hold _ (pp _ hj)] at lt
    exact lt.le.trans (fav _ (mem_erase.mp hj).2)
  obtain ⟨τ,ta,fix,ar⟩ := route _ as'
  let y := fun i => if i = z then v z (E a) else if i ∈ S then u i + 1 else u i
  let C := fun i => E (τ.symm i)
  have cp (j) : C (τ j) = E j := by simp [C]
  have inc (i) : u i ≤ y i := by
    by_cases e : i = z
    · subst i; simpa only [y,if_true] using bigger
    simp only [y,if_neg e]; split <;> linarith
  have remains (j) (js : j ∈ S) : τ j ∈ S := by
    by_contra h
    exact h ((τ.injective (fix _ h)).symm ▸ js)
  have eq (j) (js : j ∈ S) : v (τ j) (E j) - y (τ j) = 0 := by
    by_cases iz : τ j = z
    · have ja := τ.injective (iz.trans ta.symm)
      subst j; simp [ta,y]
    have hit : u (τ j) < v (τ j) (E j) := by
      by_cases self : τ j = j
      · rw [self] at iz ⊢
        linarith only [high j js iz]
      exact (ar j iz self).2
    rw [show y (τ j) = u (τ j) + 1 from by simp [y,iz,remains j js]]
    linarith only [bidEq hv ok _ iz _ hit (cap _ iz j js)]
  refine ⟨τ,C,cp,y,fromClear C v y ?_ ?_⟩
  · intro k
    obtain ⟨j,rfl⟩ := τ.surjective k
    rw [cp]
    by_cases js : j ∈ S
    · refine ⟨Or.inl (eq _ js),fun i => ?_⟩
      rw [eq _ js]
      apply sub_nonpos.mpr
      by_cases iz : i = z
      · subst i; simpa [y] using fav j js
      by_cases h : i ∈ S
      · rw [show y i = u i + 1 from by simp [y,iz,h]]
        linarith only [cap _ iz _ js]
      exact (le_of_not_gt fun lt => h (cl _ js _ ⟨iz,lt⟩) : v i (E j) ≤ u i).trans (inc i)
    have jz : j ≠ z := fun e => js (e.symm ▸ zs)
    rw [fix j js]
    unfold Clear
    rw [show y j = u j from by simp [y,jz,js]]
    exact ⟨(pr j jz).1,fun i => (sub_le_sub_left (inc i) _).trans ((pr j jz).2 i)⟩
  · intro k
    obtain ⟨j,rfl⟩ := τ.surjective k
    rw [cp]
    intro h
    obtain ⟨g,mem,x⟩ := hid j h
    exact ⟨g,mem,fun i => (x i).trans (inc i)⟩

lemma extend (hn : 0 < n) (hv : Input v z) (init : ∃ u, Legal v B u)
    (g : Fin m) (free : ∀ j, g ∉ B j) :
    ∃ (b : Fin n) (π : Equiv.Perm (Fin n)) (C : Menu n m),
      (∀ j, C (π j) = if j = b then insert g (B j) else B j) ∧ ∃ u, Legal v C u := by
  classical
  obtain ⟨u,ok,rd⟩ := prepare init z
  obtain ⟨P,r,out,pos,closed,desc⟩ :=
    region z (fun j => v j (B j) - u j = 0) (fun j i => u i < v i (B j))
      (fun S ne p cl => (rd S ne p cl).1)
  obtain ⟨b,π,bz,fix,old,norm,alt⟩ := chooseInsert hn hv ok out pos r desc g free
  let D := fun j => if j = b then insert g (B j) else B j
  let E := fun i => D (π.symm i)
  have cp (j) : E (π j) = D j := by simp [E]
  have add : E (π b) = insert g (B b) := by simp [cp,D]
  have rest (j) (ne : j ≠ b) : E (π j) = B j := by simp [cp,D,ne]
  have hidden (i) : Hidden v u (E i) := by
    obtain ⟨j,rfl⟩ := π.surjective i
    by_cases e : j = b
    · subst j; rw [add]
      intro _
      refine ⟨g,mem_insert_self _ _,fun i => ?_⟩
      rw [erase_insert (free b)]
      exact sub_nonpos.mp ((ok.clears i b).trans bz.le)
    rw [rest j e]
    exact ok.hide j
  have quiet (i) (ne : i ≠ π b) : Clear v u (E i) i := by
    obtain ⟨j,rfl⟩ := π.surjective i
    have jb := fun h : j = b => ne (congrArg π h)
    unfold Clear
    rw [rest j jb,old j jb]
    exact ⟨ok.bit j,fun a => ok.clears a j⟩
  by_cases e : π b = z
  · have ez : E z = insert g (B b) := e ▸ add
    have hold (j) (p : P j) : E j = B j := by
      have jb : j ≠ b := fun a => pos j p (a.symm ▸ bz)
      simpa only [fix j p] using rest j jb
    have le (i) (ne : i ≠ z) : v i (E z) - u i ≤ 1 := by
      rw [ez]
      have prev := (ok.clears i b).trans bz.le
      rcases hv.2 i ne (B b) g (free b) with h|h <;> linarith only [prev,h]
    obtain ⟨τ,C,ct,done⟩ := repair hv ok rd out pos closed E hold
      (fun j jz => quiet j (fun h => jz (h.trans e))) hidden le (by rw [ez]; exact alt e)
    exact ⟨b,π.trans τ,C,fun j => (ct (π j)).trans (cp j),done⟩
  refine ⟨b,π,E,cp,u,fromClear E v u ?_ hidden⟩
  intro i
  by_cases h : i = π b
  · rw [h,add]; exact norm e
  exact quiet i h

lemma build (hn : 0 < n) (hv : Input v z)
    (T : Finset (Fin m)) :
    ∃ B : Menu n m, Charity.Apart B ∧ (∀ x, x ∈ T ↔ ∃ j, x ∈ B j) ∧ ∃ u, Legal v B u := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => ∅,fun _ _ _ => by simp,by simp,fun _ => 0,?_,?_,?_⟩
    · intro j; exact Or.inl (by simp [(hv.1 j).1])
    · intro i j; simp [(hv.1 i).1,(hv.1 j).1]
    · intro j; simp
  | @insert g T h ih =>
    obtain ⟨B,d,cover,legal⟩ := ih
    have free (i) : g ∉ B i := fun e => h ((cover g).mpr ⟨i,e⟩)
    obtain ⟨b,π,C,cp,next⟩ := extend hn hv legal g free
    have test (j x) : x ∈ C (π j) ↔ (x = g ∧ j = b) ∨ x ∈ B j := by
      rw [cp]
      by_cases e : j = b <;> simp [e]
    refine ⟨C,?_,?_,next⟩
    · intro i j ne
      obtain ⟨a,rfl⟩ := π.surjective i
      obtain ⟨c,rfl⟩ := π.surjective j
      have ac : a ≠ c := fun h => ne (congrArg π h)
      refine disjoint_left.mpr ?_
      intro x hx hy
      rcases (test a x).mp hx with ⟨rfl,e⟩|ha
      · rcases (test c _).mp hy with ⟨_,f⟩|hc
        · exact ac (e.trans f.symm)
        exact free c hc
      rcases (test c _).mp hy with ⟨rfl,_⟩|hc
      · exact free a ha
      exact disjoint_left.mp (d a c ac) ha hc
    · intro x
      rw [mem_insert,cover]
      constructor
      · rintro (rfl|⟨i,hi⟩)
        · exact ⟨π b,(test _ _).mpr (.inl ⟨rfl,rfl⟩)⟩
        exact ⟨π i,(test _ _).mpr (.inr hi)⟩
      rintro ⟨i,hi⟩
      obtain ⟨j,rfl⟩ := π.surjective i
      exact ((test _ _).mp hi).imp And.left (fun a => ⟨j,a⟩)

end WideBuyer

open Finset

theorem binary_marginals_one_arbitrary_ef1_unit_subsidies {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ)
    (z : Fin n)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (hb : ∀ i, i ≠ z → has_binary_marginals (v i)) :
    ∃ (A : Fin m → Fin n) (p : Fin n → ℝ), allocation_is_ef1 v A ∧
      (∀ i, p i = 0 ∨ p i = 1) ∧
      (∀ i j, v i (allocation_bundle A j) + p j ≤ v i (allocation_bundle A i) + p i) ∧
      ∀ j, (allocation_bundle A j).Nonempty →
        ∃ g ∈ allocation_bundle A j, ∀ i,
          v i ((allocation_bundle A j).erase g) + 1 ≤ v i (allocation_bundle A i) + p i := by
  classical
  obtain ⟨B,d,cover,u,ok⟩ := WideBuyer.build (z := z) (v := v) hn ⟨hv,hb⟩ univ
  choose A ha using (fun x => (cover x).mp (mem_univ x))
  have fiber (i) : allocation_bundle A i = B i := by
    ext x
    constructor
    · intro e; exact (mem_filter.mp e).2 ▸ ha x
    intro hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra ne
    exact disjoint_left.mp (d _ _ ne) (ha x) hx
  let p := fun i => 1 - (v i (B i) - u i)
  have bit (i) : p i = 0 ∨ p i = 1 := by
    unfold p
    rcases ok.bit i with e|e <;> simp [e]
  have low (i) : u i ≤ v i (B i) := by
    rcases ok.bit i with e|e <;> linarith only [e]
  have high (i) : 0 ≤ v i (B i) := by
    exact ((hv i).2.1).trans ((hv i).2.2 _ _ (empty_subset _))
  refine ⟨A,p,?_,bit,?_,?_⟩
  · intro i j
    rw [fiber,fiber]
    rcases (B j).eq_empty_or_nonempty with e|non
    · left; rw [e,(hv i).1]; exact high i
    obtain ⟨g,mem,h⟩ := ok.hide j non
    exact Or.inr ⟨g,mem,(h i).trans (low i)⟩
  · intro i j
    rw [fiber,fiber]
    unfold p
    linarith only [ok.clears i j]
  · intro j
    rw [fiber]
    intro non
    obtain ⟨g,mem,h⟩ := ok.hide j non
    refine ⟨g,mem,fun i => ?_⟩
    rw [fiber]
    unfold p
    linarith only [h i]
