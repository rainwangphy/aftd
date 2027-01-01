import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.FiniteAssignmentClosedVacancy
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# efx_secretive_two_extra

Topic: fair_division   Node: 0317dae6d56e

Provenance: original. Related work: OP-7, IN-3824. Secretive variant of the vacancy problem of arXiv:2612.45371 §3, compared with the EF1 guarantee of arXiv:1811.10859. A sufficient uniform response to an arbitrary additional row. The related search 99068 motivated checking the range of the stronger EFX property.

Let n and m be arbitrary natural numbers, with m at most n+3. Let each of n known agents have an arbitrary monotone real-valued function v_i on subsets of the m goods. There exists a single assignment σ of every good to one of the n+1 slots indexed by Option (Fin n) satisfying EfxSecret.robust v σ. That is, for every choice r of a reserved slot there exists an injective map f from the n agents to slots avoiding r. Each i values her seat f(i) at least as much as every slot after deleting any one item from it, including deletions from the reserved slot and the assigned slot. Empty slots are allowed. Thus a secretive additional agent can reserve any one slot when the number of goods exceeds the total number of agents by at most two.
-/

set_option maxHeartbeats 700000
namespace EfxSecret
open Finset
def bag {G S : Type} [Fintype G] [DecidableEq S] (σ : G → S) (j : S) :=
  Finset.univ.filter fun x => σ x = j
def accept {I G S : Type} [Fintype G] [DecidableEq G] [DecidableEq S]
    (v : I → Finset G → ℝ) (σ : G → S) (i : I) (j : S) : Prop :=
  ∀ k x, x ∈ bag σ k → v i ((bag σ k).erase x) ≤ v i (bag σ j)
def robust {I G S : Type} [Fintype G] [DecidableEq G] [DecidableEq S]
    (v : I → Finset G → ℝ) (σ : G → S) : Prop :=
  ∀ r, ∃ f : I → S, Function.Injective f ∧ ∀ i, f i ≠ r ∧ accept v σ i (f i)
def add {I G : Type} (u : I → G → ℕ) (i : I) (B : Finset G) : ℝ :=
  ↑(∑ x ∈ B, u i x)
end EfxSecret

namespace EfxSecret
open Finset
variable {m n : ℕ} {v : Fin n → Finset (Fin m) → ℝ}

lemma serial (v : Fin n → Finset (Fin m) → ℝ) (hm : n ≤ m) (mp : 0 < m) :
    ∃ f : Fin n → Fin m, Function.Injective f ∧
      ∀ i x, (∀ j, j < i → x ≠ f j) → v i {x} ≤ v i {f i} := by
  have build (k : ℕ) (hn : k ≤ n) : ∃ f : Fin n → Fin m,
      ∀ i : Fin n, i.val < k →
        (∀ j, j < i → f i ≠ f j) ∧
        ∀ x, (∀ j, j < i → x ≠ f j) → v i {x} ≤ v i {f i} := by
    induction k with
    | zero => exact ⟨fun _ => ⟨0,mp⟩,fun i hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      obtain ⟨f,p⟩ := ih (by omega)
      let a : Fin n := ⟨k,hn⟩
      let S := univ \ (Iio a).image f
      have sz : ((Iio a).image f).card ≤ k := by
        exact card_image_le.trans (by rw [Fin.card_Iio])
      have ne : S.Nonempty := by
        apply card_pos.mp
        unfold S
        rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
        omega
      obtain ⟨y,hy,best⟩ := S.exists_max_image (fun x => v a {x}) ne
      let g (i : Fin n) := if i = a then y else f i
      have same (i) (il : i < a) : g i = f i := if_neg il.ne
      refine ⟨g,fun i hi => ?_⟩
      rcases (show i ≤ a from Nat.le_of_lt_succ hi).eq_or_lt with e|l
      · subst i
        rw [show g a = y from if_pos rfl]
        constructor
        · intro j hj eq
          rw [same j hj] at eq
          exact (mem_sdiff.mp hy).2 (mem_image.mpr ⟨j,mem_Iio.mpr hj,eq.symm⟩)
        intro x hx
        refine best x (mem_sdiff.mpr ⟨mem_univ _,?_⟩)
        intro xused
        obtain ⟨j,hj,rfl⟩ := mem_image.mp xused
        exact hx j (mem_Iio.mp hj) (same _ (mem_Iio.mp hj)).symm
      · rw [same i l]
        obtain ⟨q,b⟩ := p i l
        refine ⟨fun j hj => ?_,fun x hx => b x (fun j hj => ?_)⟩
        · rw [same j (hj.trans l)]; exact q j hj
        · rw [← same j (hj.trans l)]; exact hx j hj
  obtain ⟨f,p⟩ := build n le_rfl
  refine ⟨f,?_,fun i => (p i i.isLt).2⟩
  intro i j e
  rcases lt_trichotomy i j with l|l|l
  · exact ((p j j.isLt).1 i l e.symm).elim
  · exact l
  · exact ((p i i.isLt).1 j l e).elim

lemma source (f : Fin n → Fin m) (inj : Function.Injective f)
    (top : ∀ i x, (∀ j, j < i → x ≠ f j) → v i {x} ≤ v i {f i}) (a : Fin n) :
    ∃ b, (∀ i, v i {f b} ≤ v i {f i}) ∧
      ∀ D : Fin n → Prop, D b → (∀ i j, D i → v i {f i} < v i {f j} → D j) → D a := by
  classical
  let reach (i : Fin n) := ∀ D : Fin n → Prop, D i →
    (∀ j k, D j → v j {f j} < v j {f k} → D k) → D a
  let A := univ.filter reach
  have hit : a ∈ A := mem_filter.mpr ⟨mem_univ _,fun _ ha _ => ha⟩
  obtain ⟨b,hb,last⟩ := A.exists_max_image id ⟨a,hit⟩
  have r : reach b := (mem_filter.mp hb).2
  refine ⟨b,?_,r⟩
  intro i
  by_contra! e
  have t : reach i := fun D h s => r D (s i b h e) s
  have ib : i ≤ b := last i (mem_filter.mpr ⟨mem_univ _,t⟩)
  apply e.not_ge
  exact top i (f b) (fun j jl je => jl.not_ge (ib.trans (inj je).le))

abbrev Slots (n : ℕ) := Option (Fin n)
abbrev Boxes (n m : ℕ) := Slots n → Finset (Fin m)
def passes (v : Fin n → Finset (Fin m) → ℝ) (P : Boxes n m) (i : Fin n) (j : Slots n) :=
  ∀ k x, x ∈ P k → v i ((P k).erase x) ≤ v i (P j)

lemma matchAll {P : Boxes n m}
    (pack : ∀ x, ∃! j, x ∈ P j)
    (diag : ∀ i, passes v P i (some i))
    (escape : ∀ D : Fin n → Prop, (∃ i, D i) →
      (∀ i j, D i → passes v P i (some j) → D j) →
      ∃ i, D i ∧ passes v P i none) :
    ∃ σ : Fin m → Slots n, robust v σ := by
  classical
  choose σ hσ ht using show ∀ x, ∃ j, x ∈ P j ∧ ∀ k, x ∈ P k → k = j from pack
  have slots (j) : bag σ j = P j := by
    ext x
    simp only [bag,mem_filter,mem_univ,true_and]
    exact ⟨fun h => h ▸ hσ x,fun h => (ht x j h).symm⟩
  refine ⟨σ,fun r => ?_⟩
  let E (a j : Slots n) := match a with
    | none => j = r
    | some i => passes v P i j
  have idE (s : Slots n) (ne : s ≠ none) : E s s := by
    cases s with
    | none => contradiction
    | some i => exact diag i
  have path (T : Finset (Slots n)) (h : none ∈ T)
      (cl : ∀ i ∈ T, ∀ j, j ≠ none → E i j → j ∈ T) : ∃ i ∈ T, E i none := by
    have e : E none r := rfl
    by_cases nr : r = none
    · exact ⟨none,h,nr ▸ e⟩
    have tx := cl none h r nr e
    obtain ⟨x,hx⟩ : ∃ x, r = some x := by cases r <;> simp_all
    obtain ⟨i,hi,pass⟩ := escape (fun j => some j ∈ T) ⟨x,by rw [← hx]; exact tx⟩
      (fun j k hj p => cl (some j) hj (some k) (by simp) p)
    exact ⟨some i,hi,pass⟩
  obtain ⟨π,p⟩ := finite_assignment_closed_vacancy E none idE path
  have eq : π none = r := p none
  refine ⟨fun i => π (some i),fun i j e => Option.some.inj (π.injective e),fun i => ⟨?_,?_⟩⟩
  · exact fun h => Option.some_ne_none i (π.injective (h.trans eq.symm))
  intro k x hx
  rw [slots] at hx
  rw [slots,slots]
  exact (show passes v P i (π (some i)) from p (some i)) k x hx

lemma few (le : m ≤ n) (mono : ∀ i, Monotone (v i)) :
    ∃ σ : Fin m → Slots n, robust v σ := by
  let σ (x : Fin m) : Slots n := some (x.castLE le)
  have inj : Function.Injective σ := by
    intro x y eq; have e : x.castLE le = y.castLE le := Option.some.inj eq; exact Fin.ext (congrArg (fun z : Fin n => z.val) e)
  refine ⟨σ,fun r => ?_⟩
  let p := Equiv.swap r (none : Slots n)
  refine ⟨fun i => p (some i),fun i j e => Option.some.inj (p.injective e),fun i => ⟨?_,?_⟩⟩
  · have w : p none = r := Equiv.swap_apply_right _ _
    exact fun h => Option.some_ne_none i (p.injective (h.trans w.symm))
  intro k x hx
  apply mono
  intro y hy
  obtain ⟨ne,hy⟩ := mem_erase.mp hy
  exact (ne (inj ((mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm))).elim

lemma boxes (f : Fin n → Fin m) (inj : Function.Injective f) (R : Finset (Fin m))
    (left : ∀ x, x ∈ R ↔ ∀ i, x ≠ f i) {L : Finset (Fin m)} {P : Boxes n m}
    (sub : L ⊆ R) (idx : Fin n) (h0 : P none = R \ L)
    (h1 : ∀ i, P (some i) = if i = idx then insert (f i) L else {f i}) :
    ∀ x, ∃! j, x ∈ P j := by
  intro x
  by_cases xr : x ∈ R
  · have fne := (left x).mp xr
    by_cases xl : x ∈ L
    · refine ⟨some idx,by simp [h1,xl],?_⟩
      intro j hj
      cases j with
      | none => simp [h0,xl] at hj
      | some i =>
        by_cases e : i = idx
        · rw [e]
        simp [h1,e,fne i] at hj
    refine ⟨none,by simp [h0,xr,xl],?_⟩
    intro j hj
    cases j with
    | none => rfl
    | some i =>
      rw [h1] at hj
      split at hj <;> simp [xl,fne i] at hj
  rw [left] at xr
  push Not at xr
  obtain ⟨i,rfl⟩ := xr
  have no : f i ∉ R := fun h => (left _).mp h i rfl
  have nl : f i ∉ L := fun h => no (sub h)
  refine ⟨some i,by change f i ∈ P (some i); rw [h1]; split <;> simp,?_⟩
  intro j hj
  cases j with
  | none => simp [h0,no] at hj
  | some k =>
    have eq : f i = f k := by rw [h1] at hj; split at hj <;> simpa [nl] using hj
    exact congrArg some (inj eq).symm

lemma alone (f : Fin n → Fin m) (inj : Function.Injective f) (R : Finset (Fin m))
    (left : ∀ x, x ∈ R ↔ ∀ i, x ≠ f i) (idx : Fin n) (mono : ∀ i, Monotone (v i))
    (ok : ∀ i x, x ∈ R → v i (R.erase x) ≤ v i {f i}) :
    ∃ σ : Fin m → Slots n, robust v σ := by
  let P : Boxes n m := fun j => match j with
    | none => R
    | some i => {f i}
  have single (i j x) (hx : x ∈ P (some j)) (B) :
      v i ((P (some j)).erase x) ≤ v i B := by
    have eq : x = f j := mem_singleton.mp hx
    apply mono i
    simp [P,eq]
  apply matchAll (P := P)
  · exact boxes f inj R left (empty_subset _) idx (by simp [P]) (by intro i; simp [P])
  · intro i j x hx
    cases j with
    | none => exact ok i x hx
    | some j => exact single i j x hx _
  intro D nd _
  obtain ⟨i,di⟩ := nd
  refine ⟨i,di,?_⟩
  intro j x hx
  cases j with
  | none => exact mono i (erase_subset _ _)
  | some j => exact single i j x hx _

lemma promote (f : Fin n → Fin m) (inj : Function.Injective f)
    (top : ∀ i x, (∀ j, j < i → x ≠ f j) → v i {x} ≤ v i {f i})
    (R : Finset (Fin m)) (left : ∀ x, x ∈ R ↔ ∀ i, x ≠ f i)
    (size : R.card ≤ 3) (mono : ∀ i, Monotone (v i))
    (a : Fin n) (x : Fin m) (hx : x ∈ R) (beat : v a {f a} < v a (R.erase x)) :
    ∃ σ : Fin m → Slots n, robust v σ := by
  classical
  obtain ⟨b,low,path⟩ := source f inj top a
  let P : Boxes n m := fun j => match j with
    | none => R.erase x
    | some i => if i = b then {f i,x} else {f i}
  have pn : P none = R.erase x := rfl
  have pb : P (some b) = {f b,x} := if_pos rfl
  have pi (i) (h : i ≠ b) : P (some i) = {f i} := if_neg h
  have sub (i) : {f i} ⊆ P (some i) := by by_cases h : i = b <;> simp [P,h]
  have dom (i y) (yr : y ∈ R) : v i {y} ≤ v i {f i} :=
    top i y (fun j _ => (left _).mp yr j)
  have small (i : Fin n) (T : Finset (Fin m)) (st : T.card ≤ 2)
      (cv : ∀ y ∈ T, v i {y} ≤ v i {f i}) (z : Fin m) (hz : z ∈ T) :
      v i (T.erase z) ≤ v i {f i} := by
    rcases (T.erase z).eq_empty_or_nonempty with he|⟨y,hy⟩
    · rw [he]; exact mono i (empty_subset _)
    have card : (T.erase z).card ≤ 1 := by rw [card_erase_of_mem hz]; omega
    have e : T.erase z ⊆ {y} := by
      intro t ht
      exact mem_singleton.mpr (card_le_one.mp card t ht y hy)
    exact (mono i e).trans (cv y (mem_of_mem_erase hy))
  have bound (i j z) (hz : z ∈ P j) : v i ((P j).erase z) ≤ v i {f i} := by
    cases j with
    | none =>
      rw [pn] at hz ⊢
      exact small i _ (by rw [card_erase_of_mem hx]; omega)
        (fun y h => dom i y (mem_of_mem_erase h)) _ hz
    | some j =>
      by_cases e : j = b
      · subst j
        rw [pb] at hz ⊢
        apply small i _ card_le_two _ z hz
        intro y hy
        simp only [mem_insert,mem_singleton] at hy
        rcases hy with rfl|rfl
        · exact low i
        · exact dom i _ hx
      rw [pi j e] at hz ⊢
      have w := mem_singleton.mp hz
      rw [w,erase_singleton]
      exact mono i (empty_subset _)
  have enough (i j) (pay : v i {f i} ≤ v i (P j)) : passes v P i j :=
    fun k z hz => (bound i k z hz).trans pay
  have choose (i) : passes v P i none ∨ passes v P i (some b) := by
    have pref (j) (n0 : v i (P none) ≤ v i (P j))
        (bs : v i (P (some b)) ≤ v i (P j)) : passes v P i j := by
      intro k y hy
      have shrink := mono i (erase_subset y (P k))
      cases k with
      | none => exact shrink.trans n0
      | some k =>
        by_cases e : k = b
        · subst k; exact shrink.trans bs
        rw [pi k e] at hy ⊢
        rw [mem_singleton.mp hy,erase_singleton]
        exact mono i (empty_subset _)
    rcases le_total (v i (P none)) (v i (P (some b))) with l|l
    · exact .inr (pref _ l le_rfl)
    · exact .inl (pref _ le_rfl l)
  apply matchAll (P := P)
  · exact boxes f inj R left (singleton_subset_iff.mpr hx) b
      (by ext y; simp [P, and_comm]) (fun _ => rfl)
  · exact fun i => enough _ _ (mono i (sub i))
  intro D hit cl
  obtain ⟨i,di⟩ := hit
  rcases choose i with yes|go
  · exact ⟨i,di,yes⟩
  have da := path D (cl i b di go)
    (fun j k dj h => cl j k dj (enough _ _ (h.le.trans (mono j (sub k)))))
  exact ⟨a,da,enough a none beat.le⟩
end EfxSecret

open EfxSecret Finset in

theorem efx_secretive_two_extra {n m : ℕ} (hm : m ≤ n + 3)
    (v : Fin n → Finset (Fin m) → ℝ) (mono : ∀ i, Monotone (v i)) :
    ∃ σ : Fin m → Option (Fin n), robust v σ := by
  classical
  by_cases small : m ≤ n
  · exact few small mono
  by_cases nz : 0 < n
  · obtain ⟨f,inj,top⟩ := serial v (by omega) (by omega)
    let R := univ \ univ.image f
    have left (x) : x ∈ R ↔ ∀ i, x ≠ f i := by simp [R,ne_comm]
    have size : R.card ≤ 3 := by
      unfold R
      rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ inj,
        card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
      omega
    by_cases ok : ∀ i x, x ∈ R → v i (R.erase x) ≤ v i {f i}
    · exact alone f inj R left ⟨0,nz⟩ mono ok
    push Not at ok
    obtain ⟨i,x,hx,hi⟩ := ok
    exact promote f inj top R left size mono i x hx hi
  have e : n = 0 := by omega
  subst n
  exact ⟨fun _ => none, fun _ => ⟨fun _ => none, fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩
