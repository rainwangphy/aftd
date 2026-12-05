import AFTD.Prelude
import AFTD.Kb.Tcs.EndpointWordOrderSum
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.G

/-!
# terminal_block_convex_parametrization

Topic: graphs   Node: f99d62ac1c7b

Provenance: helper lemma. Auxiliary argument for fixed-core reconstruction, arXiv:2612.02091v1, Corollary 4.6 and Theorem G.4.

For an array of terminals indexed by a path site and a within-site label, write each terminal removal position as its block number and slot. The terminals left at every block boundary contain all terminals of all sites between their leftmost and rightmost sites if and only if the permutation removes whole groups in endpoint order, in arbitrary independent within-group orders.
-/

open Finset

def terminal_block_permutation {I T : Type*}
    (e : Equiv.Perm I) (s : I → Equiv.Perm T) : Equiv.Perm (I × T) :=
  ((Equiv.prodCongrRight s).trans (Equiv.prodCongr e (Equiv.refl T))).symm

theorem terminal_block_time {I T : Type*} (e : Equiv.Perm I) (s : I → Equiv.Perm T) (u : I × T) :
    (terminal_block_permutation e s u).1 = e.symm u.1 := rfl

theorem terminal_block_draw {I T : Type*} (e : Equiv.Perm I) (s : I → Equiv.Perm T) (i : I) (j : T) :
    (terminal_block_permutation e s).symm (i,j) = (e i,s i j) := rfl

theorem terminal_block_permutation_injective {I T : Type*} [Nonempty T] :
    Function.Injective (fun z : (Equiv.Perm I) × (I → Equiv.Perm T) =>
      terminal_block_permutation z.1 z.2) := by
  rintro ⟨e,s⟩ ⟨e',s'⟩ he
  have H (i : I) (j : T) : (e i,s i j) = (e' i,s' i j) :=
    congrArg (fun p : Equiv.Perm (I × T) => p.symm (i,j)) he
  apply Prod.ext
  · exact Equiv.ext fun i => congrArg Prod.fst (H i (Classical.choice inferInstance))
  · funext i
    exact Equiv.ext fun j => congrArg Prod.snd (H i j)

theorem terminal_block_of_simultaneous {I T : Type*} [Finite I] [Finite T] [Nonempty T]
    (p : Equiv.Perm (I × T)) (h : ∀ i j k, (p (i,j)).1 = (p (i,k)).1) :
    ∃ e s, p = terminal_block_permutation e s := by
  classical
  let j₀ : T := Classical.choice inferInstance
  let f := fun i => (p (i,j₀)).1
  let g := fun i j => (p (i,j)).2
  have hg (i : I) : Function.Injective (g i) := by
    intro j k hj
    exact congrArg Prod.snd (p.injective (Prod.ext (h i j k) hj))
  let B (i : I) := Equiv.ofBijective (g i) ⟨hg i,Finite.injective_iff_surjective.mp (hg i)⟩
  have hf : Function.Injective f := by
    intro i i' hii
    let j := (B i').symm (g i j₀)
    have h2 : g i' j = g i j₀ := (B i').apply_symm_apply _
    exact congrArg Prod.fst (p.injective (Prod.ext (hii.trans (h i' j₀ j)) h2.symm))
  let E := Equiv.ofBijective f ⟨hf,Finite.injective_iff_surjective.mp hf⟩
  refine ⟨E.symm,fun i => (B (E.symm i)).symm,?_⟩
  apply Equiv.ext
  rintro ⟨i,j⟩
  apply Prod.ext
  · exact h i j j₀
  · change (p (i,j)).2 = ((B (E.symm (E i))).symm).symm j
    simp [B,g]
    rfl

def terminal_block_convex {n : ℕ} {T : Type*} (p : Equiv.Perm (Fin n × T)) : Prop :=
  ∀ (k : Fin n) (u v x : Fin n × T), k ≤ (p u).1 → k ≤ (p v).1 →
    u.1 ≤ x.1 → x.1 ≤ v.1 → k ≤ (p x).1

theorem terminal_block_convex_iff_order {n : ℕ} {T : Type*} [Nonempty T]
    (e : Equiv.Perm (Fin n)) (s : Fin n → Equiv.Perm T) :
    terminal_block_convex (terminal_block_permutation e s) ↔ e ∈ path_peel_orders n := by
  classical
  rw [path_peel_order_mem]
  let j₀ : T := Classical.choice inferInstance
  constructor
  · intro h i j k hij hik
    have sep {a b : Fin n} (hia : i<a) (hib : i<b) (ha : e a ≤ e i) (hb : e i ≤ e b) : False := by
      let t : Fin n := ⟨i.val+1,by have := a.isLt; omega⟩
      have hta : t ≤ a := by change i.val+1 ≤ a.val; omega
      have htb : t ≤ b := by change i.val+1 ≤ b.val; omega
      have hh := h t (e a,j₀) (e b,j₀) (e i,j₀)
        (by simpa [terminal_block_time] using hta)
        (by simpa [terminal_block_time] using htb) ha hb
      simp only [terminal_block_time,Equiv.symm_apply_apply] at hh
      change i.val+1 ≤ i.val at hh
      omega
    constructor
    · intro hj
      by_contra hk
      exact sep hik hij (le_of_not_gt hk) hj.le
    · intro hk
      by_contra hj
      exact sep hij hik (le_of_not_gt hj) hk.le
  · intro H k u v x hu hv hux hxv
    simp only [terminal_block_time] at hu hv ⊢
    by_contra! hx
    have ha := hx.trans_le hu
    have hb := hx.trans_le hv
    have hne₁ : u.1 ≠ x.1 := by intro he; rw [he] at ha; exact ha.false
    have hne₂ : x.1 ≠ v.1 := by intro he; rw [he] at hb; exact hb.false
    have hpair := H (e.symm x.1) (e.symm v.1) (e.symm u.1) hb ha
    simp only [Equiv.apply_symm_apply] at hpair
    exact (not_lt_of_ge hux) (hpair.mp (lt_of_le_of_ne hxv hne₂))

open Finset in
theorem terminal_block_convex_parametrization {n : ℕ} {T : Type*} [Finite T] [Nonempty T]
    (p : Equiv.Perm (Fin n × T)) : terminal_block_convex p ↔
    ∃ e ∈ path_peel_orders n, ∃ s, p = terminal_block_permutation e s := by
  constructor
  · intro h
    have same (i : Fin n) (j k : T) : (p (i,j)).1 = (p (i,k)).1 := by
      exact le_antisymm (h _ (i,j) (i,j) (i,k) le_rfl le_rfl le_rfl le_rfl)
        (h _ (i,k) (i,k) (i,j) le_rfl le_rfl le_rfl le_rfl)
    obtain ⟨e,s,he⟩ := terminal_block_of_simultaneous p same
    exact ⟨e,(terminal_block_convex_iff_order e s).mp (he ▸ h),s,he⟩
  · rintro ⟨e,he,s,rfl⟩
    exact (terminal_block_convex_iff_order e s).mpr he
