import AFTD.Prelude

/-!
# efx_labeled_walk_cycle

Topic: fair_division   Node: d27c94001c31

Provenance: helper lemma. IN-4034, OP-7. Steps 70, 72, 80 and 84, extending the marked exchange in efx_efficient_intersecting_objections. Compare arXiv:2503.01368 Section 5 on fixed extensions, arXiv:2612.45371 Section 4 on partial payments and arXiv:2102.10654 Section 4 on charity. See state/campaigns/efx_additive_exists_of_five_le/walk.md and experiments 102969, 102971 and 102977.

Let k be positive. In a finite labeled directed graph on a nonempty vertex set R suppose that at every vertex one can choose an outgoing arc avoiding any set of fewer than k labels. Fix a set H. There is a nonempty subset C with one arc from each vertex in C permuting C, on which either more than k of the arcs enter H from outside H, or the labels of all such arcs are distinct.
-/

set_option maxHeartbeats 1400000
namespace EfxTickets
open Finset
variable {n m k : ℕ}

def recent (H S : Finset (Fin n)) (f : Fin n → Fin n) (r : Fin n → ℕ) (q : ℕ) :=
  S.filter fun i => q ≤ r i ∧ i ∉ H ∧ f i ∈ H

def fresh (k : ℕ) (H S : Finset (Fin n)) (f : Fin n → Fin n) (b : Fin n → Fin m)
    (r : Fin n → ℕ) : Prop :=
  ∀ q, (recent H S f r q).card ≤ k → Set.InjOn b ↑(recent H S f r q)

lemma extendFresh {H S : Finset (Fin n)} {v : Fin n} {f : Fin n → Fin n}
    {b : Fin n → Fin m} {r : Fin n → ℕ} (pos : 0 < k)
    (nv : v ∉ S) (last : ∀ i ∈ S, r i < r v) (ok : fresh k H S f b r) :
    ∃ D : Finset (Fin m), D.card < k ∧ ∀ w g, g ∉ D →
      fresh k H (insert v S) (Function.update f v w) (Function.update b v g) r := by
  classical
  have lo : ∃ q, (recent H S f r q).card < k := by
    have emp : recent H S f r (r v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨si,ge,_⟩ := mem_filter.mp hi
      exact (last i si).not_ge ge
    exact ⟨r v, by rwa [emp,card_empty]⟩
  let t := Nat.find lo
  refine ⟨(recent H S f r t).image b, lt_of_le_of_lt card_image_le (Nat.find_spec lo), ?_⟩
  intro w g ng q hq
  let U := recent H (insert v S) (Function.update f v w) r q
  change U.card ≤ k at hq
  have sub : recent H S f r q ⊆ U.erase v := by
    intro i hi
    obtain ⟨si,ge,nh,hf⟩ := mem_filter.mp hi
    have ne : i ≠ v := fun e => nv (e ▸ si)
    exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_insert_of_mem si,ge,nh,
      by rwa [Function.update_of_ne ne]⟩⟩
  have back (i) (hi : i ∈ U) (ne : i ≠ v) : i ∈ recent H S f r q := by
    obtain ⟨si,ge,nh,hf⟩ := mem_filter.mp hi
    rw [Function.update_of_ne ne] at hf
    exact mem_filter.mpr ⟨(mem_insert.mp si).resolve_left ne,ge,nh,hf⟩
  have free (hv : v ∈ U) (i) (hi : i ∈ recent H S f r q) : b i ≠ g := by
    have small : (recent H S f r q).card < k :=
      lt_of_le_of_lt (card_le_card sub) ((card_erase_lt_of_mem hv).trans_le hq)
    have lt : t ≤ q := Nat.find_min' lo small
    obtain ⟨si,ge,ar⟩ := mem_filter.mp hi
    exact fun e => ng (mem_image.mpr ⟨i, mem_filter.mpr ⟨si,lt.trans ge,ar⟩,e⟩)
  have old := ok q ((card_le_card (sub.trans (erase_subset _ _))).trans hq)
  intro i hi j hj e
  by_cases iv : i = v
  · subst i
    by_contra jv
    rw [Function.update_self,Function.update_of_ne (Ne.symm jv)] at e
    exact free hi j (back j hj (Ne.symm jv)) e.symm
  rw [Function.update_of_ne iv] at e
  by_cases jv : j = v
  · subst j
    rw [Function.update_self] at e
    exact (free hj i (back i hi iv) e).elim
  rw [Function.update_of_ne jv] at e
  exact old (back i hi iv) (back j hj jv) e

end EfxTickets
open Finset EfxTickets

theorem efx_labeled_walk_cycle {n m k : ℕ} (R H : Finset (Fin n)) (A : Fin n → Fin n → Fin m → Prop)
    (pos : 0 < k) (non : R.Nonempty)
    (out : ∀ v ∈ R, ∀ D : Finset (Fin m), D.card < k → ∃ w ∈ R, ∃ g ∉ D, A v w g) :
    ∃ (C : Finset (Fin n)) (f : Fin n → Fin n) (b : Fin n → Fin m), C.Nonempty ∧ C ⊆ R ∧
      (∀ i ∈ C, f i ∈ C ∧ A i (f i) (b i)) ∧ Set.InjOn f ↑C ∧
      (let T := C.filter fun i => i ∉ H ∧ f i ∈ H; k < T.card ∨ Set.InjOn b ↑T) := by
  classical
  let valid (S : Finset (Fin n)) := ∃ v ∈ R, v ∉ S ∧
    ∃ (f : Fin n → Fin n) (b : Fin n → Fin m) (r : Fin n → ℕ),
      Set.InjOn f ↑S ∧ (∀ i ∈ S, f i ∈ insert v S ∧ A i (f i) (b i) ∧
        r i < r (f i) ∧ r i < r v) ∧ fresh k H S f b r
  let P := R.powerset.filter valid
  have base : P.Nonempty := by
    obtain ⟨x,hx⟩ := non
    obtain ⟨_,_,d,_⟩ := out x hx ∅ (by rwa [card_empty])
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), x,hx,
      notMem_empty _,id,fun _ => d,fun _ => 0,?_⟩⟩
    simp [fresh,recent]
  obtain ⟨S,hs,maximal⟩ := P.exists_max_image Finset.card base
  obtain ⟨sp,v,vr,nv,f,b,r,inj,step,hist⟩ := mem_filter.mp hs
  have sub : insert v S ⊆ R := insert_subset vr (mem_powerset.mp sp)
  obtain ⟨D,dk,keep⟩ := extendFresh pos nv (fun i hi => (step i hi).2.2.2) hist
  obtain ⟨w,wr,g,ng,arc⟩ := out v vr D dk
  let F := Function.update f v w
  let B := Function.update b v g
  have endF : F v = w := Function.update_self ..
  have F0 (i) (hi : i ∈ S) : F i = f i :=
    Function.update_of_ne (fun e : i = v => nv (e ▸ hi)) _ _
  have edge (i) (hi : i ∈ insert v S) : A i (F i) (B i) := by
    rcases mem_insert.mp hi with rfl|si
    · simpa [F,B] using arc
    have ne : i ≠ v := fun e => nv (e ▸ si)
    simpa [F,B,ne] using (step i si).2.1
  have progress (i) (hi : i ∈ S) : F i ∈ insert v S ∧ r i < r (F i) := by
    rw [F0 i hi]
    exact ⟨(step i hi).1,(step i hi).2.2.1⟩
  have start : w ∈ insert v S := by
    by_contra nw
    apply (show S.card < (insert v S).card by rw [card_insert_of_notMem nv]; omega).not_ge
    apply maximal
    let r' := Function.update r w (r v + 1)
    have old (i) (hi : i ∈ insert v S) : r' i = r i :=
      Function.update_of_ne (fun e : i = w => nw (e ▸ hi)) _ _
    refine mem_filter.mpr ⟨mem_powerset.mpr sub,w,wr,nw,F,B,r',?_,?_,?_⟩
    · rw [coe_insert,Set.injOn_insert (show v ∉ (S : Set (Fin n)) from nv)]
      constructor
      · intro i hi j hj eq
        rw [F0 i hi, F0 j hj] at eq
        exact inj hi hj eq
      · rintro ⟨i,hi,eq⟩
        exact nw ((eq.trans endF) ▸ (progress i hi).1)
    · intro i hi
      refine ⟨?_,edge i hi,?_,?_⟩
      · rcases mem_insert.mp hi with rfl|si
        · exact mem_insert.mpr (Or.inl endF)
        exact mem_insert_of_mem (progress i si).1
      · rw [old i hi]
        rcases mem_insert.mp hi with rfl|si
        · rw [endF,show r' w = _ from Function.update_self ..]
          exact Nat.lt_succ_self _
        rw [old _ (progress i si).1]
        exact (progress i si).2
      · rw [old i hi,show r' w = _ from Function.update_self ..]
        rcases mem_insert.mp hi with rfl|si
        · exact Nat.lt_succ_self _
        exact (step i si).2.2.2.trans (Nat.lt_succ_self _)
    · intro q
      have eq : recent H (insert v S) F r' q = recent H (insert v S) F r q := by
        apply filter_congr
        intro i hi
        rw [old i hi]
      rw [eq]
      exact keep w g ng q
  let C := (insert v S).filter fun i => r w ≤ r i
  have wc : w ∈ C := mem_filter.mpr ⟨start,le_rfl⟩
  refine ⟨C,F,B,⟨w,wc⟩,(filter_subset _ _).trans sub,?_,?_,?_⟩
  · intro i hi
    obtain ⟨si,wi⟩ := mem_filter.mp hi
    refine ⟨?_,edge i si⟩
    rcases mem_insert.mp si with rfl|h
    · rwa [endF]
    exact mem_filter.mpr ⟨(progress i h).1,wi.trans (progress i h).2.le⟩
  · have free (i) (h : i ∈ S) (wi : r w ≤ r i) : F i ≠ w := by
      intro e
      exact (wi.trans_lt (progress i h).2).ne (congrArg r e.symm)
    intro i hi j hj e
    obtain ⟨si,wi⟩ := mem_filter.mp hi
    obtain ⟨sj,wj⟩ := mem_filter.mp hj
    rcases mem_insert.mp si with rfl|ii <;> rcases mem_insert.mp sj with rfl|jj
    · rfl
    · exact (free j jj wj (e.symm.trans endF)).elim
    · exact (free i ii wi (e.trans endF)).elim
    rw [F0 i ii,F0 j jj] at e
    exact inj ii jj e
  · have eq : (C.filter fun i => i ∉ H ∧ F i ∈ H) = recent H (insert v S) F r (r w) := by
      ext i
      simp only [C,recent,mem_filter,and_assoc]
    dsimp only
    rw [eq]
    exact lt_or_ge k _ |>.imp_right (keep w g ng (r w))
