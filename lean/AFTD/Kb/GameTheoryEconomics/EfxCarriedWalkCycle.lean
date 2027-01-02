import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxLabeledWalkCycle

/-!
# efx_carried_walk_cycle

Topic: fair_division   Node: 1fc719536d7e

Provenance: helper lemma. OP-7, IN-4034. Steps 72, 80–84 and efx_efficient_spare_matching. Fixed extensions in arXiv:2503.01368 §5, charity in arXiv:2102.10654 §4, price comparisons in https://hexagonmath.org/pdf/2612.00534v1#page=13 and https://hexagonmath.org/pdf/2612.11073v1#page=3. See state/campaigns/efx_additive_exists_of_five_le/walk.md and experiments 103132 and 103137.

In a labeled finite digraph restricted to vertices R, each label active at a vertex gives an arc on which the same label remains active. At some starting vertex and at every vertex of H in R, all labels from a list L of at least k positive in number are active. Then a nonempty set of vertices is permuted by arcs whose crossings from outside H to H either number more than k or have distinct labels.
-/

set_option maxHeartbeats 1400000
namespace EfxRelay
open Finset EfxTickets
variable {n m k : ℕ} {H S : Finset (Fin n)} {v : Fin n} {f : Fin n → Fin n}
    {b : Fin n → Fin m} {r : Fin n → ℕ} {g : Fin m} {L : Finset (Fin m)}

def New (k : ℕ) (H S : Finset (Fin n)) (f : Fin n → Fin n) (b : Fin n → Fin m)
    (r : Fin n → ℕ) (g : Fin m) : Prop :=
  ∀ q, (recent H S f r q).card < k → ∀ i ∈ recent H S f r q, b i ≠ g

lemma chooseNew (size : k ≤ L.card) (_nv : v ∉ S) (last : ∀ i ∈ S, r i < r v)
    (pos : 0 < k) :
    ∃ g ∈ L, New k H S f b r g := by
  have lo : ∃ q, (recent H S f r q).card < k := by
    have emp : recent H S f r (r v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨si,ge,_⟩ := mem_filter.mp hi
      exact (last i si).not_ge ge
    exact ⟨r v, by rwa [emp,card_empty]⟩
  let t := Nat.find lo
  have lt : ((recent H S f r t).image b).card < L.card :=
    (lt_of_le_of_lt card_image_le (Nat.find_spec lo)).trans_le size
  obtain ⟨g,gl,ng⟩ := not_subset.mp (fun h => lt.not_ge (card_le_card h))
  refine ⟨g,gl,?_⟩
  intro q small i hi e
  have le : t ≤ q := Nat.find_min' lo small
  obtain ⟨si,ge,ar⟩ := mem_filter.mp hi
  exact ng (mem_image.mpr ⟨i,mem_filter.mpr ⟨si,le.trans ge,ar⟩,e⟩)

lemma useNew (nv : v ∉ S) (_last : ∀ i ∈ S, r i < r v)
    (ok : fresh k H S f b r) (new : New k H S f b r g) :
    ∀ w, fresh k H (insert v S) (Function.update f v w) (Function.update b v g) r := by
  intro w q hq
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
    exact new q small i hi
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

end EfxRelay
open Finset EfxTickets EfxRelay

theorem efx_carried_walk_cycle {n m k : ℕ} (R H : Finset (Fin n)) (L : Finset (Fin m))
    (live : Fin n → Fin m → Prop) (A : Fin n → Fin n → Fin m → Prop)
    (pos : 0 < k) (size : k ≤ L.card)
    (non : ∃ v ∈ R, ∀ g ∈ L, live v g)
    (reset : ∀ v ∈ R, v ∈ H → ∀ g ∈ L, live v g)
    (out : ∀ v ∈ R, ∀ g ∈ L, live v g → ∃ w ∈ R, A v w g ∧ live w g) :
    ∃ (C : Finset (Fin n)) (f : Fin n → Fin n) (b : Fin n → Fin m), C.Nonempty ∧ C ⊆ R ∧
      (∀ i ∈ C, f i ∈ C ∧ A i (f i) (b i)) ∧ Set.InjOn f ↑C ∧
      (let T := C.filter fun i => i ∉ H ∧ f i ∈ H; k < T.card ∨ Set.InjOn b ↑T) := by
  classical
  let valid (S : Finset (Fin n)) := ∃ v ∈ R, v ∉ S ∧
    ∃ (f : Fin n → Fin n) (b : Fin n → Fin m) (r : Fin n → ℕ),
      Set.InjOn f ↑S ∧ (∀ i ∈ S, f i ∈ insert v S ∧ A i (f i) (b i) ∧
        r i < r (f i) ∧ r i < r v) ∧ fresh k H S f b r ∧
      ∃ g ∈ L, live v g ∧ New k H S f b r g
  let P := R.powerset.filter valid
  have base : P.Nonempty := by
    obtain ⟨x,hx,act⟩ := non
    obtain ⟨g,gl⟩ := card_pos.mp (pos.trans_le size)
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), x,hx,
      notMem_empty _,id,fun _ => g,fun _ => 0,?_,?_,?_,g,gl,act g gl,?_⟩⟩ <;>
        simp [fresh,recent,New]
  obtain ⟨S,hs,maximal⟩ := P.exists_max_image Finset.card base
  obtain ⟨sp,v,vr,nv,f,b,r,inj,step,hist,g,gl,act,new⟩ := mem_filter.mp hs
  have sub : insert v S ⊆ R := insert_subset vr (mem_powerset.mp sp)
  have last := fun i hi => (step i hi).2.2.2
  have keep := useNew nv last hist new
  obtain ⟨w,wr,arc,actw⟩ := out v vr g gl act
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
    · have eq (q : ℕ) : recent H (insert v S) F r' q = recent H (insert v S) F r q := by
        apply filter_congr
        intro i hi
        rw [old i hi]
      constructor
      · intro q
        rw [eq]
        exact keep w q
      by_cases wh : w ∈ H
      · have hi (i) (si : i ∈ insert v S) : r' i < r' w := by
          rw [old _ si,show r' w = _ from Function.update_self ..]
          rcases mem_insert.mp si with rfl|t
          · omega
          exact (last i t).trans (Nat.lt_succ_self _)
        obtain ⟨h,hl,hn⟩ := chooseNew (f:=F) (b:=B) size nw hi pos
        exact ⟨h,hl,reset w wr wh h hl,hn⟩
      refine ⟨g,gl,actw,?_⟩
      intro q
      have eq' : recent H (insert v S) F r q = recent H S f r q := by
        ext i
        by_cases h : i = v
        · simp [recent,h,nv,endF,wh]
        simp [recent,h,F]
      rw [eq,eq']
      intro small i mem
      rw [show B i = b i from Function.update_of_ne (fun e : i = v =>
         nv (e ▸ (mem_filter.mp mem).1)) _ _]
      exact new q small i mem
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
    exact lt_or_ge k _ |>.imp_right (keep w (r w))
