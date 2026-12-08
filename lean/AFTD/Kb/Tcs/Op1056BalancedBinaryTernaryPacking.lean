import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056PackingLargerThanCover
import AFTD.Kb.Tcs.SimpleGraphHasWellCoveredPowers
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs

/-!
# op1056_balanced_binary_ternary_packing

Topic: combinatorics   Node: a50c5a71d9d9

Provenance: original. Related work: OP-1056, https://arxiv.org/html/2611.03956 §5.2. Allocate two consecutive row-pair slots to each binary column and one to each ternary column in a six-pair cycle. A fixed pair collides at most m times. A three-row comparator covers by pigeonhole on these same coordinates.

Let b and c be the numbers of binary and ternary factors in any finite product of complete graphs of sizes at least two. If 2b+c≤6m, 3m<b+c and m>0, some positive power is not well-covered.
-/

namespace WCPFourRows
open Finset

def small : Fin 3 → Fin 3 → Fin 2 := ![![0,0,1],![0,1,0],![1,0,0]]
def binary : Fin 3 → Fin 4 → Fin 2 := ![![0,0,1,1],![0,1,0,1],![0,1,1,0]]
def ternary : Fin 6 → Fin 4 → Fin 3 :=
  ![![0,0,1,2],![1,2,0,0],![0,1,0,2],![1,0,2,0],![0,1,2,0],![1,0,0,2]]
theorem small_surj : ∀ k,Function.Surjective (small k) := by decide +kernel
theorem small_unique : ∀ (u v i j : Fin 3),u ≠ v → small i u=small i v → small j u=small j v → i=j := by decide +kernel
theorem tern_unique : ∀ (u v : Fin 4) (i j : Fin 6),u ≠ v → ternary i u=ternary i v →
    ternary j u=ternary j v → i=j := by decide +kernel
theorem bit_slot : ∀ (u v : Fin 4) (k : Fin 3),u ≠ v → binary k u=binary k v →
    ∃ r : Fin 2,ternary ⟨2*k.val+r.val,by have := k.isLt; have := r.isLt; omega⟩ u=
       ternary ⟨2*k.val+r.val,by have := k.isLt; have := r.isLt; omega⟩ v := by decide +kernel

theorem phase {ι : Type*} (E : Finset ι) (pos : E → ℕ) (inj : Function.Injective pos)
    (s m : ℕ) (sp : 0 < s) (bound : ∀ i,pos i < s*m) (same : ∀ i j,pos i%s=pos j%s) :
    E.card ≤ m := by
  let f (i : E) : Fin m := ⟨pos i/s,(Nat.div_lt_iff_lt_mul sp).mpr (by simpa [Nat.mul_comm] using bound i)⟩
  have fi : Function.Injective f := by
    intro x y h; apply inj
    have div : pos x/s=pos y/s := congrArg Fin.val h
    have a:=Nat.mod_add_div (pos x) s; have b:=Nat.mod_add_div (pos y) s
    rw [same x y,div] at a
    exact a.symm.trans b
  simpa using Fintype.card_le_of_injective f fi

end WCPFourRows

open WCPFourRows Finset in
theorem op1056_balanced_binary_ternary_packing (t m : ℕ) (a : Fin t → ℕ)
    (lo : ∀ i,2 ≤ a i) (hm : 0 < m)
    (packing : 2*(univ.filter (fun i => a i=2)).card+(univ.filter (fun i => a i=3)).card ≤ 6*m)
    (cover : 3*m < (univ.filter (fun i => a i ≤ 3)).card) :
    ¬simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a) := by
  classical
  let B:=univ.filter (fun i => a i=2)
  let T:=univ.filter (fun i => a i=3)
  let L:=univ.filter (fun i => a i ≤ 3)
  let b:=B.card
  let c:=T.card
  let eB : B ≃ Fin b := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let eT : T ≃ Fin c := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let phaseB (i : B) : Fin 3 := ⟨(eB i).val%3,Nat.mod_lt _ (by decide)⟩
  let tag (v : ℕ) : Fin 6 := ⟨v%6,Nat.mod_lt _ (by decide)⟩
  let C (u : Fin 3) (i : Fin t) : Fin (a i) :=
    if h : i∈B then Fin.castLE (lo i) (small (phaseB ⟨i,h⟩) u) else ⟨u.val,by
      have no : a i ≠ 2 := fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)
      have := u.isLt; have := lo i; omega⟩
  let D (u : Fin 4) (i : Fin t) : Fin (a i) :=
    if h : i∈B then Fin.castLE (lo i) (binary (phaseB ⟨i,h⟩) u)
    else if z : i∈T then Fin.castLE (show 3 ≤ a i from (mem_filter.mp z).2.ge) (ternary (tag (2*b+(eT ⟨i,z⟩).val)) u)
    else ⟨u.val,by
      have no : a i ≠ 2 := fun eq => h (mem_filter.mpr ⟨mem_univ _,eq⟩)
      have nt : a i ≠ 3 := fun eq => z (mem_filter.mpr ⟨mem_univ _,eq⟩)
      have := u.isLt; have := lo i; omega⟩
  change 2*b+c ≤ 6*m at packing
  change 3*m < L.card at cover
  have dim : L.card ≤ t := by simpa using card_le_univ L
  have ct (x y : (i : Fin t) → Fin (a i)) :
      (univ.filter (fun i => x i=y i)).card+hammingDist x y=t := by
    simpa [hammingDist] using card_filter_add_card_filter_not (s:=(univ : Finset (Fin t))) (fun i => x i=y i)
  let r:=t-(m+1)
  intro wc
  apply op1056_packing_larger_than_cover a (show 3 < 4 by decide) C D _ _ _ (wc r (by dsimp [r]; omega))
  · intro u v ne
    let E:=univ.filter (fun i => C u i=C v i)
    have mem (i : E) : i.val∈B := by
      by_contra no
      exact ne (Fin.ext (by simpa [C,no] using congrArg Fin.val (mem_filter.mp i.property).2))
    let idx (i : E):=(eB ⟨i.val,mem i⟩).val
    have eq (i : E) : small (phaseB ⟨i.val,mem i⟩) u=small (phaseB ⟨i.val,mem i⟩) v := by
      apply Fin.ext
      simpa [C,mem i] using congrArg Fin.val (mem_filter.mp i.property).2
    have size : E.card ≤ m := phase E idx (fun x y h =>
      Subtype.ext (congrArg (fun z : B => z.val) (eB.injective (Fin.ext h)))) 3 m (by decide)
      (fun i => by have := (eB ⟨i.val,mem i⟩).isLt; change _ < 3*m; dsimp [idx]; omega)
      (fun i j => congrArg Fin.val (small_unique _ _ _ _ ne (eq i) (eq j)))
    have h:=ct (C u) (C v)
    change E.card+hammingDist (C u) (C v)=t at h
    dsimp [r]; omega
  · intro x
    have hit (i : L) : ∃ u,x i.val=C u i.val := by
      by_cases h : i.val∈B
      · have s2 : a i.val=2 := (mem_filter.mp h).2
        let v : Fin 2 := ⟨(x i.val).val,(x i.val).isLt.trans_le s2.le⟩
        obtain ⟨u,eq⟩:=small_surj (phaseB ⟨i.val,h⟩) v
        exact ⟨u,Fin.ext (by simpa [C,h,v] using congrArg Fin.val eq.symm)⟩
      · let u : Fin 3:=⟨(x i.val).val,(x i.val).isLt.trans_le (mem_filter.mp i.property).2⟩
        exact ⟨u,Fin.ext (by simp [C,h,u])⟩
    choose row good using hit
    have load : Fintype.card (Fin 3)*m < Fintype.card L := by simpa using cover
    obtain ⟨u,hu⟩:=Fintype.exists_lt_card_fiber_of_mul_lt_card (f:=row) load
    have sc : (univ.filter (fun i : L => row i=u)).card ≤ (univ.filter (fun i => x i=C u i)).card := by
      apply card_le_card_of_injOn Subtype.val
      · intro i hi
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2 ▸ good i⟩
      · exact fun _ _ _ _ => Subtype.ext
    have := ct x (C u); exact ⟨u,by dsimp [r]; omega⟩
  · intro u v ne
    let E:=univ.filter (fun i => D u i=D v i)
    have slot (i : E) : ∃ z : ℕ,z < 2*b+c ∧ ternary (tag z) u=ternary (tag z) v ∧
        ((∃ h : i.val∈B,z/2=(eB ⟨i.val,h⟩).val ∧ z < 2*b) ∨
         ∃ h : i.val∈T,z=2*b+(eT ⟨i.val,h⟩).val) := by
      have agree:=congrArg Fin.val (mem_filter.mp i.property).2
      by_cases h : i.val∈B
      · let j:=eB ⟨i.val,h⟩
        let w:=phaseB ⟨i.val,h⟩
        have matchB : binary w u=binary w v := Fin.ext (by simpa [D,h,w] using agree)
        obtain ⟨l,hit⟩:=bit_slot u v w ne matchB
        let z:=2*j.val+l.val
        have v6 : (tag z).val=2*w.val+l.val := by
          change (2*j.val+l.val)%6=2*(j.val%3)+l.val
          have := l.isLt; omega
        have jt : j.val < b := j.isLt
        have lt : z < 2*b := by dsimp [z]; have := l.isLt; omega
        refine ⟨z,by omega,?_,Or.inl ⟨h,?_,lt⟩⟩
        · have et : tag z=(⟨2*w.val+l.val,by have := w.isLt; have := l.isLt; omega⟩ : Fin 6) := Fin.ext v6
          rw [et]; exact hit
        · dsimp [z,j]; have := l.isLt; omega
      · by_cases q : i.val∈T
        · let z:=2*b+(eT ⟨i.val,q⟩).val
          refine ⟨z,by have := (eT ⟨i.val,q⟩).isLt; dsimp [z]; omega,?_,Or.inr ⟨q,rfl⟩⟩
          exact Fin.ext (by simpa [D,h,q,z] using agree)
        · exact (ne (Fin.ext (by simpa [D,h,q] using agree))).elim
    choose pos bound hit src using slot
    have inject : Function.Injective pos := by
      intro i j eq
      rcases src i with ⟨hi,ei,li⟩|⟨hi,ei⟩ <;> rcases src j with ⟨hj,ej,lj⟩|⟨hj,ej⟩
      · exact Subtype.ext (congrArg (fun x : B => x.val) (eB.injective (Fin.ext (ei.symm.trans ((congrArg (·/2) eq).trans ej)))))
      · omega
      · omega
      · have valEq : (eT ⟨i.val,hi⟩).val=(eT ⟨j.val,hj⟩).val := by omega
        exact Subtype.ext (congrArg (fun x : T => x.val) (eT.injective (Fin.ext valEq)))
    have size:=phase E pos inject 6 m (by decide) (fun i => (bound i).trans_le packing)
      (fun i j => congrArg Fin.val (tern_unique _ _ _ _ ne (hit i) (hit j)))
    have h:=ct (D u) (D v)
    change E.card+hammingDist (D u) (D v)=t at h
    dsimp [r]; omega
