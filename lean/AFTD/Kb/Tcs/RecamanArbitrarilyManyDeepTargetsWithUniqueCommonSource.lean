import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanRigidPeeling
import AFTD.Kb.Tcs.RecamanFloorAreaCharge
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.RecamanLevelArea
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.C

/-!
# recaman_arbitrarily_many_deep_targets_with_unique_common_source

Topic: combinatorics   Node: 5f742c9b51fa

Provenance: original. Related work: OP-2872, https://arxiv.org/html/2612.03291v1, §§5, 7 and 9. The finite sign-walk and area witness are from the paper. These structural statements concern the internal matching route.

For any m there is a finite sign walk with m distinct deep witnessed rises, each of which has exactly one witness and all of whose witnesses are the initial vertex.
-/

namespace RecamanCommonSource

def headTable : Array (ℤ × ℤ) := #[(0,0),(1,0),(2,1),(1,3),(0,4),(-1,4),(0,3),(-1,3),(-2,2),(-1,0),(0,-1)]
def cycleTable : Array (ℤ × ℤ) := #[(1,-1),(2,0),(1,2),(0,3),(-1,3),(-2,2),(-1,0),(0,-1)]
def head (n : Nat) := headTable[n]?.getD (0,0)
def phase (n : Nat) := cycleTable[n]?.getD (0,0)
def coord (n : Nat) := if n<11 then head n else phase ((n-11)%8)

def edge (x y : ℤ × ℤ) : Prop :=
  (y.1=x.1+1 ∨ y.1=x.1-1) ∧ y.2=x.2+x.1

instance {x y : ℤ × ℤ} : Decidable (edge x y) := by unfold edge; infer_instance

theorem head_step : ∀ i : Fin 11, edge (head i.val) (if i.val+1<11 then head (i.val+1) else phase 0) := by
  decide +kernel

theorem cycle_step : ∀ i : Fin 8, edge (phase i.val) (phase ((i.val+1)%8)) := by decide +kernel

theorem coord_step (k : Nat) : edge (coord k) (coord (k+1)) := by
  by_cases early : k<11
  · have he := head_step ⟨k,early⟩
    by_cases e : k+1<11
    · simpa [coord,early,e] using he
    · have eq : k=10 := by omega
      subst k
      decide +kernel
  · have e : ¬k+1<11 := by omega
    let i : Fin 8 := ⟨(k-11)%8,Nat.mod_lt _ (by decide)⟩
    have st := cycle_step i
    have eq : (k+1-11)%8=(((k-11)%8)+1)%8 := by omega
    simpa only [coord,if_neg early,if_neg e,eq,i] using st

theorem origin (k : Nat) (h : (coord k).1=0) (a : (coord k).2=0) : k=0 := by
  have before : ∀ i : Fin 11, (head i.val).1=0 → (head i.val).2=0 → i.val=0 := by decide +kernel
  have never : ∀ i : Fin 8, (phase i.val).1=0 → (phase i.val).2=0 → False := by decide +kernel
  by_cases e : k<11
  · exact before ⟨k,e⟩ (by simpa [coord,e] using h) (by simpa [coord,e] using a)
  · exact (never ⟨(k-11)%8,Nat.mod_lt _ (by decide)⟩ (by simpa [coord,e] using h)
      (by simpa [coord,e] using a)).elim

theorem coordinates (i : Nat) : coord (11+8*i)=(1,-1) ∧ (coord ((11+8*i)+1)).1=2 := by
  have a : ¬11+8*i<11 := by omega
  have b : ¬11+8*i+1<11 := by omega
  have c : (11+8*i-11)%8=0 := by omega
  have d : (11+8*i+1-11)%8=1 := by omega
  simp only [coord,if_neg a,if_neg b,c,d]
  decide +kernel

def path (N : Nat) (i : Fin (N+1)) : ℤ := (coord i.val).1

theorem area (N : Nat) (i : Fin (N+1)) : recaman_level_area (path N) 0 i=(coord i.val).2 := by
  induction i using Fin.induction with
  | zero =>
    have empty : Finset.Ico (0:Fin (N+1)) 0=∅ := by simp
    simp [recaman_level_area,empty,coord,head,headTable]
  | succ j ih =>
    rw [recaman_level_area_step,ih]
    have eq := (coord_step j.val).2
    change (coord j.val).2+((coord j.val).1-0)=(coord (j.val+1)).2
    omega

theorem family (m : Nat) : ∃ (N : Nat) (u : Fin (N+1) → ℤ) (f : Fin m → Fin N),
    finite_walk N u ∧ Function.Injective f ∧ ∀ j,
      f j∈finite_walk_witnessed_up_steps u \ recaman_shallow_witness_targets u ∧
      ∀ s : Fin (N+1), finite_walk_witness u s (f j) ↔ s=0 := by
  classical
  let N := 12+8*m
  let u := path N
  let f := fun j : Fin m => (⟨11+8*j.val,by dsimp [N]; have := j.isLt; omega⟩ : Fin N)
  refine ⟨N,u,f,fun t => (coord_step t.val).1,?_,?_⟩
  · intro i j e
    have h := congrArg Fin.val e
    change 11+8*i.val=11+8*j.val at h
    apply Fin.ext
    omega
  · intro j
    let t := f j
    obtain ⟨xy,up⟩ := coordinates j.val
    have hh := congrArg Prod.fst xy
    have aa := congrArg Prod.snd xy
    have h0 : u 0=0 := by change (coord 0).1=0; decide +kernel
    have ht : u t.castSucc=1 := hh
    have ar : recaman_level_area u 0 t.castSucc= -1 := (area N t.castSucc).trans aa
    have base : recaman_level_area u 0 0=0 := by simp [recaman_level_area]
    have pos : (0:Fin (N+1))<t.castSucc := by change 0<11+8*j.val; omega
    have hit : finite_walk_witness u 0 t := by
      refine ⟨pos,by omega,?_⟩
      have eq := recaman_level_area_difference u 0 pos.le
      rw [ar,base] at eq
      rw [h0]; omega
    have unique (s : Fin (N+1)) (ws : finite_walk_witness u s t) : s=0 := by
      have sh : u s=0 := by have := ws.2.1; omega
      have bal := recaman_level_area_difference u (u s) ws.1.le
      rw [ws.2.2,sh,ar,area N s] at bal
      exact Fin.ext (origin s.val sh (by omega))
    have rise : u t.succ=u t.castSucc+1 := by change (coord ((11+8*j.val)+1)).1=u t.castSucc+1; omega
    have witnessed : t∈finite_walk_witnessed_up_steps u := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rise,0,hit⟩
    have deep : t∉recaman_shallow_witness_targets u := by
      intro e
      obtain ⟨_,s,ws,_,bound⟩ := Finset.mem_filter.mp e
      obtain rfl := unique s ws
      let i : Fin (N+1) := ⟨2,by dsimp [N]; omega⟩
      let k : Fin (N+1) := ⟨5,by dsimp [N]; omega⟩
      have forced := bound i k (Fin.zero_le _) (by change 2≤5; decide)
        (by change 5≤11+8*j.val; omega)
      have high : u i=2 := by change (coord 2).1=2; decide +kernel
      have low : u k= -1 := by change (coord 5).1= -1; decide +kernel
      omega
    exact ⟨Finset.mem_sdiff.mpr ⟨witnessed,deep⟩,fun s => ⟨unique s,fun e => e ▸ hit⟩⟩

end RecamanCommonSource

theorem recaman_arbitrarily_many_deep_targets_with_unique_common_source (m : Nat) : ∃ (N : Nat) (u : Fin (N+1) → ℤ) (f : Fin m → Fin N),
    finite_walk N u ∧ Function.Injective f ∧ ∀ j,
      f j∈finite_walk_witnessed_up_steps u \ recaman_shallow_witness_targets u ∧
      ∀ s : Fin (N+1), finite_walk_witness u s (f j) ↔ s=0 := RecamanCommonSource.family m
