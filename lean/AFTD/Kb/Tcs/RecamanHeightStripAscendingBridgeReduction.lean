import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# recaman_height_strip_ascending_bridge_reduction

Topic: combinatorics   Node: eb7b7ca66f2c

Provenance: helper lemma. OP-2872, arXiv:2612.03291v1 §7. Finite sign walks and the witness–descent conjecture.

Every finite sign walk in a strip of height H can be embedded in a walk starting at zero, ending at H, and never leaving that strip. The resulting walk has exactly as many descents and at least as many witnessed rises.
-/

namespace RecamanNormalizedWalk
def front {N : Nat} (u : Fin (N+1) → Int) : Fin (N+2) → Int := Fin.cases (u 0-1) u
def back {N : Nat} (u : Fin (N+1) → Int) : Fin (N+2) → Int := Fin.lastCases (u (Fin.last N)+1) u

@[simp] theorem front_z {N : Nat} (u : Fin (N+1) → Int) : front u 0=u 0-1 := rfl
@[simp] theorem front_s {N : Nat} (u : Fin (N+1) → Int) (i : Fin (N+1)) : front u i.succ=u i := rfl
@[simp] theorem back_l {N : Nat} (u : Fin (N+1) → Int) : back u (Fin.last (N+1))=u (Fin.last N)+1 := by simp [back]
@[simp] theorem back_c {N : Nat} (u : Fin (N+1) → Int) (i : Fin (N+1)) : back u i.castSucc=u i := by simp [back]
theorem front_walk {N : Nat} (u : Fin (N+1) → Int) (hu : finite_walk N u) :
    finite_walk (N+1) (front u) := by
  intro t
  refine Fin.cases ?_ (fun i => ?_) t
  · left
    change u 0=u 0-1+1;omega
  · exact hu i

theorem back_walk {N : Nat} (u : Fin (N+1) → Int) (hu : finite_walk N u) :
    finite_walk (N+1) (back u) := by
  intro t
  refine Fin.lastCases ?_ (fun i => ?_) t
  · left
    simpa only [Fin.succ_last,back_l,back_c]
  · simpa only [Fin.succ_castSucc,back_c] using hu i

theorem front_witness {N : Nat} (u : Fin (N+1) → Int) (s : Fin (N+1)) (t : Fin N)
    (h : finite_walk_witness u s t) : finite_walk_witness (front u) s.succ t.succ := by
  obtain ⟨lt,lev,area⟩:=h
  change s.val<t.val at lt
  refine ⟨show s.val+1 < t.val+1 by omega,lev,?_⟩
  rw [←area]
  symm
  apply Finset.sum_bij (fun (i : Fin (N+1)) _ => i.succ)
  · intro i hi
    obtain ⟨l,r⟩:=Finset.mem_Ico.mp hi
    change s.val ≤ i.val at l
    change i.val < t.val at r
    exact Finset.mem_Ico.mpr ⟨show s.val+1 ≤ i.val+1 by omega,show i.val+1 < t.val+1 by omega⟩
  · intro a _ b _ e; exact Fin.succ_inj.mp e
  · intro z hz
    obtain ⟨l,r⟩:=Finset.mem_Ico.mp hz
    have ze : z.val≠0 := by change s.val+1 ≤ z.val at l; omega
    let i : Fin (N+1):=⟨z.val-1,by have := z.isLt;omega⟩
    have ie : i.succ=z := Fin.ext (by dsimp [i];omega)
    change s.val+1≤z.val at l
    change z.val<t.val+1 at r
    exact ⟨i,Finset.mem_Ico.mpr ⟨show s.val≤z.val-1 by omega,show z.val-1<t.val by omega⟩,ie⟩
  · intro i _;rfl

theorem back_witness {N : Nat} (u : Fin (N+1) → Int) (s : Fin (N+1)) (t : Fin N)
    (h : finite_walk_witness u s t) : finite_walk_witness (back u) s.castSucc t.castSucc := by
  obtain ⟨lt,lev,area⟩:=h
  refine ⟨lt,by simpa only [back_c] using lev,?_⟩
  rw [←area]
  symm
  apply Finset.sum_bij (fun (i : Fin (N+1)) _ => i.castSucc)
  · intro i hi
    obtain ⟨l,r⟩:=Finset.mem_Ico.mp hi
    exact Finset.mem_Ico.mpr ⟨l,r⟩
  · intro a _ b _ e;exact Fin.castSucc_inj.mp e
  · intro z hz
    obtain ⟨l,r⟩:=Finset.mem_Ico.mp hz
    let i : Fin (N+1):=⟨z.val,by change z.val<t.val at r;have := t.isLt;omega⟩
    exact ⟨i,Finset.mem_Ico.mpr ⟨l,r⟩,rfl⟩
  · intro i _;simp [back]

theorem front_marks {N : Nat} (u : Fin (N+1) → Int) :
    (finite_walk_witnessed_up_steps u).card ≤ (finite_walk_witnessed_up_steps (front u)).card := by
  classical
  apply Finset.card_le_card_of_injOn Fin.succ
  · intro t ht
    obtain ⟨up,s,w⟩:=(Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,up,
      s.succ,front_witness u s t w⟩
  · intro a _ b _ e;exact Fin.succ_inj.mp e

theorem back_marks {N : Nat} (u : Fin (N+1) → Int) :
    (finite_walk_witnessed_up_steps u).card ≤ (finite_walk_witnessed_up_steps (back u)).card := by
  classical
  apply Finset.card_le_card_of_injOn Fin.castSucc
  · intro t ht
    obtain ⟨up,s,w⟩:=(Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [Fin.succ_castSucc,back_c] using up,
      s.castSucc,back_witness u s t w⟩
  · intro a _ b _ e;exact Fin.castSucc_inj.mp e

theorem front_down {N : Nat} (u : Fin (N+1) → Int) :
    (finite_walk_down_steps (front u)).card=(finite_walk_down_steps u).card := by
  classical
  have e : finite_walk_down_steps (front u)=(finite_walk_down_steps u).image Fin.succ := by
    ext t
    refine Fin.cases ?_ (fun i => ?_) t
    · rw [Finset.mem_image]
      simp only [finite_walk_down_steps,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · intro h;change u 0=u 0-1-1 at h;omega
      · rintro ⟨x,_,e⟩;exact (Fin.succ_ne_zero x e).elim
    · rw [Finset.mem_image]
      simp only [finite_walk_down_steps,Finset.mem_filter,Finset.mem_univ,true_and,Fin.succ_inj]
      exact ⟨fun h => ⟨i,h,rfl⟩,fun ⟨x,h,e⟩ => e ▸ h⟩
  rw [e,Finset.card_image_of_injective _ (Fin.succ_injective _)]

theorem back_down {N : Nat} (u : Fin (N+1) → Int) :
    (finite_walk_down_steps (back u)).card=(finite_walk_down_steps u).card := by
  classical
  have e : finite_walk_down_steps (back u)=(finite_walk_down_steps u).image Fin.castSucc := by
    ext t
    refine Fin.lastCases ?_ (fun i => ?_) t
    · simp [finite_walk_down_steps,back];omega
    · rw [Finset.mem_image]
      simp only [finite_walk_down_steps,Finset.mem_filter,Finset.mem_univ,true_and,Fin.succ_castSucc,back_c,Fin.castSucc_inj]
      exact ⟨fun h => ⟨i,h,rfl⟩,fun ⟨x,h,e⟩ => e ▸ h⟩
  rw [e,Finset.card_image_of_injective _ (Fin.castSucc_injective _)]
end RecamanNormalizedWalk
namespace RecamanNormalizedWalk
def strip {N : Nat} (u : Fin (N+1) → Int) (b e : Int) : Prop := ∀ i, b≤u i ∧ u i≤e
def dominates {N M : Nat} (v : Fin (M+1) → Int) (u : Fin (N+1) → Int) : Prop :=
  (finite_walk_down_steps v).card=(finite_walk_down_steps u).card ∧
  (finite_walk_witnessed_up_steps u).card≤(finite_walk_witnessed_up_steps v).card

theorem floor_pad (p : Nat) {N : Nat} (u : Fin (N+1) → Int) (walk : finite_walk N u)
    (b e : Int) (bd : strip u b e) (start : u 0=b+p) :
    ∃ (M : Nat) (v : Fin (M+1) → Int), finite_walk M v ∧ strip v b e ∧
      v 0=b ∧ v (Fin.last M)=u (Fin.last N) ∧ dominates v u := by
  induction p generalizing N with
  | zero => exact ⟨N,u,walk,bd,by simpa using start,rfl,rfl,le_rfl⟩
  | succ p ih =>
    have fs : strip (front u) b e := by
      intro i
      refine Fin.cases ?_ (fun j => bd j) i
      have z:=bd 0
      change b≤u 0-1 ∧ u 0-1≤e
      omega
    have first : front u 0=b+p := by rw [front_z,start];push_cast;ring
    obtain ⟨M,v,hv,bv,sv,ev,dd,ww⟩:=ih (front u) (front_walk _ walk) fs first
    exact ⟨M,v,hv,bv,sv,ev,dd.trans (front_down u),(front_marks u).trans ww⟩

theorem ceiling_pad (q : Nat) {N : Nat} (u : Fin (N+1) → Int) (walk : finite_walk N u)
    (b e : Int) (bd : strip u b e) (last : u (Fin.last N)+q=e) :
    ∃ (M : Nat) (v : Fin (M+1) → Int), finite_walk M v ∧ strip v b e ∧
      v 0=u 0 ∧ v (Fin.last M)=e ∧ dominates v u := by
  induction q generalizing N with
  | zero => exact ⟨N,u,walk,bd,rfl,by simpa using last,rfl,le_rfl⟩
  | succ q ih =>
    have bs : strip (back u) b e := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have z:=bd (Fin.last N)
        rw [back_l]
        omega
      · rw [back_c];exact bd j
    have final : back u (Fin.last (N+1))+q=e := by rw [back_l];omega
    obtain ⟨M,v,hv,bv,sv,ev,dd,ww⟩:=ih (back u) (back_walk _ walk) bs final
    have fst : back u 0=u 0 := back_c u 0
    exact ⟨M,v,hv,bv,sv.trans fst,ev,dd.trans (back_down u),(back_marks u).trans ww⟩

def translate {N : Nat} (u : Fin (N+1) → Int) (b : Int) (i : Fin (N+1)) := u i-b

theorem translate_witness {N : Nat} (u : Fin (N+1) → Int) (b : Int) (s : Fin (N+1)) (t : Fin N) :
    finite_walk_witness (translate u b) s t ↔ finite_walk_witness u s t := by
  have v (x y : Int) : x-b-(y-b)=x-y := by ring
  simp only [finite_walk_witness,translate,v]
  constructor <;> rintro ⟨h,k,a⟩ <;> exact ⟨h,by omega,a⟩

theorem translate_dominates {N : Nat} (u : Fin (N+1) → Int) (b : Int) : dominates (translate u b) u := by
  classical
  have d : finite_walk_down_steps (translate u b)=finite_walk_down_steps u := by
    apply Finset.ext
    intro t
    constructor
    · intro h
      have q:=(Finset.mem_filter.mp h).2
      change u t.succ-b=u t.castSucc-b-1 at q
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,show u t.succ=u t.castSucc-1 by omega⟩
    · intro h
      have q:=(Finset.mem_filter.mp h).2
      change u t.succ=u t.castSucc-1 at q
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,show u t.succ-b=u t.castSucc-b-1 by omega⟩
  have w : finite_walk_witnessed_up_steps (translate u b)=finite_walk_witnessed_up_steps u := by
    ext t
    simp only [finite_walk_witnessed_up_steps,Finset.mem_filter,Finset.mem_univ,true_and,translate_witness,translate]
    constructor <;> rintro ⟨q,h⟩ <;> exact ⟨by omega,h⟩
  exact ⟨congrArg Finset.card d,le_of_eq (congrArg Finset.card w.symm)⟩
end RecamanNormalizedWalk

theorem recaman_height_strip_ascending_bridge_reduction {N : Nat} (u : Fin (N+1) → Int)
    (walk : finite_walk N u) (b : Int) (H : Nat) (bounds : ∀ i, b≤u i ∧ u i≤b+H) :
    ∃ (M : Nat) (v : Fin (M+1) → Int), finite_walk M v ∧ v 0=0 ∧ v (Fin.last M)=H ∧
      (∀ i, 0≤v i ∧ v i≤H) ∧ (finite_walk_down_steps v).card=(finite_walk_down_steps u).card ∧
      (finite_walk_witnessed_up_steps u).card≤(finite_walk_witnessed_up_steps v).card := by
  let p:=(u 0-b).toNat
  have sp : u 0=b+p := by have := (bounds 0).1;dsimp [p];omega
  obtain ⟨K,y,hy,byd,ys,ye,dd,ww⟩:=RecamanNormalizedWalk.floor_pad p u walk b (b+H) bounds sp
  let q:=(b+H-y (Fin.last K)).toNat
  have eq : y (Fin.last K)+q=b+H := by have := (byd (Fin.last K)).2;dsimp [q];omega
  obtain ⟨M,z,hz,bz,zs,ze,dz,wz⟩:=RecamanNormalizedWalk.ceiling_pad q y hy b (b+H) byd eq
  let v:=RecamanNormalizedWalk.translate z b
  obtain ⟨dv,wv⟩:=RecamanNormalizedWalk.translate_dominates z b
  refine ⟨M,v,?_,?_,?_,?_,dv.trans (dz.trans dd),ww.trans (wz.trans wv)⟩
  · intro t;rcases hz t with up|down
    · left;dsimp [v,RecamanNormalizedWalk.translate];omega
    · right;dsimp [v,RecamanNormalizedWalk.translate];omega
  · dsimp [v,RecamanNormalizedWalk.translate];omega
  · dsimp [v,RecamanNormalizedWalk.translate];omega
  · intro i;have br:=bz i;dsimp [v,RecamanNormalizedWalk.translate];omega
