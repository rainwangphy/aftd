import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkArbitraryTwoPathIndexBlocks
import AFTD.Kb.Tcs.SimpleWalkPendantAllCoreLoadFormula
import AFTD.Kb.Tcs.SimpleWalkPendantRootAdditive
import AFTD.Kb.Tcs.SimpleWalkPendantIntermediateAdditive
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkMeanHitDirichletRec
import AFTD.Kb.Tcs.SimpleWalkMeanHitIso
import AFTD.Kb.Tcs.G

/-!
# simple_walk_pendant_resistance_potential_extension

Topic: graphs   Node: e0d87d80bf70

Provenance: helper lemma. AFTD fixed-order unicyclic hitting-time-index question OP-3056, following the all-pairs index in arXiv:2611.34295, Section 3.

A core decomposition H(x,y)=mR(x,y)+F(y)−F(x) extends over any new pendant path. On old vertices the potential gains qR(x,r), while the new vertices use the quadratic depth profile.
-/

open SplitArmBlocks
namespace CycleArmKernel

noncomputable def extendR {V : Type*} (q : ℕ) (r : V) (R : V → V → ℚ) : Fin q ⊕ V → Fin q ⊕ V → ℚ
  | .inl i,.inl j => |(j.val:ℚ)-i.val|
  | .inl i,.inr x => Depth i.val+R r x
  | .inr x,.inl i => Depth i.val+R x r
  | .inr x,.inr y => R x y

noncomputable def extendF {V : Type*} (q : ℕ) (M : ℚ) (r : V) (R : V → V → ℚ) (F : V → ℚ) : Fin q ⊕ V → ℚ
  | .inl i => F r+Q M q i.val
  | .inr x => F x+(q:ℚ)*R x r
def zeroIso {V : Type*} (G : SimpleGraph V) (r : V) : G ≃g tree_attach_pendant_path 0 G r where
  toEquiv := {
    toFun := Sum.inr
    invFun := Sum.elim Fin.elim0 id
    left_inv := fun _ => rfl
    right_inv := by rintro (i|v); exacts [Fin.elim0 i,rfl] }
  map_rel_iff' := by intros; rfl

end CycleArmKernel

open CycleArmKernel

theorem simple_walk_pendant_resistance_potential_extension {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (r : V)
    (q : ℕ) (hm : 0<G.edgeFinset.card) (R : V → V → ℚ) (F : V → ℚ)
    (hH : ∀ x y,simple_walk_mean_hit G x y=(G.edgeFinset.card:ℚ)*R x y+F y-F x)
    (x y : Fin q ⊕ V) :
    let M : ℚ := (G.edgeFinset.card+q : ℕ)
    simple_walk_mean_hit (tree_attach_pendant_path q G r) x y =
      M*extendR q r R x y + extendF q M r R F y-extendF q M r R F x := by
  by_cases hq : q=0
  · subst q
    rcases x with i|u
    · exact Fin.elim0 i
    rcases y with j|v
    · exact Fin.elim0 j
    have e := simple_walk_mean_hit_iso G _ (zeroIso G r) u v
    change simple_walk_mean_hit G u v=simple_walk_mean_hit (tree_attach_pendant_path 0 G r) (.inr u) (.inr v) at e
    simpa only [Nat.add_zero,extendR,extendF,Nat.cast_zero,zero_mul,add_zero] using e.symm.trans (hH u v)
  have hq' : 0<q := Nat.pos_of_ne_zero hq
  let M : ℚ := (G.edgeFinset.card+q:ℕ)
  let H := simple_walk_mean_hit (tree_attach_pendant_path q G r)
  let o : Fin q ⊕ V := .inr r
  have hz : R r r=0 := by
    have e := hH r r
    rw [(simple_walk_mean_hit_dirichlet_rec G r hc).1] at e
    have eqn : (G.edgeFinset.card:ℚ)*R r r=0 := by linarith only [e]
    exact (mul_eq_zero.mp eqn).resolve_left (by exact_mod_cast hm.ne')
  have io := (SplitArmBlocks.Arm q G r hc M rfl).1
  change ∀ i : Fin q,H (.inl i) o=M*Depth i.val-Q M q i.val ∧ H o (.inl i)=M*Depth i.val+Q M q i.val at io
  have core (u v : V) : H (.inr u) (.inr v)=
      M*R u v+(F v+(q:ℚ)*R v r)-(F u+(q:ℚ)*R u r) := by
    dsimp only [H,M]
    rw [simple_walk_pendant_all_core_load_formula G hc r u v q hq' hm,hH,hH,hH]
    push_cast
    field_simp [show (G.edgeFinset.card:ℚ)≠0 by exact_mod_cast hm.ne'] <;> ring
  have line (i j : Fin q) (hij : i.val≤j.val) :
      H (.inl i) (.inl j)=M*((j.val:ℚ)-i.val)+Q M q j.val-Q M q i.val ∧
      H (.inl j) (.inl i)=M*((j.val:ℚ)-i.val)+Q M q i.val-Q M q j.val := by
    obtain ⟨h₁,h₂⟩ := simple_walk_pendant_intermediate_additive q G r i j hc hij
    change H o (.inl j)=H o (.inl i)+H (.inl i) (.inl j) at h₁
    change H (.inl j) o=H (.inl j) (.inl i)+H (.inl i) o at h₂
    rw [(io j).2,(io i).2] at h₁
    rw [(io j).1,(io i).1] at h₂
    dsimp only [Depth] at h₁ h₂
    push_cast at h₁ h₂
    constructor <;> linarith only [h₁,h₂]
  change H x y=M*extendR q r R x y+extendF q M r R F y-extendF q M r R F x
  rcases x with i|u <;> rcases y with j|v <;> simp only [extendR,extendF]
  · rcases le_total i.val j.val with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
      linarith only [(line i j h).1]
    · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
      linarith only [(line j i h).2]
  · obtain ⟨_,h⟩ := simple_walk_pendant_root_additive q G r v i hc
    change H (.inl i) (.inr v)=H (.inl i) o+H (.inr r) (.inr v) at h
    rw [(io i).1,core,hz] at h
    linarith only [h]
  · obtain ⟨h,_⟩ := simple_walk_pendant_root_additive q G r u j hc
    change H (.inr u) (.inl j)=H (.inr u) (.inr r)+H o (.inl j) at h
    rw [core,(io j).2,hz] at h
    linarith only [h]
  · exact core u v
