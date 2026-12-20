import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeHoleDominatedFarRegionOfLengthAtLeastEight
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeHoleFourSiteGateComplete
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeHoleFarRegionLossExitOnAnyGateWidthSet
import AFTD.Kb.Tcs.PkFreeHoleMaximumGapGuardHandoff
import AFTD.Kb.Tcs.PkFreeHoleDominatedRegionLossExitOnAnyFourSites
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfAntipodalOrAlternatingExits
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Bit
import AFTD.Kb.Tcs.F

/-!
# pk_free_hole_far_region_of_near_five_site_exit

Topic: graphs   Node: 0f3a7f7286b3

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1. Continuations of the middle-hole argument using the guarded-subdivision checker. Experiments 69438, 70376, 70377.

In a connected graph without an induced path on k vertices, k at least eight, let R be connected, disjoint and anticomplete to an induced k-cycle. Every vertex outside R with a neighbor in R has a cycle neighbor. Suppose one such vertex has cycle neighbors exactly 0, 1 and 4. Then cops on 3 through k minus one can catch a robber starting anywhere in R.
-/

namespace Op606Guard.Hand
set_option maxRecDepth 16000
set_option maxHeartbeats 65000000
def startTeam : Team 8 := ![0,1,6,7,8]
def data := mark (mark (mark (initial 8) 8 19) 9 256) 10 512
def sub0 : Cert 8 := (.branch 14 6 (.branch 14 2 (.branch 14 9 (.branch 14 11 (.path ![3, 12, 11, 14, 9, 8, 0, 7] 7 true) (.path ![11, 12, 2, 14, 9, 8, 0, 7] 7 true)) (.path ![3, 2, 14, 6, 7, 0, 8, 9] 3 false)) (.branch 14 4 (.path ![2, 12, 13, 14, 4, 8, 0, 7] 7 true) (.path ![2, 3, 4, 8, 0, 7, 6, 14] 5 true))) (.branch 14 9 (.path ![3, 12, 6, 7, 0, 8, 9, 14] 2 false) (.branch 14 2 (.path ![9, 8, 0, 7, 6, 12, 2, 14] 3 true) (.branch 14 4 (.path ![2, 12, 6, 7, 0, 8, 4, 14] 2 false) (.branch 14 11 (.path ![9, 8, 0, 7, 6, 12, 11, 14] 3 true) (.path ![14, 13, 12, 11, 4, 8, 0, 7] 7 true))))))
def sub1 : Cert 8 := (.branch 14 4 (.branch 14 10 (.branch 14 2 (.branch 14 9 (.branch 14 11 (.path ![3, 12, 11, 14, 9, 8, 0, 7] 7 true) (.path ![11, 12, 2, 14, 9, 8, 0, 7] 7 true)) (.path ![3, 2, 14, 10, 9, 8, 0, 7] 7 true)) (.path ![2, 12, 10, 14, 4, 8, 0, 7] 7 true)) (.path ![10, 12, 13, 14, 4, 8, 0, 7] 7 true)) (.branch 14 11 (.branch 14 2 (.branch 14 6 (.branch 14 9 (.path ![3, 12, 11, 14, 9, 8, 0, 7] 7 true) (.path ![3, 2, 14, 6, 7, 0, 8, 9] 3 false)) (.path ![6, 7, 0, 8, 4, 3, 2, 14] 0 false)) (.path ![2, 13, 14, 11, 4, 8, 0, 7] 7 true)) (.path ![14, 13, 12, 11, 4, 8, 0, 7] 7 true)))
def sub2 : Cert 8 := (.branch 13 10 (.branch 13 2 (.path ![2, 13, 10, 11, 4, 8, 0, 7] 7 true) (.next ![3, 12, 0, 7, 8] 8 sub0)) (.branch 13 2 (.next ![3, 12, 0, 7, 8] 8 sub1) (.next ![3, 12, 0, 7, 8] 8 sub0)))
def sub3 : Cert 8 := (.branch 14 9 (.path ![11, 5, 13, 14, 9, 8, 0, 7] 7 true) (.branch 14 6 (.branch 14 12 (.path ![9, 8, 0, 7, 6, 14, 12, 11] 3 true) (.path ![9, 8, 0, 7, 6, 14, 13, 12] 3 true)) (.path ![9, 8, 0, 7, 6, 5, 13, 14] 3 true)))
def sub4 : Cert 8 := (.branch 13 9 (.path ![6, 7, 0, 8, 9, 13, 12, 11] 0 false) (.branch 13 5 (.next ![0, 11, 5, 7, 8] 8 sub3) (.path ![9, 8, 0, 7, 6, 5, 12, 13] 3 true)))
def sub5 : Cert 8 := (.branch 12 6 (.branch 12 3 (.branch 12 10 (.branch 12 2 (.next ![4, 11, 0, 7, 8] 8 sub2) (.path ![2, 3, 12, 6, 7, 0, 8, 9] 3 false)) (.path ![3, 12, 6, 7, 0, 8, 9, 10] 2 false)) (.branch 12 2 (.path ![3, 2, 12, 6, 7, 0, 8, 9] 3 false) (.path ![2, 3, 4, 8, 0, 7, 6, 12] 5 true))) (.branch 12 5 (.next ![0, 11, 6, 7, 8] 2 sub4) (.path ![9, 8, 0, 7, 6, 5, 11, 12] 3 true)))
def sub6 : Cert 8 := (.branch 15 8 (.path ![6, 7, 0, 8, 15, 14, 11, 10] 0 false) (.branch 15 5 (.branch 15 12 (.path ![8, 0, 7, 6, 5, 15, 12, 10] 2 true) (.path ![8, 0, 7, 6, 5, 15, 14, 12] 2 true)) (.path ![8, 0, 7, 6, 5, 11, 14, 15] 2 true)))
def sub7 : Cert 8 := (.branch 14 4 (.path ![0, 7, 6, 5, 4, 14, 13, 10] 1 true) (.branch 14 12 (.branch 14 8 (.path ![5, 6, 7, 0, 8, 14, 12, 10] 1 false) (.branch 14 11 (.next ![0, 7, 11, 6, 10] 8 sub6) (.path ![8, 0, 7, 6, 5, 11, 12, 14] 2 true))) (.path ![0, 7, 6, 5, 4, 12, 13, 14] 1 true)))
def sub8 : Cert 8 := (.branch 13 8 (.branch 13 10 (.branch 13 4 (.path ![0, 7, 6, 5, 4, 13, 10, 9] 1 true) (.next ![0, 7, 5, 6, 10] 8 sub7)) (.path ![5, 6, 7, 0, 8, 13, 12, 10] 1 false)) (.path ![5, 6, 7, 0, 8, 9, 12, 13] 1 false))
def sub9 : Cert 8 := (.branch 16 7 (.branch 16 2 (.path ![9, 8, 1, 2, 16, 7, 6, 5] 5 true) (.path ![2, 1, 8, 15, 16, 7, 6, 5] 5 true)) (.branch 16 11 (.path ![7, 6, 5, 11, 16, 15, 8, 9] 0 true) (.path ![7, 6, 5, 11, 1, 8, 15, 16] 0 true)))
def sub10 : Cert 8 := (.branch 15 5 (.path ![1, 0, 7, 6, 5, 15, 14, 9] 2 true) (.branch 15 2 (.path ![5, 6, 7, 0, 1, 2, 15, 14] 1 false) (.branch 15 4 (.path ![2, 1, 0, 7, 6, 5, 4, 15] 3 true) (.branch 15 13 (.branch 15 11 (.path ![6, 7, 0, 1, 11, 15, 13, 9] 0 false) (.branch 15 10 (.branch 15 8 (.next ![1, 6, 9, 5, 8] 1 sub9) (.path ![15, 10, 11, 5, 4, 8, 0, 7] 7 true)) (.path ![6, 7, 0, 1, 11, 10, 13, 15] 0 false))) (.path ![6, 7, 0, 1, 2, 13, 14, 15] 0 false)))))
def sub11 : Cert 8 := (.branch 14 11 (.branch 14 9 (.branch 14 5 (.path ![1, 0, 7, 6, 5, 14, 9, 10] 2 true) (.branch 14 2 (.path ![5, 6, 7, 0, 1, 2, 14, 9] 1 false) (.next ![0, 7, 9, 6, 1] 8 sub10))) (.path ![6, 7, 0, 1, 11, 14, 13, 9] 0 false)) (.path ![6, 7, 0, 1, 11, 10, 13, 14] 0 false))
def sub12 : Cert 8 := (.branch 16 7 (.branch 16 3 (.branch 16 10 (.branch 16 8 (.path ![2, 14, 8, 16, 10, 11, 5, 6] 7 false) (.path ![8, 14, 3, 16, 10, 11, 5, 6] 7 false)) (.path ![2, 3, 16, 7, 6, 5, 11, 10] 3 true)) (.branch 16 1 (.path ![3, 14, 15, 16, 1, 11, 5, 6] 7 false) (.path ![3, 2, 1, 11, 5, 6, 7, 16] 5 false))) (.branch 16 10 (.path ![2, 14, 7, 6, 5, 11, 10, 16] 2 true) (.branch 16 3 (.path ![10, 11, 5, 6, 7, 14, 3, 16] 3 false) (.branch 16 8 (.path ![10, 11, 5, 6, 7, 14, 8, 16] 3 false) (.branch 16 1 (.path ![3, 14, 7, 6, 5, 11, 1, 16] 2 true) (.path ![16, 15, 14, 8, 1, 11, 5, 6] 7 false))))))
def sub13 : Cert 8 := (.branch 16 7 (.branch 16 3 (.branch 16 10 (.branch 16 8 (.path ![2, 14, 8, 16, 10, 11, 5, 6] 7 false) (.path ![8, 14, 3, 16, 10, 11, 5, 6] 7 false)) (.path ![2, 3, 16, 7, 6, 5, 11, 10] 3 true)) (.branch 16 1 (.branch 16 9 (.path ![3, 14, 9, 16, 1, 11, 5, 6] 7 false) (.path ![9, 14, 15, 16, 1, 11, 5, 6] 7 false)) (.path ![3, 2, 1, 11, 5, 6, 7, 16] 5 false))) (.branch 16 1 (.branch 16 10 (.path ![5, 6, 7, 14, 2, 1, 16, 10] 1 false) (.branch 16 3 (.path ![10, 11, 1, 16, 3, 14, 7, 6] 6 true) (.path ![3, 14, 7, 6, 5, 11, 1, 16] 2 true))) (.path ![1, 11, 5, 6, 7, 14, 15, 16] 3 false)))
def sub14 : Cert 8 := (.branch 15 7 (.branch 15 3 (.path ![3, 15, 7, 6, 5, 11, 1, 8] 2 true) (.next ![14, 6, 5, 11, 2] 8 sub12)) (.branch 15 9 (.path ![7, 6, 5, 11, 1, 8, 9, 15] 0 true) (.next ![14, 6, 5, 11, 2] 8 sub13)))
def sub15 : Cert 8 := (.branch 16 7 (.branch 16 2 (.path ![9, 8, 1, 2, 16, 7, 6, 5] 5 true) (.branch 16 3 (.path ![8, 1, 2, 3, 16, 7, 6, 5] 5 true) (.path ![3, 2, 1, 15, 16, 7, 6, 5] 5 true))) (.branch 16 11 (.path ![7, 6, 5, 11, 16, 15, 9, 8] 0 true) (.branch 16 10 (.branch 16 14 (.path ![7, 6, 5, 11, 1, 8, 14, 16] 0 true) (.path ![7, 6, 5, 11, 10, 16, 15, 14] 0 true)) (.path ![7, 6, 5, 11, 10, 9, 15, 16] 0 true))))
def sub16 : Cert 8 := (.branch 15 7 (.path ![10, 11, 5, 6, 7, 15, 14, 8] 3 false) (.branch 15 9 (.branch 15 3 (.path ![3, 15, 9, 10, 11, 5, 6, 7] 6 false) (.branch 15 2 (.path ![3, 2, 15, 9, 10, 11, 5, 6] 7 false) (.branch 15 1 (.next ![8, 6, 9, 5, 1] 8 sub15) (.path ![7, 6, 5, 11, 1, 8, 9, 15] 0 true)))) (.path ![7, 6, 5, 11, 10, 9, 14, 15] 0 true)))
def sub17 : Cert 8 := (.branch 14 7 (.branch 14 2 (.branch 14 3 (.branch 14 9 (.branch 14 8 (.next ![8, 6, 11, 5, 1] 8 sub14) (.path ![3, 14, 7, 6, 5, 11, 1, 8] 2 true)) (.path ![9, 10, 11, 1, 2, 14, 7, 6] 6 true)) (.path ![3, 2, 14, 7, 6, 5, 11, 10] 3 true)) (.path ![2, 1, 11, 5, 6, 7, 14, 13] 4 false)) (.branch 14 8 (.branch 14 9 (.next ![8, 6, 10, 5, 11] 8 sub16) (.path ![7, 6, 5, 11, 10, 9, 8, 14] 0 true)) (.path ![7, 6, 5, 11, 1, 8, 13, 14] 0 true)))
def sub18 : Cert 8 := (.branch 13 3 (.path ![3, 13, 12, 11, 1, 0, 7, 6] 6 true) (.branch 13 4 (.path ![3, 4, 13, 12, 11, 1, 0, 7] 7 true) (.branch 13 2 (.branch 13 9 (.branch 13 10 (.next ![0, 7, 10, 6, 1] 8 sub11) (.path ![6, 7, 0, 1, 2, 13, 9, 10] 0 false)) (.path ![6, 7, 0, 1, 2, 13, 12, 9] 0 false)) (.branch 13 5 (.path ![13, 5, 4, 3, 2, 1, 0, 7] 7 true) (.branch 13 8 (.branch 13 10 (.next ![1, 6, 10, 5, 11] 1 sub17) (.path ![10, 11, 5, 6, 7, 0, 8, 13] 3 false)) (.path ![13, 12, 11, 5, 4, 8, 0, 7] 7 true))))))
def sub19 : Cert 8 := (.branch 12 3 (.path ![3, 12, 11, 5, 6, 7, 0, 8] 4 false) (.branch 12 2 (.path ![0, 7, 6, 5, 11, 12, 2, 3] 1 true) (.branch 12 9 (.branch 12 4 (.branch 12 10 (.next ![0, 7, 5, 6, 9] 8 sub8) (.path ![0, 7, 6, 5, 4, 12, 9, 10] 1 true)) (.branch 12 1 (.path ![3, 4, 5, 6, 7, 0, 1, 12] 3 false) (.next ![0, 7, 11, 6, 1] 8 sub18))) (.path ![9, 8, 0, 7, 6, 5, 11, 12] 3 true))))
def sub20 : Cert 8 := (.branch 11 5 (.branch 11 2 (.path ![2, 11, 5, 6, 7, 0, 8, 9] 3 false) (.branch 11 3 (.path ![2, 3, 11, 5, 6, 7, 0, 8] 4 false) (.branch 11 1 (.branch 11 4 (.next ![8, 4, 7, 0, 9] 2 sub5) (.next ![7, 0, 5, 6, 8] 3 sub19)) (.path ![3, 2, 1, 0, 7, 6, 5, 11] 4 true)))) (.path ![5, 6, 7, 0, 8, 9, 10, 11] 1 false))
def tree : Cert 8 := (.next ![0, 8, 6, 7, 9] 8 sub20)

theorem checked : check 6 tree data 11 startTeam 10 = true := by decide +kernel
end Op606Guard.Hand

namespace Op606Guard.Hand
open Op606Rotation
set_option maxHeartbeats 3600000
variable {V : Type*} {G : SimpleGraph V} {k : Nat}

theorem near (hk : 8 ≤ k) (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G)
    (R : Set V) (conn : (G.induce R).Preconnected)
    (far : ∀ x∈R, ∀ j, x≠f j ∧ ¬G.Adj x (f j))
    (g : V) (out : g∉R) (touch : ∃ i, G.Adj g (f i))
    (inside : ∀ i, G.Adj g (f i) → i.val<5)
    (meet : ∃ x∈R, G.Adj g x) (w : V) (hw : w∈R) (no : ¬G.Adj g w) :
    ∃ u∈R, G.Adj g u ∧ G.Adj u w := by
  have pass {x y : R} (p : (G.induce R).Walk x y) :
      (G.Adj g x.val ∨ ∃ u∈R, G.Adj g u ∧ G.Adj u x.val) →
      (G.Adj g y.val ∨ ∃ u∈R, G.Adj g u ∧ G.Adj u y.val) := by
    induction p with
    | nil => exact id
    | @cons a b c ab tail ih =>
      intro hx
      apply ih
      by_cases yes : G.Adj g b.val
      · exact .inl yes
      right
      by_cases see : G.Adj g a.val
      · exact ⟨a.val,a.property,see,ab⟩
      obtain ⟨u,hu,gu,ua⟩:=hx.resolve_left see
      exact ⟨u,hu,gu,Op606Width.component_step G (by omega) hp f R far g out touch inside
        u a.val b.val hu a.property b.property gu see yes ua ab⟩
  obtain ⟨x,hx,gx⟩:=meet
  exact (pass ((conn ⟨x,hx⟩ ⟨w,hw⟩).some) (.inl gx)).resolve_left no

theorem deny (G : SimpleGraph V) (hc : G.Connected) [NeZero k] (hk : 8 ≤ k)
    (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G)
    (R : Set V) (conn : (G.induce R).Preconnected)
    (far : ∀ x∈R, ∀ j, x≠f j ∧ ¬G.Adj x (f j))
    (boundary : ∀ q, q∉R → (∃ x∈R, G.Adj x q) → ∃ i, G.Adj q (f i))
    (r : V) (hr : r∈R) (lose : ¬ CopsCanWinFrom G (k-3) (block f) r)
    (a : V) (hit : ∃ j, G.Adj a (f j)) (meet : ∃ x∈R, G.Adj x a)
    (shift : Fin k) (small : ∀ i : Fin k, G.Adj a (f i) → (i-shift).val<4) : False := by
  obtain ⟨x,hx,xa⟩:=meet
  have off (i) : a≠turn f shift i := fun e => (far x hx (i+shift)).2 (e ▸ xa)
  have ht : ∃ j, G.Adj a (turn f shift j) := by
    obtain ⟨j,hj⟩:=hit
    exact ⟨j-shift,by change G.Adj a (f (j-shift+shift)); rwa [sub_add_cancel]⟩
  have arc (j) (h : G.Adj a (turn f shift j)) : j.val<4 := by
    simpa only [add_sub_cancel_right] using small (j+shift) h
  have cover:=pk_free_hole_four_site_gate_complete G (by omega) hp (turn f shift) R conn
    (fun y hy i => far y hy (i+shift)) a off ht arc ⟨x,hx,xa.symm⟩
  exact lose (pk_free_hole_dominated_far_region_of_length_at_least_eight G hc hk hp f R conn far boundary
    ⟨a,fun y hy => .inr (cover y hy)⟩ r hr)

def before : Team 8 := ![0,2,6,7,1]

theorem attack {t : Nat} (G : SimpleGraph V) (hc : G.Connected) [NeZero (8+t)]
    (hp : IsPkFree G (8+t)) (f : SimpleGraph.cycleGraph (8+t) ↪g G)
    (R : Set V) (conn : (G.induce R).Preconnected)
    (far : ∀ x∈R, ∀ j, x≠f j ∧ ¬G.Adj x (f j))
    (boundary : ∀ q, q∉R → (∃ x∈R, G.Adj x q) → ∃ i, G.Adj q (f i))
    (r : V) (hr : r∈R) (lose : ¬ CopsCanWinFrom G (8+t-3) (block f) r)
    (g : V) (profile : ∀ i, G.Adj g (f i) ↔ i.val=0 ∨ i.val=1 ∨ i.val=4)
    (meet : ∃ x∈R, G.Adj g x) : False := by
  have seen : ∃ i, G.Adj g (f i) := ⟨⟨0,by omega⟩,(profile _).mpr (.inl rfl)⟩
  have out : g∉R := by
    obtain ⟨i,e⟩:=seen
    exact fun h => (far _ h i).2 e
  let z:=sites 6 f (by decide)
  let x:=Function.update z 8 g
  have a:=start 6 f (by decide) (by decide)
  have h : View 6 f x 9 (mark (initial 8) 8 19) := by
    apply a.marked 19
    · intro j e
      have h:=(profile _).mp e
      dsimp [fill] at h; omega
    intro i
    have bit : ∀ j : Fin 8, (19:Nat).testBit j.val=true ↔ j.val=0 ∨ j.val=1 ∨ j.val=4 := by decide
    rw [bit,a.base _ i.isLt,profile]
    dsimp [place]; split_ifs <;> omega
  let F:=fill f 6 h.cut
  let C:=roster x F before
  let D:=roster x F startTeam
  have gx : x 8=g := Function.update_self ..
  have cover (j : Fin (8+t)) (hj : j.val<3 ∨ 5<j.val) :
      ∃ u, block (turn f (⟨3,by omega⟩ : Fin (8+t))) u=f j := by
    let u : Fin (8+t-3):=⟨if 5<j.val then j.val-6 else j.val+8+t-6,
      by have:=j.isLt;split_ifs <;> omega⟩
    refine ⟨u,congrArg f ?_⟩
    change (⟨u.val+3,by have:=u.isLt;omega⟩ : Fin (8+t)) + ⟨3,by omega⟩=j
    apply Fin.ext
    rw [Fin.val_add]
    have hi:=j.isLt
    dsimp [u]
    split
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega
  have small : ∀ i, before i<8 := by decide
  have inj : Function.Injective before := by
    exact fun i j => (show ∀ i j, before i=before j → i=j by decide) i j
  have stepCD (i) : D i=C i ∨ G.Adj (C i) (D i) := by
    unfold C D
    rcases parts h.size i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [named,named]
      exact h.go ((show ∀ u, direct 8 6 (mark (initial 8) 8 19) (before u) (startTeam u) by decide) j)
    · rw [guard,guard]
      exact .inl rfl
  apply lose
  apply Op606Gap.bring (by omega) hp f R far (fun q v => boundary q v.1 v.2) 3 _ r hr
  intro v hv
  have phase := Op606FourSites.phase_eq (by omega : 6 ≤ 8+t) (⟨3,by omega⟩ : Fin (8+t))
  unfold Op606Gap.orientation
  rw [show Op606Rotation.phase (8+t) 3=⟨3,by omega⟩ from phase]
  refine rearrange (h.injective before small inj) ?_ (.step C v D stepCD ?_)
  · intro i
    rcases parts h.size i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [named,h.base _ (small j)]
      apply cover
      have hsmall : ∀ u, before u<3 ∨ 5<before u := by decide
      have:=hsmall j
      dsimp [place];split <;> omega
    · rw [guard,fill]
      apply cover
      dsimp; omega
  intro w mv
  by_contra lost
  have safe (i) : ¬ G.Adj w (D i) := fun e => lost (covered_win ⟨i,.inr e.symm⟩)
  have no : ¬ G.Adj g w := by
    intro e
    apply safe (slot (b:=8) t ⟨4,by decide⟩)
    unfold D
    rw [named]
    change G.Adj w (x 8)
    rwa [gx,G.adj_comm]
  have hw : w∈R := by
    by_contra wo
    have edge:=mv.resolve_left (fun e => wo (e ▸ hv))
    have vw : ∃ q∈R, G.Adj q w:=⟨v,hv,edge⟩
    apply deny G hc (by omega) hp f R conn far boundary r hr lose w (boundary _ wo vw) vw ⟨2,by omega⟩
    intro i e
    have avoid (j : Fin 8) (l : j.val<2 ∨ 5<j.val) : ¬G.Adj w (f (place t 6 j)) := by
      obtain ⟨u,hu⟩:=(show ∀ j : Fin 8, j.val<2 ∨ 5<j.val → ∃ u, startTeam u=j.val by decide) j l
      rw [←h.base _ j.isLt,←hu,←named x F startTeam u]
      exact safe _
    have via (j : Fin t) : ¬G.Adj w (F j) := by rw [←guard x F startTeam h.size j];exact safe _
    have hi:=i.isLt
    have range : 2 ≤ i.val ∧ i.val<6 := by
      by_cases low : i.val<2
      · have ne:=avoid ⟨i.val,by omega⟩ (.inl low)
        rw [show place t 6 (⟨i.val,by omega⟩ : Fin 8)=i by
          apply Fin.ext; dsimp [place]; split <;> omega] at ne
        contradiction
      by_cases high : i.val<6
      · omega
      by_cases l : i.val=6 ∨ i.val=7+t
      · let j : Fin 8 := ⟨if i.val=6 then 6 else 7,by split <;> omega⟩
        have ne:=avoid j (.inr (by dsimp [j]; split <;> omega))
        rw [show place t 6 j=i by apply Fin.ext; dsimp [place,j];split_ifs <;> omega] at ne
        contradiction
      let j : Fin t:=⟨i.val-7,by omega⟩
      have ne:=via j
      have loc : F j=f i := by unfold F fill; congr 1; apply Fin.ext;dsimp [j];omega
      exact (ne (loc.symm ▸ e)).elim
    rw [Fin.sub_val_of_le range.1]
    dsimp;omega
  obtain ⟨u,hu,gu,uw⟩:=near (by omega) hp f R conn far g out seen
    (fun i e => by have:=(profile i).mp e;omega) meet w hw no
  have h2:=h.marked (y:=u) 256 (fun j => (far _ hu _).2) (by
    intro i
    have hi:=i.isLt
    have bit : ∀ j : Fin 9, (256:Nat).testBit j.val=true ↔ j.val=8 := by decide
    rw [bit]
    by_cases e : i.val<8
    · rw [h.base _ e]
      simp [ne_of_lt e,(far _ hu _).2]
    · rw [show i.val=8 by omega,gx];simp [gu.symm])
  have h3 : View 6 f (Function.update (Function.update x 9 u) 10 w) 11 data := by
    apply h2.marked 512 (fun j => (far _ hw _).2)
    intro i
    have hi:=i.isLt
    have bit : ∀ j : Fin 10, (512:Nat).testBit j.val=true ↔ j.val=9 := by decide
    rw [bit]
    by_cases e : i.val<8
    · rw [h2.base _ e]
      exact iff_of_false (far _ hw _).2 (by omega)
    rcases (show i.val=8 ∨ i.val=9 by omega) with l|l
    · rw [l];simp [gx,G.adj_comm w g,no]
    · rw [l];simp [uw.symm]
  apply sound tree hp h3 _ checked
  unfold Loss
  rw [Function.update_self]
  have eq : roster (Function.update (Function.update x 9 u) 10 w) F startTeam=D := by
    funext i
    unfold D
    rcases parts h.size i with ⟨j,rfl⟩|⟨j,rfl⟩
    · have hj:=(show ∀ i, startTeam i<9 by decide) j
      rw [named,named,Function.update_of_ne (show startTeam j≠10 by omega),
        Function.update_of_ne (ne_of_lt hj)]
    · rw [guard,guard]
  rwa [eq]
end Op606Guard.Hand

theorem pk_free_hole_far_region_of_near_five_site_exit {V : Type*} (G : SimpleGraph V)
    (hc : G.Connected) {k : Nat} [NeZero k] (lo : 8 ≤ k)
    (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G) (R : Set V)
    (conn : (G.induce R).Preconnected) (far : ∀ x∈R, ∀ i, x≠f i ∧ ¬G.Adj x (f i))
    (boundary : ∀ q, q∉R → (∃ x∈R, G.Adj x q) → ∃ i, G.Adj q (f i))
    (g : V) (profile : ∀ i, G.Adj g (f i) ↔ i.val=0 ∨ i.val=1 ∨ i.val=4)
    (meet : ∃ x∈R, G.Adj g x) (r : V) (hr : r∈R) :
    CopsCanWinFrom G (k-3) (Op606Rotation.block f) r := by
  obtain ⟨t,rfl⟩ : ∃ t, k=8+t := ⟨k-8,by omega⟩
  by_contra lose
  exact Op606Guard.Hand.attack G hc hp f R conn far boundary r hr lose g profile meet
