import AFTD.Prelude
import AFTD.Kb.Tcs.TerminalGraftMetricHullExactDecomposition
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Weight

/-!
# uniform_terminal_fork_joint_hull_activity_substitution

Topic: graphs   Node: 8f2d49fa2e42

Provenance: helper lemma. Fixed-core tree reconstruction, arXiv:2612.02091v1, Conjecture 4.4. Structural step for the two-time nearest-layer approach.

On an actual uniform (1,2)-fork graph, the full two-time hull generating function forced through at least two old vertices is exactly the old two-time generating function at the two quadratic activities.
-/

open Finset SimpleGraph GraftLeaves
namespace UnequalForkCore
variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

abbrev Arm (I : Type*) := I × Bool
abbrev First (V I : Type*) := V ⊕ Arm I
abbrev Vert (V I : Type*) := First V I ⊕ I
def first (G : SimpleGraph V) (t : I → V) : SimpleGraph (First V I) :=
  GraftLeaves.graph G (fun j : Arm I => t j.1)
def mid (i : I) : First V I := .inr (i,true)
def core (x : V) : Vert V I := .inl (.inl x)
def tip (j : Arm I) : Vert V I := if j.2 then .inr j.1 else .inl (.inr j)
def grown (G : SimpleGraph V) (t : I → V) : SimpleGraph (Vert V I) :=
  GraftLeaves.graph (first G t) mid

noncomputable def shorts (S : Finset (Arm I)) := S.filter (fun j => j.2=false)
noncomputable def longs (S : Finset (Arm I)) := (S.filter (fun j => j.2=true)).image Prod.fst
noncomputable def points (C : Finset V) (S : Finset (Arm I)) : Finset (Vert V I) :=
  (C.disjSum (shorts S)).disjSum (longs S)
theorem long_mem (S : Finset (Arm I)) (i : I) : i∈longs S ↔ (i,true)∈S := by
  simp [longs,Prod.exists]

private theorem split (S : Finset (Arm I)) : (shorts S).card+(longs S).card=S.card := by
  have inj : Set.InjOn (Prod.fst : Arm I → I) (↑(S.filter fun j => j.2=true)) := by
    rintro ⟨i,b⟩ hb ⟨j,c⟩ hc e
    simp only [mem_coe,mem_filter] at hb hc
    exact Prod.ext e (hb.2.trans hc.2.symm)
  rw [longs,card_image_of_injOn inj]
  have eq : S.filter (fun j => j.2=true) = S.filter (fun j => ¬j.2=false) := by
    ext ⟨i,b⟩; cases b <;> simp
  rw [shorts,eq,card_filter_add_card_filter_not]

private theorem first_projection (C : Finset V) (S : Finset (Arm I)) :
    (points C S).image (foot mid) = C.disjSum S := by
  ext z
  rcases z with y|⟨i,b⟩
  · simp [points,foot,mid,Finset.mem_image,Sum.exists]
  · cases b <;> simp [points,foot,mid,shorts,Finset.mem_image,Sum.exists,long_mem,Prod.exists]

private theorem second_projection (C : Finset V) (S : Finset (Arm I)) (t : I → V) :
    (C.disjSum S).image (foot (fun j : Arm I => t j.1))=C ∪ S.image (fun j => t j.1) := by
  ext y
  simp [foot,Finset.mem_image,Sum.exists]

theorem tree (G : SimpleGraph V) (t : I → V) (ht : G.IsTree) : (grown G t).IsTree :=
  GraftLeaves.isTree _ _ (GraftLeaves.isTree _ _ ht)

theorem old_dist_tip (G : SimpleGraph V) (t : I → V) (hc : G.Connected) (x : V) (j : Arm I) :
    (grown G t).dist (core x) (tip j)=G.dist x (t j.1)+1+(if j.2 then 1 else 0) := by
  have h1:=(GraftLeaves.geometry G (fun j : Arm I => t j.1) hc)
  have h2:=(GraftLeaves.geometry (first G t) (mid (V:=V) (I:=I)) h1.1)
  rcases j with ⟨i,b⟩
  cases b <;> simp [grown,core,tip,h2.2,GraftLeaves.metric,mid] <;> simp [first,h1.2,GraftLeaves.metric]

theorem tip_dist (G : SimpleGraph V) (t : I → V) (hc : G.Connected) (i j : Arm I) (ne : i≠j) :
    (grown G t).dist (tip i) (tip j) =
      G.dist (t i.1) (t j.1)+2+(if i.2 then 1 else 0)+(if j.2 then 1 else 0) := by
  have h1:=(GraftLeaves.geometry G (fun j : Arm I => t j.1) hc)
  have h2:=(GraftLeaves.geometry (first G t) (mid (V:=V) (I:=I)) h1.1)
  rcases i with ⟨i,b⟩; rcases j with ⟨j,c⟩
  cases b <;> cases c <;> simp_all [grown,tip,mid,h2.2,GraftLeaves.metric,first,h1.2]
end UnequalForkCore

open SimpleGraph GraftLeaves in
open UnequalForkCore Finset in
theorem unequal_terminal_fork_graft_hull_card {V I : Type*} [Fintype V] [Fintype I]
    [DecidableEq V] [DecidableEq I] (G : SimpleGraph V) (t : I → V) (hc : G.Connected)
    (C : Finset V) (S : Finset (Arm I)) (hs : 2≤C.card+S.card) :
    (tree_metric_hull (grown G t) (points C S)).card=
      (tree_metric_hull G (C∪S.image (fun j => t j.1))).card+S.card+(longs S).card := by
  have h1:=(GraftLeaves.geometry G (fun j : Arm I => t j.1) hc).1
  have card : (points C S).card=C.card+S.card := by
    simp only [points,card_disjSum,Nat.add_assoc,split]
  have a:=terminal_graft_metric_hull_exact_decomposition (first G t) (mid (V:=V)) h1 (points C S) (by rwa [card])
  have b:=terminal_graft_metric_hull_exact_decomposition G (fun j : Arm I => t j.1) hc (C.disjSum S) (by simpa using hs)
  rw [first_projection] at a
  rw [second_projection] at b
  change (tree_metric_hull (GraftLeaves.graph (first G t) mid) _).card=_
  rw [a,card_disjSum]
  change (tree_metric_hull (GraftLeaves.graph G (fun j : Arm I => t j.1)) _).card+_=_
  rw [b,card_disjSum]
  simp [points]

open Finset Polynomial
namespace NestedForkColors

abbrev Color := Fin 3
abbrev PairColor := Color × Color

def merge (v : PairColor) : Color := max v.1 v.2
def act {R} [CommSemiring R] (a b : R) (v : Color) : R :=
  if v=0 then 1 else if v=1 then b else a

def late {R} [CommSemiring R] (b g h : R) : R := b*g + b*h + (b*g)*(b*h)
def early {R} [CommSemiring R] (a b g h d e : R) : R :=
  a*g*(1+b*e) + a*h*(1+b*d) + (a*g)*(a*h)

def micro {R} [CommSemiring R] (a b g h d e : R) (v : PairColor) : R :=
  act (a*g) (b*d) v.1 * act (a*h) (b*e) v.2

theorem fiber {R} [CommSemiring R] (a b g h d e : R) (c : Color) :
    (∑ v : PairColor, if merge v=c then micro a b g h d e v else 0) =
    act (early a b g h d e) (late b d e) c := by
  rw [Fintype.sum_prod_type]
  fin_cases c <;> simp [Fin.sum_univ_succ,merge,micro,act,late,early] <;> ring

noncomputable def code {I R} [Fintype I] [DecidableEq I] [CommSemiring R]
    (W : (I → Color) → R) (a b : R) := ∑ c, W c * ∏ i, act a b (c i)

noncomputable def refined {I R} [Fintype I] [DecidableEq I] [CommSemiring R]
    (W : (I → Color) → R) (a b g h d e : R) :=
  ∑ c : I → PairColor, W (fun i => merge (c i)) * ∏ i, micro a b g h d e (c i)

theorem group {I R} [Fintype I] [DecidableEq I] [CommSemiring R]
    (W : (I → Color) → R) (a b g h d e : R) :
    refined W a b g h d e = code W (early a b g h d e) (late b d e) := by
  classical
  unfold refined code
  simp_rw [←fiber, Fintype.prod_sum, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  simp_rw [Fintype.prod_ite_zero,←funext_iff]
  simp

end NestedForkColors

open NestedForkColors Polynomial in
theorem uniform_terminal_fork_two_color_sum_substitution
    {I R : Type*} [Fintype I] [DecidableEq I] [CommSemiring R] (W : (I → Color) → R) (a b g h d e : R) :
    refined W a b g h d e = code W (early a b g h d e) (late b d e) := group W a b g h d e

open Finset Polynomial SimpleGraph NestedForkColors UnequalForkCore
namespace OldSiteForkLaw
variable {I V K : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [CommSemiring K]
def visible (early : Bool) (s : Color) : Bool := if early then s == 2 else s != 0
def smallColor (u : I → PairColor) (j : Arm I) := if j.2 then (u j.1).2 else (u j.1).1
def chooseTip (u : I → PairColor) (e : Bool) := univ.filter (fun j : Arm I => visible e (smallColor u j))
def macroTip (c : I → Color) (e : Bool) := univ.filter (fun i => visible e (c i))
def project (u : I → PairColor) := fun i => merge (u i)
private theorem proj_mem (e : Bool) (s : PairColor) :
    visible e (merge s)=(visible e s.1 || visible e s.2) := by
  obtain ⟨s,t⟩:=s; cases e <;> fin_cases s <;> fin_cases t <;> decide
private theorem project_set (t : I → V) (u : I → PairColor) (e : Bool) :
    (chooseTip u e).image (fun j => t j.1)=(macroTip (project u) e).image t := by
  ext v
  simp only [chooseTip,macroTip,project,mem_image,Prod.exists,mem_filter,mem_univ,true_and,proj_mem,Bool.or_eq_true]
  constructor
  · rintro ⟨i,b,h,eq⟩; refine ⟨i,?_,eq⟩; cases b <;> simp_all [smallColor]
  · rintro ⟨i,h,eq⟩; rcases h with a|a
    · exact ⟨i,false,a,eq⟩
    · exact ⟨i,true,a,eq⟩
private theorem counts (u : I → PairColor) (e : Bool) :
    (chooseTip u e).card+(longs (chooseTip u e)).card =
       ∑ i,((if visible e (u i).1 then 1 else 0)+(if visible e (u i).2 then 2 else 0)) := by
  have a : (chooseTip u e).card=∑ i,((if visible e (u i).1 then 1 else 0)+(if visible e (u i).2 then 1 else 0)) := by
    simp only [chooseTip,card_filter,Fintype.sum_prod_type]
    apply sum_congr rfl; intro i _
    rw [Fintype.sum_bool]
    simp [smallColor,add_comm]
  have b : longs (chooseTip u e)=univ.filter (fun i => visible e (u i).2) := by
    ext i
    rw [UnequalForkCore.long_mem,chooseTip,mem_filter,mem_filter]
    simp only [mem_univ,true_and]
    rfl
  rw [a,b,card_filter,←sum_add_distrib]
  apply sum_congr rfl; intro i _
  by_cases h:visible e (u i).2 <;> simp [h,Nat.add_assoc]

noncomputable def weight (G : SimpleGraph V) (t : I → V) (C : Finset V) (z w : K)
    (c : I → Color) : K := z^(tree_metric_hull G (C∪(macroTip c true).image t)).card*
      w^(tree_metric_hull G (C∪(macroTip c false).image t)).card

noncomputable def observed (G : SimpleGraph V) (t : I → V) (C : Finset V) (a b z w : K) :=
  ∑ u : I → PairColor,
    z^(tree_metric_hull (grown G t) (points C (chooseTip u true))).card*
    w^(tree_metric_hull (grown G t) (points C (chooseTip u false))).card*
    (∏ i,act a b (u i).1*act a b (u i).2)
end OldSiteForkLaw

open Finset Polynomial SimpleGraph NestedForkColors UnequalForkCore in
open OldSiteForkLaw in
theorem uniform_terminal_fork_joint_hull_activity_substitution
    {I V K : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [CommSemiring K]
    (G : SimpleGraph V) (t : I → V) (hc : G.Connected) (C : Finset V) (two : 2≤C.card) (a b z w : K) :
    observed G t C a b z w=code (weight G t C z w)
      (early a b (z*w) ((z*w)^2) w (w^2)) (late b w (w^2)) := by
  rw [←group,refined,observed]
  apply sum_congr rfl
  intro u _
  have hull (e : Bool) :
      (tree_metric_hull (grown G t) (points C (chooseTip u e))).card=
      (tree_metric_hull G (C∪(macroTip (project u) e).image t)).card+
        ∑ i,((if visible e (u i).1 then 1 else 0)+(if visible e (u i).2 then 2 else 0)) := by
    rw [unequal_terminal_fork_graft_hull_card G t hc C _ (by omega),project_set,Nat.add_assoc,counts]
  rw [hull,hull,pow_add,pow_add]
  change _=(z^_*w^_)*_
  rw [←Finset.prod_pow_eq_pow_sum,←Finset.prod_pow_eq_pow_sum]
  have loc (i : I) :
      z^((if visible true (u i).1 then 1 else 0)+(if visible true (u i).2 then 2 else 0))*
      w^((if visible false (u i).1 then 1 else 0)+(if visible false (u i).2 then 2 else 0))*
      (act a b (u i).1*act a b (u i).2) = micro a b (z*w) ((z*w)^2) w (w^2) (u i) := by
    obtain ⟨s,t⟩:=u i
    fin_cases s <;> fin_cases t <;> simp [visible,act,micro] <;> ring
  simp_rw [←loc]
  simp only [project,pow_add,prod_mul_distrib]
  ring <;> rfl
