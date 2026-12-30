import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaCutPartition
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfForwardCuts
import AFTD.Kb.GameTheoryEconomics.MixedMannaIncomingSwitch
import AFTD.Kb.GameTheoryEconomics.MixedMannaProtectedPair
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfStageTriangle
import AFTD.Kb.GameTheoryEconomics.MixedMannaNoReverseStages
import AFTD.Kb.GameTheoryEconomics.MixedMannaComplaintPath
import AFTD.Kb.GameTheoryEconomics.MixedMannaQualifiedEndpoint
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfMinimax
import AFTD.Kb.GameTheoryEconomics.MixedMannaMinimaxFrontier
import AFTD.Kb.GameTheoryEconomics.MixedMannaPrescribedAgentMinimax
import AFTD.Kb.GameTheoryEconomics.MixedMannaLastPairedBarrier
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstStepTop
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# mixed_manna_two_quota_failures

Topic: fair_division   Node: 9f5e31662abf

Provenance: helper lemma. IN-3423, OP-13, arXiv:1807.10684. Necessary conditions for a counterexample to ef1_po_mixed_manna_three_agents via ef1_po_mixed_manna_three_of_forward_cuts. See state/campaigns/ef1_po_mixed_manna_three_agents/in3423.md.

Use complete allocations of m indivisible items to three agents with additive real valuations. Write U_i for the utility of the bundle held by i. Failure of EF1 from i toward j means strict envy even after deleting at most one item in total from the two bundles. Assume each item has weakly common signs. For three distinct agents a,b,c, a stage for a is a Pareto efficient assignment C giving a at least its minimax share and allowing EF1 failures only from a. For every allocation W with U_a(W) at least U_a(C) and a failure b toward c it requires U_b(W) strictly less than U_b(C), and similarly with b,c reversed. The minimax share is the minimum over all partitions of the maximum value of a part in the agent’s row. Use the following additional two conditions to define a ready stage for a. A terminal record from b toward a consists of a qualified failure b toward a at X and a strict endpoint E with a failure c toward b, using MannaSweep.qual and MannaSweep.endpoint. For each such record and each allocation W failing c toward a with U_b(W)>U_b(X), require U_c(C)>U_c(W). Also require the condition with b,c exchanged. A maximal ready stage maximizes the designated agent’s own utility among ready stages. Assume a maximal ready triangle of failures i toward j, j toward k and k toward i but no efficient EF1 assignment. There must be an assignment with a failure i toward j at which both the source i and the outsider k reach their respective minimax shares. Moreover i clears all bounds imposed on it by terminal j toward k records, and k clears all bounds imposed on it by terminal i toward j records. Efficiency is not required of the witness.
-/

namespace MannaRays
open MannaBoundary MannaSplit MannaGuarantee MannaSweep MannaLink MannaTrack MannaCascade MixedManna
variable {m : ℕ} {v : Profile m} {i j k : Fin 3} {X Y W : Assignment m} {a b c : ℝ}
set_option maxHeartbeats 1500000

lemma bottom_exists (v : Profile m) (i : Fin 3) :
    ∃ t : ℝ, ∀ X, t < own v i X := by
  obtain ⟨A,_,h⟩ := chooseMax (fun _ : Assignment m => True) (fun X => -own v i X)
    ⟨fun _ => i,trivial⟩
  exact ⟨own v i A - 1,fun X => by linarith only [h X trivial]⟩

noncomputable def bot (v : Profile m) (i : Fin 3) := Classical.choose (bottom_exists v i)

lemma lo (v : Profile m) (i : Fin 3) (X : Assignment m) : bot v i < own v i X :=
  Classical.choose_spec (bottom_exists v i) X

def isTop (v : Profile m) (i : Fin 3) (p : Assignment m → Prop) (a : ℝ) :=
  bot v i ≤ a ∧ (∀ X, p X → own v i X ≤ a) ∧ (a = bot v i ∨ ∃ X, p X ∧ a = own v i X)

lemma existsTop (v : Profile m) (i : Fin 3) (p : Assignment m → Prop) :
    ∃ a, isTop v i p a := by
  by_cases z : ∃ X, p X
  · obtain ⟨X,h,u⟩ := chooseMax p (own v i) z
    exact ⟨_,(lo v i X).le,u,Or.inr ⟨X,h,rfl⟩⟩
  exact ⟨_,le_rfl,fun X h => (z ⟨X,h⟩).elim,Or.inl rfl⟩

noncomputable def peak (v : Profile m) (i : Fin 3) (p : Assignment m → Prop) :=
  Classical.choose (existsTop v i p)
lemma spec (v : Profile m) (i : Fin 3) (p : Assignment m → Prop) :
    isTop v i p (MannaRays.peak v i p) := Classical.choose_spec (existsTop v i p)

lemma below {p : Assignment m → Prop} (lo : bot v i ≤ a) (u : ∀ X, p X → own v i X ≤ a) :
    MannaRays.peak v i p ≤ a := by
  rcases (spec v i p).2.2 with e|⟨X,h,e⟩
  · exact e.le.trans lo
  · exact e.le.trans (u X h)

noncomputable def H (v : Profile m) (i j k : Fin 3) :=
  MannaRays.peak v i (fun X => ¬ holds v k j i X)

noncomputable def t (v : Profile m) (i j k : Fin 3) :=
  MannaRays.peak v i (fun X => ¬ holds v k j i X ∨ ¬ quota v i X)

noncomputable def F (v : Profile m) (i j k : Fin 3) (c : ℝ) :=
  MannaRays.peak v i (fun X => ¬ holds v k j i X ∨ (fails v X i j ∧ c < own v k X))

lemma hbase (v : Profile m) (i j k : Fin 3) : base v k i j (H v i j k) := by
  intro A E e X f g
  exact (spec v i _).2.1 X (fun w => lt_irrefl _ (w A E e X f g))

lemma Hlt (w : holds v k j i X) : H v i j k < own v i X := by
  unfold H
  rcases (spec v i (fun Y => ¬ holds v k j i Y)).2.2 with e|⟨Y,h,e⟩
  · exact e.trans_lt (lo v i X)
  rw [e]
  by_contra! l
  exact h (fun A E r W f g => (w A E r W f g).trans_le l)

lemma held (w : H v i j k < own v i X) : holds v k j i X :=
  fun A E r W f g => (hbase v i j k A E r W f g).trans_lt w

lemma ht (v : Profile m) (i j k : Fin 3) : H v i j k ≤ t v i j k :=
  below (spec v i _).1 (fun X h => (spec v i _).2.1 X (.inl h))

lemma hf (v : Profile m) (i j k : Fin 3) (c : ℝ) : H v i j k ≤ F v i j k c :=
  below (spec v i _).1 (fun X h => (spec v i _).2.1 X (.inl h))

lemma anti (v : Profile m) (i j k : Fin 3) : Antitone (F v i j k) := by
  intro x y xy
  refine below (spec v i _).1 ?_
  rintro X (z|⟨f,g⟩)
  · exact (spec v i _).2.1 X (.inl z)
  · exact (spec v i _).2.1 X (.inr ⟨f,xy.trans_lt g⟩)

lemma fc (v : Profile m) (i j k : Fin 3) (c : ℝ) : cap v i j k c (F v i j k c) :=
  fun X f g => (spec v i _).2.1 X (.inr ⟨f,g⟩)

lemma attained (h : H v i j k < F v i j k c) :
    ∃ X, fails v X i j ∧ c < own v k X ∧ F v i j k c = own v i X := by
  unfold F at h ⊢
  rcases (spec v i (fun X => ¬ holds v k j i X ∨ (fails v X i j ∧ c < own v k X))).2.2
    with e|⟨X,hx,e⟩
  · exact (h.not_ge (e.le.trans (spec v i _).1)).elim
  rcases hx with z|⟨f,g⟩
  · exact (z (held (h.trans_eq e))).elim
  · exact ⟨X,f,g,e⟩

lemma attainedT (h : H v i j k < t v i j k) :
    ∃ X, ¬ quota v i X ∧ t v i j k = own v i X := by
  unfold t at h ⊢
  rcases (spec v i (fun X => ¬ holds v k j i X ∨ ¬ quota v i X)).2.2 with e|⟨X,hx,e⟩
  · exact (h.not_ge (e.le.trans (spec v i _).1)).elim
  rcases hx with z|z
  · exact (z (held (h.trans_eq e))).elim
  · exact ⟨X,z,e⟩

lemma fstrict (h : H v i j k < a) (g : ∀ X, fails v X i j → c < own v k X → own v i X < a) :
    F v i j k c < a := by
  rcases (hf v i j k c).eq_or_lt with e|e
  · exact e.symm.trans_lt h
  obtain ⟨X,z,p,u⟩ := attained e
  exact u.trans_lt (g X z p)

lemma first (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (tri : triangle v i j k) :
    ∃ A E, terminal v i j k A E ∧ H v k i j < own v k A ∧
      H v k i j < own v k E ∧ F v j k i (own v i A) < own v j E := by
  obtain ⟨A,B,C,x,f,_⟩ := tri
  obtain ⟨W,⟨D,e⟩,h⟩ := chooseMax (fun W => ∃ D, terminal v i j k W D)
    (fun W => -own v i W) ⟨A,MannaTrack.result hs ij jk ki x f⟩
  have r {Z Y} (z : terminal v i j k Z Y) : own v i W ≤ own v i Z :=
    neg_le_neg_iff.mp (h Z ⟨Y,z⟩)
  refine ⟨W,D,e,Hlt ?_,Hlt ?_,fstrict (Hlt (chainHold hs ij jk ki e.1 e.2.1)) ?_⟩
  · exact fun Z Y z P l u => e.1.2 P l ((r z).trans_lt u)
  · exact fun Z Y z P l u => e.2.1.1.2 P l ((r z).trans_lt u)
  · exact jHigh hs ij jk ki e.2.1

lemma turn (tri : triangle v i j k) : triangle v j k i := by
  obtain ⟨A,B,C,x,f,y,g,z,h⟩ := tri
  exact ⟨B,C,A,y,g,z,h,x,f⟩

lemma rise (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (hn : ¬ ∃ W, fair v W ∧ efficient v W) (tri : triangle v i j k) :
    t v i j k < F v i j k (F v k i j (F v j k i (t v i j k))) := by
  let a := t v i j k
  let b := F v j k i a
  let c := F v k i j b
  change a < F v i j k c
  by_contra! no
  have h : H v i j k < a := by
    by_contra! low
    obtain ⟨A,E,e,x,y,z⟩ := first hs jk ki ij (MannaRays.turn tri)
    have p : own v j A ≤ b := fc v j k i a A e.1.1 (low.trans_lt x)
    have u : c < own v k E := (anti v k i j p).trans_lt z
    exact (low.trans_lt y).not_ge ((fc v i j k c E e.2.2 u).trans no)
  have h' : H v k i j < c := by
    by_contra! low
    obtain ⟨A,E,e,x,y,z⟩ := first hs ij jk ki tri
    have p : own v i A ≤ a := (fc v i j k c A e.1.1 (low.trans_lt x)).trans no
    have u : b < own v j E := (anti v j k i p).trans_lt z
    exact (low.trans_lt y).not_ge (fc v k i j b E e.2.2 u)
  obtain ⟨D,f,d,r⟩ := attained h'
  have hd : tight v k i j D a b :=
    ⟨f,held (h'.trans_eq r),d,
      fun U V l R g s => (hbase v i j k U V l R g s).trans h.le,
      fun U V l R g s => (hbase v j k i U V l R g s).trans (hf v j k i a),
      fun U g s => (fc v i j k c U g (r.trans_lt s)).trans no,fc v j k i a⟩
  obtain ⟨P,w,_⟩ := mixed_manna_cut_partition m v hs hn k i j ki ij jk
    (MannaRays.turn (MannaRays.turn tri)) D a b hd
  obtain ⟨X,bad,u⟩ := attainedT h
  exact bad ⟨P,fun l => (w l).trans u.le⟩

lemma pass (p : t v i j k < own v i X) : quota v i X ∧ holds v k j i X :=
  ⟨by
    by_contra h
    exact p.not_ge ((spec v i _).2.1 X (Or.inr h)),
   held ((ht v i j k).trans_lt p)⟩

end MannaRays

open MannaBoundary MannaSplit MannaTrack MannaLink MannaRays MixedManna

theorem mixed_manna_two_quota_failures (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (hs : MannaCycle.same v) (hn : ¬ ∃ W, fair v W ∧ efficient v W)
    (i j k : Fin 3) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (tri : triangle v i j k) :
    ∃ X, fails v X i j ∧ (quota v i X ∧ holds v k j i X) ∧ (quota v k X ∧ holds v j i k X) := by
  have h := MannaRays.rise hs ij jk ki hn tri
  have g := MannaRays.rise hs ki ij jk hn (MannaRays.turn (MannaRays.turn tri))
  have r : t v i j k < F v i j k (t v k i j) := by
    by_contra! no
    have p := anti v k i j (anti v j k i no)
    exact h.not_ge ((anti v i j k (g.le.trans p)).trans no)
  obtain ⟨W,f,d,e⟩ := MannaRays.attained ((ht v i j k).trans_lt r)
  exact ⟨W,f,MannaRays.pass (r.trans_eq e),MannaRays.pass d⟩
