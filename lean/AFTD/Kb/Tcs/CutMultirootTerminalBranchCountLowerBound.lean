import AFTD.Prelude
import AFTD.Kb.Tcs.CutMultirootTerminalPathLengthConcentration
import AFTD.Kb.Tcs.CutMultirootCoreWithTerminalPaths
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo
import AFTD.Kb.Tcs.CslibURMStateExt
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.M

/-!
# cut_multiroot_terminal_branch_count_lower_bound

Topic: graphs   Node: 3dead4325f43

Provenance: helper lemma. Local block reductions for arXiv:2612.00029, Conjecture 1, sections 8.3 and 8.4.

After attaching an arbitrary list of distinct terminal arms and a separate exterior, the total number of connected induced subsets dominates the claimed cubic expression in the rooted excesses. The coefficients come from counting connected core subsets with zero, one, two or three prescribed roots.
-/

section
namespace TerminalCore1491
open CycleCut1491.Word ThreeArm1491 ManyArm1491

def port {k : ℕ} (p : Branch k) : Port := ⟨p.size,p.len,p.hsize⟩
def data {k : ℕ} (ps : List (Branch k)) := ps.map port

def Bounds {k : ℕ} (D : State k) (ps : List (Branch k)) : Prop :=
  let S := stats (data ps)
  D.rooted.graph.Connected ∧
  oldN k S ≤ N D.rooted.graph ∧
  (∀ v : Fin k, v ∉ ps.map Branch.site → oldH k S ≤ H D.rooted.graph (D.embed v)) ∧
  (∀ v w : Fin k, v ≠ w → v ∉ ps.map Branch.site → w ∉ ps.map Branch.site →
      (k:ℚ)-1+S.one ≤ P D.rooted.graph (D.embed v) (D.embed w))

theorem base_bounds {k : ℕ} (G : SimpleGraph (Fin k)) (u : Fin k) (hk : 3 ≤ k)
    (hc : G.Connected) (hdel : ∀ v : Fin k, (G.induce ({v}ᶜ : Set (Fin k))).Connected) :
    Bounds (start G u) [] := by
  have hk' : 3 ≤ Fintype.card (Fin k) := by simpa using hk
  have hs : ((k-1 : ℕ):ℚ)=(k:ℚ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
  have hN := total_low G hk' hc hdel
  rw [Fintype.card_fin] at hN
  have hN' : ((k*(k-1)+1 : ℕ):ℚ) ≤ N G := by exact_mod_cast hN
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,hs] at hN'
  refine ⟨hc,?_,?_,?_⟩
  · change oldN k empty ≤ N G
    dsimp [oldN,empty,tri]; linarith only [hN']
  · intro v _
    have h := single_low G hk' hc hdel v
    rw [Fintype.card_fin] at h
    have h' : 1+((k.choose 2:ℕ):ℚ) ≤ H G v := by exact_mod_cast h
    rw [choose_tri k (by omega)] at h'
    change oldH k empty ≤ H G v
    simpa [oldH,empty] using h'
  · intro v w hvw _ _
    have h := pair_low G hk' hc hdel v w hvw
    rw [Fintype.card_fin] at h
    change (k:ℚ)-1+0 ≤ P G v w
    rw [add_zero,←hs]
    exact_mod_cast h

theorem branch_bounds {k : ℕ} (G : SimpleGraph (Fin k)) (u : Fin k) (hk : 3 ≤ k)
    (hc : G.Connected) (hdel : ∀ v : Fin k, (G.induce ({v}ᶜ : Set (Fin k))).Connected)
    (ps : List (Branch k)) (hn : (ps.map Branch.site).Nodup) : Bounds (branches G u ps) ps := by
  induction ps with
  | nil => exact base_bounds G u hk hc hdel
  | cons p ps ih =>
    obtain ⟨hp,hn'⟩ := List.nodup_cons.mp hn
    let D := branches G u ps
    let K := arm p.size p.hsize p.len
    let S := stats (data ps)
    let w := weight (port p)
    let z := (single (port p)).outside
    have hF := arm_factors p.size p.len p.hsize
    have hE : E K=w := hF.1
    have hR : R K=z := by
      dsimp only [K,z,single,port,base,ManyArm1491.delta,atom]
      simpa only [CycleCut1491.Word.delta,apply_ite (fun y:ℤ => (y:ℚ)),Int.cast_one,Int.cast_zero] using hF.2
    have hw : 0 ≤ w := by
      change 0 ≤ base (port p)+(p.len:ℚ)
      linarith [base_ge (port p)]
    have hkcon := (arm_shape p.size p.len p.hsize).1.1
    obtain ⟨hD,hN,hH,hP⟩ := ih hn'
    change D.rooted.graph.Connected at hD
    change oldN k S ≤ N D.rooted.graph at hN
    have Nplus : N (graft D p.site K).rooted.graph =
        N D.rooted.graph+z+H D.rooted.graph (D.embed p.site)*w := by
      change N (graph_glue_at_root D.rooted.graph K.graph (D.embed p.site) K.root) = _
      rw [glue_N D.rooted.graph K.graph (D.embed p.site) K.root,←hE,←hR]
      dsimp only [R,E]; ring
    have idN : oldN k (stats (data (p::ps)))=oldN k S+z+oldH k S*w := by
      change oldN k (plus (atom w z) S)=_
      dsimp [oldN,oldH,plus,atom]; ring
    have idH : oldH k (stats (data (p::ps)))=oldH k S+((k:ℚ)-1+S.one)*w := by
      change oldH k (plus (atom w z) S)=_
      dsimp [oldH,plus,atom]; ring
    refine ⟨CycleCut1491.join_conn _ _ _ _ hD hkcon,?_,?_,?_⟩
    · change oldN k (stats (data (p::ps))) ≤ N (graft D p.site K).rooted.graph
      rw [idN,Nplus]
      exact add_le_add (add_le_add_left hN z) (mul_le_mul_of_nonneg_right (hH p.site hp) hw)
    · intro v hv
      obtain ⟨hvp,hvt⟩ : v ≠ p.site ∧ v ∉ ps.map Branch.site := by simpa using hv
      change oldH k (stats (data (p::ps))) ≤ H (graph_glue_at_root D.rooted.graph K.graph (D.embed p.site) K.root) (Sum.inl (D.embed v))
      rw [idH,glue_H]
      change _ ≤ H D.rooted.graph (D.embed v)+P D.rooted.graph (D.embed v) (D.embed p.site)*E K
      rw [hE]
      exact add_le_add (hH v hvt) (mul_le_mul_of_nonneg_right (hP v p.site hvp hvt hp) hw)
    · intro v v' hvv hvm hv'm
      obtain ⟨_,hvt⟩ : v ≠ p.site ∧ v ∉ ps.map Branch.site := by simpa using hvm
      obtain ⟨_,hvt'⟩ : v' ≠ p.site ∧ v' ∉ ps.map Branch.site := by simpa using hv'm
      change (k:ℚ)-1+(w+S.one) ≤ P (graph_glue_at_root D.rooted.graph K.graph (D.embed p.site) K.root) (Sum.inl (D.embed v)) (Sum.inl (D.embed v'))
      rw [glue_P]
      change _ ≤ P D.rooted.graph (D.embed v) (D.embed v')+M D.rooted.graph (D.embed v) (D.embed v') (D.embed p.site)*E K
      rw [hE]
      have hh := hP v v' hvv hvt hvt'
      change (k:ℚ)-1+S.one ≤ P D.rooted.graph (D.embed v) (D.embed v') at hh
      have hh' := mul_le_mul_of_nonneg_right (triple_pos D.rooted.graph hD (D.embed v) (D.embed v') (D.embed p.site)) hw
      linarith only [hh,hh']

theorem full_lower {k : ℕ} (G : SimpleGraph (Fin k)) (u : Fin k) (ps : List (Branch k))
    (A : RootedGraph) (len : ℕ) (hk : 3 ≤ k) (hc : G.Connected)
    (hdel : ∀ v : Fin k, (G.induce ({v}ᶜ : Set (Fin k))).Connected)
    (hn : (ps.map Branch.site).Nodup) (hu : u ∉ ps.map Branch.site) (hx : 1 ≤ E A) :
    value k (plus (ext (E A) (R A) len) (stats (data ps))) ≤ N (original G u ps A len).graph := by
  let D := branches G u ps
  let S := stats (data ps)
  let K := prolong A len
  obtain ⟨_,hN,hH,_⟩ := branch_bounds G u hk hc hdel ps hn
  have f := prolong_factors A len
  have hE : E K=E A+len := f.1
  have hR : R K=rest (E A) len (E A-R A) := f.2
  have lhs : value k (plus (ext (E A) (R A) len) S)=
    oldN k S+rest (E A) len (E A-R A)+oldH k S*(E A+len) := by
    dsimp [value,plus,ext,atom,oldN,oldH]; ring
  have rhs : N (original G u ps A len).graph=N D.rooted.graph+R K+H D.rooted.graph (D.embed u)*E K := by
    change N (graph_glue_at_root D.rooted.graph K.graph (D.embed u) K.root)=_
    rw [glue_N D.rooted.graph K.graph (D.embed u) K.root]; dsimp only [R,E]; ring
  rw [lhs,rhs,hE,hR]
  exact add_le_add (add_le_add_left hN _) (mul_le_mul_of_nonneg_right (hH u hu) (by linarith))
end TerminalCore1491
end

theorem cut_multiroot_terminal_branch_count_lower_bound {k : ℕ} (G : SimpleGraph (Fin k)) (u : Fin k) (ps : List (TerminalCore1491.Branch k))
    (A : CycleCut1491.Word.RootedGraph) (len : ℕ) (hk : 3 ≤ k) (hc : G.Connected)
    (hdel : ∀ v : Fin k, (G.induce ({v}ᶜ : Set (Fin k))).Connected)
    (hn : (ps.map TerminalCore1491.Branch.site).Nodup) (hu : u ∉ ps.map TerminalCore1491.Branch.site) (hx : 1 ≤ ThreeArm1491.E A) :
    ManyArm1491.value k (ManyArm1491.plus (ManyArm1491.ext (ThreeArm1491.E A) (ThreeArm1491.R A) len) (ManyArm1491.stats (TerminalCore1491.data ps))) ≤ ThreeArm1491.N (TerminalCore1491.original G u ps A len).graph := by exact TerminalCore1491.full_lower G u ps A len hk hc hdel hn hu hx
