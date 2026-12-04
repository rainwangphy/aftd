import AFTD.Prelude
import AFTD.Kb.Tcs.CutThreeTerminalBlockPathsHaveStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.GlueVertexCardAddOne
import AFTD.Kb.Tcs.CutChainOneBeadConnectedSetFormula
import AFTD.Kb.Tcs.CutAntipodalBlockPathReducesToIndexedChain
import AFTD.Kb.Tcs.CutVertexCount
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.CutEndGadget
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.V

/-!
# cut_three_root_block_compression_arbitrary_exterior

Topic: graphs   Node: 7b18a2328cdb

Provenance: helper lemma. Local block reductions for arXiv:2612.00029, Conjecture 1, sections 8.3 and 8.4.

A core with three ports can be compressed locally when one carries an arbitrary exterior whose rooted excess dominates both other terminal gadgets. The same exterior is retained, and the replacement preserves the order and cut count and strictly lowers the objective.
-/

section
namespace ThreeArm1491
open CycleCut1491 CycleCut1491.Word
noncomputable abbrev prolong (A : RootedGraph) (t : ℕ) := (List.replicate t bridge).foldl extend A
theorem prolong_factors (A : RootedGraph) (t : ℕ) :
    E (prolong A t)=E A+t ∧ R (prolong A t)=rest (E A) t (E A-R A) := by
  have h := fold_sig A (List.replicate t bridge)
  rw [bridges] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  change (connected_vertex_subset_count (prolong A t).graph : ℤ) =
    (connected_vertex_subset_count A.graph:ℤ)+(t:ℤ)*(((connected_vertex_subset_count_through A.graph A.root:ℤ)-1)+2)+(t:ℤ)*(t-1)/2 at h1
  change (connected_vertex_subset_count_through (prolong A t).graph (prolong A t).root : ℤ)-1=
    (connected_vertex_subset_count_through A.graph A.root : ℤ)-1+t at h2
  have hN := congrArg (fun z:ℤ => (z:ℚ)) h1
  have hH := congrArg (fun z:ℤ => (z:ℚ)) h2
  push_cast at hN hH
  rw [int_tri] at hN
  constructor
  · exact hH
  · dsimp only [R,E,N,H,rest]
    linarith only [hN,hH]

theorem close_value (A : RootedGraph) (b t : ℕ) (hb : 2 ≤ b) :
    N (close (prolong A (t+2)) b hb).graph=comparison (E A) b t (E A-R A) (delta b) := by
  let X := prolong A (t+2)
  have g := glue_N X.graph (cut_end_gadget b hb) X.root (⟨0,by omega⟩:Fin b)
  have he := CycleCut1491.end_signature b hb
  have e1 := congrArg (fun z:ℤ => (z:ℚ)) he.1
  have e2 := congrArg (fun z:ℤ => (z:ℚ)) he.2
  change ((connected_vertex_subset_count (cut_end_gadget b hb):ℤ):ℚ) = ((2*x b+1-delta b:ℤ):ℚ) at e1
  change ((connected_vertex_subset_count_through (cut_end_gadget b hb) ⟨0,by omega⟩:ℤ):ℚ) = ((x b+1:ℤ):ℚ) at e2
  simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_one,Int.cast_ofNat_Int,Int.cast_natCast,x_tri b (by omega)] at e1 e2
  change N (cut_end_gadget b hb)=_ at e1
  change H (cut_end_gadget b hb) ⟨0,by omega⟩=_ at e2
  rw [e1,e2] at g
  have hf := prolong_factors A (t+2)
  change E X=E A+((t+2:ℕ):ℚ) ∧ R X=rest (E A) ((t+2:ℕ):ℚ) (E A-R A) at hf
  have hx : H X.graph X.root=E X+1 := by dsimp only [E]; ring
  have hn : N X.graph=R X+H X.graph X.root := by dsimp only [R]; ring
  change N (graph_glue_at_root X.graph (cut_end_gadget b hb) X.root ⟨0,by omega⟩)=_
  rw [g,hn,hx,hf.1,hf.2]
  dsimp only [comparison,rest,tri]
  push_cast
  ring

theorem general_lower (k : ℕ) (hk : 3 ≤ k) (G : SimpleGraph (Fin k)) (hc : G.Connected)
    (hdel : ∀v:Fin k,(G.induce ({v}ᶜ : Set (Fin k))).Connected)
    (u v w : Fin k) (huv : u≠v) (hvw : v≠w) (huw : u≠w)
    (A B C : RootedGraph) (ea : 0 ≤ E A) (eb : 0 ≤ E B) (ec : 0 ≤ E C) :
    R A+R B+R C+(k:ℚ)*(k-1)+1+(1+tri k)*(E A+E B+E C)+
      (k-1)*(E A*E B+E B*E C+E C*E A)+E A*E B*E C ≤ N (assembled G u v w A B C) := by
  have hk' : 3 ≤ Fintype.card (Fin k) := by simpa using hk
  have hs : ((k-1 : ℕ):ℚ)=(k:ℚ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
  have hcN := total_low G hk' hc hdel
  rw [Fintype.card_fin] at hcN
  have hN : (k:ℚ)*(k-1)+1 ≤ N G := by
    have h := (show ((k*(k-1)+1 : ℕ):ℚ) ≤ N G by exact_mod_cast hcN)
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,hs] using h
  have hH (z : Fin k) : 1+tri k ≤ H G z := by
    have h := single_low G hk' hc hdel z
    rw [Fintype.card_fin] at h
    have hh : 1+((k.choose 2 : ℕ):ℚ) ≤ H G z := by exact_mod_cast h
    rwa [choose_tri k (by omega)] at hh
  have hP (x y : Fin k) (hxy : x≠y) : (k:ℚ)-1 ≤ P G x y := by
    have h := pair_low G hk' hc hdel x y hxy
    rw [Fintype.card_fin] at h
    rw [←hs]
    exact_mod_cast h
  rw [total_factors]
  linarith only [hN,mul_le_mul_of_nonneg_right (hH u) ea,mul_le_mul_of_nonneg_right (hH v) eb,
    mul_le_mul_of_nonneg_right (hH w) ec,mul_le_mul_of_nonneg_right (hP v u huv.symm) (mul_nonneg ea eb),
    mul_le_mul_of_nonneg_right (hP w v hvw.symm) (mul_nonneg eb ec),
    mul_le_mul_of_nonneg_right (hP w u huw.symm) (mul_nonneg ec ea),
    mul_le_mul_of_nonneg_right (triple_pos G hc w v u) (mul_nonneg (mul_nonneg ea eb) ec)]

theorem exterior_value (k : ℕ) (hk : 3 ≤ k) (G : SimpleGraph (Fin k)) (hc : G.Connected)
    (hdel : ∀v:Fin k,(G.induce ({v}ᶜ : Set (Fin k))).Connected)
    (u v w : Fin k) (huv : u≠v) (hvw : v≠w) (huw : u≠w)
    (A : RootedGraph) (p q l m j : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hap : tri p ≤ E A) (haq : tri q ≤ E A) :
    let b := k+p+q-4
    ∀ hb : 2 ≤ b,
    connected_vertex_subset_count (close (prolong A (l+m+j+2)) b hb).graph < 
      connected_vertex_subset_count (assembled G u v w (prolong A l) (arm p hp m) (arm q hq j)) := by
  let b := k+p+q-4
  let t := l+m+j
  dsimp only
  intro hb
  have xlow (x:ℕ) (hx : 2 ≤ x) : 1 ≤ tri x := by
    have h := Nat.choose_le_choose 2 hx
    rw [←choose_tri x (by omega)]
    exact_mod_cast (show 1 ≤ x.choose 2 by simpa using h)
  have af := prolong_factors A l
  have bf := arm_factors p m hp
  have cf := arm_factors q j hq
  have hA := le_trans (xlow p hp) hap
  have lo := general_lower k hk G hc hdel u v w huv hvw huw (prolong A l) (arm p hp m) (arm q hq j)
    (by rw [af.1]; linarith) (by rw [bf.1]; linarith [xlow p hp]) (by rw [cf.1]; linarith [xlow q hq])
  rw [af.1,af.2,bf.1,bf.2,cf.1,cf.2] at lo
  change signatureLower (k:ℚ) (E A) (tri p) (tri q) l m j (E A-R A) (delta p) (delta q) ≤ _ at lo
  have dd (a:ℕ) : 0 ≤ ((delta a:ℤ):ℚ) ∧ ((delta a:ℤ):ℚ) ≤ 1 := by unfold CycleCut1491.Word.delta; split <;> norm_num
  have hbr : (b:ℚ)=(k:ℚ)+p+q-4 := by dsimp [b]; rw [Nat.cast_sub (by omega : 4 ≤ k+p+q)]; push_cast; ring
  have htr : (t:ℚ)=(l:ℚ)+m+j := by dsimp [t]; push_cast; ring
  have hc1 := concentrate (k:ℚ) (E A) (tri p) (tri q) l m j (E A-R A) (delta p) (delta q)
    (by exact_mod_cast hk) (by linarith [xlow p hp]) (by linarith [xlow q hq]) hap haq
    (by positivity) (by positivity) (by positivity)
  have hc2 := compress (k:ℚ) p q (E A) (t:ℚ) (E A-R A) (delta p) (delta q) (delta b)
    (by exact_mod_cast hk) (by exact_mod_cast hp) (by exact_mod_cast hq) hA (by positivity)
    (dd p).2 (dd q).2 (dd b).1
  have h0 := close_value A b t hb
  rw [hbr] at h0
  rw [htr] at hc2 h0
  exact_mod_cast h0.trans_lt (hc2.trans_le (hc1.trans lo))

theorem prolong_shape (A : RootedGraph) (hA : valid A) (t : ℕ) :
    valid (prolong A t) ∧ away (prolong A t)=away A+t ∧ Fintype.card (prolong A t).V=Fintype.card A.V+t := by
  obtain ⟨hh,ha⟩ := folds_valid A hA (List.replicate t bridge)
  have hc := fold_size A (List.replicate t bridge)
  simp only [List.length_replicate,mass_bridges,add_zero] at ha hc
  exact ⟨hh,ha,hc⟩

theorem closing_shape (A : RootedGraph) (hA : valid A) (t b : ℕ) (hb : 2 ≤ b) :
    let H := close (prolong A t) b hb
    H.graph.Connected ∧ Fintype.card H.V+1=Fintype.card A.V+t+b ∧ cut_vertex_count H.graph=away A+t+1 := by
  let X := prolong A t
  obtain ⟨hX,hh,hsize⟩ := prolong_shape A hA t
  let z : Fin b := ⟨0,by omega⟩
  have he := end_good b hb
  have hn : ∃v:Fin b,v≠z := ⟨⟨1,by omega⟩,by intro h; have := congrArg Fin.val h; change 1=0 at this; omega⟩
  have cut := glued_cuts X.graph (cut_end_gadget b hb) X.root z hX.1 he.1 hX.2 hn he.2
  have card := glue_vertex_card_add_one (V:=X.V) z
  rw [Fintype.card_fin] at card
  change Fintype.card (close X b hb).V+1=Fintype.card X.V+b at card
  change Fintype.card X.V=_ at hsize
  rw [hsize] at card
  refine ⟨join_conn _ _ _ _ hX.1 he.1,card,?_⟩
  change (cuts (graph_glue_at_root X.graph (cut_end_gadget b hb) X.root z)).card=_
  rw [cut,Finset.card_map,Finset.card_insert_of_notMem (Finset.notMem_erase _ _)]
  exact congrArg (·+1) hh

theorem exterior_admissible (k : ℕ) (hk : 3 ≤ k) (G : SimpleGraph (Fin k)) (hc : G.Connected)
    (hdel : ∀v:Fin k,(G.induce ({v}ᶜ : Set (Fin k))).Connected)
    (u v w : Fin k) (huv : u≠v) (hvw : v≠w) (huw : u≠w)
    (A : RootedGraph) (hA : valid A) (p q l m j : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hap : tri p ≤ E A) (haq : tri q ≤ E A) :
    let T := pack G u v w (prolong A l) (arm p hp m) (arm q hq j)
    let b := k+p+q-4
    ∃hb : 2 ≤ b,
      let C := close (prolong A (l+m+j+2)) b hb
      T.graph.Connected ∧ C.graph.Connected ∧ Fintype.card C.V=Fintype.card T.V ∧
      cut_vertex_count C.graph=cut_vertex_count T.graph ∧
      connected_vertex_subset_count C.graph < connected_vertex_subset_count T.graph := by
  let T := pack G u v w (prolong A l) (arm p hp m) (arm q hq j)
  let b := k+p+q-4
  let t := l+m+j+2
  have hb : 2 ≤ b := by dsimp [b]; omega
  let C := close (prolong A t) b hb
  have aa := prolong_shape A hA l
  have bb := arm_shape p m hp
  have cc := arm_shape q j hq
  obtain ⟨hT,hn,ht⟩ := star_shape k G hc hdel u v w huv hvw huw _ _ _ aa.1 bb.1 cc.1
  rw [aa.2.2,bb.2.2,cc.2.2] at hn
  rw [aa.2.1,bb.2.1,cc.2.1] at ht
  obtain ⟨hC,hn',ht'⟩ := closing_shape A hA t b hb
  have hlt := exterior_value k hk G hc hdel u v w huv hvw huw A p q l m j hp hq hap haq hb
  refine ⟨hb,hT,hC,?_,?_,hlt⟩
  · change Fintype.card C.V=Fintype.card T.V
    change Fintype.card T.V+3=_ at hn
    change Fintype.card C.V+1=_ at hn'
    have bt : b=k+p+q-4 := rfl
    have tt : t=l+m+j+2 := rfl
    omega
  · change cut_vertex_count C.graph=cut_vertex_count T.graph
    change cut_vertex_count C.graph=_ at ht'
    change cut_vertex_count T.graph=_ at ht
    have tt : t=l+m+j+2 := rfl
    omega
end ThreeArm1491
end

theorem cut_three_root_block_compression_arbitrary_exterior (k : ℕ) (hk : 3 ≤ k) (G : SimpleGraph (Fin k)) (hc : G.Connected)
    (hdel : ∀v:Fin k,(G.induce ({v}ᶜ : Set (Fin k))).Connected)
    (u v w : Fin k) (huv : u≠v) (hvw : v≠w) (huw : u≠w)
    (A : CycleCut1491.Word.RootedGraph) (hA : CycleCut1491.Word.valid A) (p q l m j : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hap : ThreeArm1491.tri p ≤ ThreeArm1491.E A) (haq : ThreeArm1491.tri q ≤ ThreeArm1491.E A) :
    let T := ThreeArm1491.pack G u v w (ThreeArm1491.prolong A l) (ThreeArm1491.arm p hp m) (ThreeArm1491.arm q hq j)
    let b := k+p+q-4
    ∃hb : 2 ≤ b,
      let C := CycleCut1491.Word.close (ThreeArm1491.prolong A (l+m+j+2)) b hb
      T.graph.Connected ∧ C.graph.Connected ∧ Fintype.card C.V=Fintype.card T.V ∧
      cut_vertex_count C.graph=cut_vertex_count T.graph ∧
      connected_vertex_subset_count C.graph < connected_vertex_subset_count T.graph := by exact ThreeArm1491.exterior_admissible k hk G hc hdel u v w huv hvw huw A hA p q l m j hp hq hap haq
