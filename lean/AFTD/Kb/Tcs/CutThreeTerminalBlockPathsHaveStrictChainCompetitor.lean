import AFTD.Prelude
import AFTD.Kb.Tcs.CutThreeTerminalCoreWithBridgedGadgets
import AFTD.Kb.Tcs.CutChainGraph
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo
import AFTD.Kb.Tcs.GraphGlueMarkedFamilyCount
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Delta

/-!
# cut_three_terminal_block_paths_have_strict_chain_competitor

Topic: graphs   Node: 1678b5ba07b8

Provenance: helper lemma. Local block reductions for arXiv:2612.00029, Conjecture 1, sections 8.3 and 8.4.

Every two-connected k-vertex core with three distinct terminals carrying end gadgets by arbitrary bridge paths has strictly more connected induced sets than the explicit indexed chain with ends a and k+p+q-4, where a is the largest terminal gadget.
-/

section
namespace ThreeArm1491
open CycleCut1491.Word
open CoreCut1491.Project

theorem triple_pos {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected) (u v w : V) :
    1 ≤ M G u v w := by
  classical
  have h : 0 < (fam G (fun S => (u∈S ∧ v∈S) ∧ w∈S)).card := by
    apply Finset.card_pos.mpr
    refine ⟨Finset.univ,(mem_fam _ _ _).2 ⟨by simp,?_⟩⟩
    rw [Finset.coe_univ]; exact G.induceUnivIso.connected_iff.mpr hG
  dsimp only [M]
  exact_mod_cast (show 1 ≤ _ from h)

theorem graph_lower (k : ℕ) (hk : 3 ≤ k) (G : SimpleGraph (Fin k)) (hc : G.Connected)
    (hdel : ∀v:Fin k,(G.induce ({v}ᶜ : Set (Fin k))).Connected)
    (u v w : Fin k) (huv : u≠v) (hvw : v≠w) (huw : u≠w)
    (a p q l m j : ℕ) (ha : 2 ≤ a) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    signatureLower k (tri a) (tri p) (tri q) l m j (delta a) (delta p) (delta q) ≤ 
    N (assembled G u v w (arm a ha l) (arm p hp m) (arm q hq j)) := by
  let A := arm a ha l
  let B := arm p hp m
  let C := arm q hq j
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
  have af := arm_factors a l ha
  have bf := arm_factors p m hp
  have cf := arm_factors q j hq
  have htri (x : ℕ) (hx : 2 ≤ x) : 0 ≤ tri x := by
    rw [←choose_tri x (by omega)]; positivity
  have ea : 0 ≤ tri a+(l:ℚ) := add_nonneg (htri _ ha) (by positivity)
  have eb : 0 ≤ tri p+(m:ℚ) := add_nonneg (htri _ hp) (by positivity)
  have ec : 0 ≤ tri q+(j:ℚ) := add_nonneg (htri _ hq) (by positivity)
  rw [total_factors,af.1,af.2,bf.1,bf.2,cf.1,cf.2]
  unfold signatureLower
  linarith only [hN,mul_le_mul_of_nonneg_right (hH u) ea,mul_le_mul_of_nonneg_right (hH v) eb,
    mul_le_mul_of_nonneg_right (hH w) ec,mul_le_mul_of_nonneg_right (hP v u huv.symm) (mul_nonneg ea eb),
    mul_le_mul_of_nonneg_right (hP w v hvw.symm) (mul_nonneg eb ec),
    mul_le_mul_of_nonneg_right (hP w u huw.symm) (mul_nonneg ec ea),
    mul_le_mul_of_nonneg_right (triple_pos G hc w v u) (mul_nonneg (mul_nonneg ea eb) ec)]

theorem strict_chain (k : ℕ) (hk : 3 ≤ k) (G : SimpleGraph (Fin k)) (hc : G.Connected)
    (hdel : ∀v:Fin k,(G.induce ({v}ᶜ : Set (Fin k))).Connected)
    (u v w : Fin k) (huv : u≠v) (hvw : v≠w) (huw : u≠w)
    (a p q l m j : ℕ) (ha : 2 ≤ a) (hp : 2 ≤ p) (hq : 2 ≤ q) (hpa : p ≤ a) (hqa : q ≤ a) :
    let n := k+(a-1)+(p-1)+(q-1)+l+m+j
    let c := l+m+j+3
    connected_vertex_subset_count (cut_chain_graph n c a (k+p+q-4)) < 
      connected_vertex_subset_count (assembled G u v w (arm a ha l) (arm p hp m) (arm q hq j)) := by
  let n := k+(a-1)+(p-1)+(q-1)+l+m+j
  let b := k+p+q-4
  let t := l+m+j
  have hb : 2 ≤ b := by dsimp [b]; omega
  have hn : a+b+(t+3)=n+2 := by dsimp [b,t,n]; omega
  have h1 := graph_lower k hk G hc hdel u v w huv hvw huw a p q l m j ha hp hq
  have dlow (x : ℕ) : 0 ≤ ((delta x:ℤ):ℚ) := by unfold CycleCut1491.Word.delta; split <;> norm_num
  have dhigh (x : ℕ) : ((delta x:ℤ):ℚ) ≤ 1 := by unfold CycleCut1491.Word.delta; split <;> norm_num
  have h2 := strict_lower (k:ℚ) a p q l m j (delta a) (delta p) (delta q) (delta b)
    (by exact_mod_cast hk) (by exact_mod_cast ha) (by exact_mod_cast hp) (by exact_mod_cast hq)
    (by exact_mod_cast hpa) (by exact_mod_cast hqa) (by positivity) (by positivity) (by positivity)
    (dhigh p) (dhigh q) (dlow b)
  have h3 := pure_value a b t n ha hb hn
  have hbr : (b:ℚ)=(k:ℚ)+p+q-4 := by dsimp [b]; rw [Nat.cast_sub (by omega : 4 ≤ k+p+q)]; push_cast; ring
  have htr : (t:ℚ)=(l:ℚ)+m+j := by dsimp [t]; push_cast; ring
  rw [hbr,htr] at h3
  have result := h3.trans_lt (h2.trans_le h1)
  exact_mod_cast result
end ThreeArm1491
end

theorem cut_three_terminal_block_paths_have_strict_chain_competitor (k : ℕ) (hk : 3 ≤ k) (G : SimpleGraph (Fin k)) (hc : G.Connected)
    (hdel : ∀v:Fin k,(G.induce ({v}ᶜ : Set (Fin k))).Connected)
    (u v w : Fin k) (huv : u≠v) (hvw : v≠w) (huw : u≠w)
    (a p q l m j : ℕ) (ha : 2 ≤ a) (hp : 2 ≤ p) (hq : 2 ≤ q) (hpa : p ≤ a) (hqa : q ≤ a) :
    let n := k+(a-1)+(p-1)+(q-1)+l+m+j
    let c := l+m+j+3
    connected_vertex_subset_count (cut_chain_graph n c a (k+p+q-4)) < 
      connected_vertex_subset_count (ThreeArm1491.assembled G u v w (ThreeArm1491.arm a ha l) (ThreeArm1491.arm p hp m) (ThreeArm1491.arm q hq j)) := by exact ThreeArm1491.strict_chain k hk G hc hdel u v w huv hvw huw a p q l m j ha hp hq hpa hqa
