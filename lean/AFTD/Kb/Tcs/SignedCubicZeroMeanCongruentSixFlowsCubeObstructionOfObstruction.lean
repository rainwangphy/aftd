import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraph
import AFTD.Kb.Tcs.BidirectedIsSimple
import AFTD.Kb.Tcs.BidirectedThreeEdgeConnected
import AFTD.Kb.Tcs.BidirectedIsCubic
import AFTD.Kb.Tcs.BidirectedHasZeroMeanCongruentSixFlows
import AFTD.Kb.Tcs.SignedCubeObstruction
import AFTD.Kb.Tcs.SixFlowZeroMeanColumn
import AFTD.Kb.Tcs.SignedCubeCanonicalNoZeroMeanSixFlows
import AFTD.Kb.Tcs.BidirectedIncidence

/-!
# signed_cubic_zero_mean_congruent_six_flows_cube_obstruction_of_obstruction

Topic: graphs   Node: c50196b95250

Provenance: original. Related work: OP-3587, obstruction direction of the conjecture proposed in AFTD. Related work on individual congruent lifts includes OP-3190 and arXiv:2612.06685, Appendix A. Experiments 61338, 70314 and 70315 motivated the cube argument.

If a simple 3-edge-connected cubic signed graph G on vertex type V with finite edge type E and decidable equality on V admits the signed cube obstruction, then it does not admit a family of zero-mean congruent six-flows.
-/

namespace CubeProject
open Finset

abbrev C := Fin 3 → Bool
def Adj (c d : C) := ∃! i, c i ≠ d i
instance instAdj (c d : C) : Decidable (Adj c d) := by unfold Adj ExistsUnique; infer_instance

def UnitSign (x : ℤ) := x = 1 ∨ x = -1
lemma UnitSign.mul {x y : ℤ} (h : UnitSign x) (k : UnitSign y) : UnitSign (x*y) := by
  rcases h with rfl | rfl <;> rcases k with rfl | rfl <;> simp [UnitSign]

lemma UnitSign.sq {x : ℤ} (h : UnitSign x) : x*x=1 := by
  rcases h with rfl | rfl <;> simp

variable {V E : Type*} {G : BidirectedMultigraph V E} {P : V → C} {θ : V → ℤ}
  {c d x y z : C} {e f k : E}

def Link (G : BidirectedMultigraph V E) (P : V → C) (c d : C) (e : E) :=
  (P (G.src e) = c ∧ P (G.tgt e) = d) ∨ (P (G.src e) = d ∧ P (G.tgt e) = c)

lemma Link.rev (h : Link G P c d e) : Link G P d c e := Or.symm h

lemma Link.ne (h : Link G P c x e) (j : Link G P c y f) (hn : x ≠ y) : e ≠ f := by
  rintro rfl
  rcases h with ⟨hs, ht⟩|⟨hs, ht⟩ <;> rcases j with ⟨js, jt⟩|⟨js, jt⟩ <;> exact hn (by grind)

def edgeSign (G : BidirectedMultigraph V E) (θ : V → ℤ) (e : E) :=
  θ (G.src e) * θ (G.tgt e) * (-G.srcDir e * G.tgtDir e)

def cubeCoef (G : BidirectedMultigraph V E) (P : V → C) (θ : V → ℤ) (c : C) (e : E) :=
  (if P (G.src e) = c then θ (G.src e) else 0) * G.srcDir e +
  (if P (G.tgt e) = c then θ (G.tgt e) else 0) * G.tgtDir e

lemma sign_mem (G : BidirectedMultigraph V E) (ht : ∀ v, UnitSign (θ v)) (e : E) :
    UnitSign (edgeSign G θ e) := by
  have hs : UnitSign (-G.srcDir e) := by
    rcases G.srcDir_mem e with h|h <;> rw [h] <;> simp [UnitSign]
  exact ((ht _).mul (ht _)).mul (hs.mul (G.tgtDir_mem e))

lemma Link.mem (h : Link G P c d e) (hn : c ≠ d) (ht : ∀ v, UnitSign (θ v)) :
    UnitSign (cubeCoef G P θ c e) := by
  rcases h with ⟨hs,hu⟩|⟨hs,hu⟩ <;> simp only [cubeCoef,hs,hu,if_true,if_neg (Ne.symm hn),
    zero_mul,zero_add,add_zero]
  · exact (ht _).mul (G.srcDir_mem e)
  · exact (ht _).mul (G.tgtDir_mem e)

lemma Link.other (h : Link G P c d e) (hn : c ≠ d) (ht : ∀ v, UnitSign (θ v)) :
    cubeCoef G P θ d e = -(edgeSign G θ e * cubeCoef G P θ c e) := by
  have a := (ht (G.src e)).sq
  have b := (ht (G.tgt e)).sq
  have r := UnitSign.sq (G.srcDir_mem e)
  have s := UnitSign.sq (G.tgtDir_mem e)
  rcases h with ⟨hs,hu⟩|⟨hs,hu⟩ <;>
    simp only [cubeCoef,hs,hu,if_true,if_neg hn,if_neg (Ne.symm hn),zero_mul,zero_add,add_zero,edgeSign]
  · linear_combination -θ (G.tgt e)*G.tgtDir e * (G.srcDir e)^2 * a -
      θ (G.tgt e)*G.tgtDir e * r
  · linear_combination -θ (G.src e)*G.srcDir e * (G.tgtDir e)^2 * b -
      θ (G.src e)*G.srcDir e * s

lemma internal (h : P (G.src e) = P (G.tgt e)) (ht : ∀ v, UnitSign (θ v))
    (he : edgeSign G θ e = 1) (c : C) : cubeCoef G P θ c e = 0 := by
  simp only [cubeCoef, h]
  split
  · have a := (ht (G.src e)).mul (G.srcDir_mem e)
    have b := (ht (G.tgt e)).mul (G.tgtDir_mem e)
    have hab : (θ (G.src e)*G.srcDir e) * (θ (G.tgt e)*G.tgtDir e) = -1 := by
      unfold edgeSign at he
      linear_combination -he
    unfold UnitSign at a b
    rcases a with a|a <;> rcases b with b|b <;> rw [a,b] at hab ⊢ <;> norm_num at *
  · simp

variable [Fintype E]

lemma cubeFiber [DecidableEq V] (G : BidirectedMultigraph V E) (P : V → C) (θ : V → ℤ)
    (g : E → ℤ) (hg : ∀ v, ∑ e, bidirected_incidence G e v * g e = 0) (c : C) :
    ∑ e, cubeCoef G P θ c e * g e = 0 := by
  let T := univ.image G.src ∪ univ.image G.tgt
  let w := fun v => if P v = c then θ v else 0
  calc
    _ = ∑ v ∈ T, w v * ∑ e, bidirected_incidence G e v * g e := by
      simp only [mul_sum]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      have hs : G.src e ∈ T := mem_union_left _ (mem_image_of_mem _ (mem_univ _))
      have ht : G.tgt e ∈ T := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
      simp only [bidirected_incidence, add_mul, mul_add, ite_mul, mul_ite, zero_mul,
        mul_zero, sum_add_distrib, sum_ite_eq, if_pos hs, if_pos ht, w, cubeCoef, mul_assoc]
    _ = 0 := by simp [hg]

lemma cubeThree
    (ht : ∀ v, UnitSign (θ v))
    (hi : ∀ e, P (G.src e) = P (G.tgt e) → edgeSign G θ e = 1)
    (hu : ∀ a b, Adj a b → ∃! e, Link G P a b e)
    (hc : ∀ e, P (G.src e) ≠ P (G.tgt e) → Adj (P (G.src e)) (P (G.tgt e)))
    (hx : Link G P c x e) (hy : Link G P c y f) (hz : Link G P c z k)
    (hn : x ≠ y ∧ x ≠ z ∧ y ≠ z)
    (hall : ∀ u, Adj c u → u=x ∨ u=y ∨ u=z)
    (g : E → ℤ) (hg : ∑ e, cubeCoef G P θ c e * g e = 0) :
    cubeCoef G P θ c e * g e + cubeCoef G P θ c f * g f + cubeCoef G P θ c k * g k = 0 := by
  classical
  have aux (i : E) (ho : i ∉ ({e,f,k} : Finset E)) (u : C)
      (hl : Link G P c u i) (ha : Adj c u) : False := by
    have hh {j : E} (hj : Link G P c u j) : i = j := (hu c u ha).unique hl hj
    apply ho
    simp only [mem_insert, mem_singleton]
    rcases hall u ha with rfl|rfl|rfl
    · exact .inl (hh hx)
    · exact .inr (.inl (hh hy))
    · exact .inr (.inr (hh hz))
  have eq : (∑ i ∈ ({e,f,k} : Finset E), cubeCoef G P θ c i * g i) = 0 := by
    rw [← hg]
    apply sum_subset (subset_univ _)
    intro i _ ho
    by_cases he : P (G.src i) = P (G.tgt i)
    · rw [internal he ht (hi i he), zero_mul]
    have ha := hc i he
    by_cases hs : P (G.src i) = c
    · subst c
      exact (aux i ho _ (.inl ⟨rfl,rfl⟩) ha).elim
    by_cases hd : P (G.tgt i) = c
    · subst c
      apply (aux i ho (P (G.src i)) (.inr ⟨rfl,rfl⟩) _).elim
      simpa only [Adj, ne_comm] using ha
    simp [cubeCoef,hs,hd]
  simpa [hx.ne hy hn.1,hx.ne hz hn.2.1,hy.ne hz hn.2.2,add_assoc] using eq
end CubeProject

namespace CubeProject
open Finset

variable {V E : Type*} {G : BidirectedMultigraph V E} {P : V → C} {θ : V → ℤ}
  {c d x y z : C} {e f k l : E}

lemma Link.disjoint (h : Link G P c x e) (j : Link G P y z f) (hcy : c ≠ y)
    (hcz : c ≠ z) : e ≠ f := by
  rintro rfl
  unfold Link at *
  grind

def Face (G : BidirectedMultigraph V E) (P : V → C) (θ : V → ℤ) (i : Fin 3) (b : Bool) :=
  ∃ e₁ e₂ e₃ e₄ : E,
    e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₁ ≠ e₄ ∧ e₂ ≠ e₃ ∧ e₂ ≠ e₄ ∧ e₃ ≠ e₄ ∧
    (∀ e : E, (P (G.src e) ≠ P (G.tgt e) ∧ P (G.src e) i = b ∧ P (G.tgt e) i = b) ↔
      (e = e₁ ∨ e = e₂ ∨ e = e₃ ∨ e = e₄)) ∧
    edgeSign G θ e₁ * edgeSign G θ e₂ * edgeSign G θ e₃ * edgeSign G θ e₄ = -1

lemma cubeSquare {i : Fin 3} {b : Bool} (hs : Face G P θ i b)
    (he : Link G P c x e) (hf : Link G P c y f)
    (hk : Link G P x z k) (hl : Link G P y z l)
    (hn : c ≠ x ∧ c ≠ y ∧ c ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z)
    (hb : c i = b ∧ x i = b ∧ y i = b ∧ z i = b) :
    edgeSign G θ e * edgeSign G θ f * edgeSign G θ k * edgeSign G θ l = -1 := by
  classical
  obtain ⟨a₁,a₂,a₃,a₄,h12,h13,h14,h23,h24,h34,hm,hprod⟩ := hs
  obtain ⟨ncx,ncy,ncz,nxy,nxz,nyz⟩ := hn
  obtain ⟨hc,hx,hy,hz⟩ := hb
  have nef := he.ne hf nxy
  have nek := he.rev.ne hk ncz
  have nel := he.disjoint hl ncy ncz
  have nfk := hf.disjoint hk ncx ncz
  have nfl := hf.rev.ne hl ncz
  have nkl := hk.rev.ne hl.rev nxy
  have mem {u v : C} {j : E} (h : Link G P u v j) (hne : u ≠ v) (hu : u i = b)
      (hv : v i = b) : j ∈ ({a₁,a₂,a₃,a₄} : Finset E) := by
    simp only [mem_insert,mem_singleton,← hm]
    rcases h with ⟨h1,h2⟩|⟨h1,h2⟩ <;> simp [h1,h2,hne,Ne.symm hne,hu,hv]
  have sets : ({e,f,k,l} : Finset E) = {a₁,a₂,a₃,a₄} := by
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem he ncx hc hx, mem hf ncy hc hy, mem hk nxz hx hz, mem hl nyz hy hz⟩
    · simp [nef,nek,nel,nfk,nfl,nkl,h12,h13,h14,h23,h24,h34]
  have h := congrArg (fun t : Finset E => ∏ j ∈ t, edgeSign G θ j) sets
  simp [nef,nek,nel,nfk,nfl,nkl,h12,h13,h14,h23,h24,h34,← mul_assoc] at h
  exact h.trans hprod

end CubeProject

namespace CubeProject

lemma cubeAdvance {a b c d : ℤ} (hb : UnitSign b) (hs : a*b*c*d = -1) (t : ℤ) :
    t*a*c*d = -(t*b) := by
  linear_combination t*b * hs - t*a*c*d * hb.sq

lemma cubeCancel {a : ℤ} (h : UnitSign a) (t : ℤ) : t*a*a = t := by
  rw [mul_assoc,h.sq,mul_one]

variable {V E : Type*} {G : BidirectedMultigraph V E} {P : V → C} {θ : V → ℤ}
  {c d x y z : C} {e f k : E}

lemma Link.back (h : Link G P c d e) (hn : c ≠ d) (ht : ∀ v, UnitSign (θ v))
    {t u : ℤ} (he : u * edgeSign G θ e = t) :
    u * cubeCoef G P θ d e = -(t * cubeCoef G P θ c e) := by
  rw [h.other hn ht, mul_neg, ← mul_assoc, he]

lemma Link.same (h : Link G P c d e) (hn : c ≠ d) (ht : ∀ v, UnitSign (θ v))
    {t u : ℤ} (he : u * edgeSign G θ e = -t) :
    u * cubeCoef G P θ d e = t * cubeCoef G P θ c e := by
  rw [h.back hn ht he, neg_mul, neg_neg]

lemma cubePreserve {m : ℕ} {hm : 0 < m} {g : Fin m → ℤ} (h : six_flow_zero_mean_column hm g)
    {a : ℤ} (ha : UnitSign a) : six_flow_zero_mean_column hm (fun i => a * g i) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    rcases ha with rfl|rfl <;> simpa using h.1 i
  · intro i
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (h.2.1 i) _
  · rw [← Finset.mul_sum, h.2.2, mul_zero]

lemma cubeScale {a b c : ℤ} (t : ℤ) {g h j : ℤ} (hs : a*g+b*h+c*j=0) :
    t*a*g+t*b*h+t*c*j=0 := by
  simpa only [mul_add,← mul_assoc,mul_zero] using congrArg (t * ·) hs

def v0 : C := ![false,false,false]
def v1 : C := ![true,false,false]
def v2 : C := ![false,true,false]
def v3 : C := ![true,true,false]
def v4 : C := ![false,false,true]
def v5 : C := ![true,false,true]
def v6 : C := ![false,true,true]
def v7 : C := ![true,true,true]

lemma neighbors0 : ∀ u, Adj v0 u → u=v1 ∨ u=v2 ∨ u=v4 := by decide +kernel
lemma neighbors1 : ∀ u, Adj v1 u → u=v0 ∨ u=v3 ∨ u=v5 := by decide +kernel
lemma neighbors2 : ∀ u, Adj v2 u → u=v3 ∨ u=v0 ∨ u=v6 := by decide +kernel
lemma neighbors3 : ∀ u, Adj v3 u → u=v2 ∨ u=v1 ∨ u=v7 := by decide +kernel
lemma neighbors4 : ∀ u, Adj v4 u → u=v5 ∨ u=v6 ∨ u=v0 := by decide +kernel
lemma neighbors5 : ∀ u, Adj v5 u → u=v4 ∨ u=v7 ∨ u=v1 := by decide +kernel
lemma neighbors6 : ∀ u, Adj v6 u → u=v7 ∨ u=v4 ∨ u=v2 := by decide +kernel
lemma neighbors7 : ∀ u, Adj v7 u → u=v6 ∨ u=v5 ∨ u=v3 := by decide +kernel
end CubeProject

open CubeProject
set_option maxHeartbeats 3000000 in

/-- The signed cube obstruction prevents the existence of zero-mean congruent six-flows (OP-3587 partial). -/
theorem signed_cubic_zero_mean_congruent_six_flows_cube_obstruction_of_obstruction
    {V E : Type*} [Fintype E] [DecidableEq V]
    (G : BidirectedMultigraph V E)
    (h_simple : bidirected_is_simple G)
    (h_3ec : bidirected_three_edge_connected G)
    (h_cubic : bidirected_is_cubic G)
    (h_obs : signed_cube_obstruction G) :
    ¬ bidirected_has_zero_mean_congruent_six_flows G := by
  intro hfamily
  obtain ⟨P,θ,ht,_,_,hi,hu,hc,hs⟩ := h_obs
  obtain ⟨m,hm,g,hg,hb,hr,hz⟩ := hfamily
  change ∀ v, UnitSign (θ v) at ht
  change ∀ e, P (G.src e) = P (G.tgt e) → edgeSign G θ e = 1 at hi
  change ∀ c d, Adj c d → ∃! e, Link G P c d e at hu
  change ∀ i b, Face G P θ i b at hs
  have cols (e : E) : six_flow_zero_mean_column hm (fun i => g i e) :=
    ⟨fun i => hb i e, fun i => hr i e, hz e⟩
  obtain ⟨a, la, _⟩ := hu v0 v1 (by decide)
  obtain ⟨b, lb, _⟩ := hu v2 v3 (by decide)
  obtain ⟨c, lc, _⟩ := hu v4 v5 (by decide)
  obtain ⟨d, ld, _⟩ := hu v6 v7 (by decide)
  obtain ⟨x, lx, _⟩ := hu v0 v2 (by decide)
  obtain ⟨y, ly, _⟩ := hu v1 v3 (by decide)
  obtain ⟨z, lz, _⟩ := hu v4 v6 (by decide)
  obtain ⟨u, lu, _⟩ := hu v5 v7 (by decide)
  obtain ⟨p, lp, _⟩ := hu v0 v4 (by decide)
  obtain ⟨q, lq, _⟩ := hu v1 v5 (by decide)
  obtain ⟨r, lr, _⟩ := hu v2 v6 (by decide)
  obtain ⟨s, ls, _⟩ := hu v3 v7 (by decide)
  -- Switch along a spanning tree rooted at the all-false vertex.
  let t0 : ℤ := 1
  have h0 : UnitSign t0 := Or.inl rfl
  let t1 := t0 * edgeSign G θ a
  have h1 : UnitSign t1 := h0.mul (sign_mem G ht a)
  let t2 := t0 * edgeSign G θ x
  have h2 : UnitSign t2 := h0.mul (sign_mem G ht x)
  let t3 := t1 * edgeSign G θ y
  have h3 : UnitSign t3 := h1.mul (sign_mem G ht y)
  let t4 := t0 * edgeSign G θ p
  have h4 : UnitSign t4 := h0.mul (sign_mem G ht p)
  let t5 := t1 * edgeSign G θ q
  have h5 : UnitSign t5 := h1.mul (sign_mem G ht q)
  let t6 := t2 * edgeSign G θ r
  have h6 : UnitSign t6 := h2.mul (sign_mem G ht r)
  let t7 := t3 * edgeSign G θ s
  have h7 : UnitSign t7 := h3.mul (sign_mem G ht s)
  -- Each chord sign is forced by a negative square.
  have faceb := cubeSquare (hs 2 false) la lx ly lb (by decide) (by decide)
  have chordb : t3 * edgeSign G θ b = -t2 := cubeAdvance (sign_mem G ht x) faceb t0
  have facec := cubeSquare (hs 1 false) la lp lq lc (by decide) (by decide)
  have chordc : t5 * edgeSign G θ c = -t4 := cubeAdvance (sign_mem G ht p) facec t0
  have facez := cubeSquare (hs 0 false) lx lp lr lz (by decide) (by decide)
  have chordz : t6 * edgeSign G θ z = -t4 := cubeAdvance (sign_mem G ht p) facez t0
  have faceu := cubeSquare (hs 0 true) ly lq ls lu (by decide) (by decide)
  have chordu : t7 * edgeSign G θ u = -t5 := cubeAdvance (sign_mem G ht q) faceu t1
  have faced := cubeSquare (hs 1 true) lb lr ls ld (by decide) (by decide)
  have chordd : t7 * edgeSign G θ d = t6 := by
    have h := cubeAdvance (sign_mem G ht r) faced (t3 * edgeSign G θ b)
    rw [cubeCancel (sign_mem G ht b), chordb, neg_mul, neg_neg] at h
    exact h
  have rela := la.back (by decide) ht (u := t1) (cubeCancel (sign_mem G ht a) t0)
  have relb := lb.same (by decide) ht (u := t3) chordb
  have relc := lc.same (by decide) ht (u := t5) chordc
  have reld := ld.back (by decide) ht (u := t7) chordd
  have relx := lx.back (by decide) ht (u := t2) (cubeCancel (sign_mem G ht x) t0)
  have rely := ly.back (by decide) ht (u := t3) (cubeCancel (sign_mem G ht y) t1)
  have relz := lz.same (by decide) ht (u := t6) chordz
  have relu := lu.same (by decide) ht (u := t7) chordu
  have relp := lp.back (by decide) ht (u := t4) (cubeCancel (sign_mem G ht p) t0)
  have relq := lq.back (by decide) ht (u := t5) (cubeCancel (sign_mem G ht q) t1)
  have relr := lr.back (by decide) ht (u := t6) (cubeCancel (sign_mem G ht r) t2)
  have rels := ls.back (by decide) ht (u := t7) (cubeCancel (sign_mem G ht s) t3)
  refine signed_cube_canonical_no_zero_mean_six_flows hm
    (fun i => t0 * cubeCoef G P θ v0 a * g i a)
    (fun i => t2 * cubeCoef G P θ v2 b * g i b)
    (fun i => t4 * cubeCoef G P θ v4 c * g i c)
    (fun i => t6 * cubeCoef G P θ v6 d * g i d)
    (fun i => t0 * cubeCoef G P θ v0 x * g i x)
    (fun i => t1 * cubeCoef G P θ v1 y * g i y)
    (fun i => t4 * cubeCoef G P θ v4 z * g i z)
    (fun i => t5 * cubeCoef G P θ v5 u * g i u)
    (fun i => t0 * cubeCoef G P θ v0 p * g i p)
    (fun i => t1 * cubeCoef G P θ v1 q * g i q)
    (fun i => t2 * cubeCoef G P θ v2 r * g i r)
    (fun i => t3 * cubeCoef G P θ v3 s * g i s)
    (cubePreserve (cols a) (h0.mul (la.mem (by decide) ht)))
    (cubePreserve (cols b) (h2.mul (lb.mem (by decide) ht)))
    (cubePreserve (cols c) (h4.mul (lc.mem (by decide) ht)))
    (cubePreserve (cols d) (h6.mul (ld.mem (by decide) ht)))
    (cubePreserve (cols x) (h0.mul (lx.mem (by decide) ht)))
    (cubePreserve (cols y) (h1.mul (ly.mem (by decide) ht)))
    (cubePreserve (cols z) (h4.mul (lz.mem (by decide) ht)))
    (cubePreserve (cols u) (h5.mul (lu.mem (by decide) ht)))
    (cubePreserve (cols p) (h0.mul (lp.mem (by decide) ht)))
    (cubePreserve (cols q) (h1.mul (lq.mem (by decide) ht)))
    (cubePreserve (cols r) (h2.mul (lr.mem (by decide) ht)))
    (cubePreserve (cols s) (h3.mul (ls.mem (by decide) ht)))
    ?_
  intro i
  have eq0 := cubeScale t0 (cubeThree ht hi hu hc la lx lp (by decide) neighbors0
    (g i) (cubeFiber G P θ (g i) (hg i) v0))
  have eq1 := cubeScale t1 (cubeThree ht hi hu hc la.rev ly lq (by decide) neighbors1
    (g i) (cubeFiber G P θ (g i) (hg i) v1))
  simp only [rela, neg_mul] at eq1
  have eq2 := cubeScale t2 (cubeThree ht hi hu hc lb lx.rev lr (by decide) neighbors2
    (g i) (cubeFiber G P θ (g i) (hg i) v2))
  simp only [relx, neg_mul] at eq2
  have eq3 := cubeScale t3 (cubeThree ht hi hu hc lb.rev ly.rev ls (by decide) neighbors3
    (g i) (cubeFiber G P θ (g i) (hg i) v3))
  simp only [relb, rely, neg_mul] at eq3
  have eq4 := cubeScale t4 (cubeThree ht hi hu hc lc lz lp.rev (by decide) neighbors4
    (g i) (cubeFiber G P θ (g i) (hg i) v4))
  simp only [relp, neg_mul] at eq4
  have eq5 := cubeScale t5 (cubeThree ht hi hu hc lc.rev lu lq.rev (by decide) neighbors5
    (g i) (cubeFiber G P θ (g i) (hg i) v5))
  simp only [relc, relq, neg_mul] at eq5
  have eq6 := cubeScale t6 (cubeThree ht hi hu hc ld lz.rev lr.rev (by decide) neighbors6
    (g i) (cubeFiber G P θ (g i) (hg i) v6))
  simp only [relz, relr, neg_mul] at eq6
  have eq7 := cubeScale t7 (cubeThree ht hi hu hc ld.rev lu.rev ls.rev (by decide) neighbors7
    (g i) (cubeFiber G P θ (g i) (hg i) v7))
  simp only [reld, relu, rels, neg_mul] at eq7
  exact ⟨eq0,eq1,eq2,eq3,eq4,eq5,eq6,eq7⟩
