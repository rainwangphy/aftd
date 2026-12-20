import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraph
import AFTD.Kb.Tcs.BidirectedIsSimple
import AFTD.Kb.Tcs.BidirectedThreeEdgeConnected
import AFTD.Kb.Tcs.BidirectedIsCubic
import AFTD.Kb.Tcs.BidirectedHasNzIntegerFlow
import AFTD.Kb.Tcs.BidirectedHasZeroMeanCongruentSixFlows
import AFTD.Kb.Tcs.BidirectedTestDef
import AFTD.Kb.Tcs.BidirectedRelabel
import AFTD.Kb.Tcs.BidirectedSignedCanonical
import AFTD.Kb.Tcs.BidirectedNormalizeSrcDir
import AFTD.Kb.Tcs.BidirectedK4Src
import AFTD.Kb.Tcs.BidirectedK4Tgt
import AFTD.Kb.Tcs.BidirectedPrismSrc
import AFTD.Kb.Tcs.BidirectedPrismTgt
import AFTD.Kb.Tcs.BidirectedK33Src
import AFTD.Kb.Tcs.BidirectedK33Tgt
import AFTD.Kb.Tcs.BidirectedK4NormalizedDichotomy
import AFTD.Kb.Tcs.BidirectedPrismNormalizedDichotomy
import AFTD.Kb.Tcs.BidirectedK33NormalizedDichotomy
import AFTD.Kb.Tcs.BidirectedIncidence
import AFTD.Kb.Tcs.C

/-!
# signed_cubic_zero_mean_congruent_six_flows_of_card_lt_eight

Topic: graphs   Node: 1453cfd21f64

Provenance: formalization of a published result. Source: OP-3587

Every finite simple 3-edge-connected cubic signed graph with strictly fewer than 8 vertices that admits a nowhere-zero integer flow admits a family of zero-mean congruent six-flows.
-/

open Finset
namespace TinySix
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : BidirectedMultigraph V E)

lemma size (hs : bidirected_is_simple G) (hc : bidirected_is_cubic G) :
    Fintype.card V * 3 = Fintype.card E * 2 := by
  calc
    _ = ∑ _v : V, 3 := by simp
    _ = ∑ v : V, ∑ e : E, if G.src e = v ∨ G.tgt e = v then 1 else 0 := by
      apply sum_congr rfl
      intro v _
      rw [← card_filter, hc]
    _ = _ := by
      rw [sum_comm]
      suffices ∀ e, (∑ v : V, if G.src e = v ∨ G.tgt e = v then 1 else 0) = 2 by
        simp [this]
      intro e
      rw [← card_filter,show ({v : V | G.src e = v ∨ G.tgt e = v} : Finset V) = {G.src e,G.tgt e} by
        ext; simp [eq_comm]]
      simp [hs.1 e]

def adj (x y : V) := #{e : E | s(G.src e,G.tgt e) = s(x,y)}

lemma sym (x y : V) : adj G x y = adj G y x := by
  unfold adj
  rw [Sym2.eq_swap]
lemma self (hs : bidirected_is_simple G) (x : V) : adj G x x = 0 := by
  simp only [adj,card_eq_zero,filter_eq_empty_iff,mem_univ,forall_const,Sym2.eq_iff]
  intro e h
  exact hs.1 e (h.elim (fun h => h.1.trans h.2.symm) (fun h => h.1.trans h.2.symm))

lemma small (hs : bidirected_is_simple G) (x y : V) : adj G x y ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro e he f hf
  exact hs.2 _ _ ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)

lemma degree (hs : bidirected_is_simple G) (hc : bidirected_is_cubic G) (x : V) :
    ∑ y, adj G x y = 3 := by
  simp only [adj,card_filter]
  rw [sum_comm,← hc x,card_filter]
  apply sum_congr rfl
  intro e _
  by_cases a : G.src e = x
  · have b := (hs.1 e).symm
    subst x
    simp [Sym2.eq_iff,b]
  by_cases b : G.tgt e = x
  · subst x
    simp [Sym2.eq_iff,a]
  simp [Sym2.eq_iff,a,b]

lemma neis (hs : bidirected_is_simple G) (hc : bidirected_is_cubic G) (x : V) :
    #{y : V | adj G x y = 1} = 3 := by
  rw [card_filter,← degree G hs hc x]
  apply sum_congr rfl
  intro y _
  have := small G hs x y
  split <;> omega
end TinySix

open Finset
namespace TinySix
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {n m : ℕ}
def Sign (x : ℤ) : Prop := x = 1 ∨ x = -1
lemma Sign.mul {x y : ℤ} (h : Sign x) (g : Sign y) : Sign (x*y) := by
  exact sq_eq_one_iff.mp (by rw [mul_pow,sq_eq_one_iff.mpr h,sq_eq_one_iff.mpr g,one_mul])
lemma Sign.sq {x : ℤ} (h : Sign x) : x*x = 1 := by
  simpa [pow_two] using sq_eq_one_iff.mpr (show x = 1 ∨ x = -1 from h)

def wins {U F : Type*} [Fintype F] [DecidableEq U] (H : BidirectedMultigraph U F) :=
  bidirected_has_zero_mean_congruent_six_flows H ∨ ¬ bidirected_has_nz_integer_flow H

lemma carry (G : BidirectedMultigraph V E) (H : BidirectedMultigraph (Fin n) (Fin m))
    (v : Fin n ≃ V) (e : Fin m ≃ E) (w : Fin n → ℤ) (o : Fin m → ℤ)
    (hw : ∀ j, Sign (w j)) (ho : ∀ i, Sign (o i))
    (eq : ∀ i j, bidirected_incidence H i j * o i = w j * bidirected_incidence G (e i) (v j))
    (hf : bidirected_has_nz_integer_flow G) (win : wins H) :
    bidirected_has_zero_mean_congruent_six_flows G := by
  obtain ⟨f,hf,fn⟩ := hf
  have st (j : Fin n) (g : Fin m → ℤ) :
      ∑ i, bidirected_incidence H i j * (o i * g i) =
      w j * ∑ i, bidirected_incidence G (e i) (v j) * g i := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← mul_assoc, eq, mul_assoc]
  have flow : bidirected_has_nz_integer_flow H := by
    refine ⟨fun i => o i * f (e i), fun j => ?_, fun i => mul_ne_zero ?_ (fn _)⟩
    · rw [st]
      have z := e.sum_comp (fun t => bidirected_incidence G t (v j) * f t)
      rw [hf] at z
      rw [z,mul_zero]
    · rcases ho i with h|h <;> simp [h]
  obtain ⟨k,hk,g,hg,bg,dg,zg⟩ := win.resolve_right (not_not.mpr flow)
  refine ⟨k,hk,fun t i => o (e.symm i) * g t (e.symm i),?_,?_,?_,?_⟩
  · intro t a
    obtain ⟨j,rfl⟩ := v.surjective a
    rw [← e.sum_comp]
    simp only [e.symm_apply_apply]
    have u := st j (fun i => o i * g t i)
    simp only [← mul_assoc (o _) (o _),fun i => (ho i).sq,one_mul,hg] at u
    exact (mul_eq_zero.mp u.symm).resolve_left (by rcases hw j with h|h <;> simp [h])
  · intro t i
    rw [abs_mul, (abs_eq (by decide : (0:ℤ) ≤ 1)).mpr (ho _),one_mul]
    exact bg t _
  · intro t i
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (dg t _) _
  · intro i
    rw [← Finset.mul_sum,zg,mul_zero]

def normalized (a b : Fin m → Fin n) : Prop :=
  ∀ t : Fin m → ℤ, (∀ i, Sign (t i)) →
    ∃ w : Fin n → ℤ, (∀ j, Sign (w j)) ∧
      ∀ (s : Fin m → ℤ) (hs : ∀ i, Sign (s i)),
        (∀ i, s i = w (a i)*w (b i)*t i) →
        wins (bidirected_signed_canonical a b s hs)
end TinySix

open Finset
namespace TinySix
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {n m : ℕ}

def fits (G : BidirectedMultigraph V E) (a b : Fin m → Fin n) :=
  ∃ v : Fin n ≃ V, ∀ i, adj G (v (a i)) (v (b i)) = 1

lemma realize (G : BidirectedMultigraph V E) (hf : bidirected_has_nz_integer_flow G)
    (a b : Fin m → Fin n) (hu : ∀ i j, s(a i,b i) = s(a j,b j) → i=j)
    (he : Fintype.card E = m) (hn : normalized a b) (hv : fits G a b) :
    bidirected_has_zero_mean_congruent_six_flows G := by
  obtain ⟨v,hv⟩ := hv
  have exist (i : Fin m) : ∃ e, s(G.src e,G.tgt e) = s(v (a i),v (b i)) := by
    have c : 0 < adj G (v (a i)) (v (b i)) := by rw [hv];decide
    obtain ⟨e,h⟩ := Finset.card_pos.mp c
    exact ⟨e,(mem_filter.mp h).2⟩
  choose g hg using exist
  have inj : Function.Injective g := by
    intro i j h
    apply hu
    have c := congrArg (Sym2.map v.symm) ((hg i).symm.trans (by rw [h,hg]))
    simpa using c
  let e : Fin m ≃ E := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,by simp [he]⟩)
  have ends (i : Fin m) : ∃ x y, Sign x ∧ Sign y ∧
      ∀ j, bidirected_incidence G (e i) (v j) =
          (if a i = j then x else 0) + (if b i = j then y else 0) := by
    have h : s(G.src (e i),G.tgt (e i)) = s(v (a i),v (b i)) := hg i
    rcases Sym2.eq_iff.mp h with ⟨p,q⟩|⟨p,q⟩
    · refine ⟨_,_,G.srcDir_mem (e i),G.tgtDir_mem (e i),?_⟩
      simp [bidirected_incidence,p,q]
    · refine ⟨_,_,G.tgtDir_mem (e i),G.srcDir_mem (e i),?_⟩
      simp [bidirected_incidence,p,q,add_comm]
  choose x y hx hy inc using ends
  obtain ⟨w,hw,win⟩ := hn (fun i => x i * y i) (fun i => (hx i).mul (hy i))
  let o := fun i => w (a i) * x i
  have ho (i) : Sign (o i) := (hw _).mul (hx i)
  let t := fun i => w (a i) * w (b i) * (x i * y i)
  have ht (i) : Sign (t i) := ((hw _).mul (hw _)).mul ((hx i).mul (hy i))
  refine carry G _ v e w o hw ho ?_ hf (win t ht (fun _ => rfl))
  intro i j
  rw [inc]
  have z : t i * o i = w (b i) * y i := by
    calc
      _ = (w (a i) * w (a i)) * (x i*x i) * (w (b i) * y i) := by unfold t o;ring
      _ = _ := by rw [(hw _).sq,(hx i).sq,one_mul,one_mul]
  simp only [bidirected_incidence,bidirected_signed_canonical,add_mul,mul_add,ite_mul,
    mul_ite,one_mul,mul_zero,zero_mul,z]
  congr 1
  · by_cases h : a i = j <;> simp [h,o]
  · by_cases h : b i = j
    · subst j; simp [z]
    · simp [h]
end TinySix

namespace TinySix
set_option maxHeartbeats 1500000
lemma step {x y : ℤ} (hx : Sign x) (hy : Sign y) : x * (x*y) * y = 1 := by
  rw [← mul_assoc,hx.sq,one_mul,hy.sq]
lemma back {x y : ℤ} (hx : Sign x) (hy : Sign y) : x*y*x*y = 1 := by
  rw [mul_comm (x*y) x,step hx hy]
lemma root : Sign 1 := Or.inl rfl
lemma k4 : normalized bidirected_k4_src bidirected_k4_tgt := by
  intro t ht
  refine ⟨![1,1*t 0,1*t 1,1*t 2],?_,?_⟩
  · intro i; fin_cases i
    · exact root
    · exact root.mul (ht 0)
    · exact root.mul (ht 1)
    · exact root.mul (ht 2)
  intro s hs eq
  apply bidirected_k4_normalized_dichotomy s hs
  · rw [eq]; exact step root (ht 0)
  · rw [eq]; exact step root (ht 1)
  · rw [eq]; exact step root (ht 2)
lemma prism : normalized bidirected_prism_src bidirected_prism_tgt := by
  intro t ht
  have a := root.mul (ht 0)
  have b := root.mul (ht 6)
  have c := b.mul (ht 3)
  refine ⟨![1,1*t 0,1*t 0*t 1,1*t 6,1*t 6*t 3,1*t 6*t 3*t 4],?_,?_⟩
  · intro i; fin_cases i
    · exact root
    · exact a
    · exact a.mul (ht 1)
    · exact b
    · exact c
    · exact c.mul (ht 4)
  intro s hs eq
  apply bidirected_prism_normalized_dichotomy s hs
  · rw [eq]; exact step root (ht 0)
  · rw [eq]; exact step a (ht 1)
  · rw [eq]; exact step b (ht 3)
  · rw [eq]; exact step c (ht 4)
  · rw [eq]; exact step root (ht 6)
lemma k33 : normalized bidirected_k33_src bidirected_k33_tgt := by
  intro t ht
  have a := root.mul (ht 0)
  refine ⟨![1,1*t 0*t 3,1*t 0*t 6,1*t 0,1*t 1,1*t 2],?_,?_⟩
  · intro i; fin_cases i
    · exact root
    · exact a.mul (ht 3)
    · exact a.mul (ht 6)
    · exact a
    · exact root.mul (ht 1)
    · exact root.mul (ht 2)
  intro s hs eq
  apply bidirected_k33_normalized_dichotomy s hs
  · rw [eq]; exact step root (ht 0)
  · rw [eq]; exact step root (ht 1)
  · rw [eq]; exact step root (ht 2)
  · rw [eq]; exact back a (ht 3)
  · rw [eq]; exact back a (ht 6)
end TinySix

open Finset
namespace TinySix
set_option maxHeartbeats 1200000
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : BidirectedMultigraph V E)
lemma sixOrder (hs : bidirected_is_simple G) (hc : bidirected_is_cubic G)
    (hv : Fintype.card V = 6) (x : V) :
    ∃ v : Fin 6 ≃ V, adj G (v 0) (v 1) = 1 ∧ adj G (v 0) (v 2) = 1 ∧
      adj G (v 0) (v 3) = 1 ∧ adj G (v 0) (v 4) = 0 ∧ adj G (v 0) (v 5) = 0 := by
  let S : Finset V := {y : V | adj G x y = 1}
  have hS : S.card = 3 := neis G hs hc x
  have hx : x ∈ Sᶜ := by simp [S,self G hs]
  have he : (Sᶜ.erase x).card = 2 := by rw [card_erase_of_mem hx,card_compl,hS,hv]
  obtain ⟨a,b,c,ab,ac,bc,s⟩ := Finset.card_eq_three.mp hS
  obtain ⟨d,e,de,t⟩ := Finset.card_eq_two.mp he
  have a1 : adj G x a = 1 := (mem_filter.mp (show a ∈ S by simp [s])).2
  have b1 : adj G x b = 1 := (mem_filter.mp (show b ∈ S by simp [s])).2
  have c1 : adj G x c = 1 := (mem_filter.mp (show c ∈ S by simp [s])).2
  have az (i : V) (hi : i ∈ Sᶜ.erase x) : i ≠ x ∧ adj G x i = 0 := by
    have h := mem_erase.mp hi
    have g : adj G x i ≠ 1 := by simpa [S] using h.2
    exact ⟨h.1,by have := small G hs x i; omega⟩
  obtain ⟨dx,d0⟩ := az d (by simp [t])
  obtain ⟨ex,e0⟩ := az e (by simp [t])
  let f : Fin 6 → V := ![x,a,b,c,d,e]
  have inj : Function.Injective f := by
    have xx := self G hs x
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f] <;> grind
  let v : Fin 6 ≃ V := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,by simp [hv]⟩)
  exact ⟨v,a1,b1,c1,d0,e0⟩
lemma four (hs : bidirected_is_simple G) (hc : bidirected_is_cubic G)
    (hv : Fintype.card V = 4) : fits G bidirected_k4_src bidirected_k4_tgt := by
  let v := (Fintype.equivFinOfCardEq hv).symm
  have all (i j : Fin 4) (h : i ≠ j) : adj G (v i) (v j) = 1 := by
    have sub : ({y : V | adj G (v i) y = 1} : Finset V) ⊆ univ.erase (v i) := by
      intro y hy
      simp only [mem_erase,mem_univ,and_true]
      rintro rfl
      have := (mem_filter.mp hy).2
      simp [self G hs] at this
    have eq := Finset.eq_of_subset_of_card_le sub
      (by rw [neis G hs hc,card_erase_of_mem (mem_univ _),card_univ,hv])
    have mem : v j ∈ ({y : V | adj G (v i) y = 1} : Finset V) := by rw [eq];simp [Ne.symm h]
    exact (mem_filter.mp mem).2
  exact ⟨v,fun i => all _ _ ((by decide : ∀ j, bidirected_k4_src j ≠ bidirected_k4_tgt j) i)⟩
end TinySix

namespace TinySix
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
lemma patterns (x12 x13 x14 x15 x23 x24 x25 x34 x35 x45 : ℕ)
    (b12 : x12 ≤ 1)
    (b13 : x13 ≤ 1)
    (b14 : x14 ≤ 1)
    (b15 : x15 ≤ 1)
    (b23 : x23 ≤ 1)
    (b24 : x24 ≤ 1)
    (b25 : x25 ≤ 1)
    (b34 : x34 ≤ 1)
    (b35 : x35 ≤ 1)
    (b45 : x45 ≤ 1)
    (h1 : 1 + x12 + x13 + x14 + x15 = 3)
    (h2 : 1 + x12 + x23 + x24 + x25 = 3)
    (h3 : 1 + x13 + x23 + x34 + x35 = 3)
    (h4 : 0 + x14 + x24 + x34 + x45 = 3)
    (h5 : 0 + x15 + x25 + x35 + x45 = 3) :
    (x14 = 1 ∧ x15 = 1 ∧ x24 = 1 ∧ x25 = 1 ∧ x34 = 1 ∧ x35 = 1) ∨
    (x12 = 1 ∧ x14 = 1 ∧ x25 = 1 ∧ x34 = 1 ∧ x35 = 1 ∧ x45 = 1) ∨
    (x13 = 1 ∧ x14 = 1 ∧ x24 = 1 ∧ x25 = 1 ∧ x35 = 1 ∧ x45 = 1) ∨
    (x12 = 1 ∧ x15 = 1 ∧ x24 = 1 ∧ x34 = 1 ∧ x35 = 1 ∧ x45 = 1) ∨
    (x14 = 1 ∧ x15 = 1 ∧ x23 = 1 ∧ x24 = 1 ∧ x35 = 1 ∧ x45 = 1) ∨
    (x13 = 1 ∧ x15 = 1 ∧ x24 = 1 ∧ x25 = 1 ∧ x34 = 1 ∧ x45 = 1) ∨
    (x14 = 1 ∧ x15 = 1 ∧ x23 = 1 ∧ x25 = 1 ∧ x34 = 1 ∧ x45 = 1) := by
  have c : x12 + x13 + x23 = x45 := by omega
  by_cases a : x45 = 0
  · left;omega
  have he : x45 = 1 := by omega
  by_cases b : x12 = 1
  · have z : x13 = 0 ∧ x23 = 0 := by omega
    have e : x14 = 1 ∨ x24 = 1 := by omega
    rcases e with e|e
    · right;left;omega
    · right;right;right;left;omega
  by_cases d : x13 = 1
  · have z : x12 = 0 ∧ x23 = 0 := by omega
    have e : x14 = 1 ∨ x34 = 1 := by omega
    rcases e with e|e
    · right;right;left;omega
    · right;right;right;right;right;left;omega
  have z : x12 = 0 ∧ x13 = 0 ∧ x23 = 1 := by omega
  have e : x24 = 1 ∨ x34 = 1 := by omega
  rcases e with e|e
  · right;right;right;right;left;omega
  · right;right;right;right;right;right;omega
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : BidirectedMultigraph V E)
lemma six (hs : bidirected_is_simple G) (hc : bidirected_is_cubic G)
    (hv : Fintype.card V = 6) (x : V) :
    fits G bidirected_k33_src bidirected_k33_tgt ∨
    fits G bidirected_prism_src bidirected_prism_tgt := by
  obtain ⟨v,h01,h02,h03,h04,h05⟩ := sixOrder G hs hc hv x
  have d1 := (v.sum_comp (adj G (v 1))).trans (degree G hs hc _)
  rw [Fin.sum_univ_six,self G hs,sym G (v 1) (v 0),h01] at d1
  simp only [add_zero,zero_add] at d1
  have d2 := (v.sum_comp (adj G (v 2))).trans (degree G hs hc _)
  rw [Fin.sum_univ_six,self G hs,sym G (v 2) (v 0),sym G (v 2) (v 1),h02] at d2
  simp only [add_zero,zero_add] at d2
  have d3 := (v.sum_comp (adj G (v 3))).trans (degree G hs hc _)
  rw [Fin.sum_univ_six,self G hs,sym G (v 3) (v 0),sym G (v 3) (v 1),sym G (v 3) (v 2),h03] at d3
  simp only [add_zero,zero_add] at d3
  have d4 := (v.sum_comp (adj G (v 4))).trans (degree G hs hc _)
  rw [Fin.sum_univ_six,self G hs,sym G (v 4) (v 0),sym G (v 4) (v 1),sym G (v 4) (v 2),sym G (v 4) (v 3),h04] at d4
  simp only [add_zero,zero_add] at d4
  have d5 := (v.sum_comp (adj G (v 5))).trans (degree G hs hc _)
  rw [Fin.sum_univ_six,self G hs,sym G (v 5) (v 0),sym G (v 5) (v 1),sym G (v 5) (v 2),sym G (v 5) (v 3),sym G (v 5) (v 4),h05] at d5
  simp only [add_zero,zero_add] at d5
  have pat := patterns _ _ _ _ _ _ _ _ _ _
    (small G hs (v 1) (v 2))
    (small G hs (v 1) (v 3))
    (small G hs (v 1) (v 4))
    (small G hs (v 1) (v 5))
    (small G hs (v 2) (v 3))
    (small G hs (v 2) (v 4))
    (small G hs (v 2) (v 5))
    (small G hs (v 3) (v 4))
    (small G hs (v 3) (v 5))
    (small G hs (v 4) (v 5))
    (by simpa only [zero_add,add_zero] using d1) (by simpa only [zero_add,add_zero] using d2) (by simpa only [zero_add,add_zero] using d3) (by simpa only [zero_add,add_zero] using d4) (by simpa only [zero_add,add_zero] using d5)
  rcases pat with
    ⟨h14,h15,h24,h25,h34,h35⟩ |
    ⟨h12,h14,h25,h34,h35,h45⟩ |
    ⟨h13,h14,h24,h25,h35,h45⟩ |
    ⟨h12,h15,h24,h34,h35,h45⟩ |
    ⟨h14,h15,h23,h24,h35,h45⟩ |
    ⟨h13,h15,h24,h25,h34,h45⟩ |
    ⟨h14,h15,h23,h25,h34,h45⟩
  · left
    let f : Fin 6 → Fin 6 := ![0,4,5,1,2,3]
    let w : Fin 6 ≃ Fin 6 := Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨by unfold Function.Injective f;decide,rfl⟩)
    refine ⟨w.trans v,?_⟩
    intro i; fin_cases i
    · exact h01
    · exact h02
    · exact h03
    · exact (sym G (v 4) (v 1)).trans h14
    · exact (sym G (v 4) (v 2)).trans h24
    · exact (sym G (v 4) (v 3)).trans h34
    · exact (sym G (v 5) (v 1)).trans h15
    · exact (sym G (v 5) (v 2)).trans h25
    · exact (sym G (v 5) (v 3)).trans h35
  · right
    let f : Fin 6 → Fin 6 := ![0,1,2,3,4,5]
    let w : Fin 6 ≃ Fin 6 := Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨by unfold Function.Injective f;decide,rfl⟩)
    refine ⟨w.trans v,?_⟩
    intro i; fin_cases i
    · exact h01
    · exact h12
    · exact (sym G (v 2) (v 0)).trans h02
    · exact h34
    · exact h45
    · exact (sym G (v 5) (v 3)).trans h35
    · exact h03
    · exact h14
    · exact h25
  · right
    let f : Fin 6 → Fin 6 := ![0,1,3,2,4,5]
    let w : Fin 6 ≃ Fin 6 := Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨by unfold Function.Injective f;decide,rfl⟩)
    refine ⟨w.trans v,?_⟩
    intro i; fin_cases i
    · exact h01
    · exact h13
    · exact (sym G (v 3) (v 0)).trans h03
    · exact h24
    · exact h45
    · exact (sym G (v 5) (v 2)).trans h25
    · exact h02
    · exact h14
    · exact h35
  · right
    let f : Fin 6 → Fin 6 := ![0,2,1,3,4,5]
    let w : Fin 6 ≃ Fin 6 := Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨by unfold Function.Injective f;decide,rfl⟩)
    refine ⟨w.trans v,?_⟩
    intro i; fin_cases i
    · exact h02
    · exact (sym G (v 2) (v 1)).trans h12
    · exact (sym G (v 1) (v 0)).trans h01
    · exact h34
    · exact h45
    · exact (sym G (v 5) (v 3)).trans h35
    · exact h03
    · exact h24
    · exact h15
  · right
    let f : Fin 6 → Fin 6 := ![0,2,3,1,4,5]
    let w : Fin 6 ≃ Fin 6 := Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨by unfold Function.Injective f;decide,rfl⟩)
    refine ⟨w.trans v,?_⟩
    intro i; fin_cases i
    · exact h02
    · exact h23
    · exact (sym G (v 3) (v 0)).trans h03
    · exact h14
    · exact h45
    · exact (sym G (v 5) (v 1)).trans h15
    · exact h01
    · exact h24
    · exact h35
  · right
    let f : Fin 6 → Fin 6 := ![0,3,1,2,4,5]
    let w : Fin 6 ≃ Fin 6 := Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨by unfold Function.Injective f;decide,rfl⟩)
    refine ⟨w.trans v,?_⟩
    intro i; fin_cases i
    · exact h03
    · exact (sym G (v 3) (v 1)).trans h13
    · exact (sym G (v 1) (v 0)).trans h01
    · exact h24
    · exact h45
    · exact (sym G (v 5) (v 2)).trans h25
    · exact h02
    · exact h34
    · exact h15
  · right
    let f : Fin 6 → Fin 6 := ![0,3,2,1,4,5]
    let w : Fin 6 ≃ Fin 6 := Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨by unfold Function.Injective f;decide,rfl⟩)
    refine ⟨w.trans v,?_⟩
    intro i; fin_cases i
    · exact h03
    · exact (sym G (v 3) (v 2)).trans h23
    · exact (sym G (v 2) (v 0)).trans h02
    · exact h14
    · exact h45
    · exact (sym G (v 5) (v 1)).trans h15
    · exact h01
    · exact h34
    · exact h25
end TinySix

/-- Zero-mean congruent six-flows exist for cubic signed graphs with fewer than 8 vertices (OP-3587 partial). -/
theorem signed_cubic_zero_mean_congruent_six_flows_of_card_lt_eight
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : BidirectedMultigraph V E)
    (h_simple : bidirected_is_simple G)
    (h_3ec : bidirected_three_edge_connected G)
    (h_cubic : bidirected_is_cubic G)
    (h_flow : bidirected_has_nz_integer_flow G)
    (h_card : Fintype.card V < 8) :
    bidirected_has_zero_mean_congruent_six_flows G := by
  have s := TinySix.size G h_simple h_cubic
  rcases isEmpty_or_nonempty V with h|h
  · haveI : IsEmpty E := ⟨fun e => h.false (G.src e)⟩
    refine ⟨1,by decide,fun _ _ => 0,?_,?_,?_,?_⟩ <;> simp
  obtain ⟨x⟩ := h
  have lo : 4 ≤ Fintype.card V := by
    have hl := TinySix.neis G h_simple h_cubic x
    have sub : ({y : V | TinySix.adj G x y = 1} : Finset V) ⊆ Finset.univ.erase x := by
      intro y hy
      simp only [Finset.mem_erase,Finset.mem_univ,and_true]
      rintro rfl
      have := (Finset.mem_filter.mp hy).2
      simp [TinySix.self G h_simple] at this
    have p := Finset.card_le_card sub
    rw [hl,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ] at p
    omega
  rcases show Fintype.card V = 4 ∨ Fintype.card V = 6 by omega with h|h
  · exact TinySix.realize G h_flow bidirected_k4_src bidirected_k4_tgt
      (by decide +kernel) (by omega) TinySix.k4 (TinySix.four G h_simple h_cubic h)
  rcases TinySix.six G h_simple h_cubic h x with u|u
  · exact TinySix.realize G h_flow bidirected_k33_src bidirected_k33_tgt
      (by decide +kernel) (by omega) TinySix.k33 u
  · exact TinySix.realize G h_flow bidirected_prism_src bidirected_prism_tgt
      (by decide +kernel) (by omega) TinySix.prism u
