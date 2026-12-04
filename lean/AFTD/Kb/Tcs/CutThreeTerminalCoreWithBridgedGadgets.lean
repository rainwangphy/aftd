import AFTD.Prelude
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.TwoConnectedMarkedConnectedSetsEachOrderLowerBound
import AFTD.Kb.Tcs.GraphGlueMarkedFamilyCount
import AFTD.Kb.Tcs.GraphGlueConnectedInducedCount
import AFTD.Kb.Tcs.GraphGlueRootedCount
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughSet
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.TwoConnectedMarkedConnectedSetBalancedGapBound
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.CutAntipodalBlockPathReducesToIndexedChain
import AFTD.Kb.Tcs.CutChainGraph
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughSetOfCard
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.V

/-!
# cut_three_terminal_core_with_bridged_gadgets

Topic: graphs   Node: 660d5a885018

Provenance: helper lemma. Local block reductions for arXiv:2612.00029, Conjecture 1, sections 8.3 and 8.4.

A core with three specified attachment vertices and three arbitrary rooted graphs grafted there. Each attachment can itself be a terminal gadget at the end of a bridge path.
-/

section
namespace ThreeArm1491
open BipolarCut1491
variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev closed (G : SimpleGraph V) (T : Finset V) := (G.induce (T:Set V)).Connected
noncomputable def layer (G : SimpleGraph V) (k : ℕ) : Finset (Finset V) := by
  classical exact Finset.univ.filter (fun T : Finset V => T.card=k ∧ closed G T)
@[simp] theorem mem_layer (G : SimpleGraph V) (k : ℕ) (T : Finset V) :
    T∈layer G k ↔ T.card=k ∧ closed G T := by classical simp [layer]

theorem layer_low (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V) (hc : G.Connected)
    (hdel : ∀v:V,(G.induce ({v}ᶜ : Set V)).Connected) (k : ℕ)
    (hk : 0 < k) (hlt : k < Fintype.card V) : Fintype.card V ≤ (layer G k).card := by
  classical
  let n := Fintype.card V
  let Y := layer G k
  have lower (v : V) : k ≤ (Y.filter (fun T => v∈T)).card := by
    have h := by_size G hn hc hdel {v} (Finset.singleton_nonempty _) (n-k) (by dsimp [n]; omega) (by dsimp [n]; omega)
    have he : Fintype.card V-(n-k)=k := by dsimp [n]; omega
    simp only [Finset.card_singleton,one_mul,he] at h
    have eq : connected_vertex_subset_count_through_set_of_card G {v} k=(Y.filter (fun T => v∈T)).card := by
      unfold connected_vertex_subset_count_through_set_of_card
      apply congrArg Finset.card
      ext T
      simp [Y,closed,and_assoc,and_comm,and_left_comm]
    rwa [eq] at h
  have tally (v : V) : (Y.filter (fun T => v∈T)).card=∑T∈Y,if v∈T then 1 else 0 := Finset.card_filter _ _
  have inner (T : Finset V) (hT : T∈Y) : (∑ v:V,if v∈T then 1 else 0)=k := by
    rw [←Finset.card_filter]
    have he : Finset.univ.filter (fun v:V => v∈T)=T := by ext; simp
    rw [he]; exact ((mem_layer _ _ _).1 hT).1
  have m := Finset.sum_le_sum (s:=Finset.univ) (fun (v:V) _ => lower v)
  simp only [Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul,tally] at m
  rw [Finset.sum_comm] at m
  simp only [Finset.sum_congr rfl inner,Finset.sum_const,Nat.nsmul_eq_mul] at m
  exact (Nat.le_of_mul_le_mul_right m hk)

theorem total_low (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V) (hc : G.Connected)
    (hdel : ∀v:V,(G.induce ({v}ᶜ : Set V)).Connected) :
    Fintype.card V*(Fintype.card V-1)+1 ≤ connected_vertex_subset_count G := by
  classical
  let n := Fintype.card V
  let Y := (Finset.Ico 1 n).biUnion (layer G)
  have pairwise : ((Finset.Ico 1 n : Finset ℕ):Set ℕ).PairwiseDisjoint (layer G) := by
    intro k hk j hj hne
    apply Finset.disjoint_left.mpr
    intro T h1 h2
    exact hne (((mem_layer _ _ _).1 h1).1.symm.trans ((mem_layer _ _ _).1 h2).1)
  have hcY : n*(n-1) ≤ Y.card := by
    rw [show Y.card=∑k∈Finset.Ico 1 n,(layer G k).card from Finset.card_biUnion pairwise]
    have h := Finset.sum_le_sum (s:=Finset.Ico 1 n) (fun k hk => layer_low G hn hc hdel k
      (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2)
    simpa [n,Nat.mul_comm] using h
  have huu : (Finset.univ : Finset V)∉Y := by
    intro h
    obtain ⟨i,hi,hT⟩ := Finset.mem_biUnion.mp h
    have hlt := (Finset.mem_Ico.mp hi).2
    have he := ((mem_layer _ _ _).1 hT).1
    rw [Finset.card_univ] at he
    exact (ne_of_lt hlt) he.symm
  let X := Finset.univ.filter (fun S : Finset V => closed G S)
  have hsub : insert (Finset.univ : Finset V) Y⊆X := by
    intro T hT
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_insert.mp hT with rfl|h
    · change (G.induce ((Finset.univ : Finset V):Set V)).Connected
      rw [Finset.coe_univ]; exact G.induceUnivIso.connected_iff.mpr hc
    · obtain ⟨i,_,hT⟩ := Finset.mem_biUnion.mp h
      exact ((mem_layer _ _ _).1 hT).2
  have hh := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem huu] at hh
  have heq : X.card=connected_vertex_subset_count G := by
    unfold connected_vertex_subset_count
    apply congrArg Finset.card
    ext S; simp [X,closed]
  rw [←heq]
  exact Nat.succ_le_succ hcY |>.trans hh

theorem single_low (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V) (hc : G.Connected)
    (hdel : ∀v:V,(G.induce ({v}ᶜ : Set V)).Connected) (v : V) :
    1+(Fintype.card V).choose 2 ≤ connected_vertex_subset_count_through G v := by
  classical
  have h := multiroot_bound G hn hc hdel {v} (Finset.singleton_nonempty v)
  have he : Fintype.card V-1+1=Fintype.card V := by omega
  simp only [Finset.card_singleton,Nat.div_one,Nat.mod_one,Nat.sub_zero,he,one_mul,zero_mul,add_zero] at h
  have eq : connected_vertex_subset_count_through_set G {v}=connected_vertex_subset_count_through G v := by
    unfold connected_vertex_subset_count_through_set connected_vertex_subset_count_through
    apply congrArg Finset.card
    ext; simp
  rwa [eq] at h

theorem pair_low (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V) (hc : G.Connected)
    (hdel : ∀v:V,(G.induce ({v}ᶜ : Set V)).Connected) (u v : V) (huv : u≠v) :
    Fintype.card V-1 ≤ connected_vertex_subset_count_through_two G u v := by
  classical
  let Y := Finset.univ.filter (fun T : Finset V => u∈T ∧ v∈T ∧ closed G T)
  let f := fun z : V => ({z}ᶜ : Finset V)
  let A := Finset.univ.erase u |>.erase v
  have hi : Function.Injective f := by intro a b h; have he := compl_injective h; simpa [f] using he
  have hcard : (A.image f).card=Fintype.card V-2 := by
    rw [Finset.card_image_of_injective _ hi,Finset.card_erase_of_mem (by simp [Ne.symm huv]),Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]; omega
  have hne : (Finset.univ:Finset V) ∉ A.image f := by
    intro h; obtain ⟨z,_,he⟩ := Finset.mem_image.mp h
    have hz : z∈f z := he ▸ Finset.mem_univ _
    simp [f] at hz
  have hs : insert (Finset.univ:Finset V) (A.image f)⊆Y := by
    intro T hT
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_insert.mp hT with rfl|h
    · simp only [Finset.mem_univ,true_and,closed,Finset.coe_univ]
      change (G.induce ((Finset.univ : Finset V):Set V)).Connected
      rw [Finset.coe_univ]
      exact G.induceUnivIso.connected_iff.mpr hc
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      have h1 := (Finset.mem_erase.mp hz).1
      have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
      have eq : ((f z):Set V)=({z}ᶜ : Set V) := by ext; simp [f]
      exact ⟨by simp [f,Ne.symm h2],by simp [f,Ne.symm h1],by change (G.induce _).Connected; rw [eq]; exact hdel z⟩
  have h := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem hne,hcard] at h
  have eq : Y.card=connected_vertex_subset_count_through_two G u v := by
    unfold connected_vertex_subset_count_through_two
    apply congrArg Finset.card
    ext; simp [Y,closed]
  omega
end ThreeArm1491
end

section
namespace ThreeArm1491
def tri (a : ℚ) := a*(a-1)/2
def rest (a l e : ℚ) := a-e+l*(1+a)+tri l
def signatureLower (k A B C l m n e f g : ℚ) :=
  rest A l e+rest B m f+rest C n g+k*(k-1)+1+
  (1+tri k)*((A+l)+(B+m)+(C+n))+
  (k-1)*((A+l)*(B+m)+(B+m)*(C+n)+(C+n)*(A+l))+(A+l)*(B+m)*(C+n)
def comparison (A b l da db : ℚ) :=
  rest A l da+4*tri b+6-db+(A+l)*(tri b+3)

theorem concentrate (k A B C l m n e f g : ℚ) (hk : 3 ≤ k)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hab : B ≤ A) (hac : C ≤ A) (hl : 0 ≤ l) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    signatureLower k A B C (l+m+n) 0 0 e f g ≤ signatureLower k A B C l m n e f g := by
  have hA : 0 ≤ A := hB.trans hab
  have hp : 0 ≤ k-2 := by linarith
  have p1 : 0 ≤ A-B := sub_nonneg.mpr hab
  have p2 : 0 ≤ A-C := sub_nonneg.mpr hac
  have positive :
    0 ≤ m*(A-B)*(k-2+C)+n*(A-C)*(k-2+B)+l*m*(k-2+C)+l*n*(k-2+B)+m*n*(k-2+A)+l*m*n := by positivity
  have eq : signatureLower k A B C l m n e f g-signatureLower k A B C (l+m+n) 0 0 e f g =
    m*(A-B)*(k-2+C)+n*(A-C)*(k-2+B)+l*m*(k-2+C)+l*n*(k-2+B)+m*n*(k-2+A)+l*m*n := by
    unfold signatureLower rest tri; ring
  linarith only [eq,positive]

theorem compress (k p q A l e f g db : ℚ) (hk : 3 ≤ k) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hA : 1 ≤ A) (hl : 0 ≤ l) (hf : f ≤ 1) (hg : g ≤ 1) (hdb : 0 ≤ db) :
    comparison A (k+p+q-4) l e db < signatureLower k A (tri p) (tri q) l 0 0 e f g := by
  let b := k+p+q-4
  let H := (1+tri k)+(k-1)*(tri p+tri q)+tri p*tri q-(3+tri b)
  let D := tri p+tri q+k*(k-1)+1+(1+tri k)*(tri p+tri q)+(k-1)*tri p*tri q-(4*tri b+6)
  have hH : 3 ≤ H := by
    obtain ⟨a,ha,rfl⟩ := exists_nonneg_add_of_le hk
    obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le hp
    obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le hq
    apply sub_nonneg.mp
    dsimp [H,b,tri]
    ring_nf
    positivity
  have hD : 1 ≤ D := by
    obtain ⟨a,ha,rfl⟩ := exists_nonneg_add_of_le hk
    obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le hp
    obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le hq
    apply sub_nonneg.mp
    dsimp [D,b,tri]
    ring_nf
    positivity
  have hprod : 1*3 ≤ (A+l)*H := mul_le_mul (by linarith) hH (by norm_num) (by linarith)
  have eq : signatureLower k A (tri p) (tri q) l 0 0 e f g-comparison A b l e db =
    D-f-g+db+(A+l)*H := by dsimp [signatureLower,comparison,D,H,rest,tri]; ring
  change comparison A b l e db < _
  linarith only [eq,hD,hprod,hf,hg,hdb]

theorem strict_lower (k a p q l m n e f g db : ℚ)
    (hk : 3 ≤ k) (ha : 2 ≤ a) (hp : 2 ≤ p) (hq : 2 ≤ q) (hpa : p ≤ a) (hqa : q ≤ a)
    (hl : 0 ≤ l) (hm : 0 ≤ m) (hn : 0 ≤ n) (hf : f ≤ 1) (hg : g ≤ 1) (hdb : 0 ≤ db) :
    comparison (tri a) (k+p+q-4) (l+m+n) e db < 
      signatureLower k (tri a) (tri p) (tri q) l m n e f g := by
  have mono (x y : ℚ) (hx : 2 ≤ x) (hxy : x ≤ y) : tri x ≤ tri y := by
    unfold tri
    have h := mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ y+x-1 by linarith)
    nlinarith only [h]
  have at_least (x:ℚ) (hx : 2 ≤ x) : 1 ≤ tri x := by
    have h := mono 2 x (by norm_num) hx
    norm_num [tri] at h ⊢
    linarith
  apply lt_of_lt_of_le (compress k p q (tri a) (l+m+n) e f g db hk hp hq (at_least a ha) (by positivity) hf hg hdb)
  exact concentrate _ _ _ _ _ _ _ _ _ _ hk (by linarith [at_least p hp]) (by linarith [at_least q hq])
    (mono p a hp hpa) (mono q a hq hqa) hl hm hn
end ThreeArm1491
end

section
namespace ThreeArm1491
open CycleCut1491.Word
open CoreCut1491.Project
noncomputable abbrev arm (a : ℕ) (ha : 2 ≤ a) (len : ℕ) : RootedGraph :=
  (List.replicate len bridge).foldl extend (first a ha)
noncomputable abbrev assembled {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u v w : V) (A B C : RootedGraph) :=
  graph_glue_at_root (graph_glue_at_root (graph_glue_at_root G A.graph u A.root)
    B.graph (Sum.inl v) B.root) C.graph (Sum.inl (Sum.inl w)) C.root
noncomputable abbrev N {V : Type*} [Fintype V] (G : SimpleGraph V) : ℚ := connected_vertex_subset_count G
noncomputable abbrev H {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℚ := connected_vertex_subset_count_through G v
noncomputable abbrev P {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) : ℚ := connected_vertex_subset_count_through_two G u v
noncomputable abbrev M {V : Type*} [Fintype V] (G : SimpleGraph V) (u v w : V) : ℚ :=
  (fam G (fun S => (u∈S ∧ v∈S) ∧ w∈S)).card
noncomputable abbrev E (A : RootedGraph) : ℚ := H A.graph A.root-1
noncomputable abbrev R (A : RootedGraph) : ℚ := N A.graph-H A.graph A.root

theorem glue_N {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W) :
    N (graph_glue_at_root G K x r)=N G+N K-1+(H G x-1)*(H K r-1) := by
  have h := congrArg (fun z:ℤ => (z:ℚ)) (graph_glue_connected_induced_count G K x r)
  simpa only [N,H,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_one,Int.cast_natCast] using h

theorem glue_H {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (K : SimpleGraph W) (x y : V) (r : W) :
    H (graph_glue_at_root G K x r) (Sum.inl y)=H G y+P G y x*(H K r-1) := by
  have h := congrArg (fun z:ℤ => (z:ℚ)) (graph_glue_rooted_count G K x y r)
  simpa only [H,P,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_one,Int.cast_natCast] using h

theorem glue_P {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (K : SimpleGraph W) (x y z : V) (r : W) :
    P (graph_glue_at_root G K x r) (Sum.inl y) (Sum.inl z)=P G y z+M G y z x*(H K r-1) := by
  classical
  let pred := fun S : Finset V => y∈S ∧ z∈S
  have h := weighted_fam G K x r pred (fun L h => ⟨y,h.1⟩)
  have h1 : (fam (graph_glue_at_root G K x r) (fun S => pred (glue_left_finset r S))).card =
      connected_vertex_subset_count_through_two (graph_glue_at_root G K x r) (Sum.inl y) (Sum.inl z) := by
    unfold connected_vertex_subset_count_through_two
    apply congrArg Finset.card
    ext S
    simp [fam,pred,and_assoc]
  have h2 : (fam G pred).card = connected_vertex_subset_count_through_two G y z := by
    unfold connected_vertex_subset_count_through_two
    apply congrArg Finset.card
    ext S; simp [fam,pred,and_assoc]
  rw [h1,h2] at h
  dsimp only [P,M,H,pred] at *
  exact_mod_cast h

theorem total_factors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u v w : V) (A B C : RootedGraph) :
    N (assembled G u v w A B C) = R A+R B+R C+N G+
      H G u*E A+H G v*E B+H G w*E C+
      P G v u*E A*E B+P G w v*E B*E C+P G w u*E C*E A+
      M G w v u*E A*E B*E C := by
  dsimp only [assembled]
  simp only [glue_N,glue_H,glue_P]
  dsimp only [R,E]
  ring

theorem x_tri (a : ℕ) (ha : 1 ≤ a) : ((x a : ℤ) : ℚ)=tri a := by
  have hh := Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self a)
  have he : ((a*(a-1)/2 : ℕ) : ℚ)*2=(a:ℚ)*(a-1) := by
    have hz : ((a-1 : ℕ) : ℚ)=(a:ℚ)-1 := by rw [Nat.cast_sub ha]; norm_num
    rw [←hz]
    exact_mod_cast hh
  change (((a*(a-1)/2:ℕ):ℤ):ℚ)=tri a
  rw [Int.cast_natCast]
  unfold tri
  linarith only [he]

theorem choose_tri (a : ℕ) (ha : 1 ≤ a) : ((a.choose 2:ℕ):ℚ)=tri a := by
  rw [Nat.choose_two_right]
  have h := x_tri a ha
  change (((a*(a-1)/2:ℕ):ℤ):ℚ)=tri a at h
  rwa [Int.cast_natCast] at h

theorem int_tri (l : ℕ) : (((l:ℤ)*(l-1)/2 : ℤ):ℚ)=tri l := by
  have hh := Int.ediv_mul_cancel (even_iff_two_dvd.mp (Int.even_mul_pred_self (l:ℤ)))
  have ht : (((l:ℤ)*(l-1)/2 : ℤ):ℚ)*2=(l:ℚ)*(l-1) := by exact_mod_cast hh
  unfold tri; linarith

theorem arm_factors (a l : ℕ) (ha : 2 ≤ a) :
    E (arm a ha l)=tri a+l ∧ R (arm a ha l)=rest (tri a) l (delta a) := by
  have hh := fold_sig (first a ha) (List.replicate l bridge)
  rw [first_sig,bridges] at hh
  have h1 := congrArg Prod.fst hh
  have h2 := congrArg Prod.snd hh
  change (connected_vertex_subset_count (arm a ha l).graph : ℤ) =
    2*x a+1-delta a+(l:ℤ)*(x a+2)+(l:ℤ)*(l-1)/2 at h1
  change (connected_vertex_subset_count_through (arm a ha l).graph (arm a ha l).root : ℤ)-1=x a+l at h2
  have hN := congrArg (fun z:ℤ => (z:ℚ)) h1
  have hH := congrArg (fun z:ℤ => (z:ℚ)) h2
  push_cast at hN hH
  rw [x_tri a (by omega),int_tri] at hN
  rw [x_tri a (by omega)] at hH
  constructor
  · exact hH
  · dsimp only [R,N,H,rest]
    linarith only [hN,hH]

theorem pure_value (a b m n : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hn : a+b+(m+3)=n+2) :
    N (cut_chain_graph n (m+3) a b)=comparison (tri a) b m (delta a) (delta b) := by
  have hh := pure_indexed a b (m+2) n ha hb (by omega) (by omega)
  rw [obj,bridges] at hh
  change (connected_vertex_subset_count (cut_chain_graph n (m+3) a b):ℤ)=
    (2*x a+1-delta a+((m+2:ℕ):ℤ)*(x a+2)+((m+2:ℕ):ℤ)*(((m+2:ℕ):ℤ)-1)/2)+
      (2*x b+1-delta b)-1+(x a+((m+2:ℕ):ℤ))*x b at hh
  have h := congrArg (fun z:ℤ => (z:ℚ)) hh
  simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_one,Int.cast_ofNat_Int,Int.cast_natCast,
    int_tri,x_tri a (by omega),x_tri b (by omega)] at h
  dsimp only [N]
  rw [h]
  dsimp [comparison,rest,tri]
  push_cast
  ring
end ThreeArm1491
end

section
namespace ThreeArm1491
open CycleCut1491 CycleCut1491.Word CoreCut1491
noncomputable abbrev pack {k : ℕ} (G : SimpleGraph (Fin k)) (u v w : Fin k) (A B C : RootedGraph) : RootedGraph where
  V := ((Fin k ⊕ {x:A.V // x≠A.root}) ⊕ {x:B.V // x≠B.root}) ⊕ {x:C.V // x≠C.root}
  graph := assembled G u v w A B C
  root := Sum.inl (Sum.inl (Sum.inl u))

end ThreeArm1491
end

noncomputable def cut_three_terminal_core_with_bridged_gadgets {k : ℕ} (G : SimpleGraph (Fin k)) (u v w : Fin k) (A B C : CycleCut1491.Word.RootedGraph) : CycleCut1491.Word.RootedGraph := ThreeArm1491.pack G u v w A B C
