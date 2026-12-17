import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticTreePairCompletionSum
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.F

/-!
# quartic_incidence_connectivity_count

Topic: graphs   Node: e95a144149fe

Provenance: helper lemma. OP-3798, AFTD question from op3440_pinned_tour_parity, with the tree count from arXiv:2304.05299, Theorem 5.17. Sum the signs of the incidence pairing over vertex bits and subsets of X. Each even subset contributes all vertex labelings by orthogonality. Reversing the summation leaves precisely the labelings constant along every selected edge.

For a finite simple graph on I and an edge subset X, the number of even edge sets supported on X times two to the power |I| equals the number of binary vertex labelings constant along X times two to the power |X|.
-/

open Finset
set_option maxHeartbeats 4600000
set_option maxRecDepth 3600
namespace Q3798Graph
open Q3798Fourier
open SimpleGraph
open scoped Classical
noncomputable section
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]

def enc (A : Finset E) (e : E) : F := if e ∈ A then 1 else 0
def dec (x : E → F) := univ.filter fun e => x e=1

lemma enc_eq (A : Finset E) (e) : enc A e=1 ↔ e∈A := by simp [enc]
lemma enc_zero (A : Finset E) (e) : enc A e=0 ↔ e∉A := by simp [enc]
lemma enc_dec (x : E → F) : enc (dec x)=x := by
  funext e
  simp only [enc,dec,mem_filter,mem_univ,true_and]
  exact (by decide : ∀ a : F, (if a=1 then 1 else 0)=a) _
lemma dec_enc (A : Finset E) : dec (enc A)=A := by ext;simp [dec,enc_eq]
lemma enc_inj : Function.Injective (enc (E:=E)) := Function.LeftInverse.injective dec_enc
lemma enc_add (A B : Finset E) :
    enc (A ∪ B)ᶜ = fun e => 1+enc A e+enc B e+enc A e*enc B e := by
  funext e
  by_cases a : e∈A <;> by_cases b : e∈B <;> simp [enc,a,b] <;> decide
lemma enc_compl (A : Finset E) : enc Aᶜ = fun e => 1+enc A e := by
  funext e
  by_cases a : e∈A <;> simp [enc,a] <;> decide
lemma enc_inter (A B : Finset E) : enc (A ∩ B) = fun e => enc A e*enc B e := by
  funext e
  by_cases a : e∈A <;> by_cases b : e∈B <;> simp [enc,a,b]

variable (G : SimpleGraph I) [DecidableRel G.Adj]

def star (v : I) := (univ : Finset G.edgeSet).filter fun e => v ∈ e.val
def bd (x : G.edgeSet → F) (v : I) := ∑ e ∈ star G v, x e
def family := univ.filter fun X : Finset G.edgeSet => bd G (enc X)=0

lemma mem_star (v : I) (e : G.edgeSet) : e ∈ star G v ↔ v ∈ e.val := by simp [star]
lemma ends (e : G.edgeSet) : ∃ a b : I, e.val=s(a,b) ∧ G.Adj a b ∧ a≠b := by
  obtain ⟨p,hp⟩ := e
  induction p with
  | h a b => exact ⟨a,b,rfl,hp,(show G.Adj a b from hp).ne⟩

lemma card_star (v : I) : (star G v).card=G.degree v := by
  rw [←card_incidenceFinset_eq_degree]
  apply card_bij (fun e _ => e.val)
  · intro e h
    rw [mem_incidenceFinset,edge_mem_incidenceSet_iff]
    exact (mem_star _ _ _).mp h
  · exact fun _ _ _ _ h => Subtype.ext h
  intro p hp
  rw [incidenceFinset_eq_filter,mem_filter,mem_edgeFinset] at hp
  exact ⟨⟨p,hp.1⟩,(mem_star _ _ _).mpr hp.2,rfl⟩

lemma edge_count : Fintype.card G.edgeSet=G.edgeFinset.card := by
  simp [SimpleGraph.edgeFinset]

lemma bd_add (x y : G.edgeSet → F) : bd G (x+y)=bd G x+bd G y := by
  funext i
  simp [bd,sum_add_distrib]

lemma bd_smul (c : F) (x : G.edgeSet → F) : bd G (c • x)= c • bd G x := by
  funext i
  simp [bd,mul_sum]

lemma bd_count (X : Finset G.edgeSet) (v) :
    bd G (enc X) v = ((X.filter (fun e => v∈e.val)).card:F) := by
  unfold bd enc
  rw [sum_boole]
  congr 2
  ext e
  simp [mem_star,and_comm]

lemma family_spec (X : Finset G.edgeSet) :
    X ∈ family G ↔ ∀ v : I, Even (X.filter fun e => v∈e.val).card := by
  simp only [family,mem_filter,mem_univ,true_and,funext_iff,Pi.zero_apply,bd_count,
    ZMod.natCast_eq_zero_iff_even]

def graph (X : Finset G.edgeSet) : SimpleGraph I :=
  fromEdgeSet (Subtype.val '' (↑X : Set G.edgeSet))

lemma graph_edges (X : Finset G.edgeSet) (e : Sym2 I) :
    e ∈ (graph G X).edgeSet ↔ ∃ p ∈ X, p.val=e := by
  rw [graph,edgeSet_fromEdgeSet]
  constructor
  · rintro ⟨⟨p,h,rfl⟩,_⟩;exact ⟨p,h,rfl⟩
  rintro ⟨p,h,rfl⟩
  exact ⟨⟨p,h,rfl⟩,G.not_isDiag_of_mem_edgeSet p.property⟩

lemma graph_mem (X : Finset G.edgeSet) (e : G.edgeSet) :
    e.val ∈ (graph G X).edgeSet ↔ e ∈ X := by
  rw [graph_edges]
  exact ⟨by rintro ⟨p,h,e⟩;rwa [←Subtype.ext e],fun h => ⟨e,h,rfl⟩⟩

lemma graph_all : graph G univ=G := by
  apply SimpleGraph.edgeSet_injective
  ext e
  rw [graph_edges]
  exact ⟨by rintro ⟨p,_,rfl⟩;exact p.property,fun h => ⟨⟨e,h⟩,mem_univ _,rfl⟩⟩

lemma graph_size (X : Finset G.edgeSet) : Nat.card (graph G X).edgeSet=X.card := by
  let e : ↥X ≃ (graph G X).edgeSet := Equiv.ofBijective
    (fun p => ⟨p.val.val,(graph_mem G X p.val).mpr p.property⟩) (by
      constructor
      · exact fun p q h => Subtype.ext (Subtype.ext (congrArg (fun t : (graph G X).edgeSet => t.val) h))
      intro y
      obtain ⟨p,hp,e⟩ := (graph_edges G X y.val).mp y.property
      exact ⟨⟨p,hp⟩,Subtype.ext e⟩)
  rw [←Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

lemma graph_degree (X : Finset G.edgeSet) (v : I) :
    (graph G X).degree v = (X.filter (fun e => v∈e.val)).card := by
  rw [←card_incidenceFinset_eq_degree]
  symm
  apply card_bij (fun e _ => e.val)
  · intro e h
    rw [incidenceFinset_eq_filter,mem_filter,mem_edgeFinset,graph_mem]
    exact mem_filter.mp h
  · exact fun _ _ _ _ h => Subtype.ext h
  intro p h
  rw [incidenceFinset_eq_filter,mem_filter,mem_edgeFinset,graph_edges] at h
  obtain ⟨⟨q,hq,rfl⟩,v⟩ := h
  exact ⟨q,mem_filter.mpr ⟨hq,v⟩,rfl⟩

lemma bd_sum (x : G.edgeSet → F) : ∑ v, bd G x v=0 := by
  simp only [bd,star,sum_filter]
  rw [sum_comm]
  refine sum_eq_zero fun e _ => ?_
  obtain ⟨a,b,he,_,ne⟩ := ends G e
  have h : (univ.filter fun v => v ∈ e.val)={a,b} := by ext;simp [he,Sym2.mem_iff]
  rw [←sum_filter,h,sum_pair ne,dbl]

def cut (b : I → F) (e : G.edgeSet) := ∑ i ∈ univ.filter (fun i => i∈e.val), b i

lemma cut_val (b : I → F) (e : G.edgeSet) {i j} (he : e.val=s(i,j)) : cut G b e=b i+b j := by
  have ne : i≠j := (show G.Adj i j from (show s(i,j)∈G.edgeSet by rw [←he];exact e.property)).ne
  have h : (univ.filter fun v => v ∈ e.val)={i,j} := by ext;simp [he,Sym2.mem_iff]
  rw [cut,h,sum_pair ne]

lemma cut_eq (b : I → F) (X : Finset G.edgeSet) :
    (∀ e∈X, cut G b e=0) ↔ ∀ i j, (graph G X).Adj i j → b i=b j := by
  have c : ∀ a d : F, a+d=0 ↔ a=d := by decide
  refine ⟨fun h i j a => ?_,fun h e he => ?_⟩
  · obtain ⟨p,hp,t⟩ := (graph_edges G X s(i,j)).mp a
    exact (c _ _).mp ((cut_val G b p t).symm.trans (h p hp))
  obtain ⟨i,j,t,_,_⟩ := ends G e
  rw [cut_val G b e t,c]
  exact h i j ((graph_edges G X s(i,j)).mpr ⟨e,he,t⟩)

def labels (X : Finset G.edgeSet) := univ.filter fun b => ∀ e∈X, cut G b e=0

lemma labels_mem (X : Finset G.edgeSet) (b : I → F) :
    b ∈ labels G X ↔ ∀ i j, (graph G X).Adj i j → b i=b j := by
  simp only [labels,mem_filter,mem_univ,true_and,cut_eq]

lemma labels_size [Nonempty I] (X : Finset G.edgeSet) :
    2 ≤ (labels G X).card ∧ ((labels G X).card=2 ↔ (graph G X).Connected) := by
  let S := (univ : Finset F).image fun c => fun _i : I => c
  have c : S.card=2 := by
    rw [show S=(univ : Finset F).image (fun c => fun _i : I => c) from rfl,
      card_image_of_injective _ (fun _ _ e => congrFun e (Classical.arbitrary I)),card_univ,ZMod.card]
  have sub : S ⊆ labels G X := by
    intro b h
    obtain ⟨d,_,rfl⟩ := mem_image.mp h
    exact (labels_mem G _ _).mpr (fun _ _ _ => rfl)
  refine ⟨c ▸ card_le_card sub,?_,?_⟩
  · intro e
    have eq := eq_of_subset_of_card_le sub (e.trans c.symm).le
    refine ⟨fun i j => ?_⟩
    let b (k : I) : F := if (graph G X).Reachable i k then 1 else 0
    have hb : b∈labels G X := by
      apply (labels_mem G X _).mpr
      intro a d h
      exact if_congr ⟨fun p => p.trans h.reachable,fun p => p.trans h.symm.reachable⟩ rfl rfl
    obtain ⟨d,_,hd⟩ := mem_image.mp (show b∈S from eq.symm ▸ hb)
    have a : b j=b i := by rw [←hd]
    by_contra ne
    simp [b,ne] at a
  intro h
  have rev : labels G X ⊆ S := by
    intro b hb
    let i := Classical.arbitrary I
    refine mem_image.mpr ⟨b i,mem_univ _,funext fun j => ?_⟩
    obtain ⟨p⟩ := h i j
    have walk {a d} (p : (graph G X).Walk a d) : b a=b d := by
      induction p with
      | nil => rfl
      | cons hx _ ih => exact ((labels_mem G _ _).mp hb _ _ hx).trans ih
    exact walk p
  rw [Subset.antisymm rev sub,c]


lemma pair (A : Finset G.edgeSet) (b : I → F) :
    ∑ i, b i*bd G (enc A) i = ∑ e ∈ A, cut G b e := by
  simp only [bd,star,sum_filter,mul_sum]
  rw [sum_comm,←sum_filter_of_ne (s:=univ) (p:=fun e => e∈A)]
  · rw [filter_mem_eq_inter,univ_inter]
    refine sum_congr rfl fun e he => ?_
    simp [cut,sum_filter,enc,he]
  intro e _ h
  by_contra hn
  simp [enc,hn] at h

lemma ortho_bd (A : Finset G.edgeSet) :
    (∑ b : I → F, Q3798Fourier.sign (∑ e ∈ A, cut G b e)) =
    if A ∈ family G then (2:ℤ)^Fintype.card I else 0 := by
  simp_rw [←pair]
  rw [ortho (fun b : I → F => ∑ i, b i*bd G (enc A) i) (by
    intro x y;simp [add_mul,sum_add_distrib])]
  have e : (∀ b : I → F, ∑ i, b i*bd G (enc A) i=0) ↔ bd G (enc A)=0 := by
    constructor
    · intro h
      ext i
      simpa using h (fun j => if j=i then 1 else 0)
    intro h b
    simp [h]
  simp [e,family,Fintype.card_fun]

lemma ortho_cut (X : Finset G.edgeSet) (b : I → F) :
    (∑ A ∈ X.powerset, Q3798Fourier.sign (∑ e ∈ A, cut G b e)) =
      if b∈labels G X then (2:ℤ)^X.card else 0 := by
  have a (A : Finset G.edgeSet) : Q3798Fourier.sign (∑ e ∈ A, cut G b e) = ∏ e ∈ A, Q3798Fourier.sign (cut G b e) := by
    induction A using Finset.induction_on with
    | empty => simp [Q3798Fourier.sign]
    | @insert i s h ih =>
      rw [sum_insert h,prod_insert h,←ih]
      exact (by decide : ∀ a b : F, Q3798Fourier.sign (a+b)=Q3798Fourier.sign a*Q3798Fourier.sign b) _ _
  simp_rw [a]
  rw [←prod_one_add]
  simp only [labels,mem_filter,mem_univ,true_and]
  split
  · next h =>
    rw [prod_congr rfl (fun e he => show 1+Q3798Fourier.sign (cut G b e)=2 by rw [h e he];decide),
      prod_const]
  next h =>
    push Not at h
    obtain ⟨e,he,ne⟩ := h
    apply prod_eq_zero he
    simp [Q3798Fourier.sign,ne]

lemma even_mem (A : Finset G.edgeSet) : A∈family G ↔ bd G (enc A)=0 := by simp [family]
lemma fam_id (C : Finset (Finset G.edgeSet))
    (cycle : ∀ X : Finset G.edgeSet, X ∈ C ↔
      ∀ v : I, Even (X.filter (fun e => v ∈ e.val)).card) : C=family G := by
  ext;rw [cycle,family_spec]

end
end Q3798Graph

theorem quartic_incidence_connectivity_count {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (X : Finset G.edgeSet) :
    Q3798.cnt (Q3798Graph.family G) X*2^Fintype.card I =
      (Q3798Graph.labels G X).card*2^X.card := by
  classical
  have q := Finset.sum_comm (s:=X.powerset) (t:=univ)
    (f:=fun A (b : I → Q3798Fourier.F) => Q3798Fourier.sign (∑ e ∈ A, Q3798Graph.cut G b e))
  simp_rw [Q3798Graph.ortho_bd,Q3798Graph.ortho_cut] at q
  have e : X.powerset.filter (fun a => a∈Q3798Graph.family G) =
      (Q3798Graph.family G).filter fun c => c ⊆ X := by ext;simp [and_comm]
  rw [←sum_filter,←sum_filter,e,filter_mem_eq_inter,univ_inter,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at q
  unfold Q3798.cnt
  exact_mod_cast q
