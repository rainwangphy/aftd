import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticTriangleEdgePins
import AFTD.Kb.Tcs.QuarticTreeIntersectionCount
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.QuarticSelfDualLineCount
import AFTD.Kb.Tcs.QuarticBinaryTransitionCongruence
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C

/-!
# quartic_two_edge_tree_mass

Topic: graphs   Node: 8b67bbe3976e

Provenance: helper lemma. OP-3798, proposed here from op3440_pinned_tour_parity. Compare arXiv:2304.05299, Theorem 5.17 and https://www.dpmms.cam.ac.uk/~agt2/HC.pdf, Theorem 2.1. Change the pin by adding a constant edge coloring. For disjoint edges, lifting even sets from the two-edge deletion preserves intersections and four vertices have degree three. At incident edges, equality makes the local determinant vanish and the alternating zero count applies.

In a connected simple quartic graph with at least five vertices, pin one edge to zero in two even binary colorings. Count ordered pairs of such colorings with even intersection, in each of which two distinct specified edges agree. Modulo four this equals the number of unordered partitions into spanning trees after deleting those two edges if they are disjoint, and equals zero if they meet.
-/

open Finset
set_option maxHeartbeats 5400000
set_option maxRecDepth 3800
namespace Q3798Graph
open SimpleGraph Q3798Fourier Q3798Pins
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 4) (p : G.edgeSet) (hc : G.Connected)

def remain (e f : G.edgeSet) := ({e,f} : Finset G.edgeSet)ᶜ

def removedTrees (e f : G.edgeSet) : ℕ :=
  if ∃ i, i ∈ e.val ∧ i ∈ f.val then 0 else
    Nat.card (unord (graph G (remain G e f)) SimpleGraph.IsTree)

lemma removed_comm (e f : G.edgeSet) : removedTrees G e f=removedTrees G f e := by
  simp only [removedTrees,remain,show ({e,f}:Finset G.edgeSet)={f,e} by ext;simp [or_comm],
    and_comm (a:=_ ∈ e.val) (b:=_ ∈ f.val)]

lemma lift_sub (S : Finset G.edgeSet) (e : (graph G S).edgeSet) : e.val ∈ G.edgeSet := by
  obtain ⟨q,_,h⟩ := (graph_edges G S _).mp e.property
  rw [←h];exact q.property

def upEdge (S : Finset G.edgeSet) (e : (graph G S).edgeSet) : G.edgeSet :=
  ⟨e.val,lift_sub G S e⟩

lemma up_inj (S : Finset G.edgeSet) : Function.Injective (upEdge G S) :=
  fun _ _ h => Subtype.ext (congrArg (fun a : G.edgeSet => a.val) h)

lemma up_family (S : Finset G.edgeSet) (X : Finset (graph G S).edgeSet) :
    X.image (upEdge G S) ∈ family G ↔ X ∈ family (graph G S) := by
  rw [family_spec,family_spec]
  have h (i : I) : ((X.image (upEdge G S)).filter fun e => i∈e.val).card=
      (X.filter fun e => i∈e.val).card := by
    rw [filter_image,card_image_of_injective _ (up_inj G S)]
    rfl
  simp_rw [h]

lemma sub_sum (e f : G.edgeSet) {A : Type} [AddCommMonoid A] (g : Finset G.edgeSet → A) :
    (∑ x : pinned G e, if x.val f=0 then g (dec x.val) else 0) =
    ∑ X ∈ family (graph G (remain G e f)), g (X.image (upEdge G (remain G e f))) := by
  let S := remain G e f
  have z (x : pinned G e) : x.val f=0 ↔ f∉dec x.val := by rw [←enc_zero,enc_dec]
  simp_rw [z]
  rw [pin_sum G e (fun X => if f∉X then g X else 0),←sum_filter]
  symm
  apply sum_bij (fun Y _ => Y.image (upEdge G S))
  · intro Y h
    have b : Y.image (upEdge G S) ⊆ S := by
      intro q hq
      obtain ⟨y,_,rfl⟩ := mem_image.mp hq
      exact (graph_mem G S _).mp y.property
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(up_family G S Y).mpr h,
      fun he => (by simp [S,remain] : e∉S) (b he)⟩,fun hf => (by simp [S,remain] : f∉S) (b hf)⟩
  · exact fun _ _ _ _ k => image_injective (up_inj G S) k
  · intro X hX
    obtain ⟨hX,nf⟩ := mem_filter.mp hX
    obtain ⟨t,ne⟩ := mem_filter.mp hX
    let Y := univ.filter fun y => upEdge G S y∈X
    have q : Y.image (upEdge G S)=X := by
      ext x
      constructor
      · intro w;obtain ⟨y,k,rfl⟩ := mem_image.mp w;exact (mem_filter.mp k).2
      intro w
      have m : x ∈ S := by
        simp only [S,remain,mem_compl,mem_insert,mem_singleton]
        rintro (rfl|rfl)
        · exact ne w
        exact nf w
      exact mem_image.mpr ⟨⟨x.val,(graph_mem G S x).mpr m⟩,mem_filter.mpr ⟨mem_univ _,w⟩,rfl⟩
    exact ⟨Y,(up_family G S Y).mp (q.symm ▸ t),q⟩
  · intros;rfl

include reg in
lemma removed_odd (e f : G.edgeSet) (sep : ¬∃ i, i∈e.val ∧ i∈f.val) :
    4 ≤ (oddSites (graph G (remain G e f))).card := by
  let S := remain G e f
  have h (i : I) (hi : i∈e.val ∨ i∈f.val) : i∈oddSites (graph G S) := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [bd_count]
    change (((star (graph G S) i).card : ℕ):F)≠0
    rw [card_star,graph_degree]
    have k : (S.filter fun r => i∈r.val).card=3 := by
      rcases hi with he|hf
      · have hf : i∉f.val := fun a => sep ⟨i,he,a⟩
        have eq : (S.filter fun r => i∈r.val)=(star G i).erase e := by
          ext x
          simp only [S,remain,mem_filter,mem_compl,mem_insert,mem_singleton,mem_erase,mem_star]
          by_cases a : x=f
          · simp [a,hf]
          simp [a]
        rw [eq,card_erase_of_mem ((mem_star G i e).mpr he),card_star,reg.degree_eq]
      have he : i∉e.val := fun a => sep ⟨i,a,hf⟩
      have eq : (S.filter fun r => i∈r.val)=(star G i).erase f := by
        ext x
        simp only [S,remain,mem_filter,mem_compl,mem_insert,mem_singleton,mem_erase,mem_star]
        by_cases a : x=e
        · simp [a,he]
        simp [a]
      rw [eq,card_erase_of_mem ((mem_star G i f).mpr hf),card_star,reg.degree_eq]
    rw [k];decide
  obtain ⟨a,b,ab,_,nab⟩ := ends G e
  obtain ⟨c,d,cd,_,ncd⟩ := ends G f
  have h1 : a≠c ∧ a≠d := by
    have r : a∉f.val := fun j => sep ⟨a,by simp [ab],j⟩
    simpa [cd,Sym2.mem_iff] using r
  have h2 : b≠c ∧ b≠d := by
    have r : b∉f.val := fun j => sep ⟨b,by simp [ab],j⟩
    simpa [cd,Sym2.mem_iff] using r
  have q : ({a,b,c,d}:Finset I) ⊆ oddSites (graph G S) := by
    intro i hi
    apply h
    simp only [mem_insert,mem_singleton] at hi
    simp only [ab,cd,Sym2.mem_iff];tauto
  have r := card_le_card q
  simpa [nab,h1.1,h1.2,h2.1,h2.2,ncd,S] using r

def rebase (reg : G.IsRegularOfDegree 4) (p : G.edgeSet) (e : G.edgeSet) (x : pinned G p) : pinned G e :=
  ⟨fun i => x.val i + x.val e,by
    constructor
    · change bd G (x.val + fun _ => x.val e)=0
      rw [bd_add,pin_bd,zero_add]
      funext i
      simp only [bd,sum_const,card_star,reg.degree_eq,nsmul_eq_mul,Pi.zero_apply]
      exact (by decide : ∀ a:F, (4:F)*a=0) _
    exact dbl _⟩

lemma repin (e : G.edgeSet) (x : pinned G p) :
    rebase G reg e p (rebase G reg p e x)=x := by
  apply Subtype.ext
  funext j
  change x.val j+x.val e+(x.val p+x.val e)=x.val j
  rw [pin_bit,zero_add,add_assoc,dbl,add_zero]

def changePin (reg : G.IsRegularOfDegree 4) (p : G.edgeSet) (e : G.edgeSet) : pinned G p ≃ pinned G e where
  toFun := rebase G reg p e
  invFun := rebase G reg e p
  left_inv := repin G reg p e
  right_inv := repin G reg e p

lemma change_proj (e : G.edgeSet) (x : pinned G p) :
    (coding G reg e hc).X (changePin G reg p e x)=(coding G reg p hc).X x := by
  funext i
  have r (j k : G.edgeSet) :
      (changePin G reg p e x).val j+(changePin G reg p e x).val k=x.val j+x.val k := by
    change x.val j+x.val e+(x.val k+x.val e)=_
    rw [add_add_add_comm,dbl,add_zero]
  exact Prod.ext (r _ _) (r _ _)

def equalMass (reg : G.IsRegularOfDegree 4) (p : G.edgeSet) (hc : G.Connected)
    (e f : G.edgeSet) :=
  edges (coding G reg p hc) (fun x => x.val e=x.val f)

lemma rebase_mass (e f : G.edgeSet) :
    equalMass G reg p hc e f = equalMass G reg e hc e f := by
  unfold equalMass edges
  rw [←Equiv.sum_comp (changePin G reg p e)]
  refine sum_congr rfl fun x _ => ?_
  rw [←Equiv.sum_comp (changePin G reg p e)]
  refine sum_congr rfl fun y _ => ?_
  have t (z : pinned G p) :
      (changePin G reg p e z).val e=(changePin G reg p e z).val f ↔ z.val e=z.val f :=
    add_left_inj (z.val e)
  simp only [change_proj,t]
  split_ifs <;> rfl

lemma mass_mod (e f : G.edgeSet) (d : e≠f) (n : 5 ≤ Fintype.card I) :
    equalMass G reg p hc e f % 4 = removedTrees G e f % 4 := by
  rw [rebase_mass,removedTrees]
  split
  · next h =>
    obtain ⟨i,a,b⟩ := h
    let t := fun x : pinned G e => x.val e+x.val f
    have z : lineZero (coding G reg e hc) t i := by
      apply pin_line G reg e hc i e f ((mem_star G i e).mpr a) ((mem_star G i f).mpr b) d
      exact fun x hx => add_right_cancel (hx.trans (dbl _).symm)
    have l : 4 ∣ edges (coding G reg e hc) (fun x => t x=0) := by
      apply div_edges _ t (fun x y => add_add_add_comm _ _ _ _) {i}
      · rw [Module.finrank_self,card_singleton]
      · rw [card_singleton];omega
      intro j hj;rw [mem_singleton] at hj;subst j;exact z
    have q : (fun x => t x=0)=(fun x : pinned G e => x.val e=x.val f) := by
      funext x
      exact propext ⟨fun h => add_right_cancel (h.trans (dbl _).symm),fun h => by unfold t;rw [h,dbl]⟩
    rw [q] at l
    exact Nat.mod_eq_zero_of_dvd l
  next h =>
    have ne : e≠f := by
      intro eq
      obtain ⟨a,b,r,_,_⟩ := ends G e
      exact h ⟨a,by simp [r],by rw [←eq,r];simp⟩
    let S := remain G e f
    have sz : Fintype.card (graph G S).edgeSet+2=2*Fintype.card I := by
      rw [←Nat.card_eq_fintype_card,graph_size]
      have eq := regular_count G reg
      unfold S remain
      rw [card_compl,card_pair ne]
      omega
    apply (ZMod.natCast_eq_natCast_iff _ _ 4).mp
    rw [quartic_tree_intersection_count (graph G S) (by omega) sz (removed_odd G reg e f h)]
    let a (X Y : Finset G.edgeSet) := if X∩Y∈family G then (1:ZMod 4) else 0
    let b (X : Finset G.edgeSet) := ∑ y : pinned G e, if y.val f=0 then a X (dec y.val) else 0
    have inner (x : pinned G e) :
        (∑ y : pinned G e, if x.val e=x.val f ∧ y.val e=y.val f ∧
          Q3798Plane.compat ((coding G reg e hc).X x) ((coding G reg e hc).X y)
          then (1:ZMod 4) else 0) = if x.val f=0 then b (dec x.val) else 0 := by
      by_cases hx : x.val f=0
      · rw [if_pos hx]
        unfold b
        refine sum_congr rfl fun y _ => ?_
        simp only [pin_bit,hx,true_and,eq_comm (a:=(0:F)),compat_dec,ite_and,a]
      simp [pin_bit,Ne.symm hx,hx]
    simp only [equalMass,edges,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    rw [sum_congr rfl (fun x _ => inner x),sub_sum G e f b]
    refine sum_congr rfl fun X _ => ?_
    unfold b
    rw [sub_sum G e f (a _)]
    refine sum_congr rfl fun Y _ => ?_
    unfold a
    rw [←image_inter _ _ (up_inj G S)]
    exact if_congr (up_family G S _) rfl rfl

end
end Q3798Graph

open scoped Classical in
theorem quartic_two_edge_tree_mass {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4)
    (hc : G.Connected) (n : 5≤Fintype.card I) (p e f : G.edgeSet) (ne : e≠f) :
    Q3798Graph.equalMass G reg p hc e f % 4 = Q3798Graph.removedTrees G e f % 4 := by
  exact Q3798Graph.mass_mod G reg p hc e f ne n
