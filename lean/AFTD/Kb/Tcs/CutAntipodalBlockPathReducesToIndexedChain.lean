import AFTD.Prelude
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.CutChainOneBeadConnectedSetFormula
import AFTD.Kb.Tcs.CutChainOneBeadTwoEqChain
import AFTD.Kb.Tcs.CutChainGraph
import AFTD.Kb.Tcs.GraphGlueConnectedInducedCount
import AFTD.Kb.Tcs.GraphGlueRightRootedCountAny
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.GraphGlueRightVertex
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.BeadCountExpression
import AFTD.Kb.Tcs.CutChainOneAntipodalBead
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo
import AFTD.Kb.Tcs.CutEndGadget
import AFTD.Kb.Tcs.Delta

/-!
# cut_antipodal_block_path_reduces_to_indexed_chain

Topic: graphs   Node: 62affeb7c14c

Provenance: helper lemma. Structural reduction for Conjecture 1, arXiv:2612.00029, section 8.4.

Every path of admissible end gadgets and two-root antipodal cycle blocks that contains an internal cycle has strictly more connected induced sets than some indexed chain with the same number of spine junctions and total vertex budget.
-/

section
namespace CycleCut1491.Word

theorem pure (w : List Block) (h : ¬∃k∈w,3≤k.val) : w=List.replicate w.length bridge := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    have hk : ¬3≤k.val := fun he => h ⟨k,by simp,he⟩
    have he : k=bridge := Subtype.ext (by have := k.property; dsimp [bridge]; omega)
    have htail : ¬∃j∈w,3≤j.val := by rintro ⟨j,hj,h3⟩; exact h ⟨j,List.mem_cons_of_mem _ hj,h3⟩
    rw [List.length_cons,List.replicate_succ,←ih htail,he]

theorem ends (w : List Block) (h : ∃k∈w,3≤k.val) :
    ∃ (l r : ℕ) (k j : Block) (t u : List Block), 3≤k.val ∧ 3≤j.val ∧
      w=List.replicate l bridge ++ k::t ∧ w.reverse=List.replicate r bridge ++ j::u ∧
      r≤t.length ∧ l≤u.length := by
  obtain ⟨l,k,t,hk,hw⟩ := first_split w h
  by_cases htail : ∃j∈t.reverse,3≤j.val
  · obtain ⟨r,j,m,hj,ht⟩ := first_split t.reverse htail
    refine ⟨l,r,k,j,t,m ++ k::List.replicate l bridge,hk,hj,hw,?_,?_,?_⟩
    · simp only [hw,List.reverse_append,List.reverse_cons,List.reverse_replicate,ht,
        List.append_assoc,List.cons_append,List.singleton_append,List.nil_append]
    · have he := congrArg List.length ht
      simp only [List.length_reverse,List.length_append,List.length_replicate,List.length_cons] at he
      omega
    · simp; omega
  · have hp := pure t.reverse htail
    rw [List.length_reverse] at hp
    refine ⟨l,t.length,k,k,t,List.replicate l bridge,hk,hk,hw,?_,le_rfl,by simp⟩
    simp only [hw,List.reverse_append,List.reverse_cons,List.reverse_replicate,hp,
      List.append_assoc,List.singleton_append]

def mass (w : List Block) : ℕ := (w.map (fun k => k.val-2)).sum

@[simp] theorem mass_nil : mass []=0 := rfl
@[simp] theorem mass_cons (k : Block) (w : List Block) : mass (k::w)=k.val-2+mass w := rfl
@[simp] theorem mass_append (w t : List Block) : mass (w++t)=mass w+mass t := by simp [mass]
@[simp] theorem mass_reverse (w : List Block) : mass w.reverse=mass w := by simp [mass,List.map_reverse]
@[simp] theorem mass_bridges (l : ℕ) : mass (List.replicate l bridge)=0 := by
  induction l with
  | zero => rfl
  | succ l ih => rw [List.replicate_succ,mass_cons,ih]; rfl

theorem root_lower (b : ℕ) (t : List Block) :
    x b+t.length ≤ (t.reverse.foldl step (endpoint b)).2 := by
  have h := fold_growth t.reverse (endpoint b) (by dsimp [endpoint,x]; positivity)
  simpa only [List.length_reverse,endpoint] using h

theorem one_move (a b : ℕ) (ha : 2≤a) (hb : 2≤b) (w : List Block) (h : ∃k∈w,3≤k.val) :
    ∃ (a' b' : ℕ) (w' : List Block), 2≤a' ∧ 2≤b' ∧ w'.length=w.length ∧
      mass w' < mass w ∧ a'+b'+mass w'=a+b+mass w ∧ obj a' b' w'<obj a b w := by
  obtain ⟨l,r,k,j,t,u,hk,hj,hw,hr,hrt,hlu⟩ := ends w h
  by_cases hs : x a+l ≤ x b+r
  · let w' := List.replicate l bridge ++ bridge::t
    have hbound := root_lower b t
    have hcmp := nearest_absorb a b l k t ha hk (by omega)
    refine ⟨a+k-2,b,w',by omega,hb,?_,?_,?_,?_⟩
    · simp [w',hw]
    · simp [w',hw,bridge]; omega
    · simp [w',hw,bridge]; omega
    · simpa only [hw,w'] using hcmp
  · let w' := List.replicate r bridge ++ bridge::u
    have hbound := root_lower a u
    have hcmp := nearest_absorb b a r j u hb hj (by omega)
    have hlen := congrArg List.length hr
    have hmass := congrArg mass hr
    simp only [List.length_reverse,List.length_append,List.length_replicate,List.length_cons] at hlen
    simp only [mass_reverse,mass_append,mass_bridges,mass_cons,zero_add] at hmass
    refine ⟨a,b+j-2,w'.reverse,ha,by omega,?_,?_,?_,?_⟩
    · simp [w',hlen]; omega
    · simp only [w',mass_reverse,mass_append,mass_bridges,mass_cons,zero_add,show bridge.val-2=0 by decide,hmass] <;> omega
    · simp only [w',mass_reverse,mass_append,mass_bridges,mass_cons,zero_add,show bridge.val-2=0 by decide,hmass] <;> omega
    · rw [reverse_obj _ _ w'.reverse,List.reverse_reverse,reverse_obj a b w,hr]
      exact hcmp

theorem eliminate (a b : ℕ) (ha : 2≤a) (hb : 2≤b) (w : List Block) :
    ∃ a' b', 2≤a' ∧ 2≤b' ∧ a'+b'=a+b+mass w ∧
      obj a' b' (List.replicate w.length bridge) ≤ obj a b w ∧
      ((∃k∈w,3≤k.val) → obj a' b' (List.replicate w.length bridge) < obj a b w) := by
  by_cases h : ∃k∈w,3≤k.val
  · obtain ⟨a1,b1,w1,ha1,hb1,hlen,hm,hsize,hcut⟩ := one_move a b ha hb w h
    obtain ⟨a',b',ha',hb',hsize',hobj,_⟩ := eliminate a1 b1 ha1 hb1 w1
    rw [hlen] at hobj
    have hlt := lt_of_le_of_lt hobj hcut
    exact ⟨a',b',ha',hb',by omega,hlt.le,fun _ => hlt⟩
  · have hw := pure w h
    have hm : mass w=0 := by rw [hw,mass_bridges]
    exact ⟨a,b,ha,hb,by omega,by rw [←hw],fun hh => (h hh).elim⟩
termination_by mass w
end CycleCut1491.Word
end

section
namespace CycleCut1491.Word
noncomputable def signature (R : RootedGraph) : Sig :=
  (connected_vertex_subset_count R.graph,(connected_vertex_subset_count_through R.graph R.root : ℤ)-1)

theorem first_sig (a : ℕ) (ha : 2 ≤ a) : signature (first a ha)=endpoint a := by
  have h := end_signature a ha
  apply Prod.ext
  · exact h.1
  · change (connected_vertex_subset_count_through (cut_end_gadget a ha) ⟨0,by omega⟩ : ℤ)-1=x a
    rw [h.2]
    dsimp [x]
    ring

theorem extend_sig (R : RootedGraph) (k : Block) :
    signature (extend R k)=step (signature R) k := by
  let hk := k.property
  obtain ⟨cn,cz,ca,cp⟩ := cycle_signature k hk
  have hx := Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self k.val)
  have he : (k.val:ℤ)*((k.val:ℤ)-1)=2*x k := by
    unfold x
    have hh : ((k.val-1 : ℕ) : ℤ)=(k.val:ℤ)-1 := by omega
    rw [←hh]
    exact_mod_cast (show k.val*(k.val-1)=2*(k.val*(k.val-1)/2) by omega)
  apply Prod.ext
  · dsimp only [signature,extend,step]
    rw [graph_glue_connected_induced_count,cn,cz,he]
    dsimp [x]
    ring
  · dsimp only [signature,extend,step]
    rw [graph_glue_right_rooted_count_any,ca,cp]
    dsimp [x,q]
    ring

theorem fold_sig (R : RootedGraph) (w : List Block) :
    signature (w.foldl extend R)=w.foldl step (signature R) := by
  induction w generalizing R with
  | nil => rfl
  | cons k w ih => simp only [List.foldl_cons,ih,extend_sig]

theorem graph_obj (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (w : List Block) :
    (connected_vertex_subset_count (graphPath a b ha hb w).graph : ℤ) = obj a b w := by
  let R := w.foldl extend (first a ha)
  change (connected_vertex_subset_count (graph_glue_at_root R.graph (cut_end_gadget b hb)
    R.root ⟨0,by omega⟩) : ℤ) = _
  rw [graph_glue_connected_induced_count]
  obtain ⟨et,er⟩ := end_signature b hb
  rw [et,er]
  have h := fold_sig (first a ha) w
  rw [first_sig] at h
  unfold obj
  rw [←h]
  change _ = join (signature R) (endpoint b)
  dsimp [join,signature,endpoint,x,delta]
  ring

theorem pure_indexed (a b m n : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hm : 1 ≤ m)
    (hn : a+b+(m+1)=n+2) :
    (connected_vertex_subset_count (cut_chain_graph n (m+1) a b) : ℤ) =
      obj a b (List.replicate m bridge) := by
  have h := bead n (m+1) a b 2 0 (by omega) ha hb (by omega) (by omega) (by omega)
  rw [cut_chain_one_bead_two_eq_chain _ _ _ _ _ (by omega)] at h
  rw [h]
  unfold obj
  rw [bridges]
  unfold join endpoint x delta bead_count_expression
  dsimp only
  have hsub : (((m+1-2-0 : ℕ) : ℤ))=(m:ℤ)-1 := by omega
  simp only [hsub]
  norm_num
  have hh : ((m:ℤ)-1)*((m:ℤ)-1-1)/2=(m:ℤ)*(m-1)/2-(m-1) := by
    have hid : ((m:ℤ)-1)*((m:ℤ)-1-1)=(m:ℤ)*(m-1)-2*(m-1) := by ring
    rw [hid]; omega
  rw [hh]
  ring

theorem all_bead_paths (a b n : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (w : List Block)
    (hasBead : ∃k∈w,3 ≤ k.val) (hn : a+b+mass w+(w.length+1)=n+2) :
    ∃ a' b', 2 ≤ a' ∧ 2 ≤ b' ∧ a'+b'=a+b+mass w ∧
      connected_vertex_subset_count (cut_chain_graph n (w.length+1) a' b') <
        connected_vertex_subset_count (graphPath a b ha hb w).graph := by
  obtain ⟨a',b',ha',hb',hsize,_,hlt⟩ := eliminate a b ha hb w
  refine ⟨a',b',ha',hb',hsize,?_⟩
  have hlen : 1 ≤ w.length := by
    obtain ⟨k,hk,_⟩ := hasBead
    cases w <;> simp_all
  have h := hlt hasBead
  rw [←graph_obj a b ha hb w,←pure_indexed a' b' _ n ha' hb' hlen (by omega)] at h
  exact_mod_cast h
end CycleCut1491.Word
end

theorem cut_antipodal_block_path_reduces_to_indexed_chain (a b n : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (w : List {k : ℕ // 2≤k})
    (hasBead : ∃k∈w,3 ≤ k.val) (hn : a+b+(w.map (fun k => k.val-2)).sum+(w.length+1)=n+2) :
    ∃ a' b', 2 ≤ a' ∧ 2 ≤ b' ∧ a'+b'=a+b+(w.map (fun k => k.val-2)).sum ∧
      connected_vertex_subset_count (cut_chain_graph n (w.length+1) a' b') <
        connected_vertex_subset_count (cut_antipodal_block_path a b ha hb w).graph := by exact CycleCut1491.Word.all_bead_paths a b n ha hb w hasBead hn
