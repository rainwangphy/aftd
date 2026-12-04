import AFTD.Prelude
import AFTD.Kb.Tcs.CutAntipodalEndBeadAbsorptionArbitraryExterior
import AFTD.Kb.Tcs.CutEndGadget
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.GraphGlueRightVertex
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.BeadCountExpression
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.V

/-!
# cut_antipodal_block_path

Topic: graphs   Node: cd407ab85566

Provenance: helper lemma. Paths of antipodal blocks toward arXiv:2612.00029, section 8.4.

The finite rooted graph built from an end gadget, any finite list of bridges or cycles attached at antipodal vertices, and a final end gadget.
-/

section
namespace CycleCut1491.Word
abbrev Block := {k : ℕ // 2≤k}
abbrev Sig := ℤ × ℤ

def x (k : ℕ) : ℤ := (k*(k-1)/2 : ℕ)
def q (k : ℕ) : ℤ := (1+(k-1)*(k-1)/4 : ℕ)
def delta (a : ℕ) : ℤ := if a=3 then 1 else 0

def endpoint (a : ℕ) : Sig := (2*x a+1-delta a,x a)

def step (s : Sig) (k : Block) : Sig :=
  (s.1+2*x k+s.2*x k,x k+q k*s.2)

def join (s t : Sig) : ℤ := s.1+t.1-1+s.2*t.2

def obj (a b : ℕ) (w : List Block) : ℤ := join (w.foldl step (endpoint a)) (endpoint b)

def bridge : Block := ⟨2,by decide⟩

theorem join_comm (s t : Sig) : join s t = join t s := by unfold join; ring

theorem move (s t : Sig) (k : Block) : join (step s k) t = join s (step t k) := by
  unfold step join
  dsimp only
  ring

theorem turn (s t : Sig) (ks : List Block) :
    join (ks.foldl step s) t = join s (ks.reverse.foldl step t) := by
  induction ks generalizing s t with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.foldl_cons,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact (ih (step s k) t).trans (move s _ k)

theorem reverse_obj (a b : ℕ) (w : List Block) : obj a b w = obj b a w.reverse :=
  (turn _ _ w).trans (join_comm _ _)

theorem x_pos (k : Block) : 1≤x k := by
  have hk := k.property
  have he := Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self k.val)
  have hm : 2 ≤ k.val*(k.val-1) := by
    calc
      2 = 2*1 := by decide
      _ ≤ k.val*(k.val-1) := Nat.mul_le_mul hk (by omega)
  unfold x
  omega

theorem growth (s : Sig) (k : Block) (hs : 0 ≤ s.2) : s.2+1≤(step s k).2 := by
  have hx := x_pos k
  have hq : 1≤q k := by unfold q; omega
  change _ ≤ x k + q k*s.2
  nlinarith only [mul_nonneg (sub_nonneg.mpr hq) hs,hx]

theorem fold_growth (w : List Block) (s : Sig) (hs : 0 ≤ s.2) :
    s.2+w.length ≤ (w.foldl step s).2 := by
  induction w generalizing s with
  | nil => simp
  | cons k ks ih =>
    have h1 := growth s k hs
    have h2 := ih (step s k) (by omega)
    simp only [List.foldl_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    omega

theorem bridge_step (s : Sig) : step s bridge = (s.1+2+s.2,s.2+1) := by
  dsimp [step,bridge,x,q]
  apply Prod.ext <;> dsimp <;> ring

theorem bridges (s : Sig) (l : ℕ) :
    ((List.replicate l bridge).foldl step s) =
      (s.1+(l:ℤ)*(s.2+2)+(l:ℤ)*(l-1)/2,s.2+l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.replicate_succ',List.foldl_append,List.foldl_cons,List.foldl_nil,ih,bridge_step]
    have htri : ((l:ℤ)+1)*((l:ℤ)+1-1)/2 = (l:ℤ)*(l-1)/2+l := by
      have he : ((l:ℤ)+1)*((l:ℤ)+1-1)=(l:ℤ)*(l-1)+2*l := by ring
      rw [he]; omega
    push_cast
    rw [htri]
    apply Prod.ext <;> dsimp <;> ring

theorem one_term (a l : ℕ) (k : Block) (t : Sig) :
    join (step ((List.replicate l bridge).foldl step (endpoint a)) k) t =
      bead_count_expression (x a) t.2 (x k) l 0 (q k) k (delta a) (2*t.2+1-t.1) := by
  rw [bridges]
  have hK := Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self k.val)
  have he : 2*x k = (k:ℤ)*((k:ℤ)-1) := by
    unfold x
    have h1 : 1 ≤ k.val := by have := k.property; omega
    have hh : ((k.val-1 : ℕ) : ℤ)=(k.val:ℤ)-1 := by omega
    rw [←hh]
    exact_mod_cast (show 2*(k.val*(k.val-1)/2)=k.val*(k.val-1) by omega)
  unfold join step endpoint bead_count_expression
  dsimp only
  rw [←he]
  ring

theorem nearest_absorb (a b l : ℕ) (k : Block) (rest : List Block) (ha : 2≤a)
    (hk : 3≤k.val) (hside : x a+l ≤ (rest.reverse.foldl step (endpoint b)).2) :
    obj (a+k-2) b (List.replicate l bridge ++ bridge::rest) <
      obj a b (List.replicate l bridge ++ k::rest) := by
  unfold obj
  simp only [List.foldl_append,List.foldl_cons]
  rw [turn _ _ rest,turn _ _ rest,one_term,one_term]
  exact absorb_relaxed a k l ha hk _ _ hside

theorem first_split (w : List Block) (h : ∃ k∈w, 3≤k.val) :
    ∃ l k t, 3≤k.val ∧ w=List.replicate l bridge ++ k::t := by
  induction w with
  | nil => simp at h
  | cons b w ih =>
    by_cases hb : 3≤b.val
    · exact ⟨0,b,w,hb,rfl⟩
    · have he : b=bridge := Subtype.ext (by have := b.property; dsimp [bridge]; omega)
      obtain ⟨k,hk,h3⟩ := h
      have hmem : k∈w := (List.mem_cons.mp hk).resolve_left (by intro hk; subst k; omega)
      obtain ⟨l,j,t,hj,hw⟩ := ih ⟨k,hmem,h3⟩
      exact ⟨l+1,j,t,hj,by rw [he,hw,List.replicate_succ]; rfl⟩
end CycleCut1491.Word
end

section
namespace CycleCut1491.Word

structure RootedGraph where
  V : Type
  [finite : Fintype V]
  [deq : DecidableEq V]
  graph : SimpleGraph V
  root : V

attribute [instance] RootedGraph.finite RootedGraph.deq

noncomputable abbrev first (a : ℕ) (ha : 2 ≤ a) : RootedGraph where
  V := Fin a
  graph := cut_end_gadget a ha
  root := ⟨0,by omega⟩

noncomputable abbrev extend (R : RootedGraph) (k : Block) : RootedGraph where
  V := R.V ⊕ {z : Fin k.val // z ≠ ⟨0,by have := k.property; omega⟩}
  graph := graph_glue_at_root R.graph (SimpleGraph.cycleGraph k) R.root ⟨0,by have := k.property; omega⟩
  root := graph_glue_right_vertex R.root (⟨0,by have := k.property; omega⟩ : Fin k.val)
    ⟨k.val/2,by have := k.property; omega⟩

noncomputable abbrev close (R : RootedGraph) (b : ℕ) (hb : 2 ≤ b) : RootedGraph where
  V := R.V ⊕ {z : Fin b // z ≠ ⟨0,by omega⟩}
  graph := graph_glue_at_root R.graph (cut_end_gadget b hb) R.root ⟨0,by omega⟩
  root := Sum.inl R.root

noncomputable abbrev graphPath (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (w : List Block) : RootedGraph :=
  close (w.foldl extend (first a ha)) b hb


end CycleCut1491.Word
end

noncomputable def cut_antipodal_block_path (a b : ℕ) (ha : 2≤a) (hb : 2≤b) (w : List {k : ℕ // 2≤k}) : CycleCut1491.Word.RootedGraph := CycleCut1491.Word.graphPath a b ha hb w
