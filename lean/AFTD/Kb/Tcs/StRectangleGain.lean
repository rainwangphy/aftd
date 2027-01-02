import AFTD.Prelude
import AFTD.Kb.Tcs.StGridOrder
import AFTD.Kb.Tcs.StChainWalk

/-!
# st_rectangle_gain

Topic: graphs   Node: 79ec85f631bb

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. See also the endpoint technique in state/techniques/2026-12-29-op-4398-5.md. Experiments 103307,103310.

Let P be a simple path with four distinct edge indices a,b,c,d for which (a,d) and (b,c) do not cross. Four distinct exterior vertices have the following pairs of contacts at path indices. The first two pairs are (a,b),(c,d) and the last two are (a+1,c+1),(b+1,d+1). There is a simple path with the same ends visiting all original vertices, exactly four edges longer.
-/

set_option maxHeartbeats 1500000
namespace STGrid

def RunPiece {V : Type*} (R : V → V → Prop) (a b : V) (l : List V) : Prop :=
  l.IsChain R ∧ l.head? = some a ∧ l.getLast? = some b

private lemma interval {V : Type*} {G : SimpleGraph V} {x y : V}
    (P : G.Walk x y) (s t : ℕ) (st : s ≤ t) (tn : t ≤ P.length) :
    RunPiece G.Adj (P.getVert s) (P.getVert t) ((P.support.take (t+1)).drop s) := by
  refine ⟨(P.isChain_adj_support.take (t+1)).drop s, ?_, ?_⟩
  · rw [List.head?_drop, List.getElem?_take_of_lt (Nat.lt_succ_of_le st),
      ← P.getVert_eq_support_getElem? (st.trans tn)]
  · have ne : ¬ (P.support.take (t+1)).length ≤ s := by
      rw [List.length_take, P.length_support]
      omega
    rw [List.getLast?_drop, if_neg ne, ← P.support_take t,
      List.getLast?_eq_some_getLast (P.take t).support_ne_nil, (P.take t).getLast_support]

end STGrid

open STGrid

theorem st_five_segments {V : Type*} {G : SimpleGraph V} {x y : V}
    (P : G.Walk x y) (i j k l : ℕ) (ij : i < j) (jk : j < k) (kl : k < l)
    (endp : l < P.length) :
    ∃ a b c d e : List V, P.support = a ++ b ++ c ++ d ++ e ∧
      RunPiece G.Adj x (P.getVert i) a ∧
      RunPiece G.Adj (P.getVert (i+1)) (P.getVert j) b ∧
      RunPiece G.Adj (P.getVert (j+1)) (P.getVert k) c ∧
      RunPiece G.Adj (P.getVert (k+1)) (P.getVert l) d ∧
      RunPiece G.Adj (P.getVert (l+1)) y e := by
  refine ⟨P.support.take (i+1), (P.support.take (j+1)).drop (i+1),
    (P.support.take (k+1)).drop (j+1), (P.support.take (l+1)).drop (k+1),
    P.support.drop (l+1), ?_, ?_, STGrid.interval P (i+1) j ij (by omega),
    STGrid.interval P (j+1) k jk (by omega), STGrid.interval P (k+1) l kl endp.le, ?_⟩
  · have join (s t : ℕ) (st : s ≤ t) :
        P.support.take s ++ (P.support.take t).drop s = P.support.take t := by
      simpa only [List.take_take, Nat.min_eq_left st] using
        List.take_append_drop s (P.support.take t)
    rw [join (i+1) (j+1) (by omega), join (j+1) (k+1) (by omega),
      join (k+1) (l+1) (by omega), List.take_append_drop]
  · simpa only [List.drop_zero, P.getVert_zero] using
      STGrid.interval P 0 i (Nat.zero_le i) (by omega)
  · have last := STGrid.interval P (l+1) P.length endp le_rfl
    rw [P.getVert_length, ← P.length_support, List.take_length] at last
    exact last

namespace STGrid

variable {V : Type*} {G : SimpleGraph V}

def RowLink (G : SimpleGraph V) (u x y : V) : Prop := G.Adj u x ∧ G.Adj u y

lemma RowLink.rev {u x y : V} (h : RowLink G u x y) : RowLink G u y x := h.symm

lemma RunPiece.flip {x y : V} {l : List V} (h : RunPiece G.Adj x y l) :
    RunPiece G.Adj y x l.reverse := by
  refine ⟨List.isChain_reverse.mpr (h.1.imp fun {_ _} e => e.symm),?_,?_⟩
  · rw [List.head?_reverse,h.2.2]
  · rw [List.getLast?_reverse,h.2.1]

lemma RunPiece.join {a b c d t : V} {l r : List V}
    (h : RunPiece G.Adj a b l) (g : RunPiece G.Adj c d r) (e : RowLink G t b c) :
    RunPiece G.Adj a d (l ++ t :: r) := by
  have nl : l ≠ [] := by have := h.2.1; rintro rfl; simp at this
  have nr : r ≠ [] := by have := g.2.1; rintro rfl; simp at this
  refine ⟨?_,?_,?_⟩
  · have post : (t :: r).IsChain G.Adj := by
      apply List.isChain_cons.mpr
      exact ⟨by rw [g.2.1]; simpa [Option.mem_def] using e.2,g.1⟩
    apply h.1.append post
    rw [h.2.2]
    simpa [Option.mem_def] using e.1.symm
  · rw [List.head?_append_of_ne_nil _ nl,h.2.1]
  · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_cons_of_ne_nil nr,g.2.2]

lemma four_perm (a b c d e : List V) (u v w z : V) :
    (a ++ u :: (b ++ v :: (c ++ w :: (d ++ z :: e)))).Perm
      (u :: v :: w :: z :: (a ++ b ++ c ++ d ++ e)) := by
  apply List.perm_middle.trans
  apply List.Perm.cons
  rw [← List.append_assoc]
  apply List.perm_middle.trans
  apply List.Perm.cons
  rw [← List.append_assoc]
  apply List.perm_middle.trans
  apply List.Perm.cons
  rw [← List.append_assoc]
  exact List.perm_middle

end STGrid

open STGrid SimpleGraph SimpleGraph.Walk

theorem st_four_links {V : Type*} {G : SimpleGraph V} {x y : V}
    (P : G.Walk x y) (hp : P.IsPath) {a b c d e : List V}
    {A B C D E F H I u v w z : V}
    (sa : RunPiece G.Adj x A a) (sb : RunPiece G.Adj B C b) (sc : RunPiece G.Adj D E c)
    (sd : RunPiece G.Adj F H d) (se : RunPiece G.Adj I y e)
    (ua : RowLink G u A B) (vc : RowLink G v C D) (we : RowLink G w E F) (zh : RowLink G z H I)
    (perm : (a ++ b ++ c ++ d ++ e).Perm P.support)
    (diff : [u,v,w,z].Nodup) (off : ∀ j ∈ [u,v,w,z], j ∉ P.support) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ Q.length = P.length + 4 ∧ ∀ t ∈ P.support, t ∈ Q.support := by
  let l := a ++ u :: (b ++ v :: (c ++ w :: (d ++ z :: e)))
  have good : RunPiece G.Adj x y l := sa.join (sb.join (sc.join (sd.join se zh) we) vc) ua
  have p : l.Perm ([u,v,w,z] ++ P.support) :=
    (four_perm a b c d e u v w z).trans (perm.append_left [u,v,w,z])
  have nd : l.Nodup := by
    apply p.symm.nodup
    refine List.nodup_append'.mpr ⟨diff,hp.support_nodup,?_⟩
    intro j h
    exact off j h
  have head : l.headD y = x := by simp [List.headD_eq_head?_getD,good.2.1]
  obtain ⟨Q,path,eq,_⟩ := st_chain_walk l nd head good.2.2 G.Adj (fun {_ _} h => h.symm)
    (fun {_ _} h => h) good.1
  refine ⟨Q,path,?_,?_⟩
  · have hh := p.length_eq
    rw [← eq,length_support,List.length_append,length_support] at hh
    simp only [List.length_cons,List.length_nil] at hh
    omega
  · rw [eq]
    exact fun _ h => p.mem_iff.mpr (List.mem_append.mpr (Or.inr h))

private lemma st_arrange_mem {i j k m : ℕ} {l : List ℕ}
    (hi : i ∈ l) (hj : j ∈ l) (hk : k ∈ l) (hm : m ∈ l) :
    ∀ u ∈ [i,j,k,m], u ∈ l := by
  intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl <;> assumption

-- The two intervals are disjoint or one contains the other.
private lemma st_arrange_order {i j k m : ℕ}
    (ij : i < j) (km : k < m) (ik : i ≠ k) (im : i ≠ m) (jk : j ≠ k) (jm : j ≠ m)
    (apart : ¬ STGrid.Cross i j k m) :
    j < k ∨ (i < k ∧ m < j) ∨ m < i ∨ (k < i ∧ j < m) := by
  unfold STGrid.Cross STGrid.Between at apart
  rw [min_eq_left ij.le, max_eq_right ij.le] at apart
  omega

theorem st_arrange_cuts (a b c d : ℕ)
    (distinct : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (good : ¬ STGrid.Cross a d b c) (L R : ℕ → ℕ → Prop)
    (symL : ∀ ⦃i j⦄, L i j → L j i) (symR : ∀ ⦃i j⦄, R i j → R j i)
    (lab : L a b) (lcd : L c d) (rac : R a c) (rbd : R b d) :
    ∃ w x y z : ℕ, w < x ∧ x < y ∧ y < z ∧ (∀ u ∈ [w,x,y,z], u ∈ [a,b,c,d]) ∧
      ((L w y ∧ L x z ∧ ((R w x ∧ R y z) ∨ (R w z ∧ R x y))) ∨
       (R w y ∧ R x z ∧ ((L w x ∧ L y z) ∨ (L w z ∧ L x y)))) := by
  obtain ⟨ab, ac, ad, bc, bd, cd⟩ := distinct
  have ha : a ∈ [a,b,c,d] := by simp
  have hb : b ∈ [a,b,c,d] := by simp
  have hc : c ∈ [a,b,c,d] := by simp
  have hd : d ∈ [a,b,c,d] := by simp
  have rev₁ : ¬ STGrid.Cross d a b c := by
    unfold STGrid.Cross STGrid.Between
    rw [min_comm d a, max_comm d a]
    exact good
  have rev₂ : ¬ STGrid.Cross a d c b := by
    unfold STGrid.Cross
    rw [or_comm]
    exact good
  have rev₃ : ¬ STGrid.Cross d a c b := by
    unfold STGrid.Cross STGrid.Between
    rw [min_comm d a, max_comm d a]
    exact rev₂
  -- Order each diagonal. Reversing just one exchanges the two matchings.
  have orient : ∃ i j k m : ℕ, i < j ∧ k < m ∧
      i ≠ k ∧ i ≠ m ∧ j ≠ k ∧ j ≠ m ∧ ¬ STGrid.Cross i j k m ∧
      i ∈ [a,b,c,d] ∧ j ∈ [a,b,c,d] ∧ k ∈ [a,b,c,d] ∧ m ∈ [a,b,c,d] ∧
      ((L i k ∧ L j m ∧ R i m ∧ R j k) ∨ (R i k ∧ R j m ∧ L i m ∧ L j k)) := by
    rcases lt_or_gt_of_ne ad with h | h <;> rcases lt_or_gt_of_ne bc with e | e
    · exact ⟨a,d,b,c,h,e,ab,ac,bd.symm,cd.symm,good,ha,hd,hb,hc,
        Or.inl ⟨lab,symL lcd,rac,symR rbd⟩⟩
    · exact ⟨a,d,c,b,h,e,ac,ab,cd.symm,bd.symm,rev₂,ha,hd,hc,hb,
        Or.inr ⟨rac,symR rbd,lab,symL lcd⟩⟩
    · exact ⟨d,a,b,c,h,e,bd.symm,cd.symm,ab,ac,rev₁,hd,ha,hb,hc,
        Or.inr ⟨symR rbd,rac,symL lcd,lab⟩⟩
    · exact ⟨d,a,c,b,h,e,cd.symm,bd.symm,ac,ab,rev₃,hd,ha,hc,hb,
        Or.inl ⟨symL lcd,lab,symR rbd,rac⟩⟩
  obtain ⟨i,j,k,m,ij,km,ik,im,jk,jm,apart,hi,hj,hk,hm,edges⟩ := orient
  rcases st_arrange_order ij km ik im jk jm apart with gap | ⟨lo,up⟩ | gap | ⟨lo,up⟩
  · refine ⟨i,j,k,m,ij,gap,km,st_arrange_mem hi hj hk hm,?_⟩
    rcases edges with ⟨p,q,r,s⟩ | ⟨p,q,r,s⟩
    · exact Or.inl ⟨p,q,Or.inr ⟨r,s⟩⟩
    · exact Or.inr ⟨p,q,Or.inr ⟨r,s⟩⟩
  · refine ⟨i,k,m,j,lo,km,up,st_arrange_mem hi hk hm hj,?_⟩
    rcases edges with ⟨p,q,r,s⟩ | ⟨p,q,r,s⟩
    · exact Or.inr ⟨r,symR s,Or.inl ⟨p,symL q⟩⟩
    · exact Or.inl ⟨r,symL s,Or.inl ⟨p,symR q⟩⟩
  · refine ⟨k,m,i,j,km,gap,ij,st_arrange_mem hk hm hi hj,?_⟩
    rcases edges with ⟨p,q,r,s⟩ | ⟨p,q,r,s⟩
    · exact Or.inl ⟨symL p,symL q,Or.inr ⟨symR s,symR r⟩⟩
    · exact Or.inr ⟨symR p,symR q,Or.inr ⟨symL s,symL r⟩⟩
  · refine ⟨k,i,j,m,lo,ij,up,st_arrange_mem hk hi hj hm,?_⟩
    rcases edges with ⟨p,q,r,s⟩ | ⟨p,q,r,s⟩
    · exact Or.inr ⟨symR s,r,Or.inl ⟨symL p,q⟩⟩
    · exact Or.inl ⟨symL s,r,Or.inl ⟨symR p,q⟩⟩

open SimpleGraph

namespace STGrid

def Duo (a b i j : ℕ) : Prop := (i = a ∧ j = b) ∨ (i = b ∧ j = a)
def MatchTwo (a b c d i j : ℕ) : Prop := Duo a b i j ∨ Duo c d i j

lemma MatchTwo.symm {a b c d i j : ℕ} (h : MatchTwo a b c d i j) :
    MatchTwo a b c d j i := by
  unfold MatchTwo Duo at *
  tauto

variable {V : Type*} {G : SimpleGraph V}

lemma takeTwo {f : ℕ → V} {a b c d i j k l : ℕ} {s t : V}
    (h : MatchTwo a b c d i j) (g : MatchTwo a b c d k l)
    (ik : i ≠ k) (il : i ≠ l)
    (hs : RowLink G s (f a) (f b)) (ht : RowLink G t (f c) (f d)) :
    ∃ u v, ((u = s ∧ v = t) ∨ (u = t ∧ v = s)) ∧
      RowLink G u (f i) (f j) ∧ RowLink G v (f k) (f l) := by
  have dis (x y) (p : Duo x y i j) (q : Duo x y k l) : False := by
    unfold Duo at *
    omega
  have go (x y) (z : V) (p : RowLink G z (f x) (f y)) (m n) (h : Duo x y m n) :
      RowLink G z (f m) (f n) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact p
    · exact p.rev
  rcases h with h|h <;> rcases g with g|g
  · exact (dis a b h g).elim
  · exact ⟨s,t,Or.inl ⟨rfl,rfl⟩,go _ _ _ hs _ _ h,go _ _ _ ht _ _ g⟩
  · exact ⟨t,s,Or.inr ⟨rfl,rfl⟩,go _ _ _ ht _ _ h,go _ _ _ hs _ _ g⟩
  · exact (dis c d h g).elim

lemma four_ok {s t p q u v w z : V} {l : List V}
    (st : [s,t,p,q].Nodup) (off : ∀ i ∈ [s,t,p,q], i ∉ l)
    (m : (u = s ∧ w = t) ∨ (u = t ∧ w = s))
    (n : (v = p ∧ z = q) ∨ (v = q ∧ z = p)) :
    [u,v,w,z].Nodup ∧ ∀ i ∈ [u,v,w,z], i ∉ l := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at *
  grind

lemma arrangePieces (a b c d e : List V) :
    let S := a ++ b ++ c ++ d ++ e
    (a ++ c.reverse ++ b ++ d.reverse ++ e).Perm S ∧
    (a ++ c.reverse ++ d ++ b.reverse ++ e).Perm S ∧
    (a ++ b.reverse ++ d ++ c.reverse ++ e).Perm S ∧
    (a ++ d.reverse ++ b ++ c.reverse ++ e).Perm S := by
  dsimp only
  have r (p q : List V) : (p.reverse ++ q).Perm (p ++ q) := (List.reverse_perm _).append_right _
  have t : (c.reverse ++ b).Perm (b ++ c) := (r c b).trans List.perm_append_comm
  have m : (c.reverse ++ d ++ b.reverse).Perm (b ++ (c ++ d)) :=
    ((r c d).append (List.reverse_perm b)).trans List.perm_append_comm
  have n : (d ++ c.reverse).Perm (c ++ d) :=
    ((List.reverse_perm c).append_left d).trans List.perm_append_comm
  have p : (d.reverse ++ (b ++ c.reverse)).Perm ((b ++ c) ++ d) :=
    ((List.reverse_perm d).append ((List.reverse_perm c).append_left b)).trans List.perm_append_comm
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [List.append_assoc] using ((t.append (List.reverse_perm d)).append_left a).append_right e
  · simpa only [List.append_assoc] using (m.append_left a).append_right e
  · simpa only [List.append_assoc] using (((List.reverse_perm b).append n).append_left a).append_right e
  · simpa only [List.append_assoc] using (p.append_left a).append_right e

end STGrid

open STGrid

theorem st_rectangle_gain {V : Type*} {G : SimpleGraph V} {x y : V}
    (P : G.Walk x y) (hp : P.IsPath) (a b c d : ℕ)
    (distinct : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (good : ¬ STGrid.Cross a d b c) (bound : ∀ i ∈ [a,b,c,d], i < P.length)
    (s t p q : V) (nd : [s,t,p,q].Nodup) (off : ∀ i ∈ [s,t,p,q], i ∉ P.support)
    (ha : RowLink G s (P.getVert a) (P.getVert b)) (hb : RowLink G t (P.getVert c) (P.getVert d))
    (hc : RowLink G p (P.getVert (a+1)) (P.getVert (c+1)))
    (hd : RowLink G q (P.getVert (b+1)) (P.getVert (d+1))) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ Q.length = P.length + 4 ∧ ∀ u ∈ P.support, u ∈ Q.support := by
  obtain ⟨i,j,k,l,ij,jk,kl,sub,pat⟩ :=
    st_arrange_cuts a b c d distinct good (MatchTwo a b c d) (MatchTwo a c b d)
      (fun {_ _} h => h.symm) (fun {_ _} h => h.symm)
      (Or.inl (Or.inl ⟨rfl,rfl⟩)) (Or.inr (Or.inl ⟨rfl,rfl⟩))
      (Or.inl (Or.inl ⟨rfl,rfl⟩)) (Or.inr (Or.inl ⟨rfl,rfl⟩))
  obtain ⟨A,B,C,D,E,eq,sa,sb,sc,sd,se⟩ :=
    st_five_segments P i j k l ij jk kl (bound l (sub _ (by simp)))
  have h := arrangePieces A B C D E
  dsimp only at h
  rw [← eq] at h
  rcases pat with ⟨h₁,h₂,⟨h₃,h₄⟩|⟨h₃,h₄⟩⟩ | ⟨h₃,h₄,⟨h₁,h₂⟩|⟨h₁,h₂⟩⟩
  · obtain ⟨u,w,m,pa,pc⟩ := takeTwo (f := P.getVert) h₁ h₂ (by omega) (by omega) ha hb
    obtain ⟨v,z,n,pb,pd⟩ := takeTwo (f := fun j => P.getVert (j+1)) h₃ h₄
      (by omega) (by omega) hc hd
    have ok := four_ok nd off m n
    exact st_four_links P hp sa sc.flip sb sd.flip se pa pb.rev pc pd h.1 ok.1 ok.2
  · obtain ⟨u,w,m,pa,pc⟩ := takeTwo (f := P.getVert) h₁ h₂ (by omega) (by omega) ha hb
    obtain ⟨z,v,n,pd,pb⟩ := takeTwo (f := fun j => P.getVert (j+1)) h₃ h₄
      (by omega) (by omega) hc hd
    have nn : (v = p ∧ z = q) ∨ (v = q ∧ z = p) := by tauto
    have ok := four_ok nd off m nn
    exact st_four_links P hp sa sc.flip sd sb.flip se pa pb pc.rev pd h.2.1 ok.1 ok.2
  · obtain ⟨u,w,m,pa,pc⟩ := takeTwo (f := P.getVert) h₁ h₂ (by omega) (by omega) ha hb
    obtain ⟨v,z,n,pb,pd⟩ := takeTwo (f := fun j => P.getVert (j+1)) h₃ h₄
      (by omega) (by omega) hc hd
    have ok := four_ok nd off m n
    exact st_four_links P hp sa sb.flip sd sc.flip se pa pb pc.rev pd h.2.2.1 ok.1 ok.2
  · obtain ⟨u,w,m,pa,pc⟩ := takeTwo (f := P.getVert) h₁ h₂ (by omega) (by omega) ha hb
    obtain ⟨v,z,n,pb,pd⟩ := takeTwo (f := fun j => P.getVert (j+1)) h₃ h₄
      (by omega) (by omega) hc hd
    have ok := four_ok nd off m n
    exact st_four_links P hp sa sd.flip sb sc.flip se pa pb.rev pc pd h.2.2.2 ok.1 ok.2
