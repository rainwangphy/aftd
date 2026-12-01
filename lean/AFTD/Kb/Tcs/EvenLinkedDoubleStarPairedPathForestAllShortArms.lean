import AFTD.Prelude
import AFTD.Kb.Tcs.G

/-!
# even_linked_double_star_paired_path_forest_all_short_arms

Topic: combinatorics   Node: 743172a56220

Provenance: helper lemma. Structural reductions for OP-1853 from https://arxiv.org/abs/2611.19632, particularly its polarized pair and shorter-tree construction. The diagonal even-cycle input, where assumed, is the upper bound in https://doi.org/10.1016/0012-365X(74)90151-4.

Let 3≤m≤n<p. Among an exterior set W all but at most p−1 vertices are designated pure. Suppose there are at least p+m−1 rows and p−1 disjoint pairs outside the rows, each row adjacent to a vertex in every pair. If two pure vertices are adjacent, there are at most three vertex-disjoint simple paths in W with pure endpoints and a total of 2(p−n)−1 edges.
-/

open SimpleGraph Classical Fin.NatCast
open scoped BigOperators
private theorem ds1321_paired_path_forest_all_short_arms_avoid_pairs {V : Type*} [DecidableEq V] {k : ℕ} (Y : Fin k × Bool ↪ V)
    (S : Finset V) : ∃ J : Finset (Fin k), k ≤ J.card+S.card ∧ ∀ i ∈ J, ∀ b, Y (i,b) ∉ S := by
  classical
  let J := Finset.univ.filter (fun i => ∀ b, Y (i,b) ∉ S)
  have bad (i : ↥(Jᶜ)) : ∃ b, Y (i.val,b) ∈ S := by
    by_contra! hh
    exact (Finset.mem_compl.mp i.property) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
  choose b hb using bad
  let f : ↥(Jᶜ) ↪ ↥S := ⟨fun i => ⟨_,hb i⟩,by
    intro i j he; exact Subtype.ext (congrArg Prod.fst (Y.injective (congrArg Subtype.val he)))⟩
  have h := Fintype.card_le_of_embedding f
  simp only [Fintype.card_coe] at h
  have hu := Finset.card_compl_add_card J
  simp only [Fintype.card_fin] at hu
  exact ⟨J,by omega,fun i hi => (Finset.mem_filter.mp hi).2⟩

private theorem ds1321_paired_path_forest_all_short_arms_embed_fin {V : Type*} (S : Finset V) (k : ℕ) (h : k ≤ S.card) :
    ∃ f : Fin k ↪ V, ∀ i, f i ∈ S := by
  classical
  have he : Nonempty (Fin k ↪ ↥S) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  obtain ⟨e⟩ := he
  exact ⟨e.trans (Function.Embedding.subtype _),fun i => (e i).property⟩

private def ds1321_paired_path_forest_all_short_arms_row_ends {V : Type*} (G : SimpleGraph V) (R : Set V) (P : List V) : Prop :=
  P.IsChain G.Adj ∧ ∃ u ∈ R, ∃ v ∈ R, P.head?=some u ∧ P.getLast?=some v

private theorem ds1321_paired_path_forest_all_short_arms_extend_both {V : Type*} {G : SimpleGraph V} (S H : Set V)
    (P : List V) (hp : ds1321_paired_path_forest_all_short_arms_row_ends G S P) (u v a b : V)
    (hu : P.head?=some u) (hv : P.getLast?=some v) (ha : a∈H) (hb : b∈H)
    (hau : G.Adj a u) (hvb : G.Adj v b) : ds1321_paired_path_forest_all_short_arms_row_ends G H (a::(P++[b])) := by
  have hne : P ≠ [] := by rintro rfl; simp at hu
  have hPB : (P++[b]).IsChain G.Adj := hp.1.append (by simp) (by simpa [hv] using hvb)
  refine ⟨hPB.cons (by simpa [List.head?_append_of_ne_nil _ hne,hu] using hau),a,ha,b,hb,rfl,?_⟩
  change ((a::P)++[b]).getLast?=some b
  rw [List.getLast?_append_of_ne_nil _ (by simp)]; rfl

private theorem ds1321_paired_path_forest_all_short_arms_extend_one {V : Type*} {G : SimpleGraph V} (H : Set V) (P : List V)
    (hp : ds1321_paired_path_forest_all_short_arms_row_ends G H P) (a u : V) (hu : P.head?=some u) (ha : a∈H) (hau : G.Adj a u) :
    ds1321_paired_path_forest_all_short_arms_row_ends G H (a::P) := by
  obtain ⟨hc,x,hx,y,hy,h0,h1⟩ := hp
  have hne : P ≠ [] := by rintro rfl; simp at hu
  refine ⟨hc.cons (by simpa [hu] using hau),a,ha,y,hy,rfl,?_⟩
  change ([a]++P).getLast?=some y
  rw [List.getLast?_append_of_ne_nil _ hne,h1]

private theorem ds1321_paired_path_forest_all_short_arms_joined_output {V : Type*} [DecidableEq V] (G : SimpleGraph V) (H W : Finset V)
    (e : ℕ) (F : List (List V)) (hs : F.length ≤ 3) (hn : F.flatten.Nodup)
    (hl : F.flatten.length=e+F.length) (hp : ∀ P∈F, ds1321_paired_path_forest_all_short_arms_row_ends G (H : Set V) P)
    (hw : ∀ v∈F.flatten, v∈W) :
    ∃ F : List (List V), F.length ≤ 3 ∧ F.flatten.Nodup ∧ F.flatten.length=e+F.length ∧
      (∀ P ∈ F, P.IsChain G.Adj ∧ ∃ x ∈ H, ∃ y ∈ H, P.head?=some x ∧ P.getLast?=some y) ∧
      ∀ v ∈ F.flatten, v ∈ W := ⟨F,hs,hn,hl,hp,hw⟩

private theorem ds1321_paired_path_forest_all_short_arms_new_edges {V : Type*} [DecidableEq V] (P Q : List V) (S : Finset V)
    (hpq : (P++Q).Nodup) (out : ∀ v∈P++Q, v∉S) (a b c d e f : V)
    (hab : [a,b,c,d,e,f].Nodup) (hs : ∀ v∈[a,b,c,d,e,f], v∈S) :
    ((a::(P++[b]))++(c::(Q++[d]))++[e,f]).Nodup := by
  have h := List.nodup_append'.mp hpq
  have hn (v) (hv : v ∈ [a,b,c,d,e,f]) : v∉P ∧ v∉Q :=
    ⟨fun hh => out v (List.mem_append_left _ hh) (hs _ hv),fun hh => out v (List.mem_append_right _ hh) (hs _ hv)⟩
  have na := hn a (by simp); have nb := hn b (by simp); have nc := hn c (by simp)
  have nd := hn d (by simp); have ne := hn e (by simp); have nf := hn f (by simp)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hab
  simp only [List.cons_append,List.nodup_cons,List.nodup_append',List.disjoint_left,List.mem_cons,
    List.not_mem_nil,List.mem_append,List.nodup_nil,List.nil_append,List.singleton_append] at *
  grind [List.disjoint_left]

private theorem ds1321_paired_path_forest_all_short_arms_merge_rows {V : Type*} {G : SimpleGraph V} {R : Set V} (P Q : List V)
    (hp : ds1321_paired_path_forest_all_short_arms_row_ends G R P) (hq : ds1321_paired_path_forest_all_short_arms_row_ends G R Q) (x y z : V)
    (hx : P.head?=some x) (hy : Q.head?=some y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    ds1321_paired_path_forest_all_short_arms_row_ends G R (P.reverse ++ z::Q) := by
  obtain ⟨hP,u,hu,v,hv,h0,h1⟩ := hp
  obtain ⟨hQ,w,hw,a,ha,h2,h3⟩ := hq
  have hpne : P ≠ [] := by intro he; simp [he] at hx
  have hqne : Q ≠ [] := by intro he; simp [he] at hy
  have rev : P.reverse.IsChain G.Adj := List.isChain_reverse.mpr (hP.imp (fun _ _ h => h.symm))
  have hzQ : (z::Q).IsChain G.Adj := List.isChain_cons.mpr ⟨by simpa [hy] using hyz.symm,hQ⟩
  refine ⟨rev.append hzQ (by simpa [List.getLast?_reverse,hx] using hxz),v,hv,a,ha,?_,?_⟩
  · rw [List.head?_append_of_ne_nil _ (by simpa using hpne),List.head?_reverse,h1]
  · rw [List.getLast?_append_cons]
    have he : z::Q=[z]++Q := rfl
    rw [he,List.getLast?_append_of_ne_nil _ hqne,h3]

private theorem ds1321_paired_path_forest_all_short_arms_single_row {V : Type*} {G : SimpleGraph V} {R : Set V} {v : V} (h : v ∈ R) :
    ds1321_paired_path_forest_all_short_arms_row_ends G R [v] := ⟨by simp,v,h,v,h,rfl,rfl⟩

private theorem ds1321_paired_path_forest_all_short_arms_three_bits {V : Type*} {G : SimpleGraph V} (a b c : V) (f : Bool → V)
    (ha : ∃ i, G.Adj a (f i)) (hb : ∃ i, G.Adj b (f i)) (hc : ∃ i, G.Adj c (f i)) :
    (∃ i, G.Adj a (f i) ∧ G.Adj b (f i)) ∨
    (∃ i, G.Adj a (f i) ∧ G.Adj c (f i)) ∨ ∃ i, G.Adj b (f i) ∧ G.Adj c (f i) := by
  obtain ⟨i,hi⟩ := ha; obtain ⟨j,hj⟩ := hb; obtain ⟨k,hk⟩ := hc
  by_cases h : i=j
  · subst j; exact Or.inl ⟨i,hi,hj⟩
  by_cases h' : i=k
  · subst k; exact Or.inr (Or.inl ⟨i,hi,hk⟩)
  have he : j=k := by cases i <;> cases j <;> cases k <;> simp_all
  subst k; exact Or.inr (Or.inr ⟨j,hj,hk⟩)

private theorem ds1321_paired_path_forest_all_short_arms_even_linked_double_star_paired_path_join {V : Type*} (G : SimpleGraph V) (s : ℕ)
    (X : Fin (s+2) ↪ V) (Y : Fin s × Bool ↪ V) (dis : ∀ i j, X i ≠ Y j)
    (hit : ∀ i j, ∃ b, G.Adj (X i) (Y (j,b))) :
    ∃ P Q : List V, (P++Q).Nodup ∧ P.length+Q.length=2*s+2 ∧
      (∀ L ∈ [P,Q], L.IsChain G.Adj ∧ ∃ i j, L.head?=some (X i) ∧ L.getLast?=some (X j)) ∧
      (∀ v ∈ P++Q, v∈Set.range X ∨ v∈Set.range Y) ∧ (∀ i, X i ∈ P++Q) := by
  classical
  induction s with
  | zero =>
    refine ⟨[X 0],[X 1],?_,rfl,?_,?_,?_⟩
    · simp [show X 0 ≠ X 1 by intro h; exact (by decide : (0:Fin 2)≠1) (X.injective h)]
    · intro L h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      · exact ⟨by simp,0,0,rfl,rfl⟩
      · exact ⟨by simp,1,1,rfl,rfl⟩
    · intro v hv; simp at hv; rcases hv with rfl|rfl <;> exact Or.inl ⟨_,rfl⟩
    · intro i; fin_cases i <;> simp
  | succ s ih =>
    let X0 : Fin (s+2) ↪ V := ⟨fun i => X i.castSucc,fun _ _ h => Fin.castSucc_injective _ (X.injective h)⟩
    let Y0 : Fin s × Bool ↪ V := ⟨fun j => Y (j.1.castSucc,j.2),by
      intro i j h; obtain ⟨h1,h2⟩ := Prod.mk.inj (Y.injective h)
      exact Prod.ext (Fin.castSucc_injective _ h1) h2⟩
    obtain ⟨P,Q,hpq,hlen,hends,hpool,hrows⟩ := ih X0 Y0
      (fun i j => dis i.castSucc (j.1.castSucc,j.2)) (fun i j => hit i.castSucc j.castSucc)
    let R := Set.range X
    let a := X (Fin.last (s+2))
    let f (b) := Y (Fin.last s,b)
    have ha : a ∈ R := ⟨_,rfl⟩
    have hP := hends P (by simp)
    have hQ := hends Q (by simp)
    obtain ⟨i,j,hi,hj⟩ := hP.2
    obtain ⟨k,l,hk,hl⟩ := hQ.2
    have eP : ds1321_paired_path_forest_all_short_arms_row_ends G R P := ⟨hP.1,_,⟨i.castSucc,rfl⟩,_,⟨j.castSucc,rfl⟩,hi,hj⟩
    have eQ : ds1321_paired_path_forest_all_short_arms_row_ends G R Q := ⟨hQ.1,_,⟨k.castSucc,rfl⟩,_,⟨l.castSucc,rfl⟩,hk,hl⟩
    have inOld (v) (hv : v ∈ P++Q) : v∈R ∨ v∈Set.range Y := by
      rcases hpool v hv with ⟨i,rfl⟩|⟨b,rfl⟩
      · exact Or.inl ⟨i.castSucc,rfl⟩
      · exact Or.inr ⟨(b.1.castSucc,b.2),rfl⟩
    have newa : a ∉ P++Q := by
      intro h; rcases hpool a h with ⟨i,he⟩|⟨b,he⟩
      · exact Fin.castSucc_ne_last i (X.injective he)
      · exact dis _ _ he.symm
    have newf (b) : f b ∉ P++Q := by
      intro h; rcases hpool _ h with ⟨i,he⟩|⟨z,he⟩
      · exact dis _ _ he
      · exact Fin.castSucc_ne_last z.1 (congrArg Prod.fst (Y.injective he))
    have af (b) : a≠f b := dis _ _
    have place (P' Q' : List V) (b : Bool) (hd : (P'++Q').Nodup) (len : P'.length+Q'.length=2*(s+1)+2)
        (e1 : ds1321_paired_path_forest_all_short_arms_row_ends G R P') (e2 : ds1321_paired_path_forest_all_short_arms_row_ends G R Q')
        (mem : ∀ v, v ∈ P'++Q' ↔ v=a ∨ v=f b ∨ v ∈ P++Q) :
        ∃ P Q : List V, (P++Q).Nodup ∧ P.length+Q.length=2*(s+1)+2 ∧
          (∀ L ∈ [P,Q], L.IsChain G.Adj ∧ ∃ i j, L.head?=some (X i) ∧ L.getLast?=some (X j)) ∧
          (∀ v ∈ P++Q, v∈Set.range X ∨ v∈Set.range Y) ∧ (∀ i, X i ∈ P++Q) := by
      refine ⟨P',Q',hd,len,?_,?_,?_⟩
      · intro L h
        have e : ds1321_paired_path_forest_all_short_arms_row_ends G R L := by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl <;> assumption
        obtain ⟨h,v,⟨i,rfl⟩,w,⟨j,rfl⟩,hx,hy⟩ := e
        exact ⟨h,i,j,hx,hy⟩
      · intro v hv
        rcases (mem v).mp hv with rfl|rfl|h
        · exact Or.inl ha
        · exact Or.inr ⟨_,rfl⟩
        · exact inOld _ h
      · intro i
        apply (mem _).mpr
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (hrows j))
    have trivP := (List.nodup_append'.mp hpq)
    have trivQ := (List.nodup_append_comm.mp hpq)
    have prepend (b) (T : List V) (et : ds1321_paired_path_forest_all_short_arms_row_ends G R T) (x) (hx : T.head?=some x)
        (ea : G.Adj a (f b)) (ex : G.Adj x (f b)) : ds1321_paired_path_forest_all_short_arms_row_ends G R (a::f b::T) := by
      simpa only [List.reverse_singleton,List.singleton_append] using
        ds1321_paired_path_forest_all_short_arms_merge_rows [a] T (ds1321_paired_path_forest_all_short_arms_single_row ha) et a x (f b) rfl hx ea ex
    rcases ds1321_paired_path_forest_all_short_arms_three_bits a (X0 i) (X0 k) f (hit _ _) (hit _ _) (hit _ _) with
      ⟨b,ea,ei⟩|⟨b,ea,ek⟩|⟨b,ei,ek⟩
    · apply place (a::f b::P) Q b
      · simpa only [List.cons_append,List.nodup_cons,List.mem_cons,not_or] using
          And.intro (And.intro (af b) newa) (And.intro (newf b) hpq)
      · simp; omega
      · exact prepend b P eP _ hi ea ei
      · exact eQ
      · intro v; simp
    · apply place (a::f b::Q) P b
      · have ha' : a ∉ Q++P := by simpa only [List.mem_append,or_comm] using newa
        have hf' : f b ∉ Q++P := by simpa only [List.mem_append,or_comm] using newf b
        simpa only [List.cons_append,List.nodup_cons,List.mem_cons,not_or] using
          And.intro (And.intro (af b) ha') (And.intro hf' trivQ)
      · simp; omega
      · exact prepend b Q eQ _ hk ea ek
      · exact eP
      · intro v; simp only [List.mem_append,List.mem_cons]; tauto
    · apply place (P.reverse ++ f b::Q) [a] b
      · have hPQ : (P.reverse++Q).Nodup := by
          rw [List.nodup_append']; refine ⟨by simpa using trivP.1,trivP.2.1,?_⟩
          exact List.disjoint_left.mpr (fun x hx hq => List.disjoint_left.mp trivP.2.2 (List.mem_reverse.mp hx) hq)
        have hnew : f b ∉ P.reverse++Q := by simpa only [List.mem_append,List.mem_reverse] using newf b
        have hjoin : (P.reverse++f b::Q).Nodup := List.nodup_middle.mpr (List.nodup_cons.mpr ⟨hnew,hPQ⟩)
        rw [List.nodup_append']; refine ⟨hjoin,by simp,List.disjoint_left.mpr ?_⟩
        intro x hx ha'
        simp only [List.mem_singleton] at ha'; subst x
        simp only [List.mem_append,List.mem_reverse,List.mem_cons] at hx
        rcases hx with h|h|h
        · exact newa (List.mem_append_left _ h)
        · exact af b h
        · exact newa (List.mem_append_right _ h)
      · simp; omega
      · exact ds1321_paired_path_forest_all_short_arms_merge_rows P Q eP eQ _ _ _ hi hk ei ek
      · exact ds1321_paired_path_forest_all_short_arms_single_row ha
      · intro v; simp only [List.mem_append,List.mem_reverse,List.mem_singleton,List.mem_cons]; tauto

private theorem ds1321_paired_path_forest_all_short_arms_pair_pool {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k s : ℕ)
    (X : Finset V) (J : Finset (Fin k)) (Y : Fin k × Bool ↪ V)
    (hx : s+2 ≤ X.card) (hj : s ≤ J.card) (hdis : ∀ i, Y i ∉ X)
    (hit : ∀ x ∈ X, ∀ i, ∃ b, G.Adj x (Y (i,b))) :
    ∃ P Q : List V, (P++Q).Nodup ∧ P.length+Q.length=2*s+2 ∧
      ds1321_paired_path_forest_all_short_arms_row_ends G (X : Set V) P ∧ ds1321_paired_path_forest_all_short_arms_row_ends G (X : Set V) Q ∧
      ∀ v ∈ P++Q, v ∈ X ∨ ∃ i ∈ J, ∃ b, v=Y (i,b) := by
  classical
  obtain ⟨f,hf⟩ := ds1321_paired_path_forest_all_short_arms_embed_fin X (s+2) hx
  obtain ⟨g,hg⟩ := ds1321_paired_path_forest_all_short_arms_embed_fin J s hj
  let e : Fin s × Bool ↪ V := ⟨fun a => Y (g a.1,a.2),by
    intro a b h; have he := Prod.mk.inj (Y.injective h); exact Prod.ext (g.injective he.1) he.2⟩
  obtain ⟨P,Q,hpq,hl,hends,hpool,_⟩ := ds1321_paired_path_forest_all_short_arms_even_linked_double_star_paired_path_join G s f e
    (fun i j he => hdis _ (he ▸ hf i)) (fun i j => hit _ (hf i) (g j))
  have ends (T) (hT : T ∈ [P,Q]) : ds1321_paired_path_forest_all_short_arms_row_ends G (X : Set V) T := by
    obtain ⟨hc,i,j,hi,hj⟩ := hends T hT; exact ⟨hc,_,hf i,_,hf j,hi,hj⟩
  refine ⟨P,Q,hpq,hl,ends P (by simp),ends Q (by simp),?_⟩
  intro v hv; rcases hpool v hv with ⟨i,rfl⟩|⟨a,rfl⟩
  · exact Or.inl (hf i)
  · exact Or.inr ⟨_,hg _,_,rfl⟩

private theorem ds1321_paired_path_forest_all_short_arms_row_mono {V : Type*} {G : SimpleGraph V} {R S : Set V} {P : List V}
    (hs : R ⊆ S) (hp : ds1321_paired_path_forest_all_short_arms_row_ends G R P) : ds1321_paired_path_forest_all_short_arms_row_ends G S P := by
  obtain ⟨h,u,hu,v,hv,h1,h2⟩ := hp
  exact ⟨h,u,hs hu,v,hs hv,h1,h2⟩

theorem even_linked_double_star_paired_path_forest_all_short_arms {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (p n m : ℕ) (hm : 3 ≤ m) (hmn : m ≤ n) (hpn : n < p)
    (W H D : Finset V) (hH : H ⊆ W) (hD : D ⊆ W) (hbad : (W \ H).card ≤ p-1)
    (hd : p+m-1 ≤ D.card) (Y : Fin (p-1) × Bool ↪ V)
    (hY : ∀ i, Y i ∈ W) (hsep : ∀ i, Y i ∉ D)
    (hit : ∀ d ∈ D, ∀ i, ∃ b, G.Adj d (Y (i,b)))
    (hedge : ∃ x ∈ H, ∃ y ∈ H, G.Adj x y) :
    ∃ F : List (List V), F.length ≤ 3 ∧ F.flatten.Nodup ∧
      F.flatten.length=2*(p-n)-1+F.length ∧
      (∀ P ∈ F, P.IsChain G.Adj ∧ ∃ x ∈ H, ∃ y ∈ H, P.head?=some x ∧ P.getLast?=some y) ∧
      ∀ v ∈ F.flatten, v ∈ W := by
  classical
  let k := p-1
  let t := p-n
  by_cases hone : t=1
  · obtain ⟨a,ha,b,hb,e⟩ := hedge
    apply ds1321_paired_path_forest_all_short_arms_joined_output G H W _ [[a,b]] (by simp)
    · simp [e.ne]
    · change _ = 2*t-1+_
      simp [hone]
    · intro P h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨by simpa using e,a,ha,b,hb,rfl,rfl⟩
    · intro v hv
      simp at hv
      rcases hv with rfl|rfl <;> exact hH (by assumption)
  have ht : 2 ≤ t := by dsimp [t] at *; omega
  let Jbad := (W \ H) \ D
  obtain ⟨I,hIc,hI'⟩ := ds1321_paired_path_forest_all_short_arms_avoid_pairs Y Jbad
  have hI i (hi : i∈I) b : Y (i,b)∈H := by
    by_contra hh; exact hI' i hi b (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hY _,hh⟩,hsep _⟩)
  have hb : (D \ H).card ≤ I.card := by
    have sub : D \ H ⊆ (W \ H)∩D := fun v hv => by
      obtain ⟨hd,hh⟩ := Finset.mem_sdiff.mp hv
      exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hD hd,hh⟩,hd⟩
    have h := Finset.card_le_card sub; have h2 := Finset.card_sdiff_add_card_inter (W \ H) D
    dsimp [Jbad] at hIc; omega
  have dh := Finset.card_sdiff_add_card_inter D H
  have outD (S : Finset V) (hs : S⊆D) (i) : Y i ∉ S := fun h => hsep i (hs h)
  by_cases few : (D \ H).card ≤ 4
  · by_cases good : I.Nonempty
    · obtain ⟨i,hi⟩ := good
      let S := D∩H
      let J := (Finset.univ : Finset (Fin (p-1))).erase i
      have hJ : J.card=k-1 := by simp [J,k]
      obtain ⟨P,Q,hpq,hlen,hP,hQ,hpool⟩ := ds1321_paired_path_forest_all_short_arms_pair_pool G k (t-1) S J Y
        (by dsimp [S,t]; omega) (by dsimp [k,t] at *; omega) (outD S Finset.inter_subset_left)
        (fun x hx => hit x (Finset.mem_inter.mp hx).1)
      obtain ⟨x,hx,y,hy,hx0,hyl⟩ := hP.2
      obtain ⟨b,hadj⟩ := hit x (Finset.mem_inter.mp hx).1 i
      let a := Y (i,b)
      have ha := hI i hi b
      have hn : a ∉ P++Q := by
        intro h; rcases hpool _ h with h|⟨j,hj,c,he⟩
        · exact hsep _ (Finset.mem_inter.mp h).1
        · exact (Finset.mem_erase.mp hj).1 (congrArg Prod.fst (Y.injective he)).symm
      have hpH := ds1321_paired_path_forest_all_short_arms_row_mono (G:=G) (R := (S : Set V)) (S := (H : Set V))
        (fun _ h => (Finset.mem_inter.mp h).2) hP
      have hqH := ds1321_paired_path_forest_all_short_arms_row_mono (G:=G) (R := (S : Set V)) (S := (H : Set V))
        (fun _ h => (Finset.mem_inter.mp h).2) hQ
      apply ds1321_paired_path_forest_all_short_arms_joined_output G H W _ [a::P,Q] (by simp)
      · simpa using List.nodup_cons.mpr ⟨hn,hpq⟩
      · simp; omega
      · intro L h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl
        · exact ds1321_paired_path_forest_all_short_arms_extend_one _ P hpH a x hx0 ha hadj.symm
        · exact hqH
      · intro v hv; simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_append,List.mem_cons] at hv
        rcases hv with (rfl|h)|h
        · exact hY _
        all_goals
          have ho : v∈P++Q := by simp [h]
          rcases hpool _ ho with h|⟨j,hj,b,rfl⟩
          · exact hD (Finset.mem_inter.mp h).1
          · exact hY _
    · have hzero : I.card=0 := by simpa [Finset.not_nonempty_iff_eq_empty.mp good]
      have hsub : D ⊆ H := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega))
      obtain ⟨a,ha,b,hb',he⟩ := hedge
      let Z : Finset V := {a,b}
      obtain ⟨J,hJ,hj⟩ := ds1321_paired_path_forest_all_short_arms_avoid_pairs Y Z
      let S := D \ Z
      have hzc : Z.card ≤ 2 := Finset.card_le_two
      have hsc := Finset.le_card_sdiff Z D
      obtain ⟨P,Q,hpq,hlen,hP,hQ,hpool⟩ := ds1321_paired_path_forest_all_short_arms_pair_pool G k (t-1) S J Y (by dsimp [S,t]; omega)
        (by dsimp [k,t] at *; omega) (outD S Finset.sdiff_subset) (fun x hx => hit x (Finset.mem_sdiff.mp hx).1)
      have orig v (hv : v∈P++Q) : v∈W ∧ v∉Z := by
        rcases hpool _ hv with h|⟨i,hi,b,rfl⟩
        · exact ⟨hD (Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2⟩
        · exact ⟨hY _,hj i hi b⟩
      have hpH := ds1321_paired_path_forest_all_short_arms_row_mono (G:=G) (R := (S : Set V)) (S := (H : Set V))
        (fun _ h => hsub (Finset.mem_sdiff.mp h).1) hP
      have hqH := ds1321_paired_path_forest_all_short_arms_row_mono (G:=G) (R := (S : Set V)) (S := (H : Set V))
        (fun _ h => hsub (Finset.mem_sdiff.mp h).1) hQ
      apply ds1321_paired_path_forest_all_short_arms_joined_output G H W _ [P,Q,[a,b]] (by simp)
      · simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,←List.append_assoc] using
          hpq.append (show [a,b].Nodup by simp [he.ne]) (List.disjoint_left.mpr (fun x hx h => (orig _ hx).2 (by simpa [Z] using h)))
      · simp; omega
      · intro L h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl|rfl
        · exact hpH
        · exact hqH
        · exact ⟨by simpa using he,a,ha,b,hb',rfl,rfl⟩
      · intro v hv
        simp only [List.flatten_cons,List.flatten_nil,List.append_nil,←List.append_assoc,List.mem_append] at hv
        rcases hv with (h|h)|h
        · exact (orig _ (List.mem_append_left _ h)).1
        · exact (orig _ (List.mem_append_right _ h)).1
        · simp at h; rcases h with rfl|rfl <;> exact hH (by assumption)
  · obtain ⟨res,hres⟩ := ds1321_paired_path_forest_all_short_arms_embed_fin I 5 (by omega)
    have hpure : 3 ≤ (D∩H).card := by
      have h := Finset.card_le_card (show D \ H ⊆ W \ H from fun _ hv => Finset.mem_sdiff.mpr ⟨hD (Finset.mem_sdiff.mp hv).1,(Finset.mem_sdiff.mp hv).2⟩)
      omega
    by_cases htwo : t=2
    · obtain ⟨X,hX⟩ := ds1321_paired_path_forest_all_short_arms_embed_fin (D∩H) 3 hpure
      let j (i : Fin 3) : Fin 5 := i.castLE (by decide)
      choose b hadj using fun i : Fin 3 => hit (X i) (Finset.mem_inter.mp (hX i)).1 (res (j i))
      let B (i : Fin 3) := Y (res (j i),b i)
      have hBi : Function.Injective B := fun a b he => Fin.ext
        (congrArg (fun z : Fin 5 => z.val) (res.injective (congrArg Prod.fst (Y.injective he))))
      have hBH i : B i ∈ H := hI _ (hres (j i)) _
      have hxH i : X i ∈ H := (Finset.mem_inter.mp (hX i)).2
      have cross (i l : Fin 3) : X i ≠ B l := fun he => hsep _ (he ▸ (Finset.mem_inter.mp (hX i)).1)
      have cross' (i l : Fin 3) : B l ≠ X i := (cross i l).symm
      let edge (i : Fin 3) := [X i,B i]
      have ends (i : Fin 3) : ds1321_paired_path_forest_all_short_arms_row_ends G (H : Set V) (edge i) :=
        ⟨by simpa [edge,B] using hadj i,X i,hxH i,B i,hBH i,rfl,rfl⟩
      apply ds1321_paired_path_forest_all_short_arms_joined_output G H W _ [edge 0,edge 1,edge 2] (by simp)
      · simp [edge,cross,cross',X.injective.eq_iff,hBi.eq_iff]
      · change _ = 2*t-1+_
        simp [edge,htwo]
      · intro P h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl|rfl <;> exact ends _
      · intro v hv
        simp only [edge,List.flatten_cons,List.flatten_nil,List.append_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hv
        rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> apply hH <;> first | exact hxH _ | exact hBH _
    have ht3 : 3 ≤ t := by omega
    obtain ⟨d,hdH⟩ := Finset.card_pos.mp (show 0 < (D∩H).card by omega)
    obtain ⟨hdD,hdH⟩ := Finset.mem_inter.mp hdH
    let S := D.erase d
    let I0 := Finset.univ.map res
    let J := (Finset.univ : Finset (Fin (p-1))) \ I0
    have hI0 : I0.card=5 := by simp [I0]
    have hJ : J.card=k-5 := by simp [J,k,hI0,Finset.card_sdiff_of_subset (Finset.subset_univ I0)]
    have hs : S.card=D.card-1 := Finset.card_erase_of_mem hdD
    have hsD : S ⊆ D := Finset.erase_subset ..
    obtain ⟨P,Q,hpq,hlen,hP,hQ,hpool⟩ := ds1321_paired_path_forest_all_short_arms_pair_pool G k (t-3) S J Y
      (by dsimp only [t] at *; omega) (by dsimp only [t,k] at *; omega) (outD S hsD)
      (fun x hx => hit x (hsD hx))
    obtain ⟨x,hx,y,hy,hx0,hyl⟩ := hP.2
    obtain ⟨z,hz,w,hw,hz0,hwl⟩ := hQ.2
    let endp : Fin 5 → V := ![x,y,z,w,d]
    have heD (i) : endp i∈D := by fin_cases i <;> first | exact hsD hx | exact hsD hy | exact hsD hz | exact hsD hw | exact hdD
    choose col hadj using fun i => hit (endp i) (heD i) (res i)
    let B (i) := Y (res i,col i)
    have eB : Function.Injective B := fun i j he => res.injective (congrArg Prod.fst (Y.injective he))
    have hBH (i) : B i∈H := hI _ (hres i) _
    have hBd (i) : B i≠d := fun he => hsep _ (he ▸ hdD)
    let K := insert d (Finset.univ.image B)
    have hK : K⊆H := by
      intro v hv; rcases Finset.mem_insert.mp hv with rfl|h
      · exact hdH
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h; exact hBH i
    have hout v (hv : v∈P++Q) : v∈W ∧ v∉K := by
      rcases hpool _ hv with h|⟨i,hi,b,rfl⟩
      · refine ⟨hD (hsD h),fun hb => ?_⟩
        rcases Finset.mem_insert.mp hb with he|hb
        · exact (Finset.mem_erase.mp h).1 he
        · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb; exact hsep _ (hsD h)
      · refine ⟨hY _,fun hb => ?_⟩
        rcases Finset.mem_insert.mp hb with he|hb
        · exact hsep _ (he ▸ hdD)
        · obtain ⟨j,_,he⟩ := Finset.mem_image.mp hb
          have eq : res j=i := congrArg Prod.fst (Y.injective he)
          exact (Finset.mem_sdiff.mp hi).2 (eq ▸ Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    let P' := B 0::(P++[B 1])
    let Q' := B 2::(Q++[B 3])
    let T := [d,B 4]
    have hp' : ds1321_paired_path_forest_all_short_arms_row_ends G (H : Set V) P' := ds1321_paired_path_forest_all_short_arms_extend_both _ _ P hP x y (B 0) (B 1) hx0 hyl
      (hBH _) (hBH _) (hadj 0).symm (hadj 1)
    have hq' : ds1321_paired_path_forest_all_short_arms_row_ends G (H : Set V) Q' := ds1321_paired_path_forest_all_short_arms_extend_both _ _ Q hQ z w (B 2) (B 3) hz0 hwl
      (hBH _) (hBH _) (hadj 2).symm (hadj 3)
    have ht' : ds1321_paired_path_forest_all_short_arms_row_ends G (H : Set V) T := ⟨by have hh : G.Adj d (B 4) := hadj 4; simpa [T] using hh,d,hdH,B 4,hBH _,rfl,rfl⟩
    apply ds1321_paired_path_forest_all_short_arms_joined_output G H W _ [P',Q',T] (by simp)
    · simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
      change ((B 0::(P++[B 1]))++((B 2::(Q++[B 3]))++[d,B 4])).Nodup
      rw [←List.append_assoc]
      apply ds1321_paired_path_forest_all_short_arms_new_edges P Q K hpq (fun v hv => (hout v hv).2)
      · simp [eB.eq_iff,hBd,Ne.symm (hBd 4)]
      · intro v hv; simp [K] at hv ⊢; rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact Or.inl rfl | exact Or.inr ⟨_,rfl⟩
    · simp [P',Q',T]; omega
    · intro L h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl <;> assumption
    · intro v hv
      simp only [List.flatten_cons,List.flatten_nil,List.append_nil,P',Q',T,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hv
      have hPW (u) (hu : u∈P) := (hout u (List.mem_append_left _ hu)).1
      have hQW (u) (hu : u∈Q) := (hout u (List.mem_append_right _ hu)).1
      grind
