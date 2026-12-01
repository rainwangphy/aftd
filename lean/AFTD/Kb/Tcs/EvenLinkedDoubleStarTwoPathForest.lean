import AFTD.Prelude
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G

/-!
# even_linked_double_star_two_path_forest

Topic: combinatorics   Node: 668982ab4c27

Provenance: helper lemma. Structural argument for OP-1853, https://arxiv.org/abs/2611.19632. The diagonal even-cycle upper bound, when assumed, is established in https://doi.org/10.1016/0012-365X(74)90151-4.

Let 2≤m≤n<p be natural numbers. In a simple graph with decidable vertex equality, let H and D be subsets of a finite vertex set W. Call the members of H pure. Suppose at most p−1 members of W are impure, and D has at least p+m−1 rows. Take p−1 disjoint pairs of distinct vertices in W outside D. Every row has a neighbor in each pair, and H contains an edge. There are at most two vertex-disjoint simple paths in W, all their endpoints pure, with exactly 2(p−n)−1 edges altogether. Singleton paths are allowed.
-/

open SimpleGraph Classical Fin.NatCast
open scoped BigOperators

private def ds1321_late_even_linked_double_star_two_path_forest_0_row_ends {V : Type*} (G : SimpleGraph V) (R : Set V) (P : List V) : Prop :=
  P.IsChain G.Adj ∧ ∃ u ∈ R, ∃ v ∈ R, P.head?=some u ∧ P.getLast?=some v

private def ds1321_late_even_linked_double_star_two_path_forest_1_pair_result {V : Type*} (G : SimpleGraph V) (H W : Finset V) (e : ℕ) : Prop :=
  ∃ F : List (List V), F.length ≤ 2 ∧ F.flatten.Nodup ∧ F.flatten.length=e+F.length ∧
    (∀ P∈F, ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G (H : Set V) P) ∧ ∀ v∈F.flatten, v∈W

private theorem ds1321_late_even_linked_double_star_two_path_forest_2_two_finish {V : Type*} [DecidableEq V] {G : SimpleGraph V} {H W : Finset V}
    {e : ℕ} (P Q L : List V) (p : ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G (H : Set V) P) (q : ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G (H : Set V) Q)
    (perm : (P++Q).Perm L) (nd : L.Nodup) (len : L.length=e+2) (sub : ∀ v∈L, v∈W) :
    ds1321_late_even_linked_double_star_two_path_forest_1_pair_result G H W e := by
  refine ⟨[P,Q],by simp,?_,?_,?_,?_⟩
  · simpa using perm.nodup_iff.mpr nd
  · simpa using perm.length_eq.trans len
  · intro X hx
    rcases (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hx : X=P ∨ X=Q) with rfl|rfl <;> assumption
  · intro v hv; exact sub v (perm.mem_iff.mp (by simpa using hv))

private theorem ds1321_late_even_linked_double_star_two_path_forest_3_merge_rows {V : Type*} {G : SimpleGraph V} {R : Set V} (P Q : List V)
    (hp : ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G R P) (hq : ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G R Q) (x y z : V)
    (hx : P.head?=some x) (hy : Q.head?=some y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G R (P.reverse ++ z::Q) := by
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

private theorem ds1321_late_even_linked_double_star_two_path_forest_4_join_spare {V : Type*} [DecidableEq V] {G : SimpleGraph V} {W H : Finset V} {t : ℕ}
    (P Q : List V) (p : ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G (H:Set V) P) (q : ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G (H:Set V) Q)
    (nd : (P++Q).Nodup) (len : P.length+Q.length+2=2*t)
    (orig : ∀ v∈P++Q, v∈W) (x y c a b : V)
    (px : P.head?=some x) (qy : Q.head?=some y) (xc : G.Adj x c) (yc : G.Adj y c)
    (aH : a∈H) (bH : b∈H) (ab : G.Adj a b) (hH : H⊆W) (cw : c∈W)
    (cn : c∉P++Q) (an : a∉P++Q) (bn : b∉P++Q) (ca : c≠a) (cb : c≠b) :
    ds1321_late_even_linked_double_star_two_path_forest_1_pair_result G H W (2*t-1) := by
  apply ds1321_late_even_linked_double_star_two_path_forest_2_two_finish (P.reverse++c::Q) [a,b] (c::a::b::(P++Q))
  · exact ds1321_late_even_linked_double_star_two_path_forest_3_merge_rows P Q p q x y c px qy xc yc
  · exact ⟨by simpa using ab,a,aH,b,bH,rfl,rfl⟩
  · (apply List.perm_iff_count.mpr; intro v; simp only [List.count_append,List.count_reverse,List.count_cons,List.count_nil,List.cons_append,List.flatten_cons,List.flatten_nil,List.append_nil] <;> omega)
  · simp [cn,an,bn,ca,cb,ab.ne,nd]
  · simp; omega
  · intro v hv; rcases List.mem_cons.mp hv with rfl|hv
    · exact cw
    rcases List.mem_cons.mp hv with rfl|hv
    · exact hH aH
    rcases List.mem_cons.mp hv with rfl|hv
    · exact hH bH
    · exact orig _ hv

private theorem ds1321_late_even_linked_double_star_two_path_forest_5_single_row {V : Type*} {G : SimpleGraph V} {R : Set V} {v : V} (h : v ∈ R) :
    ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G R [v] := ⟨by simp,v,h,v,h,rfl,rfl⟩

private theorem ds1321_late_even_linked_double_star_two_path_forest_6_end_push {V : Type*} {G : SimpleGraph V} {S : Set V}
    (P : List V) (e : ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G S P) (r u z : V) (h : P.head?=some u) (hr : r∈S)
    (a : G.Adj r z) (b : G.Adj u z) : ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G S (r::z::P) := by
  simpa only [List.reverse_singleton,List.singleton_append] using
    ds1321_late_even_linked_double_star_two_path_forest_3_merge_rows [r] P (ds1321_late_even_linked_double_star_two_path_forest_5_single_row hr) e r u z rfl h a b

private theorem ds1321_late_even_linked_double_star_two_path_forest_7_right_extend {V : Type*} {G : SimpleGraph V} {H : Set V} (P : List V)
    (ch : P.IsChain G.Adj) (a b z : V) (ha : P.head?=some a) (hb : P.getLast?=some b)
    (aH : a∈H) (zH : z∈H) (edge : G.Adj b z) : ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G H (P++[z]) := by
  have ne : P≠[] := by rintro rfl; simp at ha
  refine ⟨ch.append (by simp) (by simpa [hb] using edge),a,aH,z,zH,?_,?_⟩
  · rw [List.head?_append_of_ne_nil _ ne,ha]
  · simp

private theorem ds1321_late_even_linked_double_star_two_path_forest_8_three_bits {V : Type*} {G : SimpleGraph V} (a b c : V) (f : Bool → V)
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

private theorem ds1321_late_even_linked_double_star_two_path_forest_9_last_switch {V : Type*} [DecidableEq V] {G : SimpleGraph V} {W H : Finset V} {t : ℕ}
    (P Q : List V) (p : ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G (H:Set V) P) (q : ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G (H:Set V) Q)
    (nd : (P++Q).Nodup) (len : P.length+Q.length+2=2*t) (orig : ∀ v∈P++Q, v∈W)
    (x y w z d a b : V) (px : P.head?=some x) (qy : Q.head?=some y) (pw : P.getLast?=some w)
    (wz : G.Adj w z) (zH : z∈H) (dH : d∈H) (aH : a∈H) (bH : b∈H) (ab : G.Adj a b) (hH : H⊆W)
    (zn : z∉P++Q) (dn : d∉P++Q) (dz : d≠z) (an : a∉P++Q) (bn : b∉P++Q)
    (f : Bool → V) (fx : ∃ j, G.Adj x (f j)) (fy : ∃ j, G.Adj y (f j)) (fd : ∃ j, G.Adj d (f j))
    (fw : ∀ j, f j∈W) (fn : ∀ j, f j∉P++Q) (ff : ∀ j, f j≠a ∧ f j≠b ∧ f j≠d ∧ f j≠z) :
    ds1321_late_even_linked_double_star_two_path_forest_1_pair_result G H W (2*t-1) := by
  have xH : x∈H := by obtain ⟨u,hu,_,_,e,_⟩ := p.2; exact (Option.some.inj (e.symm.trans px)) ▸ hu
  have nz : P≠[] := by rintro rfl; simp at px
  have pz := ds1321_late_even_linked_double_star_two_path_forest_7_right_extend P p.1 x w z px pw xH zH wz
  have ph : (P++[z]).head?=some x := by rw [List.head?_append_of_ne_nil _ nz,px]
  have fresh (j) : (f j::d::z::(P++Q)).Nodup := by simp [nd,zn,dn,dz,fn,(ff j).2.2]
  have sub (j) : ∀ v∈f j::d::z::(P++Q), v∈W := by
    intro v h; simp only [List.mem_cons] at h
    rcases h with rfl|rfl|rfl|h
    · exact fw j
    · exact hH dH
    · exact hH zH
    · exact orig _ h
  rcases ds1321_late_even_linked_double_star_two_path_forest_8_three_bits x y d f fx fy fd with ⟨j,hx,hy⟩|⟨j,hx,hd⟩|⟨j,hy,hd⟩
  · exact ds1321_late_even_linked_double_star_two_path_forest_4_join_spare P Q p q nd len orig x y _ a b px qy hx hy aH bH ab hH (fw j) (fn j) an bn (ff j).1 (ff j).2.1
  · exact ds1321_late_even_linked_double_star_two_path_forest_2_two_finish (d::f j::(P++[z])) Q (f j::d::z::(P++Q))
      (ds1321_late_even_linked_double_star_two_path_forest_6_end_push _ pz d x _ ph dH hd hx) q (by (apply List.perm_iff_count.mpr; intro v; simp only [List.count_append,List.count_reverse,List.count_cons,List.count_nil,List.cons_append,List.flatten_cons,List.flatten_nil,List.append_nil] <;> omega)) (fresh j) (by simp; omega) (sub j)
  · exact ds1321_late_even_linked_double_star_two_path_forest_2_two_finish (P++[z]) (d::f j::Q) (f j::d::z::(P++Q)) pz
      (ds1321_late_even_linked_double_star_two_path_forest_6_end_push _ q d y _ qy dH hd hy) (by (apply List.perm_iff_count.mpr; intro v; simp only [List.count_append,List.count_reverse,List.count_cons,List.count_nil,List.cons_append,List.flatten_cons,List.flatten_nil,List.append_nil] <;> omega)) (fresh j) (by simp; omega) (sub j)

private theorem ds1321_late_even_linked_double_star_two_path_forest_10_pair_fresh {V : Type*} [DecidableEq V] {k : ℕ} (Y : Fin k × Bool ↪ V)
    (S : Finset V) : ∃ J : Finset (Fin k), k ≤ J.card+S.card ∧ ∀ i∈J, ∀ b, Y (i,b)∉S := by
  classical
  let J := Finset.univ.filter (fun i => ∀ b, Y (i,b)∉S)
  have bad (i : ↥(Jᶜ)) : ∃ b, Y (i.val,b)∈S := by
    by_contra! hh; exact (Finset.mem_compl.mp i.property) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
  choose b hb using bad
  let f : ↥(Jᶜ) ↪ ↥S := ⟨fun i => ⟨_,hb i⟩,by
    intro i j he; exact Subtype.ext (congrArg Prod.fst (Y.injective (congrArg Subtype.val he)))⟩
  have h := Fintype.card_le_of_embedding f
  have hu := Finset.card_compl_add_card J
  simp only [Fintype.card_coe,Fintype.card_fin] at h hu
  exact ⟨J,by omega,fun i hi => (Finset.mem_filter.mp hi).2⟩

private theorem ds1321_late_even_linked_double_star_two_path_forest_11_embed_fin {V : Type*} (S : Finset V) (k : ℕ) (h : k ≤ S.card) :
    ∃ f : Fin k ↪ V, ∀ i, f i ∈ S := by
  classical
  have he : Nonempty (Fin k ↪ ↥S) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  obtain ⟨e⟩ := he
  exact ⟨e.trans (Function.Embedding.subtype _),fun i => (e i).property⟩

private theorem ds1321_late_even_linked_double_star_two_path_forest_12_even_linked_double_star_paired_path_join {V : Type*} (G : SimpleGraph V) (s : ℕ)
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
    have eP : ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G R P := ⟨hP.1,_,⟨i.castSucc,rfl⟩,_,⟨j.castSucc,rfl⟩,hi,hj⟩
    have eQ : ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G R Q := ⟨hQ.1,_,⟨k.castSucc,rfl⟩,_,⟨l.castSucc,rfl⟩,hk,hl⟩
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
        (e1 : ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G R P') (e2 : ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G R Q')
        (mem : ∀ v, v ∈ P'++Q' ↔ v=a ∨ v=f b ∨ v ∈ P++Q) :
        ∃ P Q : List V, (P++Q).Nodup ∧ P.length+Q.length=2*(s+1)+2 ∧
          (∀ L ∈ [P,Q], L.IsChain G.Adj ∧ ∃ i j, L.head?=some (X i) ∧ L.getLast?=some (X j)) ∧
          (∀ v ∈ P++Q, v∈Set.range X ∨ v∈Set.range Y) ∧ (∀ i, X i ∈ P++Q) := by
      refine ⟨P',Q',hd,len,?_,?_,?_⟩
      · intro L h
        have e : ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G R L := by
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
    have prepend (b) (T : List V) (et : ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G R T) (x) (hx : T.head?=some x)
        (ea : G.Adj a (f b)) (ex : G.Adj x (f b)) : ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G R (a::f b::T) := by
      simpa only [List.reverse_singleton,List.singleton_append] using
        ds1321_late_even_linked_double_star_two_path_forest_3_merge_rows [a] T (ds1321_late_even_linked_double_star_two_path_forest_5_single_row ha) et a x (f b) rfl hx ea ex
    rcases ds1321_late_even_linked_double_star_two_path_forest_8_three_bits a (X0 i) (X0 k) f (hit _ _) (hit _ _) (hit _ _) with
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
      · exact ds1321_late_even_linked_double_star_two_path_forest_3_merge_rows P Q eP eQ _ _ _ hi hk ei ek
      · exact ds1321_late_even_linked_double_star_two_path_forest_5_single_row ha
      · intro v; simp only [List.mem_append,List.mem_reverse,List.mem_singleton,List.mem_cons]; tauto

private theorem ds1321_late_even_linked_double_star_two_path_forest_13_pair_pool {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k s : ℕ)
    (X : Finset V) (J : Finset (Fin k)) (Y : Fin k × Bool ↪ V)
    (hx : s+2 ≤ X.card) (hj : s ≤ J.card) (hdis : ∀ i, Y i ∉ X)
    (hit : ∀ x ∈ X, ∀ i, ∃ b, G.Adj x (Y (i,b))) :
    ∃ P Q : List V, (P++Q).Nodup ∧ P.length+Q.length=2*s+2 ∧
      ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G (X : Set V) P ∧ ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G (X : Set V) Q ∧
      ∀ v ∈ P++Q, v ∈ X ∨ ∃ i ∈ J, ∃ b, v=Y (i,b) := by
  classical
  obtain ⟨f,hf⟩ := ds1321_late_even_linked_double_star_two_path_forest_11_embed_fin X (s+2) hx
  obtain ⟨g,hg⟩ := ds1321_late_even_linked_double_star_two_path_forest_11_embed_fin J s hj
  let e : Fin s × Bool ↪ V := ⟨fun a => Y (g a.1,a.2),by
    intro a b h; have he := Prod.mk.inj (Y.injective h); exact Prod.ext (g.injective he.1) he.2⟩
  obtain ⟨P,Q,hpq,hl,hends,hpool,_⟩ := ds1321_late_even_linked_double_star_two_path_forest_12_even_linked_double_star_paired_path_join G s f e
    (fun i j he => hdis _ (he ▸ hf i)) (fun i j => hit _ (hf i) (g j))
  have ends (T) (hT : T ∈ [P,Q]) : ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G (X : Set V) T := by
    obtain ⟨hc,i,j,hi,hj⟩ := hends T hT; exact ⟨hc,_,hf i,_,hf j,hi,hj⟩
  refine ⟨P,Q,hpq,hl,ends P (by simp),ends Q (by simp),?_⟩
  intro v hv; rcases hpool v hv with ⟨i,rfl⟩|⟨a,rfl⟩
  · exact Or.inl (hf i)
  · exact Or.inr ⟨_,hg _,_,rfl⟩

private theorem ds1321_late_even_linked_double_star_two_path_forest_14_row_mono {V : Type*} {G : SimpleGraph V} {R S : Set V} {P : List V}
    (hs : R ⊆ S) (hp : ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G R P) : ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G S P := by
  obtain ⟨h,u,hu,v,hv,h1,h2⟩ := hp
  exact ⟨h,u,hs hu,v,hs hv,h1,h2⟩

private theorem ds1321_late_even_linked_double_star_two_path_forest_15_no_pure_pair {V : Type*} [DecidableEq V] {k t : ℕ} (G : SimpleGraph V)
    (W H D : Finset V) (hH : H⊆W) (dH : D⊆H) (hd : k+2≤D.card) (ht : 2≤t) (hk : t+1≤k)
    (Y : Fin k × Bool ↪ V) (inW : ∀ a, Y a∈W) (sep : ∀ a, Y a∉D)
    (hit : ∀ x∈D, ∀ i, ∃ b, G.Adj x (Y (i,b))) (one : ∀ i, ∃ b, Y (i,b)∈H)
    (a b : V) (aH : a∈H) (bH : b∈H) (ab : G.Adj a b) : ds1321_late_even_linked_double_star_two_path_forest_1_pair_result G H W (2*t-1) := by
  classical
  let Z : Finset V := {a,b}
  have zc : Z.card≤2 := Finset.card_le_two
  obtain ⟨J,jc,jOut⟩ := ds1321_late_even_linked_double_star_two_path_forest_10_pair_fresh Y Z
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<J.card by omega)
  have cardI := Finset.card_erase_of_mem hi
  obtain ⟨K,hK,kc⟩ := Finset.exists_subset_card_eq (s:=J.erase i) (n:=t-2) (by omega)
  have iK : i∉K := fun h => (Finset.mem_erase.mp (hK h)).1 rfl
  have jc' := Finset.card_compl_add_card (insert i K)
  simp only [Fintype.card_fin,Finset.card_insert_of_notMem iK,kc] at jc'
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0<((insert i K)ᶜ).card by omega)
  have ji : j≠i := fun h => (Finset.mem_compl.mp hj) (h ▸ Finset.mem_insert_self i K)
  have jK : j∉K := fun h => (Finset.mem_compl.mp hj) (Finset.mem_insert_of_mem h)
  let T := D \ Z
  have tc := Finset.le_card_sdiff Z D
  obtain ⟨d,hdT⟩ := Finset.card_pos.mp (show 0<T.card by dsimp [T]; omega)
  have hcD := Finset.card_erase_of_mem hdT
  let S := T.erase d
  have subD (v) (h : v∈S) : v∈D := (Finset.mem_sdiff.mp (Finset.mem_erase.mp h).2).1
  have dD := (Finset.mem_sdiff.mp hdT).1
  obtain ⟨P,Q,nd,plen,pS,qS,used⟩ := ds1321_late_even_linked_double_star_two_path_forest_13_pair_pool G k (t-2) S K Y
      (by dsimp only [S,T] at *; omega) (by omega) (fun v h => sep v (subD _ h)) (fun v h => hit v (subD _ h))
  have len : P.length+Q.length+2=2*t := by omega
  obtain ⟨x,hx,u,hu,px,pu⟩ := pS.2
  obtain ⟨y,hy,v,hv,qy,qv⟩ := qS.2
  have p := ds1321_late_even_linked_double_star_two_path_forest_14_row_mono (G:=G) (R:=(S:Set V)) (S:=(H:Set V)) (fun w h => dH (subD w h)) pS
  have q := ds1321_late_even_linked_double_star_two_path_forest_14_row_mono (G:=G) (R:=(S:Set V)) (S:=(H:Set V)) (fun w h => dH (subD w h)) qS
  have orig (w) (h : w∈P++Q) : w∈W ∧ w∉Z ∧ w≠d := by
    rcases used _ h with h|⟨z,hz,e,rfl⟩
    · obtain ⟨ne,mem⟩ := Finset.mem_erase.mp h
      exact ⟨hH (dH (Finset.mem_sdiff.mp mem).1),(Finset.mem_sdiff.mp mem).2,ne⟩
    · exact ⟨inW _,jOut z (Finset.mem_erase.mp (hK hz)).2 _,fun eq => sep _ (eq ▸ dD)⟩
  have clean (l) (h : l∉K) (c) : Y (l,c)∉P++Q := by
    intro e; rcases used _ e with m|⟨n,hn,b,eq⟩
    · exact sep _ (subD _ m)
    · have eq' : l=n := congrArg Prod.fst (Y.injective eq)
      exact h (by simpa only [eq'] using hn)
  have an : a∉P++Q := fun m => (orig _ m).2.1 (by simp [Z])
  have bn : b∉P++Q := fun m => (orig _ m).2.1 (by simp [Z])
  have dn : d∉P++Q := fun m => (orig _ m).2.2 rfl
  have imp (c) (nH : Y (j,c)∉H) : Y (j,c)≠a ∧ Y (j,c)≠b :=
    ⟨fun e => nH (e ▸ aH),fun e => nH (e ▸ bH)⟩
  have ff (c e) : Y (i,c)≠a ∧ Y (i,c)≠b ∧ Y (i,c)≠d ∧ Y (i,c)≠Y (j,e) := by
    have z := jOut i hi c
    exact ⟨fun h => z (h ▸ (by simp [Z])), fun h => z (h ▸ (by simp [Z])),
      fun h => sep _ (h ▸ dD),fun h => ji (congrArg Prod.fst (Y.injective h)).symm⟩
  obtain ⟨c,uc⟩ := hit u (subD u hu) j
  obtain ⟨e,ve⟩ := hit v (subD v hv) j
  by_cases uH : Y (j,c)∈H
  · exact ds1321_late_even_linked_double_star_two_path_forest_9_last_switch P Q p q nd len (fun w h => (orig w h).1) x y u (Y (j,c)) d a b px qy pu
      uc uH (dH dD) aH bH ab hH (clean j jK _) dn (fun h => sep _ (h ▸ dD)) an bn (fun b => Y (i,b))
      (hit x (subD x hx) i) (hit y (subD y hy) i) (hit d dD i) (fun _ => inW _) (clean i iK) (fun b => ff b c)
  by_cases vH : Y (j,e)∈H
  · have sw (w) : w∈Q++P ↔ w∈P++Q := by simp only [List.mem_append]; tauto
    exact ds1321_late_even_linked_double_star_two_path_forest_9_last_switch Q P q p (List.nodup_append_comm.mp nd) (by omega) (fun w h => (orig w ((sw w).mp h)).1)
      y x v (Y (j,e)) d a b qy px qv ve vH (dH dD) aH bH ab hH (fun h => clean j jK e ((sw _).mp h))
      (fun h => dn ((sw _).mp h)) (fun h => sep _ (h ▸ dD)) (fun h => an ((sw _).mp h)) (fun h => bn ((sw _).mp h))
      (fun b => Y (i,b)) (hit y (subD y hy) i) (hit x (subD x hx) i) (hit d dD i) (fun _ => inW _)
      (fun e h => clean i iK e ((sw _).mp h)) (fun b => ff b e)
  obtain ⟨b',pure⟩ := one j
  have eq : c=e := by cases c <;> cases e <;> cases b' <;> simp_all
  subst e
  have rev (T : List V) (e : ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G (H:Set V) T) : ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G (H:Set V) T.reverse := by
    obtain ⟨ch,x,hx,y,hy,xx,yy⟩ := e
    exact ⟨List.isChain_reverse.mpr (ch.imp (fun _ _ h => h.symm)),y,hy,x,hx,
      List.head?_reverse.trans yy,List.getLast?_reverse.trans xx⟩
  have perm : (P.reverse++Q.reverse).Perm (P++Q) := by (apply List.perm_iff_count.mpr; intro v; simp only [List.count_append,List.count_reverse,List.count_cons,List.count_nil,List.cons_append,List.flatten_cons,List.flatten_nil,List.append_nil] <;> omega)
  exact ds1321_late_even_linked_double_star_two_path_forest_4_join_spare P.reverse Q.reverse (rev _ p) (rev _ q) (perm.nodup_iff.mpr nd)
    (by simpa using len) (fun w h => (orig w (perm.mem_iff.mp h)).1) u v _ a b
    (List.head?_reverse.trans pu) (List.head?_reverse.trans qv) uc ve aH bH ab hH (inW _)
    (fun h => clean j jK c (perm.mem_iff.mp h)) (fun h => an (perm.mem_iff.mp h))
    (fun h => bn (perm.mem_iff.mp h)) (imp c uH).1 (imp c uH).2

private theorem ds1321_late_even_linked_double_star_two_path_forest_16_fixed_pool {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k s : ℕ)
    (X : Finset V) (J : Finset (Fin k)) (Y : Fin k × Bool ↪ V) (d : V) (hd : d∈X)
    (hx : s+2 ≤ X.card) (hj : s ≤ J.card) (outside : ∀ i, Y i∉X)
    (hit : ∀ x∈X, ∀ i, ∃ b, G.Adj x (Y (i,b))) :
    ∃ P Q : List V, (P++Q).Nodup ∧ P.length+Q.length=2*s+2 ∧ ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G (X : Set V) P ∧
      ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G (X : Set V) Q ∧ P.head?=some d ∧ ∀ v∈P++Q, v∈X ∨ ∃ i∈J, ∃ b, v=Y (i,b) := by
  classical
  have count := Finset.card_erase_of_mem hd
  cases s with
  | zero =>
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<(X.erase d).card by omega)
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hx
    refine ⟨[d],[x],by simp [Ne.symm ne],rfl,ds1321_late_even_linked_double_star_two_path_forest_5_single_row hd,ds1321_late_even_linked_double_star_two_path_forest_5_single_row mem,rfl,?_⟩
    intro v h; simp at h; rcases h with rfl|rfl <;> exact Or.inl (by assumption)
  | succ s =>
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<J.card by omega)
    have jc := Finset.card_erase_of_mem hi
    obtain ⟨P,Q,nd,len,ep,eq,used⟩ := ds1321_late_even_linked_double_star_two_path_forest_13_pair_pool G k s (X.erase d) (J.erase i) Y
      (by omega) (by omega) (fun a h => outside a (Finset.mem_erase.mp h).2)
      (fun x h => hit x (Finset.mem_erase.mp h).2)
    have ep' := ds1321_late_even_linked_double_star_two_path_forest_14_row_mono (G:=G) (R:=((X.erase d : Finset V) : Set V)) (S:=(X : Set V)) (fun _ h => (Finset.mem_erase.mp h).2) ep
    have eq' := ds1321_late_even_linked_double_star_two_path_forest_14_row_mono (G:=G) (R:=((X.erase d : Finset V) : Set V)) (S:=(X : Set V)) (fun _ h => (Finset.mem_erase.mp h).2) eq
    obtain ⟨x,hx,_,_,headP,_⟩ := ep'.2
    obtain ⟨y,hy,_,_,headQ,_⟩ := eq'.2
    let f (b : Bool) := Y (i,b)
    have fresh (b) : (d::f b::(P++Q)).Nodup := by
      have dd : d∉P++Q := by
        intro h; rcases used _ h with h|⟨j,_,c,h⟩
        · exact (Finset.mem_erase.mp h).1 rfl
        · exact outside (j,c) (h ▸ hd)
      have ff : f b∉P++Q := by
        intro h; rcases used _ h with h|⟨j,hj,c,h⟩
        · exact outside _ (Finset.mem_erase.mp h).2
        · exact (Finset.mem_erase.mp hj).1 (congrArg Prod.fst (Y.injective h)).symm
      simp [nd,dd,ff,show d≠f b from fun h => outside _ (h ▸ hd)]
    have finish (b) (A B : List V) (perm : (A++B).Perm (d::f b::(P++Q)))
        (ea : ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G (X:Set V) A) (eb : ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G (X:Set V) B) (first : A.head?=some d) :
        ∃ P Q : List V, (P++Q).Nodup ∧ P.length+Q.length=2*(s+1)+2 ∧ ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G (X : Set V) P ∧
          ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G (X : Set V) Q ∧ P.head?=some d ∧ ∀ v∈P++Q, v∈X ∨ ∃ j∈J, ∃ c, v=Y (j,c) := by
      have hl := perm.length_eq
      simp only [List.length_append,List.length_cons] at hl
      refine ⟨A,B,perm.nodup_iff.mpr (fresh b),by omega,ea,eb,first,?_⟩
      intro v h
      rcases List.mem_cons.mp (perm.mem_iff.mp h) with rfl|h
      · exact Or.inl hd
      rcases List.mem_cons.mp h with rfl|h
      · exact Or.inr ⟨i,hi,b,rfl⟩
      rcases used _ h with h|⟨j,hj,c,h⟩
      · exact Or.inl (Finset.mem_erase.mp h).2
      · exact Or.inr ⟨j,(Finset.mem_erase.mp hj).2,c,h⟩
    rcases ds1321_late_even_linked_double_star_two_path_forest_8_three_bits d x y f (hit d hd i) (hit x hx i) (hit y hy i) with ⟨b,db,xb⟩|⟨b,db,yb⟩|⟨b,xb,yb⟩
    · exact finish b (d::f b::P) Q (by (apply List.perm_iff_count.mpr; intro v; simp only [List.count_append,List.count_reverse,List.count_cons,List.count_nil,List.cons_append,List.flatten_cons,List.flatten_nil,List.append_nil] <;> omega))
        (ds1321_late_even_linked_double_star_two_path_forest_6_end_push P ep' d x _ headP hd db xb) eq' rfl
    · exact finish b (d::f b::Q) P (by (apply List.perm_iff_count.mpr; intro v; simp only [List.count_append,List.count_reverse,List.count_cons,List.count_nil,List.cons_append,List.flatten_cons,List.flatten_nil,List.append_nil] <;> omega))
        (ds1321_late_even_linked_double_star_two_path_forest_6_end_push Q eq' d y _ headQ hd db yb) ep' rfl
    · exact finish b [d] (P.reverse++f b::Q) (by (apply List.perm_iff_count.mpr; intro v; simp only [List.count_append,List.count_reverse,List.count_cons,List.count_nil,List.cons_append,List.flatten_cons,List.flatten_nil,List.append_nil] <;> omega)) (ds1321_late_even_linked_double_star_two_path_forest_5_single_row hd)
        (ds1321_late_even_linked_double_star_two_path_forest_3_merge_rows P Q ep' eq' x y _ headP headQ xb yb) rfl

private theorem ds1321_late_even_linked_double_star_two_path_forest_17_extend_both {V : Type*} {G : SimpleGraph V} (S H : Set V)
    (P : List V) (hp : ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G S P) (u v a b : V)
    (hu : P.head?=some u) (hv : P.getLast?=some v) (ha : a∈H) (hb : b∈H)
    (hau : G.Adj a u) (hvb : G.Adj v b) : ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G H (a::(P++[b])) := by
  have hne : P ≠ [] := by rintro rfl; simp at hu
  have hPB : (P++[b]).IsChain G.Adj := hp.1.append (by simp) (by simpa [hv] using hvb)
  refine ⟨hPB.cons (by simpa [List.head?_append_of_ne_nil _ hne,hu] using hau),a,ha,b,hb,rfl,?_⟩
  change ((a::P)++[b]).getLast?=some b
  rw [List.getLast?_append_of_ne_nil _ (by simp)]; rfl

private theorem ds1321_late_even_linked_double_star_two_path_forest_18_three_reserves {V : Type*} [DecidableEq V] {k t : ℕ} (G : SimpleGraph V)
    (W H D : Finset V) (Dsub : D⊆W) (Y : Fin k × Bool ↪ V) (inW : ∀ a, Y a∈W) (sep : ∀ a, Y a∉D)
    (hit : ∀ x∈D, ∀ i, ∃ b, G.Adj x (Y (i,b))) (rs : Fin 3 ↪ Fin k)
    (pure : ∀ i b, Y (rs i,b)∈H) (d : V) (dD : d∈D) (dH : d∈H)
    (ht : 2 ≤ t) (dk : t ≤ D.card) (room : t+1 ≤ k) : ds1321_late_even_linked_double_star_two_path_forest_1_pair_result G H W (2*t-1) := by
  classical
  let I := Finset.univ.map rs
  let J := (Finset.univ : Finset (Fin k)) \ I
  have hj : J.card=k-3 := by simp [J,I,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  obtain ⟨P,Q,nd,len,p,q,first,used⟩ := ds1321_late_even_linked_double_star_two_path_forest_16_fixed_pool G k (t-2) D J Y d dD (by omega) (by omega) sep hit
  obtain ⟨_,_,x,hx,_,last⟩ := p.2
  obtain ⟨y,hy,z,hz,hy',hz'⟩ := q.2
  let ends : Fin 3 → V := ![x,y,z]
  have dEnds (a) : ends a∈D := by fin_cases a <;> first | exact hx | exact hy | exact hz
  choose b edges using fun a => hit (ends a) (dEnds a) (rs a)
  let u (a : Fin 3) := Y (rs a,b a)
  have inj : Function.Injective u := fun a b eq => rs.injective (congrArg Prod.fst (Y.injective eq))
  have fresh (a) : u a∉P++Q := by
    intro h; rcases used _ h with h|⟨i,hi,c,eq⟩
    · exact sep _ h
    · have e : rs a = i := congrArg Prod.fst (Y.injective eq)
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,e⟩)
  let L := u 0::u 1::u 2::(P++Q)
  apply ds1321_late_even_linked_double_star_two_path_forest_2_two_finish (P++[u 0]) (u 1::(Q++[u 2])) L
  · exact ds1321_late_even_linked_double_star_two_path_forest_7_right_extend P p.1 d x _ first last dH (pure 0 _) (edges 0)
  · exact ds1321_late_even_linked_double_star_two_path_forest_17_extend_both _ _ Q q y z _ _ hy' hz' (pure 1 _) (pure 2 _) (edges 1).symm (edges 2)
  · dsimp only [L]; (apply List.perm_iff_count.mpr; intro v; simp only [List.count_append,List.count_reverse,List.count_cons,List.count_nil,List.cons_append,List.flatten_cons,List.flatten_nil,List.append_nil] <;> omega)
  · simp [L,inj.eq_iff,fresh,nd]
  · simp [L]; omega
  · intro v hv; simp only [L,List.mem_cons] at hv
    rcases hv with rfl|rfl|rfl|h
    · exact inW _
    · exact inW _
    · exact inW _
    rcases used _ h with h|⟨i,_,c,rfl⟩
    · exact Dsub h
    · exact inW _

private theorem ds1321_late_even_linked_double_star_two_path_forest_19_extend_one {V : Type*} {G : SimpleGraph V} (H : Set V) (P : List V)
    (hp : ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G H P) (a u : V) (hu : P.head?=some u) (ha : a∈H) (hau : G.Adj a u) :
    ds1321_late_even_linked_double_star_two_path_forest_0_row_ends G H (a::P) := by
  obtain ⟨hc,x,hx,y,hy,h0,h1⟩ := hp
  have hne : P ≠ [] := by rintro rfl; simp at hu
  refine ⟨hc.cons (by simpa [hu] using hau),a,ha,y,hy,rfl,?_⟩
  change ([a]++P).getLast?=some y
  rw [List.getLast?_append_of_ne_nil _ hne,h1]

theorem even_linked_double_star_two_path_forest {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (p n m : ℕ) (hm : 2 ≤ m) (hmn : m≤n) (hpn : n<p)
    (W H D : Finset V) (hH : H⊆W) (hD : D⊆W) (hbad : (W \ H).card≤p-1)
    (hd : p+m-1≤D.card) (Y : Fin (p-1) × Bool ↪ V) (hY : ∀ i, Y i∈W) (sep : ∀ i, Y i∉D)
    (hit : ∀ d∈D, ∀ i, ∃ b, G.Adj d (Y (i,b))) (hedge : ∃ x∈H, ∃ y∈H, G.Adj x y) :
    ∃ F : List (List V), F.length ≤ 2 ∧ F.flatten.Nodup ∧ F.flatten.length=2*(p-n)-1+F.length ∧
      (∀ P∈F, P.IsChain G.Adj ∧ ∃ x∈H, ∃ y∈H, P.head?=some x ∧ P.getLast?=some y) ∧
      ∀ v∈F.flatten, v∈W := by
  classical
  let k := p-1
  let t := p-n
  change ds1321_late_even_linked_double_star_two_path_forest_1_pair_result G H W (2*t-1)
  obtain ⟨a,ha,b,hb,ab⟩ := hedge
  by_cases t1 : t=1
  · refine ⟨[[a,b]],by simp,by simp [ab.ne],by simp [t1],?_,?_⟩
    · intro L h; obtain rfl := List.mem_singleton.mp h
      exact ⟨by simpa using ab,a,ha,b,hb,rfl,rfl⟩
    · intro w h; simp at h; rcases h with rfl|rfl <;> exact hH (by assumption)
  have ht : 2≤t := by dsimp only [t] at *; omega
  have hk : t+1≤k := by dsimp [t,k]; omega
  have hd' : k+2≤D.card := by dsimp [k]; omega
  let I := (Finset.univ : Finset (Fin k)).filter (fun i => ∀ b, Y (i,b)∈H)
  have pure i (hi : i∈I) b := (Finset.mem_filter.mp hi).2 b
  have loss : (D \ H).card≤I.card := by
    obtain ⟨J,jc,js⟩ := ds1321_late_even_linked_double_star_two_path_forest_10_pair_fresh Y ((W \ H) \ D)
    have ht := Finset.card_sdiff_add_card_inter (W \ H) D
    have sub : D \ H ⊆ (W \ H)∩D := fun v h => Finset.mem_inter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hD (Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2⟩,(Finset.mem_sdiff.mp h).1⟩
    have jI : J⊆I := by
      intro i hi
      apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      intro e; by_contra h
      exact js i hi e (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hY _,h⟩,sep _⟩)
    have h1 := Finset.card_le_card jI
    have h2 := Finset.card_le_card sub
    dsimp only [k] at *; omega
  have dc := Finset.card_sdiff_add_card_inter D H
  by_cases three : 3≤I.card
  · obtain ⟨rs,rsI⟩ := ds1321_late_even_linked_double_star_two_path_forest_11_embed_fin I 3 three
    have c := Finset.card_le_card (show D \ H ⊆ W \ H from fun v h => Finset.mem_sdiff.mpr
      ⟨hD (Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2⟩)
    obtain ⟨d,h⟩ := Finset.card_pos.mp (show 0<(D∩H).card by dsimp only [k] at *; omega)
    obtain ⟨dD,dH⟩ := Finset.mem_inter.mp h
    exact ds1321_late_even_linked_double_star_two_path_forest_18_three_reserves G W H D hD Y hY sep hit rs (fun i => pure _ (rsI i)) d dD dH ht (by omega) hk
  by_cases has : I.Nonempty
  · obtain ⟨i,hi⟩ := has
    let J := (Finset.univ : Finset (Fin k)).erase i
    have jc : J.card=k-1 := by simp [J]
    let S := D∩H
    obtain ⟨P,Q,nd,len,pS,qS,used⟩ := ds1321_late_even_linked_double_star_two_path_forest_13_pair_pool G k (t-1) S J Y
      (by dsimp only [S];omega) (by omega) (fun a h => sep a (Finset.mem_inter.mp h).1)
      (fun x h => hit x (Finset.mem_inter.mp h).1)
    obtain ⟨x,hx,_,_,px,_⟩ := pS.2
    obtain ⟨b',edge⟩ := hit x (Finset.mem_inter.mp hx).1 i
    let z := Y (i,b')
    have fresh : z∉P++Q := by
      intro h; rcases used _ h with h|⟨j,hj,c,eq⟩
      · exact sep _ (Finset.mem_inter.mp h).1
      · exact (Finset.mem_erase.mp hj).1 (congrArg Prod.fst (Y.injective eq)).symm
    have p := ds1321_late_even_linked_double_star_two_path_forest_14_row_mono (G:=G) (R:=(S:Set V)) (S:=(H:Set V)) (fun _ h => (Finset.mem_inter.mp h).2) pS
    have q := ds1321_late_even_linked_double_star_two_path_forest_14_row_mono (G:=G) (R:=(S:Set V)) (S:=(H:Set V)) (fun _ h => (Finset.mem_inter.mp h).2) qS
    apply ds1321_late_even_linked_double_star_two_path_forest_2_two_finish (z::P) Q (z::(P++Q)) (ds1321_late_even_linked_double_star_two_path_forest_19_extend_one _ P p z x px (pure i hi _) edge.symm) q (by (apply List.perm_iff_count.mpr; intro v; simp only [List.count_append,List.count_reverse,List.count_cons,List.count_nil,List.cons_append,List.flatten_cons,List.flatten_nil,List.append_nil] <;> omega))
      (List.nodup_cons.mpr ⟨fresh,nd⟩) (by simp; omega)
    intro v hv; rcases List.mem_cons.mp hv with rfl|hv
    · exact hY _
    rcases used _ hv with h|⟨_,_,_,rfl⟩
    · exact hD (Finset.mem_inter.mp h).1
    · exact hY _
  have empty := Finset.not_nonempty_iff_eq_empty.mp has
  have dsub : D⊆H := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by simpa [empty] using loss))
  have bad (i : Fin k) : ∃ b, Y (i,b)∉H := by
    by_contra! h; exact has ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  choose c hc using bad
  let e : Fin k ↪ V := ⟨fun i => Y (i,c i),fun i j h => congrArg Prod.fst (Y.injective h)⟩
  have sub : Finset.univ.map e ⊆ W \ H := by
    intro v h; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_sdiff.mpr ⟨hY _,hc i⟩
  have cover : Finset.univ.map e=W \ H := Finset.eq_of_subset_of_card_le sub (by simpa [k] using hbad)
  have good (i) : ∃ b, Y (i,b)∈H := by
    refine ⟨!(c i),?_⟩
    by_contra no
    have mem : Y (i,!(c i))∈Finset.univ.map e := cover ▸ Finset.mem_sdiff.mpr ⟨hY _,no⟩
    obtain ⟨j,_,eq⟩ := Finset.mem_map.mp mem
    obtain ⟨eqJ,eqB⟩ := Prod.mk.inj (Y.injective eq)
    subst j
    cases h : c i <;> simp [h] at eqB
  exact ds1321_late_even_linked_double_star_two_path_forest_15_no_pure_pair G W H D hH dsub hd' ht hk Y hY sep hit good a b ha hb ab
