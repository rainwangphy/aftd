import AFTD.Prelude
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleGraphIsTreeNonemptyIsoPathGraphOfDegreeLeTwo
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# finite_nonpath_tree_has_eligible_pendant_arms

Topic: graphs   Node: 2343ed6ccc16

Provenance: helper lemma. Structural extraction for the path-maximality theorem in https://doi.org/10.5281/zenodo.24574394 , Theorem 3. Independent attached-path representation.

Every finite non-path tree of order at least two is obtained from a rooted core tree of order p by attaching two paths at its root with lengths 1 ≤ a ≤ b < p.
-/

namespace TreeExtremalFork

variable {V : Type*} [Fintype V] {T : SimpleGraph V}

private theorem lower_neighbor (hT : T.IsTree) (o : V) {v : V} (h : o ≠ v) :
    ∃ w, T.Adj v w ∧ T.dist o w + 1 = T.dist o v := by
  obtain ⟨p,hp⟩ := hT.connected.exists_walk_length_eq_dist v o
  cases p with
  | nil => exact False.elim (h rfl)
  | cons e q =>
    refine ⟨_,e,?_⟩
    have hl := T.dist_le q
    have hd := hT.dist_eq_dist_add_one_of_adj o e
    rw [T.dist_comm (v := o)] at hl hp
    simp only [SimpleGraph.Walk.length_cons] at hp
    omega

private theorem lower_unique (hT : T.IsTree) (o : V) {v x y : V} (hx : T.Adj v x)
    (hy : T.Adj v y) (hxd : T.dist o x + 1 = T.dist o v)
    (hyd : T.dist o y + 1 = T.dist o v) : x = y := by
  obtain ⟨p,hp⟩ := hT.connected.exists_walk_length_eq_dist x o
  obtain ⟨q,hq⟩ := hT.connected.exists_walk_length_eq_dist y o
  have plen : (p.cons hx).length = T.dist v o := by
    simp only [SimpleGraph.Walk.length_cons,hp]; simpa only [T.dist_comm (u := o)] using hxd
  have qlen : (q.cons hy).length = T.dist v o := by
    simp only [SimpleGraph.Walk.length_cons,hq]; simpa only [T.dist_comm (u := o)] using hyd
  have eq := hT.isAcyclic.path_unique
    ⟨p.cons hx,(p.cons hx).isPath_of_length_eq_dist plen⟩
    ⟨q.cons hy,(q.cons hy).isPath_of_length_eq_dist qlen⟩
  simpa only [SimpleGraph.Walk.snd_cons] using congrArg SimpleGraph.Walk.snd (congrArg Subtype.val eq)

private theorem no_third [DecidableEq V] [DecidableRel T.Adj] {v x y z : V}
    (h : T.degree v ≤ 2) (hx : T.Adj v x) (hy : T.Adj v y) (hz : T.Adj v z)
    (hxy : x ≠ y) (hxz : x ≠ z) : z=y := by
  by_contra hzy
  have hsub : ({x,y,z} : Finset V) ⊆ T.neighborFinset v := by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rw [T.mem_neighborFinset]
    rcases hw with rfl | rfl | rfl <;> assumption
  have hc := Finset.card_le_card hsub
  simpa [hxy,hxz,Ne.symm hzy,T.card_neighborFinset_eq_degree] using
    (show ({x,y,z}:Finset V).card ≤ 2 from hc.trans (by simpa using h))

private structure Arm (T : SimpleGraph V) (o v : V) (a : ℕ) (f : ℕ → V) : Prop where
  pos : 1 ≤ a
  zero : f 0 = v
  depth : ∀ i, i ≤ a → T.dist o (f i) = T.dist o v + i
  edges : ∀ i, i < a → T.Adj (f i) (f (i+1))
  neighbors : ∀ i, 1 ≤ i → i ≤ a → ∀ w,
    T.Adj (f i) w → w = f (i-1) ∨ i<a ∧ w=f (i+1)

private theorem arm_exists [DecidableEq V] [DecidableRel T.Adj] (hT : T.IsTree) (o v c : V)
    (hc : T.Adj v c) (hd : T.dist o c = T.dist o v + 1)
    (hdeg : ∀ w, T.dist o v < T.dist o w → T.degree w ≤ 2) :
    ∃ a f, Arm T o v a f ∧ f 1=c := by
  classical
  let P (k : ℕ) := ∃ f : ℕ → V, f 0=v ∧ f 1=c ∧
    (∀ i, i≤k → T.dist o (f i)=T.dist o v+i) ∧ (∀ i, i<k → T.Adj (f i) (f (i+1)))
  have h1 : P 1 := by
    refine ⟨fun i => if i=0 then v else c,by simp,by simp,?_,?_⟩
    · intro i hi
      interval_cases i <;> simp [hd]
    · intro i hi
      have : i=0 := by omega
      simpa [this] using hc
  have hbound {k} (h : P k) : k < Fintype.card V := by
    obtain ⟨f,_,_,hf,_⟩ := h
    have inj : Function.Injective (fun i : Fin (k+1) => f i.val) := by
      intro i j he
      apply Fin.ext
      have eq := congrArg (T.dist o) he
      have hi := hf i.val (by have := i.isLt; omega)
      have hj := hf j.val (by have := j.isLt; omega)
      change T.dist o (f i.val)=T.dist o (f j.val) at eq
      omega
    have hc' := Fintype.card_le_of_injective _ inj
    simpa using hc'
  let a := Nat.findGreatest P (Fintype.card V)
  have hpos : 1≤a := Nat.le_findGreatest (hbound h1).le h1
  obtain ⟨f,h0,hf1,hdep,hedge⟩ := Nat.findGreatest_spec (hbound h1).le h1
  change ∀ i, i≤a → _ at hdep
  change ∀ i, i<a → _ at hedge
  refine ⟨a,f,⟨hpos,h0,hdep,hedge,?_⟩,hf1⟩
  intro i hi hia w hw
  have prev := hedge (i-1) (by omega)
  rw [Nat.sub_add_cancel hi] at prev
  have pd := hdep (i-1) (by omega)
  have cd := hdep i hia
  rcases hT.dist_eq_dist_add_one_of_adj o hw with down | up
  · exact Or.inl (lower_unique hT o hw prev.symm (by omega) (by omega))
  · have hn : f (i-1) ≠ w := by
      intro eq
      rw [eq] at pd
      omega
    by_cases hlt : i<a
    · have nd := hdep (i+1) (by omega)
      have hpn : f (i-1) ≠ f (i+1) := by intro eq; rw [eq] at pd; omega
      exact Or.inr ⟨hlt,no_third (hdeg _ (by omega)) prev.symm (hedge i hlt) hw hpn hn⟩
    · have ie : i=a := by omega
      subst i
      have extP : P (a+1) := by
        let g (j : ℕ) := if j=a+1 then w else f j
        refine ⟨g,by simpa [g] using h0,by simpa only [g,if_neg (show 1≠a+1 by omega)] using hf1,?_,?_⟩
        · intro j hj
          by_cases he : j=a+1
          · subst j; simp only [g,if_pos rfl]; omega
          · simpa [g,he] using hdep j (by omega)
        · intro j hj
          by_cases he : j=a
          · subst j; simpa [g] using hw
          · simpa only [g,if_neg (show j≠a+1 by omega),if_neg (show j+1≠a+1 by omega)] using hedge j (by omega)
      have hle : a+1≤a := Nat.le_findGreatest (hbound extP).le extP
      omega

private theorem arm_disjoint (hT : T.IsTree) {o v : V} {a b : ℕ} {f g : ℕ → V}
    (A : Arm T o v a f) (B : Arm T o v b g) (hne : f 1≠g 1)
    {i j : ℕ} (hip : 1 ≤ i) (hia : i ≤ a) (hjp : 1 ≤ j) (hjb : j ≤ b) : f i≠g j := by
  intro eq
  have he : i=j := by have h := A.depth i hia; rw [eq,B.depth j hjb] at h; omega
  subst j
  have back (k : ℕ) : ∀ (_ : k+1 ≤ a) (_ : k+1 ≤ b), f (k+1)=g (k+1) → False := by
    induction k with
    | zero => exact fun _ _ => hne
    | succ k ih =>
      intro ha hb he
      have e₁ := (A.edges (k+1) (by omega)).symm
      have e₂ := (B.edges (k+1) (by omega)).symm
      rw [← he] at e₂
      have sm := lower_unique hT o e₁ e₂
        (by rw [A.depth _ (by omega),A.depth _ ha]; omega)
        (by rw [B.depth _ (by omega),A.depth _ ha]; omega)
      exact ih (by omega) (by omega) sm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  exact back k hia hjb eq

end TreeExtremalFork

namespace TreeExtremalFork

variable {V : Type*} [Fintype V] {T : SimpleGraph V}

private theorem inside_adj (hT : T.IsTree) {o v : V} {a : ℕ} {f : ℕ → V}
    (A : Arm T o v a f) (i j : Fin a) :
    T.Adj (f (i.val+1)) (f (j.val+1)) ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  constructor
  · intro h
    have d := hT.dist_eq_dist_add_one_of_adj o h
    rw [A.depth _ i.isLt,A.depth _ j.isLt] at d
    omega
  · rintro (h|h)
    · simpa only [h] using A.edges (i.val+1) (by omega)
    · simpa only [h] using (A.edges (j.val+1) (by omega)).symm

private theorem outside_adj {o v : V} {a : ℕ} {f : ℕ → V}
    (A : Arm T o v a f) (i : Fin a) {w : V} (hout : ∀ j : Fin a, w ≠ f (j.val+1)) :
    T.Adj (f (i.val+1)) w ↔ i.val=0 ∧ w=v := by
  constructor
  · intro h
    rcases A.neighbors _ (by omega) i.isLt w h with hp | ⟨hlt,hc⟩
    · change w = f i.val at hp
      by_cases hz : i.val=0
      · exact ⟨hz,by simpa [hz,A.zero] using hp⟩
      · let k : Fin a := ⟨i.val-1,by have := i.isLt; omega⟩
        have hk : k.val+1=i.val := by dsimp [k]; omega
        exact False.elim (hout k (hk.symm ▸ hp))
    · exact False.elim (hout ⟨i.val+1,hlt⟩ hc)
  · rintro ⟨hi,rfl⟩
    simpa [hi,A.zero] using (A.edges 0 A.pos).symm

private theorem core_connected {C : Type*} {q : ℕ} {G : SimpleGraph C} {r : C}
    (hc : (tree_attach_pendant_path q G r).Connected) : G.Connected := by
  let π : Fin q ⊕ C → C := Sum.elim (fun _ => r) id
  have e {x y : Fin q ⊕ C} (h : (tree_attach_pendant_path q G r).Adj x y) :
      G.Reachable (π x) (π y) := by
    rcases x with i|u <;> rcases y with j|w
    · exact SimpleGraph.Reachable.refl _
    · change i.val=0 ∧ w=r at h
      simp [π,h.2]
    · change j.val=0 ∧ u=r at h
      simp [π,h.2]
    · exact (show G.Adj u w from h).reachable
  have walk {x y} (p : (tree_attach_pendant_path q G r).Walk x y) :
      G.Reachable (π x) (π y) := by
    induction p with
    | nil => exact .refl _
    | cons h _ ih => exact (e h).trans ih
  letI : Nonempty C := ⟨r⟩
  exact ⟨fun u w => (hc (.inr u) (.inr w)).elim fun p => walk p⟩

private theorem lower_levels (hT : T.IsTree) (o v : V) (k : ℕ) (hk : k≤T.dist o v) :
    ∃ w, T.dist o w=k := by
  induction h : T.dist o v generalizing v with
  | zero => exact ⟨o,by simp_all⟩
  | succ d ih =>
    by_cases e : k=d+1
    · exact ⟨v,by omega⟩
    · have hn : o≠v := by rintro rfl; simp at h
      obtain ⟨w,_,hw⟩ := lower_neighbor hT o hn
      exact ih w (by omega) (by omega)

private theorem pack (hT : T.IsTree) {o v : V} {a b : ℕ} {f g : ℕ → V}
    (A : Arm T o v a f) (B : Arm T o v b g) (hne : f 1 ≠ g 1)
    (hlen : b≤T.dist o v) :
    ∃ (p : ℕ) (G : SimpleGraph (Fin p)) (r : Fin p), b<p ∧ G.IsTree ∧
      Nonempty (T ≃g tree_attach_pendant_path a (tree_attach_pendant_path b G r) (.inr r)) := by
  classical
  let fa (i : Fin a) := f (i.val+1)
  let gb (i : Fin b) := g (i.val+1)
  let C := {w : V // (∀ i, w≠fa i) ∧ (∀ j, w≠gb j)}
  let p := Fintype.card C
  let enum : C ≃ Fin p := Fintype.equivFin C
  let h (i : Fin p) : V := (enum.symm i).val
  have adequate (w : V) (hw : T.dist o w ≤ T.dist o v) :
      (∀ i, w≠fa i) ∧ (∀ j, w≠gb j) := by
    constructor <;> intro i eq <;> rw [eq] at hw
    · exact (show ¬ T.dist o (fa i) ≤ T.dist o v by dsimp [fa]; rw [A.depth _ i.isLt]; omega) hw
    · exact (show ¬ T.dist o (gb i) ≤ T.dist o v by dsimp [gb]; rw [B.depth _ i.isLt]; omega) hw
  let r : Fin p := enum ⟨v,adequate v le_rfl⟩
  have hr : h r=v := by simp [h,r]
  have h_inj : Function.Injective h := fun _ _ eq => enum.symm.injective (Subtype.ext eq)
  have hroot (k) : h k=v ↔ k=r := by rw [← hr]; exact h_inj.eq_iff
  have hx (k : Fin p) : (∀ i, h k≠fa i) ∧ (∀ j, h k≠gb j) := (enum.symm k).property
  have fa_i : Function.Injective fa := by
    intro i j eq
    have e := congrArg (T.dist o) eq
    change T.dist o (f (i.val+1))=T.dist o (f (j.val+1)) at e
    rw [A.depth _ i.isLt,A.depth _ j.isLt] at e
    exact Fin.ext (by omega)
  have gb_i : Function.Injective gb := by
    intro i j eq
    have e := congrArg (T.dist o) eq
    change T.dist o (g (i.val+1))=T.dist o (g (j.val+1)) at e
    rw [B.depth _ i.isLt,B.depth _ j.isLt] at e
    exact Fin.ext (by omega)
  have sep (i : Fin a) (j : Fin b) : fa i ≠ gb j :=
    arm_disjoint hT A B hne (i := i.val+1) (j := j.val+1) (by omega) i.isLt (by omega) j.isLt
  let label : Fin a ⊕ (Fin b ⊕ Fin p) → V := Sum.elim fa (Sum.elim gb h)
  have linj : Function.Injective label := by
    rintro (i|j|u) (k|l|w) eq <;> simp only [label,Sum.elim_inl,Sum.elim_inr,Sum.inl.injEq,Sum.inr.injEq] at eq ⊢
    · exact fa_i eq
    · exact (sep i l eq).elim
    · exact ((hx w).1 i eq.symm).elim
    · exact (sep k j eq.symm).elim
    · exact gb_i eq
    · exact ((hx w).2 j eq.symm).elim
    · exact ((hx u).1 k eq).elim
    · exact ((hx u).2 l eq).elim
    · exact h_inj eq
  have lsurj : Function.Surjective label := by
    intro w
    by_cases a' : ∃i, w=fa i
    · obtain ⟨i,rfl⟩ := a'; exact ⟨.inl i,rfl⟩
    by_cases b' : ∃j, w=gb j
    · obtain ⟨j,rfl⟩ := b'; exact ⟨.inr (.inl j),rfl⟩
    let c : C := ⟨w,fun i hi => a' ⟨i,hi⟩,fun j hj => b' ⟨j,hj⟩⟩
    refine ⟨.inr (.inr (enum c)),?_⟩
    simp [label,h,c]
  let G := T.comap h
  let S := tree_attach_pendant_path a (tree_attach_pendant_path b G r) (.inr r)
  have cross (i : Fin a) (j : Fin b) : ¬T.Adj (fa i) (gb j) := by
    have hs := outside_adj A i (fun k => Ne.symm (sep k j))
    have hv := (adequate v le_rfl).2 j
    exact fun hadj => hv (hs.mp hadj).2.symm
  have ac (i : Fin a) (k : Fin p) : T.Adj (fa i) (h k) ↔ i.val=0 ∧ k=r := by
    rw [outside_adj A i (hx k).1,hroot]
  have bc (j : Fin b) (k : Fin p) : T.Adj (gb j) (h k) ↔ j.val=0 ∧ k=r := by
    rw [outside_adj B j (hx k).2,hroot]
  let iso : S ≃g T := {
    toEquiv := Equiv.ofBijective label ⟨linj,lsurj⟩
    map_rel_iff' := by
      rintro (i|j|u) (k|l|w)
      · exact inside_adj hT A i k
      · change T.Adj (fa i) (gb l) ↔ i.val=0 ∧ (Sum.inl l : Fin b ⊕ Fin p)=Sum.inr r
        simp [cross i l]
      · change T.Adj (fa i) (h w) ↔ i.val=0 ∧ (Sum.inr w : Fin b ⊕ Fin p)=Sum.inr r
        simpa only [Sum.inr.injEq] using ac i w
      · change T.Adj (gb j) (fa k) ↔ k.val=0 ∧ (Sum.inl j : Fin b ⊕ Fin p)=Sum.inr r
        rw [T.adj_comm]; simp [cross k j]
      · exact inside_adj hT B j l
      · exact bc j w
      · change T.Adj (h u) (fa k) ↔ k.val=0 ∧ (Sum.inr u : Fin b ⊕ Fin p)=Sum.inr r
        rw [T.adj_comm]; simpa only [Sum.inr.injEq] using ac k u
      · exact (T.adj_comm _ _).trans (bc l u)
      · rfl }
  have hg : G.IsTree := ⟨core_connected (core_connected (iso.connected_iff.mpr hT.connected)),
    hT.isAcyclic.of_comap (⟨h,h_inj⟩ : Fin p ↪ V)⟩
  have levels (i : Fin (T.dist o v+1)) : ∃ c : C, T.dist o c.val=i.val := by
    obtain ⟨w,hw⟩ := lower_levels hT o v i.val (by have := i.isLt; omega)
    exact ⟨⟨w,adequate w (by have := i.isLt; omega)⟩,hw⟩
  choose c hc using levels
  have cinj : Function.Injective c := by
    intro i j eq
    apply Fin.ext
    simpa only [← hc i,← hc j,eq]
  have hcard := Fintype.card_le_of_injective _ cinj
  simp only [Fintype.card_fin] at hcard
  exact ⟨p,G,r,by dsimp [p]; omega,hg,⟨iso.symm⟩⟩

end TreeExtremalFork

theorem finite_nonpath_tree_has_eligible_pendant_arms {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) (hnot : ¬ Nonempty (T ≃g SimpleGraph.pathGraph (Fintype.card V))) : ∃ (a b p : ℕ) (G : SimpleGraph (Fin p)) (r : Fin p), 1 ≤ a ∧ a ≤ b ∧ b < p ∧ G.IsTree ∧ Nonempty (T ≃g tree_attach_pendant_path a (tree_attach_pendant_path b G r) (.inr r)) := by
  classical
  have hex : ∃ v, 3 ≤ T.degree v := by
    by_contra! h
    exact hnot (simple_graph_is_tree_nonempty_iso_path_graph_of_degree_le_two T hT (fun v => by have := h v; omega))
  let M : Finset (V × V) := Finset.univ.filter (fun t => 3≤T.degree t.2)
  obtain ⟨w,hw⟩ := hex
  have hm : M.Nonempty := ⟨(w,w),by simp [M,hw]⟩
  obtain ⟨⟨o,v⟩,hv,hmax⟩ := Finset.exists_max_image M (fun t => T.dist t.1 t.2) hm
  have hv' : 3≤T.degree v := (Finset.mem_filter.mp hv).2
  have maxd (s z : V) (hz : 3≤T.degree z) : T.dist s z ≤ T.dist o v := hmax (s,z) (by simp [M,hz])
  have hn' : o≠v := by
    rintro rfl
    obtain ⟨x,hx⟩ : (T.neighborFinset o).Nonempty := Finset.card_pos.mp (by simpa using (show 0<T.degree o by omega))
    have hxo : x≠o := (T.mem_neighborFinset _ _ |>.mp hx).ne.symm
    have pos := hT.connected.pos_dist_of_ne hxo
    have zero := maxd x o hv'
    rw [T.dist_self] at zero
    omega
  obtain ⟨u,hu,hud⟩ := TreeExtremalFork.lower_neighbor hT o hn'
  have hcard : 1 < ((T.neighborFinset v).erase u).card := by
    rw [Finset.card_erase_of_mem (by simpa using hu),T.card_neighborFinset_eq_degree]
    omega
  obtain ⟨x,y,hx,hy,hxy⟩ := Finset.one_lt_card_iff.mp hcard
  have next (z) (hz : z∈(T.neighborFinset v).erase u) :
      T.Adj v z ∧ T.dist o z = T.dist o v+1 := by
    obtain ⟨hne,hz'⟩ := Finset.mem_erase.mp hz
    have e := (T.mem_neighborFinset _ _).mp hz'
    refine ⟨e,?_⟩
    rcases hT.dist_eq_dist_add_one_of_adj o e with down | up
    · exact (hne (TreeExtremalFork.lower_unique hT o e hu down.symm hud)).elim
    · exact up
  have dg (z) (hz : T.dist o v < T.dist o z) : T.degree z ≤ 2 := by
    by_contra! he
    exact hz.not_ge (maxd o z he)
  obtain ⟨a,f,A,fx⟩ := TreeExtremalFork.arm_exists hT o v x (next x hx).1 (next x hx).2 dg
  obtain ⟨b,g,B,gy⟩ := TreeExtremalFork.arm_exists hT o v y (next y hy).1 (next y hy).2 dg
  have hne : f 1≠g 1 := by rwa [fx,gy]
  have bound {k F} (S : TreeExtremalFork.Arm T o v k F) : k≤T.dist o v := by
    have t := hT.connected.dist_triangle (u := o) (v := v) (w := F k)
    have d := S.depth k le_rfl
    have h := maxd (F k) v hv'
    rw [T.dist_comm (u := F k)] at h
    omega
  rcases le_total a b with ab|ba
  · obtain ⟨p,G,r,hp,hg,iso⟩ := TreeExtremalFork.pack hT A B hne (bound B)
    exact ⟨a,b,p,G,r,A.pos,ab,hp,hg,iso⟩
  · obtain ⟨p,G,r,hp,hg,iso⟩ := TreeExtremalFork.pack hT B A (Ne.symm hne) (bound A)
    exact ⟨b,a,p,G,r,B.pos,ba,hp,hg,iso⟩
