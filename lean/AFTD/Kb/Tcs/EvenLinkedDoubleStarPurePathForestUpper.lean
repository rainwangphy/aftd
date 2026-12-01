import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStar
import AFTD.Kb.Tcs.EvenLinkedDoubleStarLeavesOnSpine

/-!
# even_linked_double_star_pure_path_forest_upper

Topic: combinatorics   Node: f8ef49fc32e2

Provenance: helper lemma. Structural reductions for OP-1853 from https://arxiv.org/abs/2611.19632, particularly its polarized pair and shorter-tree construction. The diagonal even-cycle input, where assumed, is the upper bound in https://doi.org/10.1016/0012-365X(74)90151-4.

Suppose n<p, n+1 or more anchors are complete to H, and H is contained in an exterior set disjoint from the anchors and has at least 2p+m−1 vertices. If the exterior contains at most n disjoint nonempty paths with endpoints in H and a total of 2(p−n)−1 edges, the graph contains the linked double star with spine order 2p and n,m leaves.
-/

open SimpleGraph Classical Fin.NatCast
open scoped BigOperators
private def ds1321_pure_path_forest_upper_row_ends {V : Type*} (G : SimpleGraph V) (R : Set V) (P : List V) : Prop :=
  P.IsChain G.Adj ∧ ∃ u ∈ R, ∃ v ∈ R, P.head?=some u ∧ P.getLast?=some v

private theorem ds1321_pure_path_forest_upper_single_row {V : Type*} {G : SimpleGraph V} {R : Set V} {v : V} (h : v ∈ R) :
    ds1321_pure_path_forest_upper_row_ends G R [v] := ⟨by simp,v,h,v,h,rfl,rfl⟩

private theorem ds1321_pure_path_forest_upper_weave {V : Type*} (G : SimpleGraph V) (A H : Set V)
    (join : ∀ a ∈ A, ∀ h ∈ H, G.Adj a h) (F : List (List V)) (S : List V)
    (length : S.length=F.length+1) (hs : ∀ s ∈ S, s ∈ A) (hf : ∀ P ∈ F, ds1321_pure_path_forest_upper_row_ends G H P) :
    ∃ P : List V, P.Perm (S++F.flatten) ∧ ds1321_pure_path_forest_upper_row_ends G A P := by
  induction F generalizing S with
  | nil =>
    obtain ⟨s,rfl⟩ := List.length_eq_one_iff.mp (by simpa using length)
    exact ⟨[s],by simp,ds1321_pure_path_forest_upper_single_row (hs _ (by simp))⟩
  | cons T F ih =>
    cases S with
    | nil => simp at length
    | cons a S =>
      have ha := hs a (by simp)
      obtain ⟨P,perm,pc,s,hsa,z,hza,hp0,hp1⟩ := ih S (by simpa using length) (fun w hw => hs _ (by simp [hw]))
        (fun w hw => hf _ (by simp [hw]))
      obtain ⟨tc,x,hx,y,hy,ht0,ht1⟩ := hf T (by simp)
      have tn : T≠[] := by rintro rfl; simp at ht0
      have pn : P≠[] := by rintro rfl; simp at hp0
      have chain : (T++P).IsChain G.Adj := tc.append pc (by simpa [ht1,hp0] using (join _ hsa _ hy).symm)
      have first : (T++P).head?=some x := (List.head?_append_of_ne_nil _ tn).trans ht0
      refine ⟨a::(T++P),?_,chain.cons (by simpa [first] using join a ha x hx),a,ha,z,hza,rfl,?_⟩
      · change (a::(T++P)).Perm (a::(S++(T++F.flatten)))
        apply List.Perm.cons
        exact (perm.append_left T).trans (by simpa [List.append_assoc] using (List.perm_append_comm (l₁:=T) (l₂:=S)).append_right F.flatten)
      · change ((a::T)++P).getLast?=some z
        rw [List.getLast?_append_of_ne_nil _ pn,hp1]

theorem even_linked_double_star_pure_path_forest_upper {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (p n m : ℕ) (hn : n < p) (A W H : Finset V) (ha : n+1 ≤ A.card) (hH : H⊆W) (hdis : Disjoint A W)
    (hc : 2*p+m-1 ≤ H.card) (join : ∀ a∈A, ∀ v∈H, G.Adj a v)
    (F : List (List V)) (hf : F.length ≤ n) (hno : F.flatten.Nodup)
    (hl : F.flatten.length=2*(p-n)-1+F.length) (hw : ∀ x∈F.flatten, x∈W)
    (hend : ∀ P∈F, P.IsChain G.Adj ∧ ∃ u∈H, ∃ v∈H, P.head?=some u ∧ P.getLast?=some v) :
    (even_linked_double_star p n m).IsContained G := by
  classical
  let I := F.flatten.toFinset
  have hi : I.card=F.flatten.length := List.toFinset_card_of_nodup hno
  obtain ⟨U,hU,hUc⟩ := Finset.exists_subset_card_eq (s:=H \ I) (n:=n-F.length) (by have h:=Finset.le_card_sdiff I H; omega)
  let extra := U.toList.map (fun u => [u])
  let K := F++extra
  have flatten_extra : extra.flatten=U.toList := by
    dsimp [extra]; induction U.toList with
    | nil => rfl
    | cons u l ih => simpa using congrArg (List.cons u) ih
  have flat : K.flatten=F.flatten++U.toList := by simp [K,flatten_extra]
  have kc : K.length=n := by simp [K,extra,hUc]; omega
  have hKU : K.flatten.Nodup := by
    rw [flat]; apply hno.append U.nodup_toList
    exact List.disjoint_left.mpr (fun x hx hu => (Finset.mem_sdiff.mp (hU (Finset.mem_toList.mp hu))).2 (List.mem_toFinset.mpr hx))
  have hkW (x) (hx : x∈K.flatten) : x∈W := by
    rw [flat] at hx
    exact (List.mem_append.mp hx).elim (hw x) (fun h => hH (Finset.mem_sdiff.mp (hU (Finset.mem_toList.mp h))).1)
  have hkE (P) (hp : P∈K) : ds1321_pure_path_forest_upper_row_ends G (H:Set V) P := by
    rcases List.mem_append.mp hp with h|h
    · exact hend P h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      exact ds1321_pure_path_forest_upper_single_row (Finset.mem_sdiff.mp (hU (Finset.mem_toList.mp hu))).1
  obtain ⟨B,hBA,hBc⟩ := Finset.exists_subset_card_eq ha
  obtain ⟨L,hL,eL,s,hs,z,hz,h0,h1⟩ := ds1321_pure_path_forest_upper_weave G (A:Set V) (H:Set V) join K B.toList (by simp [hBc,kc])
    (fun s h => hBA (Finset.mem_toList.mp h)) hkE
  have hnodup : L.Nodup := hL.nodup_iff.mpr (B.nodup_toList.append hKU
    (List.disjoint_left.mpr fun x hx hw => Finset.disjoint_left.mp hdis (hBA (Finset.mem_toList.mp hx)) (hkW _ hw)))
  have len : L.length=2*p := by have h:=hL.length_eq; simp only [List.length_append,Finset.length_toList,flat,hBc,hUc] at h; omega
  let P : Fin (2*p) ↪ V := ⟨fun i => L.get ⟨i.val,by omega⟩, fun i j he => Fin.ext (congrArg (fun z : Fin L.length => z.val) (hnodup.injective_get he))⟩
  have hpath (i j : Fin (2*p)) (hij : i.val+1=j.val) : G.Adj (P i) (P j) := by
    have e := List.isChain_iff_getElem.mp eL i.val (by omega)
    change G.Adj L[i.val] L[j.val]; simpa only [hij] using e
  let leaves := H \ K.flatten.toFinset
  have lsize : n+m ≤ leaves.card := by
    have h := Finset.le_card_sdiff K.flatten.toFinset H
    have h' := List.toFinset_card_of_nodup hKU
    have lenK : K.flatten.length=F.flatten.length+U.card := by rw [flat,List.length_append,Finset.length_toList]
    dsimp only [leaves]; omega
  have hLne : L ≠ [] := by rintro rfl; simp at h0
  have head : P ⟨0,by omega⟩=s := by
    cases L with
    | nil => contradiction
    | cons u l => exact Option.some.inj h0
  have last : P ⟨2*p-1,by omega⟩=z := by
    have h := List.getLast?_eq_getLast_of_ne_nil hLne
    rw [h] at h1
    have he : (⟨2*p-1,by omega⟩ : Fin L.length)=⟨L.length-1,by omega⟩ := Fin.ext (by dsimp; omega)
    change L.get _=z; rw [he]; simpa only [List.getLast_eq_getElem,List.get_eq_getElem] using Option.some.inj h1
  have outside w (hw : w∈leaves) : w∉Set.range P := by
    rintro ⟨i,rfl⟩
    have h := hL.mem_iff.mp (show P i ∈ L from List.get_mem ..)
    rcases List.mem_append.mp h with h|h
    · exact Finset.disjoint_left.mp hdis (hBA (Finset.mem_toList.mp h)) (hH (Finset.mem_sdiff.mp hw).1)
    · exact (Finset.mem_sdiff.mp hw).2 (List.mem_toFinset.mpr h)
  exact even_linked_double_star_leaves_on_spine G p n m (by omega) P hpath leaves leaves
    (by omega) (by omega) (by simpa using lsize)
    (fun w hw => ⟨outside w hw,head ▸ join s hs w (Finset.mem_sdiff.mp hw).1⟩)
    (fun w hw => ⟨outside w hw,last ▸ join z hz w (Finset.mem_sdiff.mp hw).1⟩)
