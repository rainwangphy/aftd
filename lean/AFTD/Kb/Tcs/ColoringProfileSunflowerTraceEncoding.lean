import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileTraceCount
import AFTD.Kb.Tcs.IsSunflower
import AFTD.Kb.Tcs.ColoringProfilePrivateWordCount

/-!
# coloring_profile_sunflower_trace_encoding

Topic: information   Node: 9e628b6456f2

Provenance: helper lemma. OP-4154, IN-2599. Counting sunflower traces for coloring profiles (arXiv:2612.27023). Direct slot construction for op_4154_sunflower_trace_count, following the decomposition proposed in memory 74450 and tested in experiments 74410 and 74411.

For a nonempty sunflower covering the alphabet, the distinct trace tuples on words of length n are in bijection with a shared word of length j at most n and a family of private words of total length n−j indexed by a petal and one of the j+1 gaps of the shared word.
-/

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 2200
noncomputable section
namespace TraceSlots
variable {α : Type} {j : ℕ}
def inter : {k : ℕ} → (Fin k → α) → (Fin (k+1) → List α) → List α
  | 0, _, L => L 0
  | k+1, w, L => L 0 ++ w 0 :: inter (fun i : Fin k => w i.succ) (fun i => L i.succ)

lemma inter_len (w : Fin j → α) (L : Fin (j+1) → List α) :
    (inter w L).length = j + ∑ i, (L i).length := by
  induction j with
  | zero => simp [inter]
  | succ j ih =>
    rw [inter,List.length_append,List.length_cons,ih,Fin.sum_univ_succ (fun i => (L i).length)]
    omega

lemma inter_filter (p : α → Bool) (w : Fin j → α) (L : Fin (j+1) → List α)
    (h : ∀ i, p (w i) = true) :
    (inter w L).filter p = inter w (fun i => (L i).filter p) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [inter,List.filter_append,List.filter_cons,if_pos (h _),ih _ _ (fun i => h i.succ)]
    rfl

lemma inter_clear (w : Fin j → α) :
    inter w (fun _ => []) = List.ofFn w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [inter,List.ofFn_succ,ih]
    rfl

lemma splitHead {C : Finset α} {u v : List α} {a b : α} {s t : List α}
    (p : ∀ x ∈ u, x ∉ C) (q : ∀ x ∈ v, x ∉ C) (ha : a ∈ C) (hb : b ∈ C)
    (h : u ++ a :: s = v ++ b :: t) : u = v ∧ s = t := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact ⟨rfl,(List.cons.inj h).2⟩
    | cons y v =>
      have e : a = y := (List.cons.inj h).1
      exact (q y (by simp) (e ▸ ha)).elim
  | cons x u ih =>
    cases v with
    | nil =>
      have e : x = b := (List.cons.inj h).1
      exact (p x (by simp) (e.symm ▸ hb)).elim
    | cons y v =>
      obtain ⟨rfl,hh⟩ := List.cons.inj h
      obtain ⟨rfl,eq⟩ := ih (fun x hx => p x (List.mem_cons_of_mem _ hx))
        (fun x hx => q x (List.mem_cons_of_mem _ hx)) hh
      exact ⟨rfl,eq⟩

lemma inter_unique (C : Finset α) (w : Fin j → α) (A B : Fin (j+1) → List α)
    (hw : ∀ i, w i ∈ C) (ha : ∀ i, ∀ x ∈ A i, x ∉ C) (hb : ∀ i, ∀ x ∈ B i, x ∉ C)
    (e : inter w A = inter w B) : A = B := by
  induction j with
  | zero =>
    funext i
    rw [show i = 0 by omega]
    exact e
  | succ j ih =>
    rw [inter,inter] at e
    obtain ⟨h0,h⟩ := splitHead (ha 0) (hb 0) (hw _) (hw _) e
    have t := ih _ _ _ (fun i => hw i.succ) (fun i => ha i.succ) (fun i => hb i.succ) h
    exact funext (Fin.cases h0 (fun i => congrFun t i))

end TraceSlots
end
noncomputable section
namespace TraceSlots
variable {q j : ℕ} {F : Finset (Finset (Fin q))} {C : Finset (Fin q)}
abbrev Pos (F : Finset (Finset (Fin q))) (j : ℕ) := Fin (j+1) × ↥F
abbrev Letter (F : Finset (Finset (Fin q))) (C : Finset (Fin q)) (j : ℕ) (i : Pos F j) :=
  ↥(i.2.val \ C)
abbrev Blocks (F : Finset (Finset (Fin q))) (C : Finset (Fin q)) (j : ℕ) :=
  (i : Pos F j) → List (Letter F C j i)
def strip (L : Blocks F C j) (I : F) (r : Fin (j+1)) :=
  (L (r,I)).map Subtype.val
def readout (u : Fin j → C) (L : Blocks F C j) (I : F) :=
  inter (fun r => (u r).val) (strip L I)
def trace (F : Finset (Finset (Fin q))) (w : List (Fin q)) (I : F) :=
  w.filter (fun x => decide (x ∈ I.val))

lemma private_mem (L : Blocks F C j) (I : F) (r : Fin (j+1)) (x) (h : x ∈ strip L I r) :
    x ∈ I.val ∧ x ∉ C := by
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
  exact mem_sdiff.mp y.property

lemma recover (u : Fin j → C) (L : Blocks F C j) (I : F) :
    (readout u L I).filter (fun x => decide (x ∈ C)) = List.ofFn (fun i => (u i).val) := by
  unfold readout
  rw [inter_filter (fun x => decide (x ∈ C)) (fun r => (u r).val) (strip L I) (fun i => decide_eq_true (u i).property)]
  have e (r) : (strip L I r).filter (fun x => decide (x ∈ C)) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx => by simpa using (private_mem L I r x hx).2
  simp only [e,inter_clear]

lemma unique {u v : Fin j → C} {L K : Blocks F C j} (i : F)
    (eq : readout u L = readout v K) : u = v ∧ L = K := by
  have e := recover u L i
  rw [eq,recover,List.ofFn_inj] at e
  have eu : u = v := funext fun r => Subtype.ext (congrFun e r).symm
  subst v
  refine ⟨rfl,?_⟩
  funext z
  rcases z with ⟨r,I⟩
  have hv : strip L I = strip K I :=
    inter_unique C (fun r => (u r).val) _ _ (fun i => (u i).property)
      (fun r x hx => (private_mem L I r x hx).2) (fun r x hx => (private_mem K I r x hx).2)
      (congrFun eq I)
  exact (List.map_injective_iff.mpr Subtype.val_injective) (congrFun hv r)

lemma owner (hs : IsSunflower F C) {x : Fin q} {I J : F}
    (hi : x ∈ I.val) (hj : x ∈ J.val) (hx : x ∉ C) : I = J := by
  apply Subtype.ext
  by_contra hne
  exact hx (hs.2 I.val I.property J.val J.property hne ▸ mem_inter.mpr ⟨hi,hj⟩)

lemma cat_single {ι α : Type} (g : ι → List α) (i : ι)
    (hg : ∀ z, z ≠ i → g z = []) (w : List ι) (hw : w.Nodup) (hi : i ∈ w) :
    w.flatMap g = g i := by
  induction w with
  | nil => simp at hi
  | cons x w ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp hw
    rw [List.flatMap_cons]
    by_cases e : x = i
    · subst x
      rw [List.flatMap_eq_nil_iff.mpr (fun z hz => hg z fun he => a (he ▸ hz)),List.append_nil]
    rw [hg _ e,List.nil_append]
    exact ih b ((List.mem_cons.mp hi).resolve_left (Ne.symm e))

def collect (L : Blocks F C j) (r : Fin (j+1)) :=
  (univ : Finset F).toList.flatMap (fun I => strip L I r)

lemma length_collect (L : Blocks F C j) (r : Fin (j+1)) :
    (collect L r).length = ∑ I : F, (L (r,I)).length := by
  rw [collect,List.length_flatMap,←List.sum_toFinset _ (nodup_toList _),toList_toFinset]
  simp only [strip,List.length_map]

lemma keep_collect (hs : IsSunflower F C) (L : Blocks F C j) (I : F) (r : Fin (j+1)) :
    (collect L r).filter (fun x => decide (x ∈ I.val)) = strip L I r := by
  rw [collect,List.filter_flatMap]
  have keep : (strip L I r).filter (fun x => decide (x ∈ I.val)) = strip L I r :=
    List.filter_eq_self.mpr fun x hx => decide_eq_true (private_mem L I r x hx).1
  refine (cat_single _ I ?_ _ (nodup_toList _) (mem_toList.mpr (mem_univ I))).trans keep
  intro J hJ
  apply List.filter_eq_nil_iff.mpr
  intro x hx e
  obtain ⟨a,b⟩ := private_mem L J r x hx
  exact hJ (owner hs a (of_decide_eq_true e) b)

lemma realize (hs : IsSunflower F C) (u : Fin j → C) (L : Blocks F C j) :
    ∃ w : List (Fin q), w.length = j + ∑ z, (L z).length ∧ trace F w = readout u L := by
  refine ⟨inter (fun r => (u r).val) (collect L),?_,?_⟩
  · rw [inter_len,Fintype.sum_prod_type]
    simp only [length_collect]
  funext I
  unfold trace readout
  rw [inter_filter (fun x => decide (x ∈ I.val)) (fun r => (u r).val) (collect L) (fun r => decide_eq_true (hs.1 _ I.property (u r).property))]
  simp only [keep_collect hs]

def liftCore (L : Blocks F C j) : Blocks F C (j+1) :=
  fun i => Fin.cases [] (fun r => L (r,i.2)) i.1

lemma lift_total (L : Blocks F C j) :
    ∑ z, (liftCore L z).length = ∑ z, (L z).length := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fin.sum_univ_succ]
  simp [liftCore]

lemma lift_readout (u : Fin j → C) (L : Blocks F C j) (x : C) (I : F) :
    readout (Fin.cons x u : Fin (j+1) → C) (liftCore L) I = x.val :: readout u L I := by
  simp [readout,inter,strip,liftCore]
  rfl

def put (L : Blocks F C j) (x : Fin q) : Blocks F C j :=
  fun z => if h : z.1 = 0 ∧ x ∈ z.2.val \ C then ⟨x,h.2⟩ :: L z else L z

lemma put_total (hs : IsSunflower F C) (L : Blocks F C j) (x : Fin q)
    (hx : x ∉ C) (I : F) (hi : x ∈ I.val) :
    ∑ z, (put L x z).length = (∑ z, (L z).length)+1 := by
  have a (z : Pos F j) : (put L x z).length = (L z).length + if z = (0,I) then 1 else 0 := by
    have e : (z.1 = 0 ∧ x ∈ z.2.val \ C) ↔ z = (0,I) := by
      constructor
      · rintro ⟨b,h⟩
        exact Prod.ext b (owner hs (mem_sdiff.mp h).1 hi hx)
      · rintro rfl
        exact ⟨rfl,mem_sdiff.mpr ⟨hi,hx⟩⟩
    unfold put
    split
    · rename_i h
      rw [if_pos (e.mp h),List.length_cons]
    · rename_i h
      rw [if_neg (mt e.mpr h),Nat.add_zero]
  simp_rw [a,sum_add_distrib]
  simp

lemma put_readout (u : Fin j → C) (L : Blocks F C j) (x : Fin q) (hx : x ∉ C) (I : F) :
    readout u (put L x) I = if x ∈ I.val then x :: readout u L I else readout u L I := by
  have s (r : Fin j) : strip (put L x) I r.succ = strip L I r.succ := by simp [strip,put]
  have z : strip (put L x) I 0 = if x ∈ I.val then x :: strip L I 0 else strip L I 0 := by
    by_cases h : x ∈ I.val <;> simp [strip,put,h,hx]
  unfold readout
  cases j with
  | zero => exact z
  | succ j =>
    rw [inter,inter,z]
    simp only [s]
    split <;> rfl

lemma decompose (hc : F.biUnion id = univ) (hs : IsSunflower F C) (w : List (Fin q)) :
    ∃ (j : ℕ) (u : Fin j → C) (L : Blocks F C j),
      j + ∑ z, (L z).length = w.length ∧ readout u L = trace F w := by
  induction w with
  | nil =>
    refine ⟨0,Fin.elim0,fun _ => [],by simp,?_⟩
    funext I
    rfl
  | cons x w ih =>
    obtain ⟨j,u,L,tot,out⟩ := ih
    by_cases hx : x ∈ C
    · refine ⟨j+1, Fin.cons ⟨x,hx⟩ u, liftCore L,?_,?_⟩
      · rw [lift_total,List.length_cons]
        omega
      funext I
      rw [lift_readout,out]
      simp [trace,hs.1 _ I.property hx]
    have e : x ∈ F.biUnion id := hc.symm ▸ mem_univ x
    obtain ⟨I,hI,hi⟩ := mem_biUnion.mp e
    refine ⟨j,u,put L x,?_,?_⟩
    · rw [put_total hs L x hx ⟨I,hI⟩ hi,List.length_cons]
      omega
    funext J
    rw [put_readout u L x hx,out]
    simp [trace,List.filter_cons]

end TraceSlots
end
noncomputable section
namespace TraceSlots
variable {q n : ℕ} {F : Finset (Finset (Fin q))} {C : Finset (Fin q)}

abbrev Record (F : Finset (Finset (Fin q))) (C : Finset (Fin q)) (n : ℕ) :=
  Σ j : Fin (n+1), (Fin j.val → C) × Code (Letter F C j.val) (n-j.val)

def emit (d : Record F C n) := readout d.2.1 (unpack d.2.2)

lemma emit_injective (i : F) : Function.Injective (emit (F:=F) (C:=C) (n:=n)) := by
  rintro ⟨j,u,L⟩ ⟨k,v,D⟩ e
  change readout u (unpack L) = readout v (unpack D) at e
  have a := recover u (unpack L) i
  rw [e,recover] at a
  have jk : j = k := by
    apply Fin.ext
    simpa only [List.length_ofFn] using congrArg List.length a.symm
  subst k
  obtain ⟨rfl,h⟩ := unique i e
  rw [unpack_injective h]

lemma emit_range (hs : IsSunflower F C) (d : Record F C n) :
    ∃ w : Fin n → Fin q, trace F (List.ofFn w) = emit d := by
  rcases d with ⟨j,u,L⟩
  obtain ⟨w,len,e⟩ := realize hs u (unpack L)
  have wn : w.length = n := by
    rw [len,unpack_total,Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)]
  have same (l : List (Fin q)) (m : ℕ) (eq : l.length = m) :
      ∃ z : Fin m → Fin q, List.ofFn z = l := by
    subst m
    exact ⟨l.get,List.ofFn_get _⟩
  obtain ⟨z,hz⟩ := same w n wn
  exact ⟨z,by rw [hz]; exact e⟩

lemma emit_cover (hc : F.biUnion id = univ) (hs : IsSunflower F C) (w : Fin n → Fin q) :
    ∃ d : Record F C n, emit d = trace F (List.ofFn w) := by
  obtain ⟨j,u,L,len,e⟩ := decompose hc hs (List.ofFn w)
  rw [List.length_ofFn] at len
  have hn : j < n+1 := by omega
  obtain ⟨p,hp⟩ := pack L (k:=n-j) (by omega)
  refine ⟨⟨⟨j,hn⟩,u,p⟩,?_⟩
  change readout u (unpack p) = _
  rw [hp,e]

end TraceSlots
end
open Finset

theorem coloring_profile_sunflower_trace_encoding {q : ℕ} (F : Finset (Finset (Fin q)))
    (C : Finset (Fin q)) (n : ℕ) (hn : F.Nonempty)
    (hc : F.biUnion id = Finset.univ) (hs : IsSunflower F C) :
    coloring_profile_trace_count F n = Fintype.card (TraceSlots.Record F C n) := by
  obtain ⟨I,hI⟩ := hn
  unfold coloring_profile_trace_count
  symm
  rw [←Finset.card_univ]
  refine Finset.card_bij (fun d _ => TraceSlots.emit d) ?_ ?_ ?_
  · intro d _
    obtain ⟨w,e⟩ := TraceSlots.emit_range hs d
    exact Finset.mem_image.mpr ⟨w,Finset.mem_univ _,e⟩
  · exact fun _ _ _ _ h => TraceSlots.emit_injective ⟨I,hI⟩ h
  intro w hw
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨d,hd⟩ := TraceSlots.emit_cover hc hs v
  exact ⟨d,Finset.mem_univ _,hd⟩
