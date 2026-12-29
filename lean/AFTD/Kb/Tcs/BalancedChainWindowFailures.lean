import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainEditedWindow
import AFTD.Kb.Tcs.BalancedChainRecoveryTransfer
import AFTD.Kb.Tcs.BalancedChainLocalLaw
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.BalancedChainLocalLosses

/-!
# balanced_chain_window_failures

Topic: combinatorics   Node: 7240d1442709

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444. The size gap in §7 of arXiv:2612.39219. Finite sign edits and counts of paths through central even layers.

For n=2d and N=⌈d/4⌉ fix a window of 2D steps ending no later than time 3N−3. Give each d-subset a reference path of balanced even vertices on this window whenever its failure set is nonempty. Count pairs of times s,b satisfying the width, distance and ball conditions in BCWindow.legal for which the edited path required by BCWindow.repair does not exist. If 2R≤D, 8D≤Q and 32(8PD+H)≤N, their total product weight is at most 289^H J² ((2R)² + (2D+1) J P₀ L) times the mass of the d-slice.
-/

namespace BCWindow
open Finset
variable {n : ℕ}

def band (G : Family n) (Z : Face n) (H : ℕ) (t : ℤ) : Family n :=
  (row G t).filter fun y => |ht Z y| ≤ (H:ℤ)

noncomputable def cut (J : ℕ) (V : Family n) : Family n :=
  if V.card ≤ J then V else ∅

lemma cut_le (J : ℕ) (V : Family n) : (cut J V).card ≤ J := by
  unfold cut
  split
  · assumption
  simp

lemma sub_cut (J : ℕ) (V : Family n) : cut J V ⊆ V := by
  unfold cut
  split
  · exact Subset.refl _
  exact empty_subset _

lemma longest (G : Family n) (Z : Face n) (a b : ℤ) (ab : a ≤ b) (R : Face n) :
    ∃ (e : ℤ) (Y : ℤ → Face n), Monotone Y ∧ e ≤ b ∧
      ∀ u ∈ Icc a b, ∀ X, path G Z a u X → X a = R →
        u ≤ e ∧ path G Z a e Y ∧ Y a = R := by
  classical
  let T := (Icc a b).filter fun u => ∃ X, path G Z a u X ∧ X a = R
  by_cases h : T.Nonempty
  · obtain ⟨he,Y,yp,yr⟩ := mem_filter.mp (show T.max' h ∈ T from max'_mem _ h)
    refine ⟨T.max' h,Y,yp.1,(mem_Icc.mp he).2,?_⟩
    intro u hu X p r
    exact ⟨le_max' T u (mem_filter.mpr ⟨hu,X,p,r⟩),yp,yr⟩
  refine ⟨a,fun _ => R,monotone_const,ab,?_⟩
  intro u hu X p r
  exact (h ⟨u,mem_filter.mpr ⟨hu,X,p,r⟩⟩).elim

lemma swap_bounds (G : Family n) (Z F C : Face n)
    (d : Disjoint F Z) (sub : C ⊆ Z) (sz : C.card = F.card)
    (H : ℕ) (cap : F.card ≤ H) (t : ℤ) :
    ((Z \ C) ∪ F).card = Z.card ∧
    band G ((Z \ C) ∪ F) H t ⊆ band G Z (2*H) t := by
  have dj : Disjoint (Z \ C) F := d.symm.mono_left sdiff_subset
  refine ⟨by rw [card_union_of_disjoint dj,← sz,card_sdiff_add_card_eq_card sub],?_⟩
  intro A ha
  obtain ⟨a,small⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨a,?_⟩
  have e : A ∩ ((Z \ C) ∪ F) = ((A ∩ Z) \ C) ∪ (A ∩ F) := by
    ext x
    simp [and_or_left,and_assoc]
  have s : ((A ∩ Z) \ C) ⊆ Z \ C := sdiff_subset_sdiff inter_subset_right (Subset.refl _)
  have b : (A ∩ F).card ≤ F.card := card_le_card inter_subset_right
  have c : ((A ∩ Z) \ C).card ≤ (A ∩ Z).card := card_le_card sdiff_subset
  have u := card_le_card_sdiff_add_card (s := A ∩ Z) (t := C)
  simp only [ht,e,card_union_of_disjoint (dj.mono s inter_subset_right),abs_le] at small ⊢
  omega

lemma on_ball (G : Family n) (S A Z F C : Face n)
    (r : ℕ) (d : dist S A ≤ r) (g : A ∈ G)
    (pool : C ⊆ (Z \ S) \ marks G S r) :
    ∀ x ∈ A, x ∈ (Z \ C) ∪ F ↔ x ∈ Z ∨ x ∈ F := by
  intro x hx
  have notC : x ∉ C := by
    intro e
    obtain ⟨z,h⟩ := mem_sdiff.mp (pool e)
    exact h (mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨g,d⟩,
      mem_union_right _ (mem_sdiff.mpr ⟨hx,(mem_sdiff.mp z).2⟩)⟩)
  simp [notC]

lemma before_edit (G : Family n) (Z F C : Face n) (X : ℤ → Face n)
    (a s : ℤ) (h : path G Z a s X)
    (sf : Disjoint (X s) F) (sc : Disjoint (X s) C) :
    path G ((Z \ C) ∪ F) a s X := by
  refine ⟨h.1,?_⟩
  intro t ht'
  obtain ⟨g,y,z⟩ := h.2 t ht'
  have eq : X t ∩ ((Z \ C) ∪ F) = X t ∩ Z := by
    ext x
    by_cases m : x ∈ X t
    · have xs := h.1 (mem_Icc.mp ht').2 m
      simp [m,disjoint_left.mp sf xs,disjoint_left.mp sc xs]
    simp [m]
  exact ⟨g,y,by rwa [eq]⟩

lemma cap_swap (G : Family n) (Z E : Face n) (a b : ℤ) (X : ℤ → Face n)
    (H J : ℕ) (h : path G Z a b X) (t : ℤ) (ht' : t ∈ Icc a b)
    (sub : band G E H t ⊆ band G Z (2*H) t)
    (small : (band G Z (2*H) t).card ≤ J) (be : |ht E (X t)| ≤ H) :
    X t ∈ cut J (band G E H t) := by
  have bound := (card_le_card sub).trans small
  rw [cut,if_pos bound]
  obtain ⟨l,u⟩ := mem_Icc.mp ht'
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨(h.2 t ht').1,(path_time h t l u).1⟩,be⟩

lemma cut_width (G : Family n) (Z E : Face n) (t : ℤ) (H J : ℕ)
    (sub : band G E H t ⊆ band G Z (2*H) t)
    (small : (band G Z (2*H) t).card ≤ J) :
    row (pop G E 0) t ⊆ cut J (band G E H t) := by
  rw [cut,if_pos ((card_le_card sub).trans small)]
  intro y hy
  obtain ⟨p,u⟩ := mem_filter.mp hy
  obtain ⟨g,e⟩ := mem_filter.mp p
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨g,u⟩,by simp [e]⟩

end BCWindow

namespace BCWindow
open Finset
variable {n : ℕ}

def light (G : Family n) (Z : Face n) (H J : ℕ) (t : ℤ) :=
  (band G Z (2*H) t).card ≤ J

def endpoint (G : Family n) (Z : Face n) (X : ℤ → Face n) (H D P₀ : ℕ) (b : ℤ) : Prop :=
  ∀ y ∈ band G Z H b, dist (X b) y ≤ 8*D → dist (X b) y ≤ P₀

def legal (G : Family n) (Z : Face n) (X : ℤ → Face n)
    (a s b : ℤ) (K L D R Q P H J P₀ : ℕ) : Prop :=
  a ≤ s ∧ s ≤ a+D ∧ s+L ≤ b ∧ b ≤ s+2*R ∧
  light G Z H J a ∧ light G Z H J s ∧ light G Z H J b ∧
  (marks G (X s) (K+2*L)).card ≤ H ∧ (ball G (X s) (2*Q+4)).card ≤ P ∧
  endpoint G Z X H D P₀ b

lemma pool_size {N d : ℕ} (nd : 4*N ≤ d+3) (dn : d ≤ 4*N) (G : Family (2*d)) (Z : Face (2*d)) (hz : Z.card = d)
    (S : Face (2*d)) (small : (S ∩ Z).card + 3 ≤ 3*N)
    (D Q P H : ℕ) (dq : 8*D ≤ Q) (cutoff : 32*(P*(8*D)+H) ≤ N)
    (cap : (ball G S (2*Q+4)).card ≤ P) :
    2*d + 32*H ≤ 32*((Z \ S) \ marks G S (8*D)).card := by
  have sub : ball G S (8*D) ⊆ ball G S (2*Q+4) := by
    intro y hy
    obtain ⟨g,d⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨g,by omega⟩
  have w := (marks_size _ _ _).trans (Nat.mul_le_mul_right _ ((card_le_card sub).trans cap))
  have c := card_sdiff_add_card_inter Z S
  rw [inter_comm] at c
  have b := card_le_card_sdiff_add_card (s := Z \ S) (t := marks G S (8*D))
  omega

lemma edit_on_path (G : Family n) (Z F C : Face n)
    (a s b : ℤ) (D : ℕ) (as' : a ≤ s) (sb : s ≤ b) (ba : b ≤ a+2*D)
    (X Y : ℤ → Face n) (h : path G Z a b X)
    (k : path G ((Z \ C) ∪ F) a b Y) (eq : X a = Y a)
    (pool : C ⊆ (Z \ X s) \ marks G (X s) (8*D)) :
    ∀ x ∈ Y b, x ∈ (Z \ C) ∪ F ↔ x ∈ Z ∨ x ∈ F := by
  have d := paths_dist h k eq s b as' sb (as'.trans sb) le_rfl
  exact on_ball G (X s) (Y b) Z F C (8*D) (by omega)
    (k.2 b (mem_Icc.mpr ⟨as'.trans sb,le_rfl⟩)).1 pool

lemma end_gap (G : Family n) (Z E F : Face n)
    (a b : ℤ) (X Y : ℤ → Face n) (h : path G Z a b X) (k : path G E a b Y)
    (eq : X a = Y a) (H D P₀ : ℕ) (ab : a ≤ b) (ba : b ≤ a+2*D)
    (d : Disjoint Z F) (cap : F.card ≤ H)
    (edit : ∀ x ∈ Y b, x ∈ E ↔ x ∈ Z ∨ x ∈ F)
    (gap : endpoint G Z X H D P₀ b) :
    (Y b \ X b).card ≤ P₀ := by
  have e := edit_count Z E F (Y b) d edit
  have q : (Y b ∩ F).card ≤ H := (card_le_card inter_subset_right).trans cap
  obtain ⟨g,_,p⟩ := k.2 b (mem_Icc.mpr ⟨ab,le_rfl⟩)
  have t := (path_time k b ab le_rfl).1
  have hy : Y b ∈ band G Z H b := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨g,t⟩,?_⟩
    rw [abs_le]
    unfold ht
    omega
  have r := paths_dist h k eq b b ab le_rfl ab le_rfl
  exact (Nat.le_add_left _ _).trans (gap _ hy (by omega))

lemma step_width (G : Family n) (Z E F : Face n)
    (a b : ℤ) (X : ℤ → Face n) (h : path G Z a b X)
    (H J : ℕ) (ab : a ≤ b) (d : Disjoint Z F) (cap : F.card ≤ H)
    (edit : ∀ x ∈ X b, x ∈ E ↔ x ∈ Z ∨ x ∈ F)
    (sub : band G E H b ⊆ band G Z (2*H) b) (small : light G Z H J b) :
    X b ∈ cut J (band G E H b) := by
  refine cap_swap G Z E a b X H J h b (mem_Icc.mpr ⟨ab,le_rfl⟩) sub small ?_
  have e := edit_count Z E F (X b) d edit
  have q : (X b ∩ F).card ≤ H := (card_le_card inter_subset_right).trans cap
  have z := (h.2 b (mem_Icc.mpr ⟨ab,le_rfl⟩)).2.2
  have t := (path_time h b ab le_rfl).1
  unfold ht
  rw [abs_le]
  omega
end BCWindow

open Finset BCWindow in
set_option maxHeartbeats 4200000 in
theorem balanced_chain_window_failures {N d : ℕ} (nd : 4*N ≤ d+3) (dn : d ≤ 4*N) (np : 0 < d)
    (G : Family (2*d)) (p : Fin (2*d) → ℝ) (hp : ∀ i, 1/4 ≤ p i ∧ p i ≤ 3/4)
    (K L D R Q P H J P₀ : ℕ) (rd : 2*R ≤ D) (dq : 8*D ≤ Q)
    (cutoff : 32*(P*(8*D)+H) ≤ N)
    (a : ℤ) (maxA : a+2*D ≤ 3*N-3)
    (X : Face (2*d) → ℤ → Face (2*d)) (A : Face (2*d) → Finset (ℤ × ℤ))
    (fail : ∀ Z ∈ BCWindow.slice (2*d) d, ∀ s b, (s,b) ∈ A Z →
      BCWindow.path G Z a (a+2*D) (X Z) ∧ legal G Z (X Z) a s b K L D R Q P H J P₀ ∧
      ¬repair G Z (X Z) a s b K L) :
    sumP p d (fun Z => (A Z).card) ≤ 289^H * ((∑ Z ∈ BCWindow.slice (2*d) d, mass p Z) *
      (J * ((2*R)*(2*R) + (2*D+1)*(J*(P₀*L))) * J : ℕ)) := by
  classical
  let W := Icc a (a+2*D)
  let Ω := BCWindow.slice (2*d) d
  let V := fun E t => cut J (band G E H t)
  let I := fun E => cut J (row (pop G E 0) a)
  let pool := fun S => if (marks G S (K+2*L)).card ≤ H then marks G S (K+2*L) else ∅
  have size (S) : (pool S).card ≤ H := by
    unfold pool
    split
    · assumption
    simp
  choose e Y long using (fun E T => longest G E a (a+2*D) (by omega) T)
  have wc : W.card = 2*D+1 := by unfold W; rw [Int.card_Icc]; omega
  rw [← wc]
  refine balanced_chain_recovery_transfer (by omega) p hp H L (2*R) J P₀ Ω W A X
    pool size I V e Y (fun E _ => cut_le _ _) (fun E _ t => cut_le _ _)
    (fun E _ T _ => (long E T).1) ?_
  intro Z hz s b hsb
  obtain ⟨h,good,no⟩ := fail Z hz s b hsb
  obtain ⟨sa,sd,sb,br,smA,smS,smB,mk,cb,gap⟩ := good
  have su : s ≤ b := by omega
  have ab := sa.trans su
  have ba : b ≤ a+2*D := by omega
  let F := force G Z (X Z) a s (K+2*L)
  let T := X Z a
  let C := (Z \ X Z s) \ marks G (X Z s) (8*D)
  have fm : F ⊆ marks G (X Z s) (K+2*L) := sdiff_subset.trans sdiff_subset
  have fH : F.card ≤ H := (card_le_card fm).trans mk
  have fs : F ⊆ pool (X Z s) := by unfold pool; rwa [if_pos mk]
  have dz : Disjoint Z F := disjoint_left.mpr fun x xz xf =>
    (mem_sdiff.mp (mem_sdiff.mp xf).1).2 xz
  have df : Disjoint (X Z s) F := disjoint_left.mpr fun x xs xf =>
    (mem_sdiff.mp xf).2 (mem_union_left _ xs)
  have dc : Disjoint (X Z s) C := disjoint_left.mpr fun x xs xc =>
    (mem_sdiff.mp (mem_sdiff.mp xc).1).2 xs
  have cz : C ⊆ Z := sdiff_subset.trans sdiff_subset
  have sz : (X Z s ∩ Z).card + 3 ≤ 3*N := by
    have := (h.2 s (mem_Icc.mpr ⟨sa,by omega⟩)).2.2
    omega
  have reserve := pool_size nd dn G Z (mem_filter.mp hz).2 (X Z s) sz D Q P H dq cutoff cb
  refine ⟨mem_Icc.mpr ⟨ab,ba⟩,sb,by omega,F,fs,dz.symm,C,cz,?_,?_⟩
  · change 2*d + 32*H ≤ 32*C.card at reserve
    omega
  intro B bc eq
  let E := (Z \ B) ∪ F
  have bz := bc.trans cz
  obtain ⟨ez,_⟩ := swap_bounds G Z F B dz.symm bz eq H fH a
  have sub (t) : band G E H t ⊆ band G Z (2*H) t :=
    (swap_bounds G Z F B dz.symm bz eq H fH t).2
  have pre : BCWindow.path G E a s (X Z) := before_edit G Z F B (X Z) a s
    (subpath h le_rfl (su.trans ba)) df (dc.mono_right bc)
  have start : T ∈ row (pop G E 0) a := row_level pre le_rfl sa
  have smallI : (row (pop G E 0) a).card ≤ J :=
    (card_le_card (cut_width G Z E a H J (sub a) smA)).trans (cut_le _ _)
  have ti : T ∈ I E := by unfold I; rwa [cut,if_pos smallI]
  refine ⟨mem_filter.mpr ⟨mem_univ _,ez.trans (mem_filter.mp hz).2⟩,
    cut_width G Z E s H J (sub s) smS (row_level pre sa le_rfl),T,ti,?_⟩
  obtain ⟨se,py,yt⟩ := (long E T).2.2 s (mem_Icc.mpr ⟨sa,su.trans ba⟩) (X Z) pre rfl
  refine ⟨se,?_⟩
  rcases lt_or_ge (e E T) b with stop|be
  · exact Or.inl stop
  have xb := subpath h (le_refl a) ba
  have yb := subpath py (le_refl a) be
  have eq0 : X Z a = Y E T a := yt.symm
  have edit := edit_on_path G Z F B a s b D sa su ba (X Z) (Y E T) xb yb eq0 bc
  have distB := end_gap G Z E F a b (X Z) (Y E T) xb yb eq0 H D P₀ ab ba dz fH edit gap
  have editX := on_ball G (X Z s) (X Z b) Z F B (8*D)
    (by have := path_dist xb s b sa su le_rfl; omega)
    (xb.2 b (mem_Icc.mpr ⟨ab,le_rfl⟩)).1 bc
  exact Or.inr ⟨be,X Z b,step_width G Z E F a b (X Z) xb H J ab dz fH editX (sub b) smB,
    distB,fun ok => no ⟨Y E T,E,yb,eq0,edit,ok⟩⟩
