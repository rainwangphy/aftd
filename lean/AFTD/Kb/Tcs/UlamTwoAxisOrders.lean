import AFTD.Prelude
import AFTD.Kb.Tcs.UlamRelabelingAnticode
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_two_axis_orders

Topic: combinatorics   Node: 9024d035d746

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/orders-3959.md

Let Q be a pool of labels in Fin n, x a member of Q and y,z distinct labels of Fin n. Let a,b be words and F a family. Suppose each c in F satisfies at least one of three alternatives. Either Same a c (Q.erase x), or both Same a c (Q.erase y) and Same b c (Q.erase z), or both Same a c (Q.erase z) and Same b c (Q.erase y). Then (F.image (fun c => UPoint.read c Q)).card ≤ Q.card + 4.
-/

open Finset UBound UPoint
namespace UTwoAxis
variable {n : ℕ} {Q : Pool n} {x y z : Fin n} {a b : Word n}

-- Count orders rather than their extensions outside Q.
private lemma count_by (Q : Pool n) (F : Fam n) (k : ℕ) (key : Word n → ℕ)
    (small : ∀ c ∈ F, key c < k)
    (restore : ∀ c ∈ F, ∀ d ∈ F, key c = key d → Same c d Q) :
    (F.image (fun c => UPoint.read c Q)).card ≤ k := by
  classical
  have pick (l : ℕ) : ∃ c : Word n, (∃ d ∈ F, key d = l) → c ∈ F ∧ key c = l := by
    by_cases h : ∃ d ∈ F, key d = l
    · obtain ⟨d,hd,dl⟩ := h
      exact ⟨d,fun _ => ⟨hd,dl⟩⟩
    exact ⟨1,fun e => (h e).elim⟩
  choose c hc using pick
  rw [← card_range k]
  apply card_le_card_of_surjOn (fun l => UPoint.read (c l) Q)
  intro v hv
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
  obtain ⟨cf,cd⟩ := hc (key d) ⟨d,hd,rfl⟩
  exact ⟨key d,mem_range.mpr (small d hd),read_same (restore _ cf _ hd cd)⟩

lemma single (xq : x ∈ Q) (F : Fam n)
    (stay : ∀ c ∈ F, Same a c (Q.erase x)) :
    (F.image (fun c => UPoint.read c Q)).card ≤ Q.card := by
  apply count_by Q F Q.card (fun c => tag c (Q.erase x) x)
  · intro c _
    have h := tag_lt (i:=c) (notMem_erase x Q)
    rwa [card_erase_add_one xq] at h
  intro c hc d hd e
  have h : Same c d ((insert x (Q.erase x)).erase x) := by
    rw [insert_erase xq]
    exact (stay c hc).symm.trans (stay d hd)
  have res := tag_restore (notMem_erase x Q) (mem_insert_self x _) h e
  rwa [insert_erase xq] at res

-- The two restrictions fix every comparison except that of y and z.
private lemma combine (yz : y ≠ z) (hy : Same a b (Q.erase y))
    (hz : Same a b (Q.erase z))
    (keep : pos a y < pos a z ↔ pos b y < pos b z) : Same a b Q := by
  intro u hu v hv
  by_cases uy : u = y
  · subst u
    by_cases vz : v = z
    · subst v
      exact keep
    exact hz y (mem_erase.mpr ⟨yz,hu⟩) v (mem_erase.mpr ⟨vz,hv⟩)
  by_cases vy : v = y
  · subst v
    by_cases uz : u = z
    · subst u
      have left : pos a y ≠ pos a z := fun h => yz (a.symm.injective (Fin.ext h))
      have right : pos b y ≠ pos b z := fun h => yz (b.symm.injective (Fin.ext h))
      omega
    exact hz u (mem_erase.mpr ⟨uz,hu⟩) y (mem_erase.mpr ⟨yz,hv⟩)
  exact hy u (mem_erase.mpr ⟨uy,hu⟩) v (mem_erase.mpr ⟨vy,hv⟩)

lemma pair (yz : y ≠ z) (F : Fam n)
    (stay : ∀ c ∈ F, Same a c (Q.erase y) ∧ Same b c (Q.erase z)) :
    (F.image (fun c => UPoint.read c Q)).card ≤ 2 := by
  apply count_by Q F 2 (fun c => if pos c y < pos c z then 0 else 1)
  · intro c _
    split <;> decide
  intro c hc d hd e
  refine combine yz ((stay c hc).1.symm.trans (stay d hd).1)
    ((stay c hc).2.symm.trans (stay d hd).2) ?_
  change (if pos c y < pos c z then 0 else 1 : ℕ) =
    (if pos d y < pos d z then 0 else 1 : ℕ) at e
  split_ifs at e <;> omega

end UTwoAxis

theorem ulam_two_axis_orders {n : ℕ} (Q : Pool n) (x y z : Fin n) (xq : x ∈ Q)
    (yz : y ≠ z) (a b : Word n) (F : Fam n)
    (cover : ∀ c ∈ F, Same a c (Q.erase x) ∨
      (Same a c (Q.erase y) ∧ Same b c (Q.erase z)) ∨
      (Same a c (Q.erase z) ∧ Same b c (Q.erase y))) :
    (F.image (fun c => UPoint.read c Q)).card ≤ Q.card + 4 := by
  classical
  let X := F.filter (fun c => Same a c (Q.erase x))
  let Y := F.filter (fun c => Same a c (Q.erase y) ∧ Same b c (Q.erase z))
  let Z := F.filter (fun c => Same a c (Q.erase z) ∧ Same b c (Q.erase y))
  let order (c : Word n) := UPoint.read c Q
  have sub : F ⊆ X ∪ Y ∪ Z := by
    intro c hc
    rcases cover c hc with h|h|h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hc,h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hc,h⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hc,h⟩)
  have hx : (X.image order).card ≤ Q.card :=
    UTwoAxis.single (a:=a) xq X (fun _ h => (mem_filter.mp h).2)
  have hy : (Y.image order).card ≤ 2 :=
    UTwoAxis.pair (Q:=Q) (a:=a) (b:=b) yz Y (fun _ h => (mem_filter.mp h).2)
  have hz : (Z.image order).card ≤ 2 :=
    UTwoAxis.pair (Q:=Q) (a:=a) (b:=b) yz.symm Z (fun _ h => (mem_filter.mp h).2)
  have allOrders := card_le_card (image_mono order sub)
  rw [image_union,image_union] at allOrders
  have first := card_union_le (X.image order) (Y.image order)
  have second := card_union_le (X.image order ∪ Y.image order) (Z.image order)
  change (F.image order).card ≤ Q.card + 4
  omega
