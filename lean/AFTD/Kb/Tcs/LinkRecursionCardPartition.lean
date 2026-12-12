import AFTD.Prelude

/-!
# link_recursion_card_partition

Topic: combinatorics   Node: 34dad5919533

Provenance: helper lemma. folklore

Let F be a finite family of finite sets over a type with decidable equality, and let v be an element. Let F0 = F.filter (fun e => v ∉ e) and F1 = (F.filter (fun e => v ∈ e)).image (fun e => e.erase v). Then F.card = F0.card + F1.card.
-/

/-- The cardinality of a hypergraph family is the sum of the sizes of its deletion and link at any vertex. -/
theorem link_recursion_card_partition {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (v : α) :
    let F0 := F.filter (fun e => v ∉ e)
    let F1 := (F.filter (fun e => v ∈ e)).image (fun e => e.erase v)
    F.card = F0.card + F1.card := by
  intro F0 F1
  have h_inj : Set.InjOn (fun (e : Finset α) => e.erase v) ↑(F.filter (fun e => v ∈ e)) := by
    intro e1 h1 e2 h2 heq
    rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
    dsimp only at heq
    rw [← Finset.insert_erase h1.2, ← Finset.insert_erase h2.2, heq]
  have h_card1 : F1.card = (F.filter (fun e => v ∈ e)).card := by
    change ((F.filter (fun e => v ∈ e)).image (fun e => e.erase v)).card = _
    exact Finset.card_image_of_injOn h_inj
  rw [h_card1]
  change F.card = (F.filter (fun e => v ∉ e)).card + (F.filter (fun e => v ∈ e)).card
  rw [add_comm]
  exact (Finset.card_filter_add_card_filter_not (fun e => v ∈ e)).symm
