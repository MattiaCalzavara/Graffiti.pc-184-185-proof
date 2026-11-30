-- Adapted from the MIT-licensed Calzavara graph library. See LICENSE.
import Std

namespace Common184185

abbrev VSet (n : Nat) := Fin n → Prop
abbrev Sub {α : Type} (s t : α → Prop) := ∀ x, s x → t x
def single {α : Type} (a : α) (x : α) : Prop := x = a
def ins {α : Type} (a : α) (s : α → Prop) (x : α) : Prop := x = a ∨ s x
def union {α : Type} (s t : α → Prop) (x : α) : Prop := s x ∨ t x
def erase {α : Type} (s : α → Prop) (a x : α) : Prop := s x ∧ x ≠ a
def support {α : Type} (l : List α) (x : α) : Prop := x ∈ l
def full {α : Type} : α → Prop := fun _ => True

theorem setext {α : Type} {s t : α → Prop} (h : ∀ x, s x ↔ t x) : s = t :=
  funext fun x => propext (h x)

noncomputable def tally {α : Type} (s : α → Prop) (l : List α) : Nat := by
  classical exact l.countP (fun x => decide (s x))

noncomputable def card {n} (s : VSet n) := tally s (List.finRange n)

@[simp] theorem tally_nil {α} (s : α → Prop) : tally s [] = 0 := by simp [tally]

theorem tally_cons {α} (s : α → Prop) (x : α) (l : List α) :
    tally s (x :: l) = tally s l + @ite _ (s x) (Classical.propDecidable _) 1 0 := by
  classical simp [tally, List.countP_cons]

theorem card_mono {s t : VSet n} (h : Sub s t) : card s ≤ card t := by
  classical
  apply List.countP_mono_left
  simpa using fun x (_ : x ∈ List.finRange n) => h x

@[simp] theorem card_full : card (@full (Fin n)) = n := by
  classical
  unfold card tally
  calc
    _ = (List.finRange n).length := by
      apply List.countP_eq_length.mpr
      intro _ _
      exact decide_eq_true True.intro
    _ = n := List.length_finRange

theorem card_le (s : VSet n) : card s ≤ n := by
  exact Nat.le_trans (card_mono (s := s) (t := full) (fun _ _ => True.intro)) (Nat.le_of_eq card_full)

theorem card_union {s t : VSet n} (h : ∀ x, s x → ¬ t x) :
    card (union s t) = card s + card t := by
  unfold card
  generalize List.finRange n = l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [tally_cons, tally_cons, tally_cons, ih]
    by_cases hs : s a <;> by_cases ht : t a <;> simp_all [union] <;> omega

@[simp] theorem card_single (a : Fin n) : card (single a) = 1 := by
  classical
  have aux (l : List (Fin n)) (h : l.Nodup) :
      tally (single a) l = if a ∈ l then 1 else 0 := by
    induction l with
    | nil => simp
    | cons x l ih =>
      obtain ⟨hn, hd⟩ := List.nodup_cons.mp h
      rw [tally_cons, ih hd]
      by_cases hx : x = a <;> by_cases ha : a ∈ l <;> simp_all [single, eq_comm]
  simpa [card, List.mem_finRange] using aux (List.finRange n) (List.nodup_finRange n)

theorem card_ins {s : VSet n} {a : Fin n} (ha : ¬s a) :
    card (ins a s) = card s + 1 := by
  have hh : ∀ x, single a x → ¬s x := by intro x hx; change x = a at hx; simpa [hx]
  change card (union (single a) s) = card s + 1
  rw [card_union hh, card_single, Nat.add_comm]

theorem card_erase {s : VSet n} {a : Fin n} (ha : s a) :
    card (erase s a) + 1 = card s := by
  have he : ins a (erase s a) = s := setext fun x => by
    by_cases h : x = a <;> simp_all [ins, erase]
  have hh : ¬ erase s a a := by simp [erase]
  rw [←card_ins hh, he]

theorem card_strict {s t : VSet n} (h : Sub s t) {a} (ht : t a) (hs : ¬s a) :
    card s < card t := by
  have hx : Sub (ins a s) t := by intro v hv; rcases hv with rfl | hv; exact ht; exact h _ hv
  have := card_mono hx
  rw [card_ins hs] at this
  omega

theorem eq_of_sub_card {s t : VSet n} (h : Sub s t) (hc : card t ≤ card s) : s = t := by
  apply setext
  intro a
  refine ⟨h a, fun ht => ?_⟩
  apply Classical.byContradiction
  intro hs
  have := card_strict h ht hs
  omega

theorem card_compl (s : VSet n) : card s + card (fun x => ¬s x) = n := by
  have h := card_union (s := s) (t := fun x => ¬s x) (fun _ h hn => hn h)
  have he : union s (fun x => ¬s x) = full := setext fun _ => by simp [union, full, Classical.em]
  rw [←h, he, card_full]

theorem card_list {l : List (Fin n)} (hl : l.Nodup) : card (support l) = l.length := by
  induction l with
  | nil => simp [support, card, tally]
  | cons a l ih =>
    obtain ⟨ha, hd⟩ := List.nodup_cons.mp hl
    have he : support (a :: l) = ins a (support l) := setext fun _ => by simp [support, ins]
    rw [he, card_ins (s := support l) ha, ih hd, List.length_cons]

/-- Greatest candidate at most the bound, or zero if none exists. See `maximum_mem` for attainment given a bounded witness. -/
noncomputable def maximum (p : Nat → Prop) : Nat → Nat
  | 0 => 0
  | k + 1 => @ite _ (p (k+1)) (Classical.propDecidable _) (k+1) (maximum p k)

theorem maximum_le (p : Nat → Prop) (k : Nat) : maximum p k ≤ k := by
  induction k with
  | zero => simp [maximum]
  | succ k ih => unfold maximum; split <;> omega

theorem le_maximum {p : Nat → Prop} {j k : Nat} (hj : p j) (hk : j ≤ k) :
    j ≤ maximum p k := by
  induction k with
  | zero => simp_all [maximum]
  | succ k ih =>
    unfold maximum
    split
    · exact hk
    · next hn =>
        apply ih
        have : j ≠ k+1 := fun h => hn (h ▸ hj)
        omega

theorem maximum_mem {p : Nat → Prop} {k j : Nat} (hj : p j) (hk : j ≤ k) :
    p (maximum p k) := by
  induction k with
  | zero => have : j = 0 := by omega
            simpa [maximum, this] using hj
  | succ k ih =>
    unfold maximum
    split
    · assumption
    · next hn =>
        apply ih
        have : j ≠ k+1 := fun h => hn (h ▸ hj)
        omega

theorem bounded_argmax {α : Type} {P : α → Prop} (w : α → Nat) (b : Nat)
    (hb : ∀ x, P x → w x ≤ b) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → w y ≤ w x := by
  obtain ⟨y, hy⟩ := h
  let p := fun j => ∃ x, P x ∧ w x = j
  have hm := maximum_mem (p := p) (j := w y) (k := b) ⟨y, hy, rfl⟩ (hb y hy)
  obtain ⟨x, hx, hval⟩ := hm
  refine ⟨x, hx, fun z hz => ?_⟩
  rw [hval]
  exact le_maximum (p := p) ⟨z, hz, rfl⟩ (hb z hz)

theorem exists_least {p : Nat → Prop} (h : ∃ a, p a) :
    ∃ a, p a ∧ ∀ b, p b → a ≤ b := by
  obtain ⟨a, ha⟩ := h
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases he : ∃ b, b < a ∧ p b
    · obtain ⟨b, hba, hb⟩ := he
      exact ih b hba hb
    · exact ⟨a, ha, fun b hb => by apply Nat.le_of_not_gt; intro h; exact he ⟨b, h, hb⟩⟩

end Common184185
