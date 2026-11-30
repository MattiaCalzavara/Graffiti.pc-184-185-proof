-- Adapted from the MIT-licensed Calzavara graph library. See LICENSE.
import Common184185.Graph

namespace Common184185.Graph
variable {G : Graph n} {a b c : Fin n}

-- Reflexive steps allow padding. Thus Steps k means distance at most k.
inductive Steps (G : Graph n) (a : Fin n) : Nat → Fin n → Prop
  | zero : Steps G a 0 a
  | next {k : Nat} {b c : Fin n} (p : Steps G a k b) (e : G.Step b c) : Steps G a (k+1) c

theorem steps_zero : G.Steps a 0 b ↔ a = b := ⟨by rintro h; cases h; rfl, by rintro rfl; exact .zero⟩
theorem steps_one : G.Steps a 1 b ↔ G.Step a b := by
  constructor
  · intro h; cases h with | next p e => cases p; exact e
  · exact fun h => Steps.zero.next h

theorem Steps.add (p : G.Steps a i b) (q : G.Steps b j c) : G.Steps a (i+j) c := by
  induction q with
  | zero => exact p
  | next _ e ih => exact ih.next e

theorem Steps.rev (p : G.Steps a i b) : G.Steps b i a := by
  induction p with
  | zero => exact .zero
  | next _ e ih => simpa [Nat.add_comm] using (steps_one.mpr e.rev).add ih

theorem steps_refl (G : Graph n) (a : Fin n) (k : Nat) : G.Steps a k a := by
  induction k with
  | zero => exact .zero
  | succ _ ih => exact ih.next (.inl rfl)

theorem Steps.mono (p : G.Steps a i b) (h : i ≤ j) : G.Steps a j b := by
  have := p.add (steps_refl G b (j-i))
  simpa [show i+(j-i)=j by omega] using this

theorem steps_add_iff : G.Steps a (i+j) c ↔ ∃ b, G.Steps a i b ∧ G.Steps b j c := by
  refine ⟨?_,fun ⟨_,p,q⟩ => p.add q⟩
  induction j generalizing c with
  | zero => exact fun p => ⟨_,p,.zero⟩
  | succ j ih =>
    intro h
    cases h with
    | next p e =>
      obtain ⟨w,h₁,h₂⟩ := ih p
      exact ⟨w,h₁,h₂.next e⟩

theorem steps_two : G.Steps a 2 b ↔ ∃ u, G.Step a u ∧ G.Step u b := by
  exact (steps_add_iff (i:=1) (j:=1)).trans (by simp only [steps_one])

theorem square_step : G.square.Step a b ↔ G.Steps a 2 b := by
  constructor
  · rintro (rfl | ⟨_,h⟩); exact steps_refl _ _ _; exact steps_two.mpr h
  · intro h; by_cases e : a = b
    · exact .inl e
    · exact .inr ⟨e, steps_two.mp h⟩

theorem square_steps : G.square.Steps a k b ↔ G.Steps a (2*k) b := by
  induction k generalizing a b with
  | zero => simp [steps_zero]
  | succ k ih =>
    rw [Nat.mul_succ,steps_add_iff (i:=2*k) (j:=2),
        steps_add_iff (i:=k) (j:=1)]
    simp only [ih, steps_one, square_step]

theorem Reach.steps {s} (h : G.Reach s a b) : ∃ k, G.Steps a k b := by
  induction h with
  | refl => exact ⟨0,.zero⟩
  | tail _ e _ ih => obtain ⟨k,hk⟩ := ih; exact ⟨k+1,hk.next (.inr e)⟩

noncomputable def least (p : Nat → Prop) : Nat := by
  classical exact if h : ∃ k, p k then (exists_least h).choose else 0

theorem least_spec {p : Nat → Prop} (h : ∃ k, p k) : p (least p) ∧ ∀ j, p j → least p ≤ j := by
  classical simpa [least, h] using (exists_least h).choose_spec

noncomputable def dist (G : Graph n) (a b : Fin n) := least (fun k => G.Steps a k b)

theorem dist_steps (con : G.Connected) (a b : Fin n) : G.Steps a (G.dist a b) b :=
  (least_spec ((con.between (a:=a) (b:=b) True.intro True.intro).steps)).1

theorem Steps.dist_le (p : G.Steps a k b) : G.dist a b ≤ k :=
  (least_spec (p := fun j => G.Steps a j b) ⟨k,p⟩).2 k p

theorem steps_iff_dist (con : G.Connected) : G.Steps a k b ↔ G.dist a b ≤ k :=
  ⟨Steps.dist_le,fun h => (dist_steps con a b).mono h⟩

noncomputable def radius (G : Graph n) := least (fun k => ∃ a, ∀ b, G.Steps a k b)
noncomputable def degree (G : Graph n) (v : Fin n) := card (G.Adj v)
noncomputable def maxDegree (G : Graph n) := maximum (fun k => ∃ a, G.degree a = k) n

theorem max_degree_attained (a : Fin n) : ∃ v, G.degree v = G.maxDegree :=
  maximum_mem (p := fun k => ∃ v, G.degree v = k) (j:=G.degree a) ⟨a,rfl⟩ (card_le _)


end Common184185.Graph
