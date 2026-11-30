-- Adapted from the MIT-licensed Calzavara graph library. See LICENSE.
import Common184185.Finite

namespace Common184185

/-- A finite undirected loopless graph on the labelled vertices 0,…,n−1. -/
structure Graph (n : Nat) where
  Adj : Fin n → Fin n → Prop
  symm : ∀ {a b}, Adj a b → Adj b a
  loopless : ∀ a, ¬ Adj a a

namespace Graph

variable {G : Graph n} {s t : VSet n} {a b c : Fin n}

def Step (G : Graph n) (a b : Fin n) := a = b ∨ G.Adj a b

theorem Step.rev (h : G.Step a b) : G.Step b a := h.elim (fun e => .inl e.symm) (fun e => .inr (G.symm e))

def square (G : Graph n) : Graph n where
  Adj a b := a ≠ b ∧ ∃ u, G.Step a u ∧ G.Step u b
  symm := by rintro a b ⟨hn, u, ha, hb⟩; exact ⟨Ne.symm hn, u, hb.rev, ha.rev⟩
  loopless := fun _ h => h.1 rfl

def closed (G : Graph n) (s : VSet n) (x : Fin n) := ∃ y, s y ∧ G.Step y x
def Dominates (G : Graph n) (s : VSet n) := ∀ x, G.closed s x

theorem closed_self (ha : s a) : G.closed s a := ⟨a, ha, .inl rfl⟩
theorem closed_mono (h : Sub s t) : Sub (G.closed s) (G.closed t) := by
  rintro _ ⟨x, hx, hs⟩; exact ⟨x, h x hx, hs⟩

/-- Reachability within an induced vertex set. -/
inductive Reach (G : Graph n) (s : VSet n) (a : Fin n) : Fin n → Prop
  | refl (ha : s a) : Reach G s a a
  | tail {b c : Fin n} (p : Reach G s a b) (h : G.Adj b c) (hc : s c) : Reach G s a c

theorem Reach.startMem (p : G.Reach s a b) : s a := by induction p <;> assumption
theorem Reach.endMem (p : G.Reach s a b) : s b := by cases p <;> assumption

theorem Reach.trans (p : G.Reach s a b) (q : G.Reach s b c) : G.Reach s a c := by
  induction q with
  | refl => exact p
  | tail q h hc ih => exact ih.tail h hc

theorem Reach.rev (p : G.Reach s a b) : G.Reach s b a := by
  induction p with
  | refl h => exact .refl h
  | tail q h hc ih => exact ((Reach.refl hc).tail (G.symm h) q.endMem).trans ih

theorem Reach.mono (p : G.Reach s a b) (h : Sub s t) : G.Reach t a b := by
  induction p with
  | refl ha => exact .refl (h _ ha)
  | tail _ e hc ih => exact ih.tail e (h _ hc)

def Conn (G : Graph n) (s : VSet n) := ∃ a, s a ∧ ∀ b, s b → G.Reach s a b
def Connected (G : Graph n) := G.Conn full

theorem Conn.between (h : G.Conn s) (ha : s a) (hb : s b) : G.Reach s a b := by
  obtain ⟨r, _, hr⟩ := h
  exact (hr _ ha).rev.trans (hr _ hb)

theorem conn_single (G : Graph n) (a : Fin n) : G.Conn (single a) := by
  refine ⟨a, rfl, ?_⟩
  rintro _ rfl
  exact .refl rfl

theorem Conn.adjoin (h : G.Conn s) (ha : s a) (he : G.Adj a b) : G.Conn (ins b s) := by
  refine ⟨a, .inr ha, ?_⟩
  rintro x (rfl | hx)
  · exact (Reach.refl (Or.inr ha)).tail he (.inl rfl)
  · exact (h.between ha hx).mono (fun _ ht => .inr ht)

theorem Conn.join (hs : G.Conn s) (ht : G.Conn t) (ha : s a) (hb : t b)
    (he : G.Step a b) : G.Conn (union s t) := by
  refine ⟨a, .inl ha, ?_⟩
  rintro x (hx | hx)
  · exact (hs.between ha hx).mono (fun _ h => .inl h)
  · have hp := (ht.between hb hx).mono (t := union s t) (fun _ h => Or.inr h)
    rcases he with rfl | he
    · exact hp
    · exact ((Reach.refl (Or.inl ha)).tail he (Or.inr hb)).trans hp

theorem Reach.boundary (p : G.Reach s a b) (ha : t a) (hb : ¬t b) :
    ∃ u v, s u ∧ t u ∧ s v ∧ ¬t v ∧ G.Adj u v := by
  induction p with
  | refl => contradiction
  | @tail u v q e hv ih =>
    by_cases hu : t u
    · exact ⟨u, v, q.endMem, hu, hv, hb, e⟩
    · exact ih hu

theorem Conn.boundary (h : G.Conn s) (ha : s a) (hb : s b) (hat : t a) (hbt : ¬t b) :
    ∃ u v, s u ∧ t u ∧ s v ∧ ¬t v ∧ G.Adj u v :=
  (h.between ha hb).boundary hat hbt

def ColorOK (G : Graph n) (s : VSet n) (col : Fin n → Bool) :=
  ∀ a b, s a → s b → G.Adj a b → col a ≠ col b

def Bip (G : Graph n) (s : VSet n) := ∃ col, G.ColorOK s col

theorem bip_single (G : Graph n) (a : Fin n) : G.Bip (single a) := by
  refine ⟨fun _ => false, ?_⟩
  rintro _ _ rfl rfl h
  exact (G.loopless _ h).elim

theorem Bip.union (hs : G.Bip s) (ht : G.Bip t)
    (dis : ∀ x, s x → ¬t x) (sep : ∀ x y, s x → t y → ¬G.Adj x y) :
    G.Bip (union s t) := by
  classical
  obtain ⟨f, hf⟩ := hs
  obtain ⟨g, hg⟩ := ht
  refine ⟨fun x => if s x then f x else g x, ?_⟩
  rintro a b (ha | ha) (hb | hb) he
  · simpa [ha, hb] using hf a b ha hb he
  · exact (sep a b ha hb he).elim
  · exact (sep b a hb ha (G.symm he)).elim
  · have h₁ : ¬s a := fun h => dis a h ha
    have h₂ : ¬s b := fun h => dis b h hb
    simpa [h₁,h₂] using hg a b ha hb he

noncomputable def bipartiteNumber (G : Graph n) : Nat :=
  maximum (fun k => ∃ s, G.Bip s ∧ card s = k) n

theorem Bip.le_number (h : G.Bip s) : card s ≤ G.bipartiteNumber :=
  le_maximum (p := fun k => ∃ s, G.Bip s ∧ card s = k) ⟨s, h, rfl⟩ (card_le s)

end Graph
end Common184185
