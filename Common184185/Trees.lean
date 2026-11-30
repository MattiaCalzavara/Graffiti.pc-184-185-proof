-- Adapted from the MIT-licensed Calzavara graph library. See LICENSE.
import Common184185.Graph

namespace Common184185.Graph

variable {G : Graph n} {s t : VSet n} {a b : Fin n}

/-- Induction by adjoining one adjacent vertex to a nonempty connected set. -/
theorem Conn.growFrom (hc : G.Conn s) {base : VSet n} (ha : base a) (baseSub : Sub base s)
    (P : VSet n → Prop) (start : P base)
    (grow : ∀ {t x y}, Sub t s → Sub base t → P t → t x → s y → ¬t y →
      G.Adj x y → P (ins y t)) : P s := by
  let prop := fun t => Sub t s ∧ Sub base t ∧ P t
  have init : prop base := ⟨baseSub, fun _ h => h, start⟩
  obtain ⟨t, ⟨ht, hbt, hp⟩, hm⟩ :=
    bounded_argmax (P := prop) card n (fun _ _ => card_le _) ⟨_, init⟩
  by_cases he : ∃ z, s z ∧ ¬t z
  · obtain ⟨z, hz, hn⟩ := he
    obtain ⟨x,y,_,hx,hy,hny,e⟩ := hc.boundary (baseSub _ ha) hz (hbt _ ha) hn
    have hi : prop (ins y t) := by
      refine ⟨?_, fun u hu => .inr (hbt u hu), grow ht hbt hp hx hy hny e⟩
      rintro _ (rfl | h); exact hy; exact ht _ h
    have h := hm _ hi
    rw [card_ins hny] at h
    omega
  · have hts : t = s := setext fun x => ⟨ht x, fun hs => Classical.byContradiction fun h => he ⟨x, hs, h⟩⟩
    exact hts ▸ hp

theorem Conn.grow (hc : G.Conn s) (ha : s a) (P : VSet n → Prop)
    (start : P (single a))
    (grow : ∀ {t x y}, Sub t s → t a → P t → t x → s y → ¬t y →
      G.Adj x y → P (ins y t)) : P s :=
  hc.growFrom (base := single a) rfl (fun _ h => h ▸ ha) P start
    (fun ht hb hp hx hy hny e => grow ht (hb a rfl) hp hx hy hny e)

theorem Conn.removable (hc : G.Conn s) (ha : s a) (hex : ∃ b, s b ∧ b ≠ a) :
    ∃ b, s b ∧ b ≠ a ∧ G.Conn (erase s b) := by
  let P := fun t : VSet n => G.Conn t ∧ ((∃ b, t b ∧ b ≠ a) →
                                ∃ b, t b ∧ b ≠ a ∧ G.Conn (erase t b))
  have h := hc.grow ha P ⟨conn_single G a, by rintro ⟨_, rfl, h⟩; exact (h rfl).elim⟩ (by
    intro t x y _ hta hp htx _ hny e
    refine ⟨hp.1.adjoin htx e, fun _ => ⟨y, .inl rfl, fun h => hny (h ▸ hta), ?_⟩⟩
    have he : erase (ins y t) y = t := setext fun z => by by_cases hh : z = y <;> simp_all [ins, erase]
    rw [he]; exact hp.1)
  exact h.2 hex

abbrev EdgeRel (n : Nat) := Fin n → Fin n → Prop
def addEdge (E : EdgeRel n) (u v x y : Fin n) :=
  E x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)

/-- Trees are generated from a singleton by adding a fresh vertex with one edge. -/
inductive TreeOn (G : Graph n) : VSet n → EdgeRel n → Prop
  | one (v : Fin n) : TreeOn G (single v) (fun _ _ => False)
  | attach {s : VSet n} {E : EdgeRel n} {u v : Fin n} (tree : TreeOn G s E)
      (hu : s u) (hv : ¬ s v) (edge : G.Adj u v) :
      TreeOn G (ins v s) (addEdge E u v)

theorem TreeOn.ends {E : EdgeRel n} (tree : G.TreeOn s E) : ∀ x y, E x y → s x ∧ s y := by
  induction tree with
  | one => simp
  | attach tree hu _ _ ih =>
    rintro x y (e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨.inr (ih _ _ e).1, .inr (ih _ _ e).2⟩
    · exact ⟨.inr hu, .inl rfl⟩
    · exact ⟨.inl rfl, .inr hu⟩

theorem Conn.tree (hc : G.Conn s) : ∃ E, G.TreeOn s E := by
  obtain ⟨a, ha, _⟩ := hc
  apply Conn.grow (G := G) (a := a) (s := s) (by exact ⟨a,ha,by assumption⟩) ha
    (fun t => ∃ E, G.TreeOn t E) ⟨_, .one a⟩
  rintro t x y _ _ ⟨E,T⟩ hx _ hy e
  exact ⟨_, T.attach hx hy e⟩

def Leaf (E : EdgeRel n) (x : Fin n) := ∃ y, E x y ∧ ∀ z, E x z → z = y
noncomputable def leafNumber (G : Graph n) :=
  maximum (fun k => ∃ E, G.TreeOn full E ∧ card (Leaf E) = k) n

theorem TreeOn.leaf_bound {E : EdgeRel n} (tree : G.TreeOn full E) :
    card (Leaf E) ≤ G.leafNumber :=
  le_maximum (p := fun k => ∃ E, G.TreeOn full E ∧ card (Leaf E) = k) ⟨E,tree,rfl⟩ (card_le _)

/-- Attach every vertex outside a connected dominating set directly to that set. -/
theorem leaves_of_dominating (hc : G.Conn s) (hd : G.Dominates s) :
    n ≤ G.leafNumber + card s := by
  let P := fun t : VSet n => Sub s t ∧ ∃ E, G.TreeOn t E ∧ ∀ x, t x → ¬s x → Leaf E x
  obtain ⟨E, tree⟩ := hc.tree
  have init : P s := ⟨fun _ h => h, E, tree, fun _ h hn => (hn h).elim⟩
  obtain ⟨t, ⟨hsub,F,T,hf⟩, hm⟩ := bounded_argmax (P := P) card n (fun _ _ => card_le _) ⟨s,init⟩
  have ht : ∀ x, t x := by
    intro v
    apply Classical.byContradiction
    intro hv
    obtain ⟨u,hu,hstep⟩ := hd v
    have htu := hsub u hu
    have he : G.Adj u v := hstep.elim (fun h => (hv (h ▸ htu)).elim) id
    have hp : P (ins v t) := by
      refine ⟨fun x hx => .inr (hsub x hx), _, T.attach htu hv he, ?_⟩
      rintro x (rfl | hx) hn
      · refine ⟨u, .inr (.inr ⟨rfl,rfl⟩), ?_⟩
        rintro z (hz | ⟨hh,_⟩ | ⟨_,hh⟩)
        · exact (hv (T.ends _ _ hz).1).elim
        · exact (hv (hh ▸ htu)).elim
        · exact hh
      · obtain ⟨y,hy,hy'⟩ := hf x hx hn
        refine ⟨y, .inl hy, ?_⟩
        rintro z (hz | ⟨hh,_⟩ | ⟨hh,_⟩)
        · exact hy' z hz
        · exact (hn (hh ▸ hu)).elim
        · exact (hv (hh ▸ hx)).elim
    have := hm _ hp
    rw [card_ins hv] at this
    omega
  have hall : t = full := setext fun x => ⟨fun _ => True.intro, fun _ => ht x⟩
  have hleaf := (hall ▸ T : G.TreeOn full F).leaf_bound
  have hle := card_mono (s := fun x => ¬s x) (t := Leaf F) (fun x h => hf x (ht x) h)
  have hsum := card_compl s
  omega

end Common184185.Graph
