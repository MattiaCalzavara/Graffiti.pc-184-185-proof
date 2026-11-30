import Common184185.Trees

namespace Common184185.Graph

variable {G : Graph n} {s : VSet n} {E : EdgeRel n}

theorem TreeOn.edgeFacts (t : G.TreeOn s E) :
    ∀ {a b}, E a b → G.Adj a b ∧ E b a := by
  induction t with
  | one => simp
  | attach _ _ _ e ih =>
    rintro a b (h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨(ih h).1, .inl (ih h).2⟩
    · exact ⟨e, .inr (.inr ⟨rfl,rfl⟩)⟩
    · exact ⟨G.symm e, .inr (.inl ⟨rfl,rfl⟩)⟩

/-- A connected set of nonleaves, dominating along actual tree edges. -/
private def Trunk (G : Graph n) (s : VSet n) (E : EdgeRel n) :=
  ∃ D : VSet n, G.Conn D ∧ Sub D s ∧
    (∀ x, s x → ∃ d, D d ∧ (d = x ∨ E d x)) ∧
    (∀ x, D x → ∃ a b, E x a ∧ E x b ∧ a ≠ b)

private theorem alternatives (t : G.TreeOn s E) :
    (∃ a, s = single a) ∨
    (∃ a b, a ≠ b ∧ (∀ x, s x → x = a ∨ x = b) ∧ E a b ∧ E b a) ∨
    Trunk G s E := by
  induction t with
  | one v => exact .inl ⟨v,rfl⟩
  | @attach old F u v t hu hv edge ih =>
    have huv : u ≠ v := fun h => hv (h ▸ hu)
    rcases ih with ⟨a, h⟩ | ⟨a,b,hab,cover,eab,eba⟩ | ⟨D,conn,sub,dom,internal⟩
    · have hua : u = a := (h ▸ hu : single a u)
      exact .inr (.inl ⟨u,v,huv,fun x hx => hx.elim Or.inr
        (fun ho => .inl ((h ▸ ho : single a x).trans hua.symm)),
        .inr (.inl ⟨rfl,rfl⟩), .inr (.inr ⟨rfl,rfl⟩)⟩)
    · right; right
      obtain ⟨w,hw,huw,other⟩ : ∃ w, old w ∧ F u w ∧ ∀ x, old x → x = u ∨ x = w := by
        rcases cover u hu with rfl | rfl
        · exact ⟨b,(t.ends _ _ eab).2,eab,cover⟩
        · exact ⟨a,(t.ends _ _ eab).1,eba,fun x hx => (cover x hx).symm⟩
      refine ⟨single u,conn_single G u,fun _ h => .inr (h ▸ hu), ?_, ?_⟩
      · rintro x (rfl | hx)
        · exact ⟨u,rfl,.inr (.inr (.inl ⟨rfl,rfl⟩))⟩
        · rcases other x hx with rfl | rfl
          · exact ⟨_,rfl,.inl rfl⟩
          · exact ⟨u,rfl,.inr (.inl huw)⟩
      · rintro _ rfl
        exact ⟨w,v,.inl huw,.inr (.inl ⟨rfl,rfl⟩),fun h => hv (h ▸ hw)⟩
    · right; right
      obtain ⟨d,hd,de⟩ := dom u hu
      have cu : G.Conn (ins u D) := by
        by_cases h : D u
        · have eq : ins u D = D := setext fun x => by
            constructor
            · rintro (rfl | h'); exact h; exact h'
            · exact Or.inr
          rw [eq]
          exact conn
        · exact conn.adjoin hd ((t.edgeFacts (de.resolve_left (fun e => h (e ▸ hd)))).1)
      refine ⟨ins u D,cu,fun x hx => .inr (hx.elim (fun e => e ▸ hu) (sub x)), ?_, ?_⟩
      · rintro x (rfl | hx)
        · exact ⟨u,.inl rfl,.inr (.inr (.inl ⟨rfl,rfl⟩))⟩
        · obtain ⟨y,hy,he⟩ := dom x hx
          exact ⟨y,.inr hy,he.imp_right Or.inl⟩
      · rintro x (rfl | hx)
        · obtain ⟨w,hw⟩ : ∃ w, F x w := by
            rcases de with rfl | h
            · obtain ⟨a,_,ha,_,_⟩ := internal d hd
              exact ⟨a,ha⟩
            · exact ⟨d,(t.edgeFacts h).2⟩
          exact ⟨w,v,.inl hw,.inr (.inl ⟨rfl,rfl⟩),fun h => hv (h ▸ (t.ends _ _ hw).2)⟩
        · obtain ⟨a,b,ha,hb,hn⟩ := internal x hx
          exact ⟨a,b,.inl ha,.inl hb,hn⟩

theorem TreeOn.internal_dominating (t : G.TreeOn full E) (hn : 3 ≤ n) :
    ∃ D, G.Conn D ∧ G.Dominates D ∧ Sub D (fun x => ¬Leaf E x) := by
  let v0 : Fin n := ⟨0,by omega⟩
  let v1 : Fin n := ⟨1,by omega⟩
  let v2 : Fin n := ⟨2,by omega⟩
  have h01 : v0 ≠ v1 := by simp [v0,v1]
  have h02 : v0 ≠ v2 := by simp [v0,v2]
  have h12 : v1 ≠ v2 := by simp [v1,v2]
  rcases alternatives t with ⟨a,h⟩ | ⟨a,b,_,cover,_,_⟩ | ⟨D,c,_,dom,intern⟩
  · have ha (x : Fin n) : x = a := (h ▸ (True.intro : full x) : single a x)
    exact (h01 ((ha _).trans (ha _).symm)).elim
  · have c0 := cover v0 trivial
    have c1 := cover v1 trivial
    have c2 := cover v2 trivial
    grind
  · refine ⟨D,c,?_,?_⟩
    · intro x
      obtain ⟨y,hy,he⟩ := dom x trivial
      exact ⟨y,hy,he.imp_right (fun e => (t.edgeFacts e).1)⟩
    · rintro x hx ⟨y,_,unique⟩
      obtain ⟨a,b,ha,hb,hn'⟩ := intern x hx
      exact hn' ((unique a ha).trans (unique b hb).symm)

end Common184185.Graph
