import Common184185.Trunk
import Common184185.Metric

namespace Common184185
open Graph

abbrev V := Fin 42

/-- The four cliques, and the six ports in the order used in counterexamples/original42.edges. -/
def block (v : V) := if v.val < 6 then 0 else 1 + (v.val - 6) / 12
def port (v : V) := if v.val < 6 then v.val else (v.val - 6) / 6
def limb (v : V) := port v / 2
def Outer (i : Fin 3) (v : V) := 6 ≤ v.val ∧ limb v = i.val
instance (i : Fin 3) (v : V) : Decidable (Outer i v) := inferInstanceAs (Decidable (_ ∧ _))

def Edge (a b : V) := a ≠ b ∧ (block a = block b ∨
    (a.val < 6 ∧ a.val = port b) ∨ (b.val < 6 ∧ b.val = port a))
instance (a b : V) : Decidable (Edge a b) := inferInstanceAs (Decidable (_ ∧ _))

def witness : Graph 42 where
  Adj := Edge
  symm := by unfold Edge; grind
  loopless := fun _ h => h.1 rfl

instance (a b : V) : Decidable (witness.Adj a b) := inferInstanceAs (Decidable (Edge a b))
instance (a b : V) : Decidable (witness.Step a b) := inferInstanceAs (Decidable (_ ∨ _))

private theorem reachStep {G : Graph n} {S : VSet n} {a b c}
    (h : G.Reach S a b) (hc : S c) (e : G.Step b c) : G.Reach S a c := by
  rcases e with rfl | he
  · exact h
  · exact h.tail he hc

private theorem ports : ∀ b : V, ∃ p : V, p.val < 6 ∧ witness.Step 0 p ∧ witness.Step p b := by decide

theorem witness_connected : witness.Connected := by
  refine ⟨0,trivial,?_⟩
  intro b _
  obtain ⟨p,_,e,f⟩ := ports b
  exact reachStep (reachStep (.refl trivial) trivial e) trivial f

/-- Two nominated outside vertices see different ports; a vertex in another
    satellite has no neighbour in this satellite. All are local edge tests. -/
private theorem terminals : ∀ i : Fin 3, ∃ a b z p q : V,
    p ≠ q ∧ limb p = i.val ∧ limb q = i.val ∧
    (∀ u, witness.Step u a → Outer i u ∨ u = p) ∧
    (∀ u, witness.Step u b → Outer i u ∨ u = q) ∧
    (∀ u, witness.Step u z → ¬Outer i u) := by
  intro i
  have casesI : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases casesI with rfl | rfl | rfl
  · exact ⟨6,12,18,0,1,by decide⟩
  · exact ⟨18,24,30,2,3,by decide⟩
  · exact ⟨30,36,6,4,5,by decide⟩

private theorem exit_limb : ∀ (i : Fin 3) (u v : V),
    Outer i u → ¬Outer i v → witness.Adj u v → limb v = i.val := by decide

private theorem two_in_limb {D} (c : witness.Conn D) (dom : witness.Dominates D) (i : Fin 3) :
    ∃ u v, D u ∧ D v ∧ u ≠ v ∧ limb u = i.val ∧ limb v = i.val := by
  obtain ⟨a,b,z,p,q,pq,pi,qi,ha,hb,hz⟩ := terminals i
  by_cases meets : ∃ x, D x ∧ Outer i x
  · obtain ⟨x,hx,ox⟩ := meets
    obtain ⟨y,hy,ey⟩ := dom z
    obtain ⟨u,v,hu,ou,hv,ov,e⟩ := c.boundary hx hy ox (hz y ey)
    exact ⟨u,v,hu,hv,e.1,ou.2,exit_limb i u v ou ov e⟩
  · obtain ⟨u,hu,eu⟩ := dom a
    obtain ⟨v,hv,ev⟩ := dom b
    have up := (ha u eu).resolve_left (fun h => meets ⟨u,hu,h⟩)
    have vq := (hb v ev).resolve_left (fun h => meets ⟨v,hv,h⟩)
    exact ⟨p,q,up ▸ hu,vq ▸ hv,pq,pi,qi⟩

theorem six_internal {D} (c : witness.Conn D) (dom : witness.Dominates D) : 6 ≤ card D := by
  obtain ⟨a,b,ha,hb,hab,ai,bi⟩ := two_in_limb c dom 0
  obtain ⟨d,e,hd,he,hde,di,ei⟩ := two_in_limb c dom 1
  obtain ⟨f,g,hf,hg,hfg,fi,gi⟩ := two_in_limb c dom 2
  let l := [a,b,d,e,f,g]
  have nd : l.Nodup := by
    simp only [l,List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    change limb a = 0 at ai
    change limb b = 0 at bi
    change limb d = 1 at di
    change limb e = 1 at ei
    change limb f = 2 at fi
    change limb g = 2 at gi
    grind (splits := 24)
  have sub : Sub (support l) D := by
    intro x hx
    simp only [support,l,List.mem_cons,List.not_mem_nil] at hx
    grind
  have h := card_mono sub
  rwa [card_list nd] at h

theorem maximum_bound {p : Nat → Prop} {bound : Nat} (h : ∀ k, p k → k ≤ bound) (m) :
    maximum p m ≤ bound := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih => unfold maximum; split <;> first | apply h; assumption | exact ih

theorem leaf_upper : witness.leafNumber ≤ 36 := by
  apply maximum_bound
  rintro _ ⟨E,t,rfl⟩
  obtain ⟨D,c,dom,sub⟩ := t.internal_dominating (by decide)
  have h := six_internal c dom
  have h' := card_mono sub
  have h'' := card_compl (Leaf E)
  omega

theorem leaf_exact : witness.leafNumber = 36 := by
  let C : List V := [0,1,2,3,4,5]
  have hc : witness.Conn (support C) := by
    refine ⟨0,by change (0 : V) ∈ C; decide,?_⟩
    intro b hb
    have edges : ∀ v, v ∈ C → witness.Step 0 v := by decide
    exact reachStep (.refl (by change (0 : V) ∈ C; decide)) hb (edges b hb)
  have hd : witness.Dominates (support C) := by
    intro b
    obtain ⟨p,hp,_,e⟩ := ports b
    exact ⟨p,(show ∀ v : V, v.val < 6 → v ∈ C by decide) p hp,e⟩
  have h := leaves_of_dominating hc hd
  rw [card_list (show C.Nodup by decide)] at h
  change 42 ≤ witness.leafNumber + 6 at h
  have := leaf_upper
  omega

private theorem block_bound : ∀ v : V, block v < 4 := by decide

/-- A proper color and a clique index give an injective eight-valued code. -/
theorem bip_upper : witness.bipartiteNumber ≤ 8 := by
  classical
  apply maximum_bound
  rintro _ ⟨S,⟨color,proper⟩,rfl⟩
  let l := (List.finRange 42).filter (fun x => decide (S x))
  let code (x : V) : Fin 8 := ⟨2 * block x + (if color x then 1 else 0), by
    have := block_bound x; split <;> omega⟩
  have inj (a b : V) (ha : a ∈ l) (hb : b ∈ l) (hh : code a = code b) : a = b := by
    have val := congrArg Fin.val hh
    change 2*block a + _ = 2*block b + _ at val
    have hsa : S a := of_decide_eq_true (List.mem_filter.mp ha).2
    have hsb : S b := of_decide_eq_true (List.mem_filter.mp hb).2
    apply Classical.byContradiction
    intro hn
    have eq : block a = block b := by cases ea : color a <;> cases eb : color b <;> simp [ea,eb] at val <;> omega
    have diff := proper a b hsa hsb ⟨hn,.inl eq⟩
    cases ea : color a <;> cases eb : color b <;> simp_all [code]
  have nodup : (l.map code).Nodup := List.pairwise_map.mpr
    (((List.nodup_finRange 42).filter _).imp_of_mem (fun ha hb ne eq => ne (inj _ _ ha hb eq)))
  have h := nodup.length_le_of_subset (l₂ := List.finRange 8) (fun x _ => List.mem_finRange x)
  simpa [card,tally,l,List.countP_eq_length_filter] using h

theorem bip_exact : witness.bipartiteNumber = 8 := by
  let l : List V := [0,1,6,12,18,19,30,31]
  let color (v : V) := [0,12,18,30].contains v
  have h : witness.ColorOK (support l) color := by
    change ∀ a b : V, a ∈ l → b ∈ l → Edge a b → color a ≠ color b
    decide
  have lb := Bip.le_number (show witness.Bip (support l) from ⟨color,h⟩)
  rw [card_list (show l.Nodup by decide)] at lb
  exact Nat.le_antisymm bip_upper lb

end Common184185
