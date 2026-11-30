import Common184185.Witness

namespace Common184185
open Graph
set_option maxRecDepth 4000

/-- Finite sums over ordered pairs. The diagonal terms have distance zero.
    The positive-pair denominator for sources S is |S|(n-1). -/
def sumRows (d : Fin n → Fin n → Nat) (src : Fin n → Bool) :=
  ((List.finRange n).map (fun u =>
    if src u then ((List.finRange n).map (d u)).sum else 0)).sum

def rowMax (d : Fin n → Fin n → Nat) (u : Fin n) :=
  ((List.finRange n).map (d u)).foldr max 0

def Peripheral (H : Graph n) (u : Fin n) :=
  ∀ v, rowMax H.dist v ≤ rowMax H.dist u

noncomputable def totalFrom (H : Graph n) (S : VSet n) := by
  classical exact sumRows H.dist (fun u => decide (S u))

/-- The two printed bounds with their positive denominators cleared. -/
noncomputable def Bound (G : Graph n) (S : VSet n) : Prop :=
  let denominator := card S * (n-1)
  G.square.maxDegree * denominator + 2 * totalFrom G.square S ≤
    (G.leafNumber + G.bipartiteNumber) * denominator

def Conjecture184 := ∀ n, 2 ≤ n → ∀ G : Graph n, G.Connected → Bound G (Peripheral G.square)
def Conjecture185 := ∀ n, 2 ≤ n → ∀ G : Graph n, G.Connected → Bound G full

def Near (a b : V) := a.val < 6 ∨ b.val < 6 ∨ block a = block b
instance (a b : V) : Decidable (Near a b) := inferInstanceAs (Decidable (_ ∨ _))

private theorem samePort : ∀ a b : V, 6 ≤ a.val → 6 ≤ b.val →
    port a = port b → block a = block b := by decide

private theorem oneStep : ∀ a u : V, 6 ≤ a.val → witness.Step a u →
    (u.val < 6 → port a = u.val) ∧ (6 ≤ u.val → block a = block u) := by decide

private def hubOf (u : V) : V := ⟨port u, (show ∀ x : V, port x < 42 by decide) u⟩
private def middle (a b : V) : V :=
  if a.val < 6 then hubOf b else if b.val < 6 then hubOf a else b

private theorem squareStep (a b : V) : witness.square.Step a b ↔ Near a b := by
  constructor
  · intro hs
    obtain ⟨u,au,ub⟩ := steps_two.mp (square_step.mp hs)
    by_cases ha : a.val < 6
    · exact .inl ha
    by_cases hb : b.val < 6
    · exact .inr (.inl hb)
    right; right
    have a' := oneStep a u (by omega) au
    have b' := oneStep b u (by omega) ub.rev
    by_cases hu : u.val < 6
    · exact samePort _ _ (by omega) (by omega) ((a'.1 hu).trans (b'.1 hu).symm)
    · exact (a'.2 (by omega)).trans (b'.2 (by omega)).symm
  · intro hn
    have cert : ∀ x y : V, Near x y → witness.Step x (middle x y) ∧ witness.Step (middle x y) y := by decide
    exact square_step.mpr (steps_two.mpr ⟨_,cert a b hn⟩)

def metric (a b : V) := if a = b then 0 else if Near a b then 1 else 2

theorem square_distance : witness.square.dist = metric := by
  funext a b
  have two : witness.square.Steps a 2 b := steps_two.mpr
    ⟨0,(squareStep _ _).mpr (.inr (.inl (by decide))), (squareStep _ _).mpr (.inl (by decide))⟩
  have att : witness.square.Steps a (witness.square.dist a b) b :=
    (least_spec (p := fun k => witness.square.Steps a k b) ⟨2,two⟩).1
  have le2 := two.dist_le
  by_cases eq : a = b
  · subst b
    have z := (steps_refl witness.square a 0).dist_le
    simpa [metric] using z
  have nz : witness.square.dist a b ≠ 0 := fun h => eq (steps_zero.mp (h ▸ att))
  by_cases near : Near a b
  · have le := (steps_one.mpr ((squareStep a b).mpr near)).dist_le
    simp [metric,eq,near]; omega
  · have no : witness.square.dist a b ≠ 1 := fun h => near ((squareStep _ _).mp (steps_one.mp (h ▸ att)))
    simp [metric,eq,near]; omega

private theorem card_bool {S : VSet n} (f : Fin n → Bool) (h : ∀ v, S v ↔ f v = true) :
    card S = (List.finRange n).countP f := by
  classical
  unfold card tally
  congr 1
  funext x
  have := h x
  cases e : f x <;> simp_all

theorem square_degree (a : V) : witness.square.degree a = if a.val < 6 then 41 else 17 := by
  let f (a b : V) := decide (a ≠ b ∧ Near a b)
  have eq (b : V) : witness.square.Adj a b ↔ f a b = true := by
    simp only [f,decide_eq_true_eq]
    exact ⟨fun h => ⟨h.1,(squareStep _ _).mp (.inr h)⟩,
           fun ⟨hn,he⟩ => ((squareStep _ _).mpr he).resolve_left hn⟩
  unfold degree
  rw [card_bool (f a) eq]
  exact (show ∀ x : V, (List.finRange 42).countP (f x) = if x.val < 6 then 41 else 17 by decide) a

theorem square_max_degree : witness.square.maxDegree = 41 := by
  obtain ⟨a,ha⟩ := max_degree_attained (G := witness.square) 0
  have low := le_maximum (p := fun k => ∃ v, witness.square.degree v = k)
    (k := 42) (j := 41) ⟨0,square_degree 0⟩ (by decide)
  change 41 ≤ witness.square.maxDegree at low
  rw [square_degree] at ha
  split at ha <;> omega

private theorem row_maximum : ∀ a : V, rowMax metric a = if a.val < 6 then 1 else 2 := by decide

theorem peripheral_exact (a : V) : Peripheral witness.square a ↔ 6 ≤ a.val := by
  unfold Peripheral
  rw [square_distance]
  simp only [row_maximum]
  constructor
  · intro h
    have h6 := h (6 : V)
    change 2 ≤ (if a.val < 6 then 1 else 2) at h6
    split at h6 <;> omega
  · intro h v
    simp [show ¬ a.val < 6 by omega]
    split <;> decide

private theorem eval_sources {S : VSet 42} (f : V → Bool) (h : ∀ v, S v ↔ f v = true) :
    totalFrom witness.square S = sumRows metric f := by
  classical
  unfold totalFrom
  rw [square_distance]
  congr 1
  funext v
  have := h v
  cases e : f v <;> simp_all

theorem peripheral_sums :
    card (Peripheral witness.square) = 36 ∧ totalFrom witness.square (Peripheral witness.square) = 2340 := by
  let f (v : V) := decide (6 ≤ v.val)
  have h (v) : Peripheral witness.square v ↔ f v = true := by simpa [f] using peripheral_exact v
  rw [card_bool f h, eval_sources f h]
  decide

theorem all_sums : totalFrom witness.square full = 2586 := by
  rw [eval_sources (S := full) (fun _ => true) (fun _ => ⟨fun _ => rfl,fun _ => trivial⟩)]
  decide

theorem counterexample184 : ¬Bound witness (Peripheral witness.square) := by
  unfold Bound
  rw [leaf_exact,bip_exact,square_max_degree,peripheral_sums.1,peripheral_sums.2]
  decide

theorem counterexample185 : ¬Bound witness full := by
  unfold Bound
  rw [leaf_exact,bip_exact,square_max_degree,card_full,all_sums]
  decide

theorem refute184 : ¬Conjecture184 :=
  fun h => counterexample184 (h 42 (by decide) witness witness_connected)

theorem refute185 : ¬Conjecture185 :=
  fun h => counterexample185 (h 42 (by decide) witness witness_connected)

end Common184185
