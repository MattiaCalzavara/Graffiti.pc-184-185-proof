import Common184185.Witness

open Common184185

def main : IO Unit := do
  for a in List.finRange 42 do
    for b in List.finRange 42 do
      if a < b ∧ witness.Adj a b then
        IO.println s!"{a.val} {b.val}"
