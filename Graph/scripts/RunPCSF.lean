import Papers.Graph.Growth.Fast

open Papers.Graph.Fast

def render (xs : Array Nat) : String :=
  String.intercalate "," (xs.toList.map toString)

def runLine (line : String) : String := Id.run do
  let a := ((line.trim.splitOn " ").map (fun w => w.toNat?.getD 0)).toArray
  if a.size < 3 then return "invalid"
  let d := a[0]!
  let m := a[1]!
  if a.size != 3+d+3*m then return "invalid"
  let mut edges := #[]
  for i in [:m] do
    let j := 3+d+3*i
    edges := edges.push (⟨a[j]!,a[j+1]!,a[j+2]!⟩ : Edge)
  let some z := solve (a.extract 3 (3+d)) edges a[2]! | return "failed"
  return s!"{z.resets} {z.extracts}|{render z.vertices}|{render z.edges}"

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    IO.println (runLine line)
