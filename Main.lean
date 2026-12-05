import AdventOfProofs.Day1

def main : IO Unit := do
  IO.println s!"Advent of code!"
  let day1_solution ← Day1.solution
  IO.println s!"Day 1 solution: {day1_solution}"
