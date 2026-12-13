import FrontierResearch.Decide
import FrontierResearch.Low
namespace FrontierResearch.Check

def empty : Colour := ⟨[],[]⟩

def both : Pattern := .branch .pin .pin

def shareId : Coloured :=
  .app (.lam (.app (.var 0 ⟨[],[both]⟩) (.var 0 empty) empty) empty)
    (.lam (.var 0 empty) ⟨[both],[]⟩) empty

/-- Clash, cycle, forbidden atom, escaping index, valid nested scope,
and clash after a child identification. -/
def checkCases : List Bool :=
  [fails (V := Nat) [.tag 0 (.ref 0),.tag 0 (.atom 0)],
   fails (V := Nat) [.tag 0 (.box 0)],
   fails (V := Nat) [.tag 0 (.atom 9),.test (.fresh 9) 0],
   fails (V := Nat) [.tag 0 (.box 1),.tag 1 (.ref 1),.test (.scope 0) 0],
   fails (V := Nat) [.tag 0 (.box 1),.tag 1 (.ref 0),.test (.scope 0) 0,.test (.fresh 0) 1],
   fails (V := Nat) [.tag 0 (.box 1),.tag 0 (.box 2),.tag 1 (.atom 3),.tag 2 (.ref 3)]]

end FrontierResearch.Check

open FrontierResearch FrontierResearch.Check

/-- Executable regression checks only. None of these results is imported
into the Lean proof. A rejected witness does not refute typability. -/
def main : IO Unit := do
  let probes := [
    ("graph predicates", checkCases == [true,true,true,true,false,true]),
    ("zero accepts I I", decideOrder 0 (.app ident ident)),
    ("zero excludes D", !decideOrder 0 dup),
    ("wrong term", !verify 2 dup shareId),
    ("wrong order", !verify 1 (.app dup ident) shareId),
    ("shared identity", verify 2 (.app dup ident) shareId),
    ("unmarked sharing fails", !verify 2 (.app dup ident) (bare (.app dup ident)))]
  for (label, ok) in probes do
    unless ok do throw (IO.userError s!"FAIL {label}")
    IO.println s!"PASS {label}"
