import FrontierResearch.ContactWalkPick

/-! A streaming version of the fixed scheduler's first event.  The prefix
records messages already skipped, while the remaining board is scanned in
its original order.  Thus no list of all splits is constructed. -/
namespace FrontierResearch.Contact.Walk
open Msg Reply

def scan (pre : Board) : Board → Option Event
  | [] => none
  | m :: rest =>
    match triggers (pre ++ rest) m with
    | u :: _ => some (m, pre ++ rest, u)
    | [] => scan (pre ++ [m]) rest

def firstEvent (s : Board) : Option Event := scan [] s

/- The following list is only a proof-side view of the remaining events. -/
def remainingEvents (pre rest : Board) : List Event :=
  (splits rest).flatMap fun (m,t) =>
    (triggers (pre ++ t) m).map fun u => (m, pre ++ t, u)

theorem remainingEvents_cons (pre : Board) (m : Msg) (rest : Board) :
    remainingEvents pre (m :: rest) =
      (triggers (pre ++ rest) m).map (fun u => (m, pre ++ rest, u)) ++
        remainingEvents (pre ++ [m]) rest := by
  simp [remainingEvents, splits, List.flatMap_map, List.append_assoc]

theorem scan_eq (pre rest : Board) :
    scan pre rest = (remainingEvents pre rest).head? := by
  induction rest generalizing pre with
  | nil => simp [scan, remainingEvents, splits]
  | cons m rest ih =>
    rw [remainingEvents_cons]
    cases h : triggers (pre ++ rest) m with
    | nil => simp [scan, h, ih]
    | cons u us => simp [scan, h]

theorem firstEvent_eq (s : Board) : firstEvent s = pick s := by
  rw [firstEvent, scan_eq]
  change (remainingEvents [] s).head? = (events s).head?
  congr 1

end FrontierResearch.Contact.Walk
