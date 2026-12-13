# A concrete run before reconstruction

13 December 2026 · [Issue 67](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/67) · codex/TLCA-14-directrun · base fb8193ca1e8d6c66c38582dc829dbf176bc13370

## Route

Run the first applications I I and D I from empty boards using only the contact instructions. Keep readable, stable IDs for addresses instead of shifting old addresses. Log every step with the chosen ticket, inspect every probe and every possible call walk after each move, and verify silence. Compare the first case with the independent paper trace. A finite failed schedule is evidence about that attempt only.

## Outcome

Run `python3 scripts/contact_example.py` from the repository root. [The trace](../results/contact-run.txt) uses the [computed name rule](../formal/FrontierResearch/ContactGame.lean#L70). In each allocating move, the numerical shift in Lean injects every old address into the even addresses from 4 upwards, with distinct unused addresses for registers and cells. The script gives each new address a permanent increasing ID. Transport the old correspondence by that injection and add the new ID pairs. By induction this preserves every post, path and equality on all addresses used in the trace. Only IDs for allocated addresses are needed. The machine never compares their numerical order. Key blocks use the original numerical rule.

- I I reaches silence in eight steps. Twelve replays and one transmission sleep. All 36 probes pass. This checks the paper's count.
- D I reaches silence in 48 steps. The source is silent at seven replays with a nonempty table. In chronological order the choices are copy, five first-slot interceptions, then copy. This leaves 50 idle replays and 148 successful probes. Every other action is determined by the selected demand. In particular steps 16 and 29 intercept at the same address 12 from different sides of the same call.
- Change only the last choice. At step 43 a private token becomes visible at address 6, where the original application placed a zero guard. The check fails immediately. Thus even on a program reachable from an empty board, the choice of route matters. This says nothing negative about the term. The preceding trace succeeds on it.

The schedule runs the queue in order, then active transmissions, conflicts and replays, giving priority to replays with an active source. A collision keeps the first post. This is a worked positive execution, with deliberately supplied tickets. It does not compute the minimum time or run the positional policy. No term is rejected by exhausting a budget or failing a branch. The small [Python calculation](../scripts/contact_example.py) is independent of the Lean proof of the order threshold and has no role in the formal evidence.
