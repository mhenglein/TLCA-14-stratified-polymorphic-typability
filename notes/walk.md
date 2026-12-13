# Executing the test without a strategy

13 December 2026 · [Issue 69](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/69) · codex/TLCA-14-walk · base e1baff4bac1d4e9e376865863f2a4ed4aaab1b37

## Question and route

A paper-only reader asked whether the policy just defers the problem to deciding which replies win. Remove it from the test. Always run the first job, pushing its children to the front, then take the first enabled message in list order. Grow a finite tree of possible replies to that single demand. Test safety before every move, including at silence. Target equality with the original set for arbitrary open terms. Try a lost duplicate message, a mismatched pair, hidden and exposed tokens, a cycle and a missed free slot.

## Outcome

[detect](../formal/FrontierResearch/ContactWalk.lean#L18) takes only n, a natural number k and the input syntax. It returns false at zero. At k+1 test all call paths and probes with budget k+1. Continue at k after the selected job or along the possible responses to one contact. Accept silence. Failure to respond to an enabled message is different from silence.

* [Selection](../formal/FrontierResearch/ContactWalkPick.lean) removes one entry, retaining the others in order. Even for a different permutation, a challenge would contribute an entry to the list. Thus the first entry exists whenever any challenge does.
* [Generation](../formal/FrontierResearch/ContactWalkMove.lean) has exactly the legal successors. Use the first signal on the source or destination for copying. Also try each permitted interception. A posted source forces any legal choice.
* [Safety](../formal/FrontierResearch/ContactWalkSafe.lean) checks finite paths. A safe board passes for all sufficiently large budgets. At each address take the maximum over its finitely many immediate children and add one. Well-foundedness justifies this recursion. Take one further finite maximum over the board. A probe in a safe board passes whenever the path bound at its root suffices.
* [Equivalence](../formal/FrontierResearch/ContactWalkExact.lean#L86) reconstructs a loose successful run from a true result. Conversely, follow just the chosen schedule in the finite-deadline theorem. At each step there is some response on the generated list with a smaller remaining deadline. Take a maximum of the local safety bound and one plus the recursive budget for that response. All sufficiently large initial budgets succeed. No shortest-time policy is imported into this argument.
* [Prefix safety](../formal/FrontierResearch/ContactWalkPrefix.lean) also applies to older loose runs with only a final check. Read back each suffix to its first position. Calls strictly decrease arrow mass and a visible bad token path would violate its probe. This proof does not assume an unsafe path persists verbatim after a meeting.

The targeted build of both proof roots passed. All 32 new named theorems were checked with `#print axioms`. The individual sets are subsets of propext, Classical.choice and Quot.sound. Full integration and audit are tracked under [#64](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/64).

## Independent execution

From the integrated repository root, with the pinned Lean already installed, copy only the following eight modules to an empty directory.

```sh
(
  set -eu
  d=$(mktemp -d "${TMPDIR:-/tmp}/TLCA-14-walk.XXXXXXXX")
  mkdir "$d/FrontierResearch"
  cp formal/lakefile.toml formal/lean-toolchain formal/lake-manifest.json formal/WalkExamples.lean "$d/"
  for name in Input ContactGame ContactProgram ContactChoice ContactWalkPick ContactWalkMove ContactWalkSafe ContactWalk
  do
    cp "formal/FrontierResearch/$name.lean" "$d/FrontierResearch/"
  done
  cd "$d"
  lake build FrontierResearch.ContactWalk
  cat > Verify.lean <<'EOF'
import FrontierResearch.ContactWalk
open FrontierResearch
#check Contact.Walk.detect
#check_failure FrontierResearch.Ty
#check_failure FrontierResearch.Deriv
#check_failure FrontierResearch.Typable
#check_failure FrontierResearch.Contact.Policy
#check_failure FrontierResearch.Contact.Within
#print axioms Contact.Walk.detect
EOF
  lake env lean Verify.lean
  lake env lean --run WalkExamples.lean
)
```

The five unknown identifiers are expected. The program had only propext and Quot.sound in its dependency audit. All nine example checks passed, including D I at order two with budget 53. The budget also pays for final safety inspection. It is neither a claim of minimal time nor the length of the separate Python execution. In that illustration the scheduling order differs.

A combined exploratory evaluation including D applied to the first projection of arity two at orders two and three was stopped after 32 seconds without complete output. Its numerical results are UNKNOWN. The general threshold follows independently from [the projection proof](../formal/FrontierResearch/Trees.lean#L142) and the equivalence. No failed budget can establish a negative instance. A direct useful bound on the machine for negative inputs remains a further question.
