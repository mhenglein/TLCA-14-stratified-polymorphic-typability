# Test the machine in isolation

13 December 2026 · [Issue 68](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/68) · codex/TLCA-14-bare · base fb8193ca1e8d6c66c38582dc829dbf176bc13370

## Plan

The program used the term grammar, slot count and numerical block size from modules that also imported the typing rules. Move the three unchanged definitions to a small common input module. Build the operational statements and proofs of policy uniqueness, one deadline and routing choices from a copy containing only the seven machine files and the Lake configuration. Verify the typing types and predicates are absent. Verify the moved definitions stayed identical and recheck the entire integrated proof.

## Outcome

Checked the five moved definitions byte for byte against the base, from each declaration to the following blank line. Only imports, comments and file placement changed. The two acceptance tests are [May](../formal/FrontierResearch/ContactProgram.lean#L77) and [FiniteTime](../formal/FrontierResearch/ContactPolicy.lean#L137).

From the repository root with the pinned Lean and Lake, this recreates the independent check. The three unknown-identifier diagnostics from `#check_failure` are expected. The source directory contains no module defining types or typing.

```sh
(
  set -eu
  d=$(mktemp -d "${TMPDIR:-/tmp}/TLCA-14-untyped.XXXXXXXX")
  mkdir "$d/FrontierResearch"
  cp formal/lakefile.toml formal/lean-toolchain formal/lake-manifest.json "$d/"
  for name in Input ContactGame ContactProgram ContactChoice ContactClock ContactPolicy ContactFork
  do
    cp "formal/FrontierResearch/$name.lean" "$d/FrontierResearch/"
  done
  cd "$d"
  lake build FrontierResearch.ContactPolicy FrontierResearch.ContactFork
  cat > Read.lean <<'EOF'
import FrontierResearch.ContactPolicy
import FrontierResearch.ContactFork
open FrontierResearch
#check Contact.FiniteTime
#check Contact.Executed
#check Contact.positional
#check Contact.opposite
#check_failure FrontierResearch.Ty
#check_failure FrontierResearch.Deriv
#check_failure FrontierResearch.Typable
EOF
  lake env lean Read.lean
)
```

All seven modules compiled. The four operational declarations were present and all three checks for absence passed. The independent build proves that the policy is specified without a type system in scope. It cannot settle whether the underlying operations have a natural interpretation. That requires reading the rules, examples and review. The separate [equivalence proof](../formal/FrontierResearch/ContactDecision.lean#L52) imports both sides.
