# Application paths classified on main

15 December 2026 · [Issue 273](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/273) · [Verified main b5a6ca3](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/b5a6ca331b42b0b8f5727960a71862eddccc4621) · [Previous checkpoint](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/55915ce7d7a4620c68e1ea17e29543df0201bd35)

The [projection-depth file](formal/FrontierResearch/ScopePathTail.lean) in this draft matches the one on main byte for byte. Main supersedes the stopped checkpoint. See [C141](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/blob/b5a6ca331b42b0b8f5727960a71862eddccc4621/research/claims/C141.md) for the complete classification and [the article](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/blob/b5a6ca331b42b0b8f5727960a71862eddccc4621/output/pdf/scopepath.pdf) for the proof. Formal and research checks passed. Lean audited 3,400 declarations across 556 modules with fresh kernel replay.

At every order n ≥ 2, a path through applications always permits moving a subterm into a fresh binding exactly when every step is a function step except for a possible final argument step. The result concerns universal safety over all siblings. It does not give a direct test for arbitrary terms or cover paths through abstractions.

The previous next test is settled. Use main for any separate investigation of [the general question](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/blob/b5a6ca331b42b0b8f5727960a71862eddccc4621/research/questions/Q002.md). No continuation is pending on this draft. Keep this note off main.
