# Interruptible execution

13 December 2026. Codex TLCA-14-batches. [Issue 50](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/50), A008, d63da5110fcc2818485d47fcca96bed794be38ae. Exploratory proof outline.

## What changes

The opponent may choose **any pending job**, inspect any channel or interrupt with any enabled challenge to the traffic already present. No initialization pass over subterms, private annotation on the input, or fixed ordering of evaluation. Address changes take effect everywhere, including in the environments and destinations of dormant closures. The previous queue followed by the board game is one way of scheduling. The converse must handle all schedules, even a challenge immediately after the first application appears.

## Contract

Keep a natural budget on total program steps (the initial sum of job sizes) and a separately chosen finite budget for every stretch between program steps. Each interaction consumes a round of the latter. At zero the board must be quiet, with terminating and safe inspections. A pending job may still be selected and resets the interaction budget for the new state. At zero program budget there must be no pending jobs and the remaining board must still win the ordinary interaction game. All challenges must be answered within the declared budgets. A player cannot decide a previous move after seeing later choices.

## Route

For soundness let the adversary repeatedly select the first job before requesting any interactions. Read the resulting board backwards. For completeness use induction on the program budget, then on the interaction budget. The only new invariant needed is that every response supplies a valuation whose pullback along its address change agrees with the old one after freeing an unused key. This transports the unresolved jobs, including every alias created by a collision. A job may raise the cost of the board. Reset that budget only when the program size strictly decreases. Test idle copies which become active late, both collision orders, alpha-capture and the hidden uses in C018 and C019. The proof should not require any particular schedule or fairness.
