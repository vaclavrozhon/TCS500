# TCS500 solution review · December 29, 2026

The [prophet secretary problem, #333](https://vaclavrozhon.github.io/TCS500/#333), brings the number of likely public solutions to **139 of 500 (27.8%)**. Of these, **58** have public Lean proof evidence.

## What number answers the question?

An observer knows the laws of independent nonnegative offers. The offers arrive in uniformly random order. The observer learns the identity and value of each arriving offer and must accept or reject it immediately. Only the first accepted offer pays. The benchmark is the expected maximum, assumed positive and finite. The problem asks us to estimate, within 0.01, the largest fraction of this benchmark that the observer can guarantee in every instance.

**The answer 0.72 suffices.** In [Theorem 1.1](https://arxiv.org/pdf/2612.26657v2#page=2), Navneel Singhal shows that the worst ratio is unchanged if one offer is a constant and all the others are independent draws from a common law. [Theorem F.1](https://arxiv.org/pdf/2612.26657v2#page=157) bounds the infimum in this restricted family. The [combined bounds in Section 13.3](https://arxiv.org/pdf/2612.26657v2#page=124) put the ratio strictly between 0.72263 and 0.72264. The error of 0.72 is therefore less than 0.00264. The earlier assessment on December 1 had a gap of 0.023 between the available endpoints.

## Why the guarantees agree

The [formal model](https://github.com/NavneelSinghal/prophet-inequalities/blob/2487938a650f755218a6eb11db86ed5dca658301/lean/ProphetSecretary/Model.lean#L23) takes the supremum over stopping rules after averaging each rule's payoff over all permutations. A rule knows the laws and sees only the observed prefix. A list of past identity-value pairs and the current pair carry exactly the information in the two lists of identities and values used by the Atlas. At each length there are only finitely many identity lists, so measurability for each such list is equivalent to joint measurability. The uniform seed has the same law whether or not its interval contains the left endpoint. Nonnegativity makes the integrability conditions equivalent since each offer is bounded by the maximum and the maximum is bounded by their sum.

For each instance let its value be the supremum of expected payoffs divided by its benchmark. Let c be the infimum of these values. Every instance admits a rule achieving at least c minus any positive slack. Conversely, if a number r has the guarantee required by the Atlas, each instance has value at least r by taking the slack to zero. Thus the supremum in the Atlas is c. This argument needs no worst instance attaining the infimum.

## Formal evidence and date

Singhal's [first repository commit](https://github.com/NavneelSinghal/prophet-inequalities/commit/72668900ffe7e4810dde47dc82efd2df1e1aa674) dates from December 14 and contains both Lean theorems. The [first arXiv submission](https://arxiv.org/abs/2612.26657v1) dates from December 16. Version 2 combines the two parts.

The proof of [Sharp.PS.sharp_secretary](https://github.com/NavneelSinghal/prophet-inequalities/blob/2487938a650f755218a6eb11db86ed5dca658301/lean/ProphetSecretary/Proofs/Assembly.lean#L33) identifies the two infima. [Sharp.IID.sharp_ratio](https://github.com/NavneelSinghal/prophet-inequalities/blob/2487938a650f755218a6eb11db86ed5dca658301/lean/ProphetSecretary/Proofs/Companion.lean#L179) gives a numerical enclosure for the same restricted constant. This review compared the definitions and theorem statements. We did not independently rebuild [Singhal's project](https://github.com/NavneelSinghal/prophet-inequalities/blob/2487938a650f755218a6eb11db86ed5dca658301/lean/README.md) or verify a separate Lean translation to the Atlas declaration.

## A second proof for symmetric Markov chains

For [#347](https://vaclavrozhon.github.io/TCS500/#347), ryo proved the [identity testing theorem](https://prove2.me/theorems/1541a961-33aa-5caa-a212-2ad9121fa14d) on December 25. Prove2Me accepted a [second proof using repeated blocks](https://prove2.me/submissions/27058fd5-2b65-4f70-8e80-3ee3bdba3cef) on December 27. When a state has supplied a full block of transitions, the test starts another block there. Thus it can keep using visits even if the trajectory returns to a few states very often. The program uses a single trajectory from the specified start. The earlier proof retains its date and credit.
