# TCS500 solution review · December 30, 2026

## The lower bound for stationary cover time

[Problem #160](https://vaclavrozhon.github.io/TCS500/#160) asks how long it takes a reversible Markov chain to visit all its states when it starts in the stationary distribution. Suppose the chain is irreducible and has n ≥ 2 states. Write H for the sum of the reciprocals of the first n−1 positive integers. The [Lean proof on Prove2Me](https://prove2.me/theorems/5c4a252c-659e-5212-96fa-19fcb0d1c2b7) establishes that the expected number of steps is at least (n−1) H. The [paper](https://hexagonmath.org/2612.08277v1) strengthens this bound by dividing it by the probability that a step changes the state.

The [reduction](https://prove2.me/submissions/52400693-e6ed-4525-a753-632c96523524) is complete. Its last two inputs are the [table certificates](https://prove2.me/submissions/e7b9d9c2-e60a-4818-8e1d-6475c4667a44) and the [bounds for indices 42 through 147](https://prove2.me/submissions/4379a030-042c-409f-9a89-57214ec1eaa1). Prove2Me accepted the last certificate on December 30. The paper appeared on December 26, which remains the date of the mathematical solution.

## Changing the order of integration

[Problem #424](https://vaclavrozhon.github.io/TCS500/#424) asks whether two iterated integrals must agree for continuous subprobability valuations. A valuation assigns a mass to each open set. [Yuxu Chen’s examples](https://chanyuxu.github.io/domain-theory/zfc-fubini-counterexamples/) use total mass one. The two inputs are a point and a Scott-open set, ordered respectively by the original order and by inclusion. The test returns 1 when the point belongs to the set and 0 otherwise.

In the [Cantor example, Theorem 6.3](https://chanyuxu.github.io/downloads/zfc-fubini-counterexamples/cantor-ideal-paper.pdf#page=16), integrating over the points first gives 1 after the second integration. Reversing the order gives a value between 1/4 and 1/2. [Ji, Xu and Zhao, Theorem 2](https://arxiv.org/pdf/2612.23893v1#page=4) obtain the pair p and 1 for every 0 < p < 1.

The [Lean statements](https://github.com/ChanYuxu/Fubini-Valuations-Lean/blob/66f549ef7d0cc0debf20ad8a9ae9a735f50e2bd1/Solution.lean#L44-L100) use the Scott topology of the componentwise order. They integrate the masses of strict upper level sets over the unit interval. The test and both inner integrals take values in that interval, so higher levels are empty. Every relevant level is open, hence taking its interior leaves it unchanged. The masses are finite and the single endpoint zero has Lebesgue measure zero. This identifies the integrals with those in the Atlas. The [external verification](https://github.com/ChanYuxu/Fubini-Valuations-Lean/actions/runs/49001154969) checks counterexamples to the universal equation. The [positive statement on Prove2Me](https://prove2.me/theorems/a324d54c-70b4-5deb-9300-fe54222993eb) remains open.

The [paper note](https://chanyuxu.github.io/Recent-Progress-on--Domain-Theory/papers/zfc-fubini-counterexamples/) is dated October 16. The [October 23 commit](https://github.com/ChanYuxu/Recent-Progress-on--Domain-Theory/commit/8b007c2cffb80e7c02fa5553a4cb00ade25a74c4) includes both Lean projects.

## Euclidean convex body chasing

In [Problem #88](https://vaclavrozhon.github.io/TCS500/#88), a player starts at the origin and moves to a point of each new convex set as it arrives. The cost is total Euclidean distance. Could a strategy in dimension d always pay at most a constant times √d times the cost of the best route chosen with advance knowledge of the entire sequence?

[Christianson’s Proposition 9](https://arxiv.org/pdf/2610.32670v2#page=14) rules this out. In dimension d = 2r + 1, let L be the distance between the two terminals in his construction. With Euclidean movement, every sequence in his distribution admits a route of cost at most √d · L. Every online strategy pays at least c r² L / (8√d) in expectation for an absolute constant c > 0. A uniform guarantee would hold in expectation as well, so its factor must be at least c r² / (8d), which grows linearly with d.

The requests are convex hulls of nonempty finite sets and hence compact. The strategy sees the current set before choosing its point, with no advance notice of the horizon. The [result for nested requests](https://arxiv.org/abs/2612.21049) concerns a narrower class of sequences. The [first version](https://arxiv.org/abs/2610.32670v1) of Christianson’s paper already included the Euclidean case.

The Atlas now records 143 likely public solutions in 500 problems, including 62 documented Lean proofs.
