# TCS500 solution review · December 30, 2026

## The lower bound for stationary cover time

[Problem #160](https://vaclavrozhon.github.io/TCS500/#160) asks how long it takes a reversible Markov chain to visit all its states when it starts in the stationary distribution. Suppose the chain is irreducible and has n ≥ 2 states. Write H for the sum of the reciprocals of the first n−1 positive integers. The [Lean proof on Prove2Me](https://prove2.me/theorems/5c4a252c-659e-5212-96fa-19fcb0d1c2b7) establishes that the expected number of steps is at least (n−1) H. The [paper](https://hexagonmath.org/2612.08277v1) strengthens this bound by dividing it by the probability that a step changes the state.

The [reduction](https://prove2.me/submissions/52400693-e6ed-4525-a753-632c96523524) is complete. Its last two inputs are the [table certificates](https://prove2.me/submissions/e7b9d9c2-e60a-4818-8e1d-6475c4667a44) and the [bounds for indices 42 through 147](https://prove2.me/submissions/4379a030-042c-409f-9a89-57214ec1eaa1). Prove2Me accepted the last certificate on December 30. The paper appeared on December 26, so the Atlas still counts 141 likely public solutions among the 500 problems. Of these, 61 now have documented Lean proofs.
