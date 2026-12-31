# Solution review for December 31, 2026

## Universality over the integers

[Problem #473](https://vaclavrozhon.github.io/TCS500/#473) asks about automata that store integers in registers. A transition may guess new register values. Every word has at most one accepting run, with register values included in the run. [The accepted proof](https://prove2.me/submissions/7b3f2cc5-891f-4f00-bef8-d849f343c1fe) gives one algorithm deciding whether every word is accepted, as required by the [formal statement](https://github.com/vaclavrozhon/TCS500/blob/f46fd7e97b10ae7f34ab572a10148357269018fe/Atlas500/GroupA/Trees.lean#L107-L108).

Keep a finite interval containing all constants discrete and allow rational values in the two tails. Any finite pair of competing accepting runs could be mapped back to the integers in order, preserving the constants. Unambiguity therefore survives this enlargement. Outside the central interval a guess in an accepting run must be pinned down by the input. The proof bounds the length of a shortest rejected word and reduces the search to a finite set of values. The verified program uses exhaustive search. Its statement gives no space complexity classification.

Václav Rozhoň directed the project. OpenAI Codex developed the argument and the Lean proof. The Atlas counts the accepted decision theorem once, on 31 December 2026.

## A load lower bound for parallel joins with arbitrary messages

[Problem #349](https://vaclavrozhon.github.io/TCS500/#349) asks how much communication a parallel algorithm needs to list every tuple in a join. [The accepted Lean proof](https://prove2.me/submissions/a191b723-ea80-4e18-8ffa-ac4546bb99b6) refutes the [full guarantee for unrestricted messages](https://github.com/vaclavrozhon/TCS500/blob/f46fd7e97b10ae7f34ab572a10148357269018fe/Atlas500/GroupD/ParallelExtra.lean#L61-L75).

The example uses the five relations ABC, DEF, AD, BE and CF of [Hu and Tao, Theorem 1](https://cs.uwaterloo.ca/~xiaohu/papers/jacm.pdf#page=7). Their lower bound requires a machine emitting a tuple to have obtained all its constituent rows. Here the machine can infer the answer from any messages it receives. Each answer reveals three independently chosen labels. The relation DEF forces a machine emitting a substantial fraction of the answers to reveal many distinct labels. Counting its possible local inputs and transcripts then bounds the information it could have learned, even with adaptive communication.

For sufficiently large integers q, take p = q⁶ machines and m = 5q²⁴ input rows. The load required in any constant number of rounds is at least a constant times m/p^(1/3). The schema has fractional edge-cover number two, so the proposed bound would be at most a constant times m/√p times a fixed power of log m.

Václav Rozhoň directed the project. OpenAI Codex developed the argument and the Lean proof. The Atlas counts the accepted refutation once, on 31 December 2026.
