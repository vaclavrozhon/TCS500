# Solution review for December 31, 2026

## Universality over the integers

[Problem #473](https://vaclavrozhon.github.io/TCS500/#473) asks about automata that store integers in registers. A transition may guess new register values. Every word has at most one accepting run, with register values included in the run. [The accepted proof](https://prove2.me/submissions/7b3f2cc5-891f-4f00-bef8-d849f343c1fe) gives one algorithm deciding whether every word is accepted, as required by the [formal statement](https://github.com/vaclavrozhon/TCS500/blob/f46fd7e97b10ae7f34ab572a10148357269018fe/Atlas500/GroupA/Trees.lean#L107-L108).

Keep a finite interval containing all constants discrete and allow rational values in the two tails. Any finite pair of competing accepting runs could be mapped back to the integers in order, preserving the constants. Unambiguity therefore survives this enlargement. Outside the central interval a guess in an accepting run must be pinned down by the input. The proof bounds the length of a shortest rejected word and reduces the search to a finite set of values. The verified program uses exhaustive search. Its statement gives no space complexity classification.

Václav Rozhoň directed the project. OpenAI Codex developed the argument and the Lean proof. The Atlas counts the accepted decision theorem once, on 31 December 2026.
