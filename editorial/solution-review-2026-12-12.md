# December 12, 2026 · Approximate multicommodity-flow sparsifiers

Anas Kournif submitted an affirmative proof for problem #72 (TCS-7380) and reports that GPT-6.3 generated it. We replayed the proof against the benchmark declaration in Lean 4.30.0. The kernel check used only Lean’s standard axioms of propositional extensionality, choice and quotient soundness. [Benchmark statement](https://github.com/vaclavrozhon/TCS500/blob/e920544ee63c5033425ab18c5c3f44ab244b6300/Atlas500/GroupA/Graphs.lean#L43)

For each terminal count and positive error, there is a bound on the number of vertices in the replacement graph, independent of the input graph and its capacities. One replacement graph satisfies the required congestion inequalities for all fractional terminal demands simultaneously. This answers the unrestricted graph sparsifier question of Andoni, Gupta and Krauthgamer. [Original question](https://arxiv.org/abs/1310.3252)

## December 13 update

Kournif published the [Lean proof and reproduction instructions](https://doi.org/10.5281/zenodo.25161782). The [public ZIP](https://zenodo.org/records/25161782/files/TCS7380-reproduction.zip?download=1) matches the archive we verified byte for byte. Its SHA-256 is `b84b8296c6bd38e6510683eff2d731aada0f4a91db47b19e890487de4c801975`.

Zenodo lists December 12 as the work’s date. The [record](https://zenodo.org/api/records/25161782) was created on December 13, 2026, the day Kournif confirmed that he made the archive public. We count the result and its Lean proof once, on December 13. Kournif directed the research and credits GPT-6.3 with generating the formal proof.
