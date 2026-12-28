# Exact sampling of matroid bases

[TCS500 #265](https://vaclavrozhon.github.io/TCS500/#265) asks whether one can sample a basis with prescribed rational marginals and weak negative regression in expected polynomial time. **Yes.** One machine works for every finite matroid presented by an independence oracle and every rational point of its base polytope. The same distribution satisfies the inequalities for all increasing functions. The guarantees include boundary points and rank zero.

[Proof outline](Proof.md) · [Guide to the Lean development](Guide.md) · [Conclusion](MatroidSampler.lean) · [Axiom reports](axioms.log)

The proof samples an order and accepts elements greedily. Switching adjacent elements certifies the distributional inequalities. The ordinary computation walks between simplices whose volumes give the order probabilities. A second computation corrects the small finite-time error exactly. It is selected with sufficiently small probability that its cost preserves the expected polynomial bound.

## Formal statement

The final declaration is

```lean
theorem solution : Atlas500.GroupC.TCS2861
```

[The machine model and target](Definitions/Def_TCS500_C_Algorithms.lean#L281-L321) are identical to the corresponding declarations in [the Atlas release](https://github.com/vaclavrozhon/TCS500/blob/f46fd7e97b10ae7f34ab572a10148357269018fe/Atlas500/GroupC/Interactive.lean#L7-L46). This proof uses the environment of the [Prove2Me target](https://prove2.me/theorems/3fc53bd2-0374-5a6e-9446-d710821a1b70). The eleven files in `Definitions/` are its statement dependencies. There are no additional mathematical assumptions. The final axiom report lists only `propext`, `Classical.choice` and `Quot.sound`.

## Reproduction

Use Lean 4.33.1 with the Mathlib revision in [lakefile.toml](lakefile.toml). From this directory, with Elan, Python 3 and Bash installed, run

```sh
lake update
lake exe cache get
lake env bash check.sh
sha256sum --quiet -c SHA256SUMS
```

The check compiles the dependencies and all 370 modules. It then generates and checks [the single-file version](Reduction.lean) and runs [the axiom queries](Inspect.lean). The initial module comments are retained in the individual files. With an existing build of this exact Mathlib revision, setting `LEAN_PATH` to the corresponding dependency paths also suffices to run `bash check.sh`.

## Provenance

Václav Rozhoň directed the project. OpenAI Codex developed the mathematical argument and the Lean proof. This release reports local formal verification on December 28, 2026. The proof uses a walk on compatible orders and iterated integration of rational affine functions. The source and the pinned definitions are included so that the verification can be repeated independently.
