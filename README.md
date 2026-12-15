# Joint cofactor signs in prime-factor windows on consecutive integers

A Lean 4.37.0-rc2 formalization for Brice Pouly's [Zenodo paper](https://doi.org/10.5281/zenodo.24578855). The goal is one Palomar record for this paper. **Partial development.** The main arithmetic estimates are open in this repository. No registry submission or manuscript revision has been made.

## Main results here

A [nine-page research note](docs/two-rough-parts.pdf) with [TeX source](docs/two-rough-parts.tex) proposes an affirmative answer to Question B.2 for every fixed positive shift and every fixed progression. It distinguishes the Lean results from the written transfer through the joint Dickman argument. That transfer needs independent review.

* **Appendix B.** A signed renewal inequality, a uniform estimate on every translated and truncated log and residue interval, and decay of the full signed fair-split operator, including its residue-constant modes. The [main comparison](Challenge.lean) states the progression input explicitly. A [separate Lean build](scripts/siegel/README.md) proves that input and the two resulting unconditional statements on the same toolchain. The full dyadic question requires further arguments outside Lean.
* **Disclosure.** For a real sign matrix with $K$ columns the exact loss in going from sign tests to total absolute mass is $K/\mathbb E|S_K|$, with $S_K$ a simple symmetric walk. The code proves this sharp finite factor, its $\sqrt{2K}$ upper bound, and exact decoding with both labels under the product threshold.
* **Prime marks and messages.** [Eight affine masks](docs/masks.md) recover the degree-three extraction, at optimal coefficient cost in the affine class. A finite stochastic message has an exact score loss controlled by the mixing of opposite signs. A single bit achieves zero loss.

See the [research log and proof map](docs/findings.md) for hypotheses and remaining work. The [concordance](docs/concordance.md) maps the 19 theorem, proposition, lemma and corollary environments of the release. Question B.2 is separately indexed in the research log.

## Reproduce

With Lean and the pinned Mathlib dependencies installed, run from the repository root

```sh
lake build
python3 scripts/axioms.py
python3 scripts/check_sources.py
lake comparator --paranoid --json
python3 scripts/check_masks.py
```

[Challenge](Challenge.lean) and [Solution](Solution.lean) give the comparison boundary. See the [source hashes](docs/validation.json), [axiom inventory](docs/axioms.json), [comparison report](docs/comparator-report.json) and [local Verso check](docs/rendering.json). The [optional application](scripts/siegel/LocalTheorem.lean.in) is excluded from that comparison and has a separate reproduction procedure. Its [fresh kernel replay](docs/siegel.json) succeeded. All four inspected declarations use only `propext`, `Classical.choice` and `Quot.sound`.

Software is under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) and the [adaptation register](docs/reuse.json). The manuscript and its headings retain [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The new research notes are also available under CC BY 4.0. OpenAI Codex (GPT-6) developed the proofs and prepared the notes at the author's request. No independent human review is implied.
