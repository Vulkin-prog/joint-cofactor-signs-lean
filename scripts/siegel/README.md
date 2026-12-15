# Closing the progression premise in Lean

The comparison project proves `signed_local` and `signed_operator` with the precise estimate `swInput` for primes in reduced progressions. The [application](LocalTheorem.lean.in) derives that estimate at exponents 2 and 210 from the Jacobsthal project in the OpenAI mathematical release. It then proves `JointCofactors.Proof.signed_local_unconditional` and `JointCofactors.Proof.signed_operator_unconditional`. Read [the definitions](../../JointCofactors/BasisData.lean) of `signedLocal` and `channelEstimate` for all quantifiers. This component has no axiom asserting a prime-distribution theorem.

## Reproduction

With Git, Python 3.10 or later, the pinned Mathlib environment and Lean 4.37.0-rc2, run from the repository root

```sh
lake build JointCofactors
lake env python3 scripts/siegel/build.py --jobs 2
lake env python3 scripts/siegel/bridge.py --fresh
```

The [builder](build.py) fetches a sparse checkout into `.lake/siegel/upstream`. The option `--checkout path/to/openai-math` selects an existing checkout at the pinned revision. Use `--prepare-only` for source verification without the build. The [manifest](port.json) contains the SHA-256 values of both the upstream and the adapted UTF-8 sources with LF line endings. It covers 133 OpenAI modules, 19 from the PrimeNumberTheoremAnd patch, and seven from the StrongPNT patch. The adaptation changes module headers, imports, declaration visibility and options. Thirty modules also need individually recorded edits. The builder extracts the relevant new-file hunks of the two patches directly, verifies the results and compiles the 159 files in dependency order.

The [second program](bridge.py) compiles the application at trust level zero, checks the axiom reports of four named statements and, with `--fresh`, replays the import closure of `LocalTheorem` using `leanchecker`. The report is in `.lake/siegel/bridge.json`. The [recorded replay](../../docs/siegel.json) succeeded for the pinned sources and Lean version. The optional project is independent of the six local comparison checks for the 84 main statements. Neither check constitutes registration.

## Attribution

OpenAI's [source](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Jacobsthal/Sieve/ResidueSqrtSplit.lean) is distributed under [Apache-2.0](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/LICENSE). The pinned release supplies the selected auxiliary files with the [PrimeNumberTheoremAnd patch](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/patches/PrimeNumberTheoremAnd-lean4341.patch) and [StrongPNT patch](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/patches/StrongPNT-lean4341.patch). The corresponding original projects are [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/c39a751132c88b6e8080b74c74023fd95b3d8be0) and [StrongPNT](https://github.com/math-inc/strongpnt/tree/2f5835c322314f55f1026ec2f139d704b7c45c69). The builder uses only files from the pinned OpenAI release. This repository distributes the adaptation recipe and the new applications. The original authors' credits in the sources are retained.
