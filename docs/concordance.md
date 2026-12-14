# Source concordance

Brice Pouly, [Joint cofactor signs in prime-factor windows on consecutive integers](https://doi.org/10.5281/zenodo.24578855). The statement headings and source locations refer to the [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) Zenodo release. This index pairs the printed headings with TeX environments in input order. It includes 19 entries. Labels, when shown, are taken from the statement. A heading may introduce an external input, a conditional statement or a result proved in the paper. The index records their locations without assigning proof status.

Page numbers count PDF pages starting at one. File paths are relative to the root of the source ZIP. [The machine-readable index](statements.json) includes full paths and SHA-256 digests of the inclusive line spans, with LF line endings and no final newline. The `refs` field lists explicit LaTeX cross-references in the statement only. It does not describe the proof dependencies.

## `Joint_Cofactor_Signs.pdf`


### `Joint_Cofactor_Signs_sources/main.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 1.1 | 2 | 61–69 | `Separate observations` |
| Theorem 1.2 | 2 | 72–79 | `Partial disclosure` |

### `Joint_Cofactor_Signs_sources/mass.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition 2.1 | 3 | 9–17 | `Physical dispersion` |
| Lemma 2.2 | 4 | 21–36 | `Dispersion for rough moduli` |

### `Joint_Cofactor_Signs_sources/graph.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 3.1 | 6 | 7–31 | `Numerical phases in a path expansion` |
| Lemma 3.2 | 7 | 82–88 | `Marked graph transfer` |
| Theorem 3.3 | 9 | 172–180 | `th:free` |

### `Joint_Cofactor_Signs_sources/fibres.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 4.1 | 10 | 3–5 | `th:fibres` |

### `Joint_Cofactor_Signs_sources/windows.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition 4.2 | 12 | 3–9 | `prop:many` |

### `Joint_Cofactor_Signs_sources/observations.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition 4.3 | 13 | 26–32 | `prop:quot` |
| Theorem 4.4 | 14 | 53–60 | `th:power` |

### `Joint_Cofactor_Signs_sources/states.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 5.1 | 14 | 6–19 | `th:nine` |

### `Joint_Cofactor_Signs_sources/counts.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 6.1 | 16 | 18–30 | `Gaussian approximation and residues` |
| Theorem 6.2 | 16 | 32–39 | `Dependence on the observed label` |
| Corollary 6.3 | 17 | 41–58 | `Constants for the prime windows` |

### `Joint_Cofactor_Signs_sources/balanced.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition 7.1 | 19 | 4–10 | `prop:good` |

### `Joint_Cofactor_Signs_sources/sieve.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition A.1 | 21 | 5–7 | `prop:sieve` |
| Proposition A.2 | 22 | 71–77 | `prop:origin` |

### `Joint_Cofactor_Signs_sources/rough.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Corollary B.1 | 24 | 3–10 | — |

## Reproduce the source check

Run `python3 scripts/check_sources.py` from the project root, or supply a directory containing the original ZIP and PDF files as its argument. It checks every artifact against [the pinned release](source.json), reads the TeX in memory and verifies the span digests. This is a source-integrity check. Correct interpretation of every statement still requires reading the paper.
