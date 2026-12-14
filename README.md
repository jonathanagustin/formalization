# Formalization

Each project pairs a theorem statement with a Lean 4 proof. The links below identify the results in the published papers.

| Lean project | Published result |
| --- | --- |
| [Upper density one for harmonic denominator cancellation](erdos/291/) | [Theorem 2](https://doi.org/10.5281/zenodo.25123544) |
| [Maximum-term constant upper bound](erdos/513/) | [Theorem 1](https://doi.org/10.5281/zenodo.25118114) |

## Repository layout

This repository is the umbrella for these Lean formalizations. It is never renamed or replaced, because Palomar registry records cite it by repository name and commit.

- `erdos/291` and `erdos/513` live directly in this repository.
- Each new result gets its own public child repository named `formalization-erdos-<N>`, with a short suffix such as `-covers` when one problem has several papers. Each child repository is submitted to Palomar on its own and included here as a git submodule at `erdos/<N>`, pinned to the registered commit.
- A child repository is created from the template repository [formalization-template](https://github.com/jonathanagustin/formalization-template), and only after the corresponding paper has a Zenodo DOI.
- Child repositories carry the same signed-commit and author-identity rules as this repository.
