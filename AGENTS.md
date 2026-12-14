# Agent instructions

These rules apply to every change in this repository.

## Repository layout

- Never rename or replace this repository. Palomar registry records cite it by repository name and commit.
- Keep `erdos/291` and `erdos/513` directly in this repository.
- Put each new result in its own public child repository named `formalization-erdos-<N>`. Add a short suffix such as `-covers` when one problem has several papers.
- Create each child repository from the template repository `jonathanagustin/formalization-template`, and only after its paper has a Zenodo DOI.
- Apply the signed-commit ruleset (`required_signatures` on `~ALL`, no bypass actors) and the default-branch protection (`deletion` and `non_fast_forward` on `~DEFAULT_BRANCH`) to each new child repository. Template repositories do not copy rulesets.
- Submit each new result to Palomar from its child repository, not from this repository.
- After registration, add the child repository to this repository as a git submodule at `erdos/<N>`, pinned to the registered commit.
- Never put unpublished results in this repository or in any other public repository. Every branch, commit and pull request in a public repository is public.
- Never submit to Palomar, register, or withdraw a submission without Jonathan's explicit confirmation.

## Commits

- Sign every commit.
- Use `jonathanagustin <5193877+jonathanagustin@users.noreply.github.com>` as both author and committer.
- Do not include any AI attribution or `Co-authored-by` trailers.
- Follow [CONTRIBUTING.md](CONTRIBUTING.md) for commit subjects.
