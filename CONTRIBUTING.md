# Commit messages

Use [Conventional Commits](https://www.conventionalcommits.org/en/v1.0.0/).
Use a lowercase type and, when helpful, a scope identifying the project.

- `feat(erdos-291): prove the upper density bound`
- `test(erdos-513): check the theorem statement`
- `docs(readme): link the published theorem`

For proof changes, describe the mathematical scope and verification in the
commit body. Preserve commit IDs cited in submissions and verification records.

To enable the subject check in a checkout without existing hooks, run
`git config --local core.hooksPath .githooks`. If you already use hooks,
call `.githooks/commit-msg "$1"` from your existing commit-msg hook.
