# A bound for the Erdős maximum-term constant

This project formalizes Theorem 1 of Jonathan Agustin’s [technical note](https://doi.org/10.5281/zenodo.25118114). The target is exactly
`Erdos513.maxTermConstant ≤ (12399 : ℝ) / 20000`. The exact value is open.

The development adapts [Nakamoto Umaru’s proof](https://github.com/hhmm-umr/erdos-513-upper-bound/tree/8ec7a39cfc7c2e8d2c77e2533578e4da888f1bd2) at 31/50, [registered on Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000047&version=1). The new certificate uses thirteen elimination rounds. The paper’s source archive contains the generating scripts and patches. The proof here contains the resulting Lean modules, including the modified threshold, arithmetic certificates and headline theorem. Original copyright notices are retained.

Run `lake exe cache get` and `lake build Challenge Solution` in this directory with the pinned toolchain. From the repository root, run `scripts/verify-comparator.sh erdos/513` to compare the single Challenge target with the Solution. The hole in Challenge is intentional. See [formalization.yaml](formalization.yaml) for automation, scope and provenance.
