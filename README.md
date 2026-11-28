# Log-Concavity of Matroid $Z$-Polynomials for All Finite Matroids of Rank $\le 5$

Unconditional Lean 4 (`v4.35.0` + Mathlib) formalization proving that the $Z$-polynomial $Z_M(t)$ is log-concave for every finite matroid $M$ of rank $\le 5$. Combined with the rank-$6$ counterexample repos, this establishes that rank $6$ is the exact minimal rank at which log-concavity of $Z_M(t)$ fails.

## Exported Theorems (`Challenge.lean`)

- `ZmRank5.zPoly_u23_calibration`
- `ZmRank5.zPoly_boolean_sharp`
- `ZmRank5.zPoly_coeff1_lt_coeff2_le_choose`
- `ZmRank5.zPoly_logConcave_of_rank_le_five`
- `ZmRank5.zPoly_strictly_logConcave_of_rank_two_to_five`

## Verification Summary

- **Toolchain:** Lean `v4.35.0` + Mathlib (exact pins in `lean-toolchain` and `lake-manifest.json`).
- **Local pre-submission checks:** Built locally with `lake build` and checked locally with `lake comparator --config comparator.json --paranoid` prior to submission. Authoritative server-side build, warning, and kernel verification outputs for this commit are recorded in Palomar's mechanical verification report.
- **Axiom Hygiene:** No `sorry`, `native_decide`, or custom axioms in `Solution` modules; `comparator.json` restricts all compared theorems strictly to the standard Lean axioms `[propext, Quot.sound, Classical.choice]`.
## Reproduce Locally

```bash
lake build
lake comparator --config comparator.json --paranoid
```

*(On macOS, pass `--inadvisably-no-sandbox` to `lake comparator` if bubblewrap is unavailable; on Linux, the default sandboxed comparator runs directly.)*

## References

- N. Proudfoot, Y. Xu, and B. Young, *The Z-polynomial of a matroid*, Electron. J. Combin. **25**(1) (2018), #P1.26, [arXiv:1706.05575](https://arxiv.org/abs/1706.05575).
- Companion rank <= 5 real-rootedness repo: [`matroid-zm-rank5-realroots-lean`](https://github.com/Jac0xb/matroid-zm-rank5-realroots-lean).

## Acknowledgments & License

Developed by Jacob (`@Jac0xb`) with AI assistance under human review and formal verification. Released under the [Apache-2.0 License](LICENSE).
