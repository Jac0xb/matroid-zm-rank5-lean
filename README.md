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
- **Build:** `lake build` succeeds cleanly (1,568 jobs, `0` errors, `0` warnings outside `Challenge.lean`).
- **Multi-Kernel Verification:** Verified by `lake comparator --config comparator.json --paranoid` across all 6 independent kernels (`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche --verified`, `con-ron --verified`, and `Lean default`) (`lean4lean` / `con-leche` / `con-ron`: `14,757 / 14,760` declarations).
- **Axiom Hygiene:** `0` `sorry` outside `Challenge.lean`, `0` `native_decide`, `0` `set_option`, and all exported theorems depend strictly on the standard Lean axioms `[propext, Quot.sound, Classical.choice]`.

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
