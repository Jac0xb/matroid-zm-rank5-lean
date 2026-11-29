# Log-Concavity of Matroid $Z$-Polynomials for All Finite Matroids of Rank $\le 5$

Unconditional, Hodge-theory-free Lean 4 (`v4.35.0` + Mathlib) formalization proving that for every finite matroid $M$ of rank $r \ge 4$, $0 < z_1(M) < z_2(M) \le \binom{z_1(M)}{2}$, and consequently that the $Z$-polynomial $Z_M(t)$ is log-concave for every finite matroid $M$ of rank $\le 5$ (and strictly log-concave for $2 \le r \le 5$). Combined with the rank-$6$ counterexample repos, this establishes that rank $6$ is the exact minimal rank at which log-concavity of $Z_M(t)$ fails.

*Priority and ancillary checks:* Novelty is stated relative to the cited papers; broader priority across the wider literature is left open. Elementary $U_{2,3}$ calibration and Boolean $U_{r,r}$ sharpness checks are retained as ancillary checks in `Solution` modules rather than selected theorems in `comparator.json`.

## Exported Theorems (`Challenge.lean`)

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

- B. Elias, N. Proudfoot, and M. Wakefield, *The Kazhdan–Lusztig polynomial of a matroid*, Adv. Math. **299** (2016), 36–70, [arXiv:1412.7408](https://arxiv.org/abs/1412.7408).
- N. Proudfoot, Y. Xu, and B. Young, *The Z-polynomial of a matroid*, Electron. J. Combin. **25**(1) (2018), #P1.26, [arXiv:1706.05575](https://arxiv.org/abs/1706.05575).
- T. Braden, J. Huh, J. P. Matherne, N. Proudfoot, and B. Wang, *Singular Hodge theory for combinatorial geometries*, J. Amer. Math. Soc., [arXiv:2010.06088](https://arxiv.org/abs/2010.06088).
- Companion rank $\le 5$ real-rootedness repo: [`matroid-zm-rank5-realroots-lean`](https://github.com/Jac0xb/matroid-zm-rank5-realroots-lean).

## Acknowledgments & License

Developed by Jacob (`@Jac0xb`) with AI assistance under human review and formal verification. Released under the [Apache-2.0 License](LICENSE).
