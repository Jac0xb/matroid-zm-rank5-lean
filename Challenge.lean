module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset

/-!
# Universal Bounds on `z_2(M)` (`r ≥ 4`) and Log-Concavity of Matroid `Z`-Polynomials in Rank `≤ 5`

This challenge uses the exact same `FinMatroid`, lattice-of-flats, Möbius function, characteristic
polynomial, Kazhdan–Lusztig polynomial `P_M(t)` (Elias–Proudfoot–Wakefield 2016), and
`Z`-polynomial `Z_M(t)` (Proudfoot–Xu–Young 2018) definitions as `ZmRank6`.

It states:
1. Non-degeneracy calibration on `U_{2, 3}` (`Z_{U_{2,3}}(t) = 1 + 3t + t^2`).
2. Sharpness of `z_2(M) ≤ C(z_1(M), 2)` in every rank `r ≥ 4` (attained by Boolean `U_{r, r}`).
3. Universal sharp bounds `0 < z_1(M) < z_2(M) ≤ C(z_1(M), 2)` for every finite matroid of rank
   `r ≥ 4` (elementary proof, zero Hodge theory).
4. Log-concavity of `Z_M(t)` for every finite matroid of rank `r ≤ 5` (and strict log-concavity
   for `2 ≤ r ≤ 5`), showing that rank `6` is the exact minimum rank for non-log-concavity.
-/

@[expose] public section

open scoped Polynomial BigOperators Classical

namespace ZmRank5

/-- A finite matroid on a finite ground set `α`, specified by the three standard Whitney–Oxley
rank axioms. -/
structure FinMatroid (α : Type*) [Fintype α] [DecidableEq α] where
  /-- The rank function on subsets of the ground set. -/
  rk : Finset α → ℕ
  /-- Subcardinality: the rank of any subset is at most its cardinality. -/
  rk_le_card : ∀ A : Finset α, rk A ≤ A.card
  /-- Monotonicity: larger subsets have at least as large rank. -/
  rk_mono : ∀ ⦃A B : Finset α⦄, A ⊆ B → rk A ≤ rk B
  /-- Submodularity: `rk(A ∪ B) + rk(A ∩ B) ≤ rk(A) + rk(B)`. -/
  rk_submod : ∀ A B : Finset α, rk (A ∪ B) + rk (A ∩ B) ≤ rk A + rk B

namespace FinMatroid

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The rank of the matroid `M`. -/
def rank (M : FinMatroid α) : ℕ := M.rk Finset.univ

/-- A finite matroid is simple iff it has no loops and no parallel elements (equivalently,
every subset of cardinality at most 2 has rank equal to its cardinality). -/
def IsSimple (M : FinMatroid α) : Prop :=
  ∀ A : Finset α, A.card ≤ 2 → M.rk A = A.card

/-- Standard Tutte 2-connectivity (matroid connectedness): `M` has no 1-separation. -/
def IsConnected (M : FinMatroid α) : Prop :=
  ∀ A : Finset α, 1 ≤ A.card → 1 ≤ Aᶜ.card → M.rank + 1 ≤ M.rk A + M.rk Aᶜ

/-- A subset `F` is a flat (closed set) of `M` iff adding any element outside `F` strictly
increases its rank. -/
def IsFlat (M : FinMatroid α) (F : Finset α) : Prop :=
  ∀ x : α, x ∉ F → M.rk F < M.rk (insert x F)

/-- The finite set of all flats of `M`. -/
noncomputable def flats (M : FinMatroid α) : Finset (Finset α) := by
  classical
  exact Finset.univ.filter M.IsFlat

/-- The bottom flat of `M` (the set of loops; empty when `M` is simple). -/
noncomputable def botFlat (M : FinMatroid α) : Finset α := by
  classical
  exact Finset.univ.filter (fun x => M.rk {x} = 0)

/-- The closed interval `[F, G]` in the lattice of flats of `M`. -/
noncomputable def interval (M : FinMatroid α) (F G : Finset α) : Finset (Finset α) :=
  M.flats.filter (fun H => F ⊆ H ∧ H ⊆ G)

/-- The Möbius function `μ(F, G)` on the lattice of flats of `M`, defined by the standard
poset recursion `∑_{F ≤ H ≤ G} μ(F, H) = δ_{F, G}`. -/
noncomputable def mu (M : FinMatroid α) (F G : Finset α) : ℤ :=
  if M.IsFlat F ∧ M.IsFlat G ∧ F ⊆ G then
    if F = G then 1
    else - ∑ H ∈ (M.interval F G).erase G,
      if M.rk H - M.rk F < M.rk G - M.rk F then mu M F H else 0
  else 0
termination_by M.rk G - M.rk F

/-- The characteristic polynomial `χ_{[F, G]}(t) = ∑_{H ∈ [F, G]} μ(F, H) t^{rk(G) - rk(H)}`
of the interval `[F, G]` in the lattice of flats of `M`. -/
noncomputable def charPoly (M : FinMatroid α) (F G : Finset α) : ℤ[X] :=
  ∑ H ∈ M.interval F G, Polynomial.C (M.mu F H) * Polynomial.X ^ (M.rk G - M.rk H)

/-- Truncate a polynomial to its terms of degree strictly less than `n`. -/
noncomputable def lowTrunc (n : ℕ) (p : ℤ[X]) : ℤ[X] :=
  ∑ k ∈ Finset.range n, Polynomial.C (p.coeff k) * Polynomial.X ^ k

/-- The Kazhdan–Lusztig polynomial `P_{[F, G]}(t)` (Elias–Proudfoot–Wakefield 2016). -/
noncomputable def klPoly (M : FinMatroid α) (F G : Finset α) : ℤ[X] :=
  if M.IsFlat F ∧ M.IsFlat G ∧ F ⊆ G then
    if F = G then 1
    else
      let rhs : ℤ[X] :=
        ∑ H ∈ (M.interval F G).erase F,
          if M.rk G - M.rk H < M.rk G - M.rk F then
            M.charPoly F H * klPoly M H G
          else 0;
      - lowTrunc ((M.rk G - M.rk F + 1) / 2) rhs
  else 0
termination_by M.rk G - M.rk F

/-- The `Z`-polynomial `Z_M(t) = ∑_{F ∈ L(M)} t^{rk(F)} P_{M/F}(t)` (Proudfoot–Xu–Young 2018). -/
noncomputable def zPoly (M : FinMatroid α) : ℤ[X] :=
  ∑ F ∈ M.interval M.botFlat Finset.univ,
    Polynomial.X ^ (M.rk F - M.rk M.botFlat) * M.klPoly F Finset.univ

end FinMatroid

/-- **Calibration Check:** On `U_{2, 3}`, `Z_M(t) = 1 + 3t + t^2`. -/
theorem zPoly_u23_calibration :
    ∀ (M : FinMatroid (Fin 3)),
      (∀ A : Finset (Fin 3), M.rk A = min 2 A.card) →
      M.zPoly = 1 + 3 * Polynomial.X + Polynomial.X ^ 2 := by
  sorry

/-- **Sharpness of the Upper Bound (`r ≥ 4`):** For every `r ≥ 4`, the Boolean matroid `U_{r, r}`
is simple of rank `r` and attains `z_1(M) = r` and `z_2(M) = C(z_1(M), 2)`. -/
theorem zPoly_boolean_sharp :
    ∀ r : ℕ, 4 ≤ r →
      ∃ (M : FinMatroid (Fin r)),
        M.IsSimple ∧ M.rank = r ∧
        M.zPoly.coeff 1 = (r : ℤ) ∧
        2 * M.zPoly.coeff 2 = M.zPoly.coeff 1 * (M.zPoly.coeff 1 - 1) := by
  sorry

/-- **Main Theorem 1 (Universal Sharp Bounds on `z_2(M)` in All Ranks `r ≥ 4`):**
For every finite matroid `M` of rank `r ≥ 4`,
`0 < z_1(M) < z_2(M) ≤ C(z_1(M), 2)` (equivalently `2 * z_2(M) ≤ z_1(M) * (z_1(M) - 1)`). -/
theorem zPoly_coeff1_lt_coeff2_le_choose :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (M : FinMatroid α),
      4 ≤ M.rank →
      0 < M.zPoly.coeff 1 ∧
      M.zPoly.coeff 1 < M.zPoly.coeff 2 ∧
      2 * M.zPoly.coeff 2 ≤ M.zPoly.coeff 1 * (M.zPoly.coeff 1 - 1) := by
  sorry

/-- **Main Theorem 2 (Log-Concavity of `Z_M(t)` for Every Matroid of Rank `≤ 5`):**
For every finite matroid `M` of rank `r ≤ 5`, `Z_M(t)` has strictly positive coefficients on
degrees `0, ..., r`, vanishes above degree `r`, and is logarithmically concave everywhere. -/
theorem zPoly_logConcave_of_rank_le_five :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (M : FinMatroid α),
      M.rank ≤ 5 →
      (∀ k ≤ M.rank, 0 < M.zPoly.coeff k) ∧
      (∀ k, M.rank < k → M.zPoly.coeff k = 0) ∧
      (∀ k : ℕ, 1 ≤ k →
        M.zPoly.coeff (k - 1) * M.zPoly.coeff (k + 1) ≤ (M.zPoly.coeff k) ^ 2) := by
  sorry

/-- **Main Theorem 3 (Strict Log-Concavity of `Z_M(t)` for Ranks `2 ≤ r ≤ 5`):**
For every finite matroid `M` of rank `2 ≤ r ≤ 5`, `Z_M(t)` is strictly logarithmically concave
at every interior index `1 ≤ k < r`. -/
theorem zPoly_strictly_logConcave_of_rank_two_to_five :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (M : FinMatroid α),
      2 ≤ M.rank → M.rank ≤ 5 →
      ∀ k : ℕ, 1 ≤ k → k < M.rank →
        M.zPoly.coeff (k - 1) * M.zPoly.coeff (k + 1) < (M.zPoly.coeff k) ^ 2 := by
  sorry

end ZmRank5
