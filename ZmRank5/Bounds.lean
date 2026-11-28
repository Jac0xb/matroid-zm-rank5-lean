module

public import ZmRank5.Rank3
public import Mathlib.Tactic.IntervalCases

/-!
# Universal Sharp Bounds on `z_2(M)` (`r ≥ 4`) and Rank-`≤ 5` Log-Concavity of `Z_M(t)`

Proves all five theorems stated in `Challenge.lean` unconditionally with zero Hodge theory:
1. `zPoly_u23_calibration`: calibration on `U_{2, 3}`.
2. `zPoly_boolean_sharp`: sharpness of `z_2(M) ≤ C(z_1(M), 2)` in every rank `r ≥ 4` via `U_{r, r}`.
3. `zPoly_coeff1_lt_coeff2_le_choose`: `0 < z_1(M) < z_2(M) ≤ C(z_1(M), 2)` for all `r ≥ 4`.
4. `zPoly_logConcave_of_rank_le_five`: log-concavity of `Z_M(t)` for every matroid of rank `≤ 5`.
5. `zPoly_strictly_logConcave_of_rank_two_to_five`: strict log-concavity for `2 ≤ r ≤ 5`.
-/

@[expose] public section

open scoped Polynomial BigOperators Classical

namespace ZmRank5

open ZmRank5.FinMatroid

section Helpers

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### 1. Upper Bound: `2 * z_2(M) ≤ z_1(M) * (z_1(M) - 1)` for All `r ≥ 4` -/

private lemma two_mul_choose_two (n : ℕ) : 2 * Nat.choose n 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      linarith

theorem zPoly_coeff2_le_choose (M : FinMatroid α) (hr : 4 ≤ M.rank) :
    2 * M.zPoly.coeff 2 ≤ M.zPoly.coeff 1 * (M.zPoly.coeff 1 - 1) := by
  let Hset := M.slice M.botFlat Finset.univ (M.rank - 1)
  let L2 := M.slice M.botFlat Finset.univ (M.rank - 2)
  let L3 := M.slice M.botFlat Finset.univ (M.rank - 3)
  let pairs := Hset.powersetCard 2
  let p (X : Finset α) : ℕ := (pairs.filter (fun e => meetOfPair e = X)).card
  have hp_G : ∀ G ∈ L2, 1 ≤ p G := by
    intro G hG
    have hg := (M.mem_slice_iff).mp hG
    have hGrk : M.rk G = M.rank - 2 := by rw [hg.2.2.2, M.rk_botFlat, zero_add]
    have h2 := M.card_slice_one_ge_two hg.1 M.isFlat_univ (Finset.subset_univ G)
      (by change 2 ≤ M.rank - M.rk G; omega)
    obtain ⟨H₁, hH₁, H₂, hH₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (M.slice G Finset.univ 1).card)
    have hh1 := (M.mem_slice_iff).mp hH₁
    have hh2 := (M.mem_slice_iff).mp hH₂
    have hH₁_mem : H₁ ∈ Hset := (M.mem_slice_iff).mpr
      ⟨hh1.1, hg.2.1.trans hh1.2.1, Finset.subset_univ _, by rw [M.rk_botFlat, zero_add]; omega⟩
    have hH₂_mem : H₂ ∈ Hset := (M.mem_slice_iff).mpr
      ⟨hh2.1, hg.2.1.trans hh2.2.1, Finset.subset_univ _, by rw [M.rk_botFlat, zero_add]; omega⟩
    have hG_inter : H₁ ∩ H₂ = G := by
      have hGsub : G ⊆ H₁ ∩ H₂ := Finset.subset_inter hh1.2.1 hh2.2.1
      have hflat := M.isFlat_inter hh1.1 hh2.1
      have hne1 : H₁ ∩ H₂ ≠ H₁ := by
        intro heq
        have hsub12 : H₁ ⊆ H₂ := by rw [← heq]; exact Finset.inter_subset_right
        exact hne (M.eq_of_subset_of_rk_eq hh1.1 hsub12 (by omega))
      have hlt : M.rk (H₁ ∩ H₂) < M.rk H₁ :=
        M.rk_lt_of_ssubset hflat (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne1⟩)
      have hge : M.rk G ≤ M.rk (H₁ ∩ H₂) := M.rk_mono hGsub
      exact (M.eq_of_subset_of_rk_eq hg.1 hGsub (by omega)).symm
    have he_mem : ({H₁, H₂} : Finset (Finset α)) ∈ pairs.filter (fun e => meetOfPair e = G) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩, ?_⟩
      · intro H hH
        rcases Finset.mem_insert.mp hH with rfl | hH
        · exact hH₁_mem
        · rw [Finset.mem_singleton.mp hH]; exact hH₂_mem
      · rw [meetOfPair_pair, hG_inter]
    exact Finset.card_pos.mpr ⟨_, he_mem⟩
  have hp_F : ∀ F ∈ L3,
      ((M.slice F Finset.univ 2).card : ℤ) - ((M.slice F Finset.univ 1).card : ℤ) ≤ (p F : ℤ) := by
    intro F hF
    have hf := (M.mem_slice_iff).mp hF
    have hFrk : M.rk F = M.rank - 3 := by rw [hf.2.2.2, M.rk_botFlat, zero_add]
    have hbd := M.rank3_lines_le_points_add_disjoint_pairs hf.1 (by omega)
    have hsub_F :
        ((M.slice F Finset.univ 2).powersetCard 2).filter (fun e => meetOfPair e = F) ⊆
          pairs.filter (fun e => meetOfPair e = F) := by
      intro e he
      rw [Finset.mem_filter, Finset.mem_powersetCard] at he ⊢
      refine ⟨⟨?_, he.1.2⟩, he.2⟩
      intro H hH
      have hh := (M.mem_slice_iff).mp (he.1.1 hH)
      exact (M.mem_slice_iff).mpr
        ⟨hh.1, hf.2.1.trans hh.2.1, Finset.subset_univ _, by rw [M.rk_botFlat, zero_add]; omega⟩
    have hc := Finset.card_le_card hsub_F
    have hnat : (M.slice F Finset.univ 2).card ≤ (M.slice F Finset.univ 1).card + p F :=
      le_trans hbd (Nat.add_le_add_left hc _)
    omega
  have hdisj_L23 : Disjoint L2 L3 := by
    refine Finset.disjoint_left.mpr fun X hX2 hX3 => ?_
    have h2 := ((M.mem_slice_iff).mp hX2).2.2.2
    have h3 := ((M.mem_slice_iff).mp hX3).2.2.2
    omega
  have hsum_p_le : (∑ G ∈ L2, p G) + (∑ F ∈ L3, p F) ≤ pairs.card := by
    rw [← Finset.sum_union hdisj_L23]
    have hbi :
        ∑ X ∈ L2 ∪ L3, (pairs.filter (fun e => meetOfPair e = X)).card =
          ((L2 ∪ L3).biUnion (fun X => pairs.filter (fun e => meetOfPair e = X))).card := by
      symm
      refine Finset.card_biUnion fun X _ Y _ hXY => Finset.disjoint_left.mpr fun e h1 h2 => ?_
      have he1 := (Finset.mem_filter.mp h1).2
      have he2 := (Finset.mem_filter.mp h2).2
      exact hXY (he1.symm.trans he2)
    rw [hbi]
    refine Finset.card_le_card fun e he => ?_
    rcases Finset.mem_biUnion.mp he with ⟨_, _, he'⟩
    exact (Finset.mem_filter.mp he').1
  have hz2_le_choose : M.zPoly.coeff 2 ≤ (Nat.choose Hset.card 2 : ℤ) := by
    rw [M.zPoly_coeff_two hr]
    have hL2_le : (L2.card : ℤ) ≤ ∑ G ∈ L2, (p G : ℤ) := by
      calc (L2.card : ℤ) = ∑ _G ∈ L2, (1 : ℤ) := by simp
        _ ≤ ∑ G ∈ L2, (p G : ℤ) := Finset.sum_le_sum fun G hG => by exact_mod_cast hp_G G hG
    have hL3_le :
        ∑ F ∈ L3, (((M.slice F Finset.univ 2).card : ℤ) - ((M.slice F Finset.univ 1).card : ℤ)) ≤
          ∑ F ∈ L3, (p F : ℤ) := Finset.sum_le_sum hp_F
    have htot : (∑ G ∈ L2, (p G : ℤ)) + (∑ F ∈ L3, (p F : ℤ)) ≤ (Nat.choose Hset.card 2 : ℤ) := by
      have hpairs_card : pairs.card = Nat.choose Hset.card 2 := Finset.card_powersetCard 2 Hset
      have hcast : ((∑ G ∈ L2, p G) + (∑ F ∈ L3, p F) : ℤ) ≤ (Nat.choose Hset.card 2 : ℤ) := by
        exact_mod_cast (hpairs_card ▸ hsum_p_le)
      simpa using hcast
    linarith
  rw [M.zPoly_coeff_one (by omega)]
  have h2c : (2 : ℤ) * (Nat.choose Hset.card 2 : ℤ) = (Hset.card : ℤ) * ((Hset.card : ℤ) - 1) := by
    cases hcard : Hset.card with
    | zero => simp
    | succ k =>
      have h := two_mul_choose_two (k + 1)
      simp only [Nat.add_sub_cancel] at h
      have hz : (2 : ℤ) * (Nat.choose (k + 1) 2 : ℤ) = ((k + 1 : ℕ) : ℤ) * (k : ℤ) := by
        exact_mod_cast h
      push_cast at hz ⊢
      linarith
  linarith

/-! ### 2. Lower Bound: `z_1(M) < z_2(M)` for All `r ≥ 4` (Zero Hodge Theory) -/

private lemma card_slice_strict_lt_of_ssubset (M : FinMatroid α) {P H : Finset α}
    (hr : 4 ≤ M.rank)
    (hP : P ∈ M.slice M.botFlat Finset.univ (M.rank - 2))
    (hH : H ∈ M.slice M.botFlat Finset.univ (M.rank - 1))
    (hPH : P ⊆ H) :
    (M.slice M.botFlat P (M.rank - 3)).card < (M.slice M.botFlat H (M.rank - 3)).card := by
  have hp := (M.mem_slice_iff).mp hP
  have hh := (M.mem_slice_iff).mp hH
  have hPrk : M.rk P = M.rank - 2 := by rw [hp.2.2.2, M.rk_botFlat, zero_add]
  have hHrk : M.rk H = M.rank - 1 := by rw [hh.2.2.2, M.rk_botFlat, zero_add]
  have hne : P ≠ H := by intro heq; subst heq; omega
  obtain ⟨x, hxH, hxP⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hPH, hne⟩)
  obtain ⟨J, hJ⟩ := M.exists_mem_slice M.isFlat_botFlat hp.1 hp.2.1 (M.rank - 4)
    (by rw [hPrk, M.rk_botFlat]; omega)
  have hj := (M.mem_slice_iff).mp hJ
  have hJrk : M.rk J = M.rank - 4 := by rw [hj.2.2.2, M.rk_botFlat, zero_add]
  have hxJ : x ∉ J := fun hx => hxP (hj.2.2.1 hx)
  let S := M.cl (insert x J)
  have hS_H : S ∈ M.slice M.botFlat H (M.rank - 3) := (M.mem_slice_iff).mpr
    ⟨M.isFlat_cl _, hj.2.1.trans ((Finset.subset_insert x J).trans (M.subset_cl _)),
     M.cl_subset_of_isFlat hh.1 (Finset.insert_subset hxH (hj.2.2.1.trans hPH)),
     by rw [M.rk_cl_insert_eq_succ hj.1 hxJ, hJrk, M.rk_botFlat]; omega⟩
  have hS_notP : S ∉ M.slice M.botFlat P (M.rank - 3) := by
    intro hmem
    have hxS : x ∈ S := M.subset_cl _ (Finset.mem_insert_self x J)
    exact hxP (((M.mem_slice_iff).mp hmem).2.2.1 hxS)
  have hsub : M.slice M.botFlat P (M.rank - 3) ⊂ M.slice M.botFlat H (M.rank - 3) := by
    refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨S, hS_H, hS_notP⟩
    intro Q hQ
    have hq := (M.mem_slice_iff).mp hQ
    exact (M.mem_slice_iff).mpr ⟨hq.1, hq.2.1, hq.2.2.1.trans hPH, hq.2.2.2⟩
  exact Finset.card_lt_card hsub

theorem zPoly_coeff1_lt_coeff2 (M : FinMatroid α) (hr : 4 ≤ M.rank) :
    M.zPoly.coeff 1 < M.zPoly.coeff 2 := by
  let L3 := M.slice M.botFlat Finset.univ (M.rank - 3)
  let L2 := M.slice M.botFlat Finset.univ (M.rank - 2)
  let L1 := M.slice M.botFlat Finset.univ (M.rank - 1)
  let W3 (X : Finset α) : ℕ := (M.slice M.botFlat X (M.rank - 3)).card
  have hW3_pos_H : ∀ H ∈ L1, 1 ≤ W3 H := by
    intro H hH
    have hh := (M.mem_slice_iff).mp hH
    have hHrk : M.rk H = M.rank - 1 := by rw [hh.2.2.2, M.rk_botFlat, zero_add]
    exact Finset.card_pos.mpr
      (M.exists_mem_slice M.isFlat_botFlat hh.1 hh.2.1 (M.rank - 3) (by rw [hHrk, M.rk_botFlat]; omega))
  have hW3_pos_P : ∀ P ∈ L2, 1 ≤ W3 P := by
    intro P hP
    have hp := (M.mem_slice_iff).mp hP
    have hPrk : M.rk P = M.rank - 2 := by rw [hp.2.2.2, M.rk_botFlat, zero_add]
    exact Finset.card_pos.mpr
      (M.exists_mem_slice M.isFlat_botFlat hp.1 hp.2.1 (M.rank - 3) (by rw [hPrk, M.rk_botFlat]; omega))
  have hdiff_rat :
      ((M.zPoly.coeff 2 - M.zPoly.coeff 1 : ℤ) : ℚ) =
        ∑ F ∈ L3,
          ((∑ H ∈ M.slice F Finset.univ 2, (1 - 1 / (W3 H : ℚ))) -
           (∑ P ∈ M.slice F Finset.univ 1, (1 - 1 / (W3 P : ℚ)))) := by
    rw [M.zPoly_coeff_two hr, M.zPoly_coeff_one (by omega)]
    have hswapH :
        ∑ H ∈ L1, ((W3 H : ℚ) - 1) =
          ∑ F ∈ L3, ∑ H ∈ M.slice F Finset.univ 2, (1 - 1 / (W3 H : ℚ)) := by
      have h1 : ∑ H ∈ L1, ((W3 H : ℚ) - 1) =
          ∑ H ∈ L1, ∑ _F ∈ M.slice M.botFlat H (M.rank - 3), (1 - 1 / (W3 H : ℚ)) := by
        refine Finset.sum_congr rfl fun H hH => ?_
        have hpos : (0 : ℚ) < (W3 H : ℚ) := by exact_mod_cast hW3_pos_H H hH
        rw [Finset.sum_const, nsmul_eq_mul]
        change (W3 H : ℚ) - 1 = (W3 H : ℚ) * (1 - 1 / (W3 H : ℚ))
        rw [mul_sub, mul_one, mul_one_div_cancel (ne_of_gt hpos)]
      rw [h1]
      have hsw := M.sum_slice_swap M.botFlat Finset.univ (M.rank - 3) (M.rank - 1) (by omega)
        (fun _ H => (1 - 1 / (W3 H : ℚ)))
      rw [show (M.rank - 1) - (M.rank - 3) = 2 by omega] at hsw
      exact hsw
    have hswapP :
        ∑ P ∈ L2, ((W3 P : ℚ) - 1) =
          ∑ F ∈ L3, ∑ P ∈ M.slice F Finset.univ 1, (1 - 1 / (W3 P : ℚ)) := by
      have h1 : ∑ P ∈ L2, ((W3 P : ℚ) - 1) =
          ∑ P ∈ L2, ∑ _F ∈ M.slice M.botFlat P (M.rank - 3), (1 - 1 / (W3 P : ℚ)) := by
        refine Finset.sum_congr rfl fun P hP => ?_
        have hpos : (0 : ℚ) < (W3 P : ℚ) := by exact_mod_cast hW3_pos_P P hP
        rw [Finset.sum_const, nsmul_eq_mul]
        change (W3 P : ℚ) - 1 = (W3 P : ℚ) * (1 - 1 / (W3 P : ℚ))
        rw [mul_sub, mul_one, mul_one_div_cancel (ne_of_gt hpos)]
      rw [h1]
      have hsw := M.sum_slice_swap M.botFlat Finset.univ (M.rank - 3) (M.rank - 2) (by omega)
        (fun _ P => (1 - 1 / (W3 P : ℚ)))
      rw [show (M.rank - 2) - (M.rank - 3) = 1 by omega] at hsw
      exact hsw
    have hf31 : ∑ H ∈ L1, (W3 H : ℚ) = ∑ F ∈ L3, ((M.slice F Finset.univ 2).card : ℚ) := by
      have hsw := M.sum_slice_swap M.botFlat Finset.univ (M.rank - 3) (M.rank - 1) (by omega)
        (fun _ _ => (1 : ℚ))
      rw [show (M.rank - 1) - (M.rank - 3) = 2 by omega] at hsw
      simpa [W3] using hsw
    have hf32 : ∑ P ∈ L2, (W3 P : ℚ) = ∑ F ∈ L3, ((M.slice F Finset.univ 1).card : ℚ) := by
      have hsw := M.sum_slice_swap M.botFlat Finset.univ (M.rank - 3) (M.rank - 2) (by omega)
        (fun _ _ => (1 : ℚ))
      rw [show (M.rank - 2) - (M.rank - 3) = 1 by omega] at hsw
      simpa [W3] using hsw
    conv_rhs => rw [Finset.sum_sub_distrib, ← hswapH, ← hswapP]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hf31, hf32]
    dsimp only [L1, L2, L3]
    push_cast
    ring
  have hterm_pos : ∀ F ∈ L3,
      (0 : ℚ) < (∑ H ∈ M.slice F Finset.univ 2, (1 - 1 / (W3 H : ℚ))) -
                (∑ P ∈ M.slice F Finset.univ 1, (1 - 1 / (W3 P : ℚ))) := by
    intro F hF
    have hf := (M.mem_slice_iff).mp hF
    have hFrk : M.rk F = M.rank - 3 := by rw [hf.2.2.2, M.rk_botFlat, zero_add]
    obtain ⟨φ, hφ_inj, hφ_sub⟩ := M.rank3_exists_point_to_line_inj hf.1 (by omega)
    let img : Finset (Finset α) := (M.slice F Finset.univ 1).attach.image (fun P => (φ P).1)
    have himg_sub : img ⊆ M.slice F Finset.univ 2 := by
      intro H hH
      rcases Finset.mem_image.mp hH with ⟨P, _, rfl⟩
      exact (φ P).2
    have hH_nonneg : ∀ H ∈ M.slice F Finset.univ 2, (0 : ℚ) ≤ 1 - 1 / (W3 H : ℚ) := by
      intro H hH
      have hh := (M.mem_slice_iff).mp hH
      have hHL1 : H ∈ L1 := (M.mem_slice_iff).mpr
        ⟨hh.1, hf.2.1.trans hh.2.1, Finset.subset_univ _, by rw [M.rk_botFlat, zero_add]; omega⟩
      have h1 : (1 : ℚ) ≤ (W3 H : ℚ) := by exact_mod_cast hW3_pos_H H hHL1
      have hdiv : 1 / (W3 H : ℚ) ≤ 1 := by
        rw [div_le_one (by linarith)]; exact h1
      linarith
    have hsum_img_le :
        ∑ H ∈ img, (1 - 1 / (W3 H : ℚ)) ≤
          ∑ H ∈ M.slice F Finset.univ 2, (1 - 1 / (W3 H : ℚ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun H hH _ => hH_nonneg H hH)
    have hφ_val_inj : Function.Injective (fun P : {P // P ∈ M.slice F Finset.univ 1} => (φ P).1) :=
      fun P₁ P₂ h => hφ_inj (Subtype.ext h)
    have hsum_img_eq :
        ∑ H ∈ img, (1 - 1 / (W3 H : ℚ)) =
          ∑ P ∈ (M.slice F Finset.univ 1).attach, (1 - 1 / (W3 (φ P).1 : ℚ)) :=
      Finset.sum_image (fun P₁ _ P₂ _ h => hφ_val_inj h)
    have hsum_P_eq :
        ∑ P ∈ M.slice F Finset.univ 1, (1 - 1 / (W3 P : ℚ)) =
          ∑ P ∈ (M.slice F Finset.univ 1).attach, (1 - 1 / (W3 P.1 : ℚ)) :=
      (Finset.sum_attach (M.slice F Finset.univ 1) (fun P => 1 - 1 / (W3 P : ℚ))).symm
    have hne_V : (M.slice F Finset.univ 1).attach.Nonempty := by
      have hne := M.exists_mem_slice hf.1 M.isFlat_univ (Finset.subset_univ F) 1
        (by change 1 ≤ M.rank - M.rk F; omega)
      exact Finset.attach_nonempty_iff.mpr hne
    have hlt_img :
        ∑ P ∈ (M.slice F Finset.univ 1).attach, (1 - 1 / (W3 P.1 : ℚ)) <
          ∑ P ∈ (M.slice F Finset.univ 1).attach, (1 - 1 / (W3 (φ P).1 : ℚ)) := by
      refine Finset.sum_lt_sum_of_nonempty hne_V fun P _ => ?_
      have hp := (M.mem_slice_iff).mp P.2
      have hh := (M.mem_slice_iff).mp (φ P).2
      have hPL2 : P.1 ∈ L2 := (M.mem_slice_iff).mpr
        ⟨hp.1, hf.2.1.trans hp.2.1, Finset.subset_univ _, by rw [M.rk_botFlat, zero_add]; omega⟩
      have hHL1 : (φ P).1 ∈ L1 := (M.mem_slice_iff).mpr
        ⟨hh.1, hf.2.1.trans hh.2.1, Finset.subset_univ _, by rw [M.rk_botFlat, zero_add]; omega⟩
      have hlt_nat : W3 P.1 < W3 (φ P).1 :=
        card_slice_strict_lt_of_ssubset M hr hPL2 hHL1 (hφ_sub P)
      have hposP : (0 : ℚ) < (W3 P.1 : ℚ) := by exact_mod_cast hW3_pos_P P.1 hPL2
      have hltQ : (W3 P.1 : ℚ) < (W3 (φ P).1 : ℚ) := by exact_mod_cast hlt_nat
      have hinv : 1 / (W3 (φ P).1 : ℚ) < 1 / (W3 P.1 : ℚ) :=
        one_div_lt_one_div_of_lt hposP hltQ
      linarith
    linarith
  have hL3_ne : L3.Nonempty :=
    M.exists_mem_slice M.isFlat_botFlat M.isFlat_univ (Finset.subset_univ _) (M.rank - 3)
      (by rw [M.rk_botFlat]; change M.rank - 3 ≤ M.rank - 0; omega)
  have hpos_rat : (0 : ℚ) < ((M.zPoly.coeff 2 - M.zPoly.coeff 1 : ℤ) : ℚ) := by
    rw [hdiff_rat]
    exact Finset.sum_pos hterm_pos hL3_ne
  have hpos_int : (0 : ℤ) < M.zPoly.coeff 2 - M.zPoly.coeff 1 := by exact_mod_cast hpos_rat
  omega

private lemma zPoly_rk2_coeff1_ge_two (M : FinMatroid α) (hr : M.rank = 2) :
    2 ≤ M.zPoly.coeff 1 := by
  rw [M.zPoly_coeff_one (by omega), hr]
  have h2 := M.card_slice_one_ge_two M.isFlat_botFlat M.isFlat_univ (Finset.subset_univ _)
    (by rw [M.rk_botFlat]; change 2 ≤ M.rank - 0; omega)
  exact_mod_cast h2

private lemma zPoly_rk3_coeff1_ge_three (M : FinMatroid α) (hr : M.rank = 3) :
    3 ≤ M.zPoly.coeff 1 := by
  rw [M.zPoly_coeff_one (by omega), hr]
  have h3 := M.card_slice_one_ge_three M.isFlat_botFlat M.isFlat_univ (Finset.subset_univ _)
    (by rw [M.rk_botFlat]; change 3 ≤ M.rank - 0; omega)
  have hle := M.rank3_points_le_lines M.isFlat_botFlat (by rw [M.rk_botFlat]; omega)
  have hnat : 3 ≤ (M.slice M.botFlat Finset.univ 2).card := le_trans h3 hle
  exact_mod_cast hnat

end Helpers

/-! ### 3. Main Theorems (Matching `Challenge.lean` Verbatim) -/

/-- **Main Theorem 1 (Universal Sharp Bounds on `z_2(M)` in All Ranks `r ≥ 4`):** -/
theorem zPoly_coeff1_lt_coeff2_le_choose :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (M : FinMatroid α),
      4 ≤ M.rank →
      0 < M.zPoly.coeff 1 ∧
      M.zPoly.coeff 1 < M.zPoly.coeff 2 ∧
      2 * M.zPoly.coeff 2 ≤ M.zPoly.coeff 1 * (M.zPoly.coeff 1 - 1) := by
  intro α _ _ M hr
  have hz1_pos : 0 < M.zPoly.coeff 1 := by
    rw [M.zPoly_coeff_one (by omega)]
    have hne := M.exists_mem_slice M.isFlat_botFlat M.isFlat_univ (Finset.subset_univ _) (M.rank - 1)
      (by rw [M.rk_botFlat]; change M.rank - 1 ≤ M.rank - 0; omega)
    exact_mod_cast Finset.card_pos.mpr hne
  exact ⟨hz1_pos, zPoly_coeff1_lt_coeff2 M hr, zPoly_coeff2_le_choose M hr⟩

/-- **Main Theorem 2 (Log-Concavity of `Z_M(t)` for Every Matroid of Rank `≤ 5`):** -/
theorem zPoly_logConcave_of_rank_le_five :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (M : FinMatroid α),
      M.rank ≤ 5 →
      (∀ k ≤ M.rank, 0 < M.zPoly.coeff k) ∧
      (∀ k, M.rank < k → M.zPoly.coeff k = 0) ∧
      (∀ k : ℕ, 1 ≤ k →
        M.zPoly.coeff (k - 1) * M.zPoly.coeff (k + 1) ≤ (M.zPoly.coeff k) ^ 2) := by
  intro α _ _ M hr
  have hzero : ∀ k, M.rank < k → M.zPoly.coeff k = 0 := fun k hk => M.zPoly_coeff_eq_zero_of_gt hk
  have hz0 : M.zPoly.coeff 0 = 1 := M.zPoly_coeff_zero
  have hzr : M.zPoly.coeff M.rank = 1 := M.zPoly_coeff_top
  have hr_cases : M.rank = 0 ∨ M.rank = 1 ∨ M.rank = 2 ∨ M.rank = 3 ∨ M.rank = 4 ∨ M.rank = 5 := by
    omega
  have hpos : ∀ k ≤ M.rank, 0 < M.zPoly.coeff k := by
    intro k hk
    rcases hr_cases with hr_eq | hr_eq | hr_eq | hr_eq | hr_eq | hr_eq
    · have hk0 : k = 0 := by omega
      subst hk0; rw [hz0]; norm_num
    · rw [hr_eq] at hk
      interval_cases k
      · rw [hz0]; norm_num
      · rw [← hr_eq, hzr]; norm_num
    · have h1 := zPoly_rk2_coeff1_ge_two M hr_eq
      rw [hr_eq] at hk
      interval_cases k
      · rw [hz0]; norm_num
      · omega
      · rw [← hr_eq, hzr]; norm_num
    · have h1 := zPoly_rk3_coeff1_ge_three M hr_eq
      have hs2 : M.zPoly.coeff 2 = M.zPoly.coeff 1 := by
        have h := M.zPoly_coeff_symm (k := 1) (by omega)
        rw [hr_eq] at h; exact h
      rw [hr_eq] at hk
      interval_cases k
      · rw [hz0]; norm_num
      · omega
      · rw [hs2]; omega
      · rw [← hr_eq, hzr]; norm_num
    · obtain ⟨hp1, hlt12, _⟩ := zPoly_coeff1_lt_coeff2_le_choose M (by omega)
      have hs3 : M.zPoly.coeff 3 = M.zPoly.coeff 1 := by
        have h := M.zPoly_coeff_symm (k := 1) (by omega)
        rw [hr_eq] at h; exact h
      rw [hr_eq] at hk
      interval_cases k
      · rw [hz0]; norm_num
      · omega
      · omega
      · rw [hs3]; omega
      · rw [← hr_eq, hzr]; norm_num
    · obtain ⟨hp1, hlt12, _⟩ := zPoly_coeff1_lt_coeff2_le_choose M (by omega)
      have hs4 : M.zPoly.coeff 4 = M.zPoly.coeff 1 := by
        have h := M.zPoly_coeff_symm (k := 1) (by omega)
        rw [hr_eq] at h; exact h
      have hs3 : M.zPoly.coeff 3 = M.zPoly.coeff 2 := by
        have h := M.zPoly_coeff_symm (k := 2) (by omega)
        rw [hr_eq] at h; exact h
      rw [hr_eq] at hk
      interval_cases k
      · rw [hz0]; norm_num
      · omega
      · omega
      · rw [hs3]; omega
      · rw [hs4]; omega
      · rw [← hr_eq, hzr]; norm_num
  refine ⟨hpos, hzero, ?_⟩
  intro k hk1
  by_cases hkr : M.rank ≤ k
  · rw [hzero (k + 1) (by omega), mul_zero]
    exact sq_nonneg _
  · rcases hr_cases with hr_eq | hr_eq | hr_eq | hr_eq | hr_eq | hr_eq
    · omega
    · omega
    · have hk_eq : k = 1 := by omega
      subst hk_eq
      have h1 := zPoly_rk2_coeff1_ge_two M hr_eq
      have hz2 : M.zPoly.coeff 2 = 1 := hr_eq ▸ hzr
      rw [hz0, hz2]; nlinarith
    · have h1 := zPoly_rk3_coeff1_ge_three M hr_eq
      have hz3 : M.zPoly.coeff 3 = 1 := hr_eq ▸ hzr
      have hs2 : M.zPoly.coeff 2 = M.zPoly.coeff 1 := by
        have h := M.zPoly_coeff_symm (k := 1) (by omega)
        rw [hr_eq] at h; exact h
      have hkl : k ≤ 2 := by omega
      interval_cases k
      · rw [hz0, hs2]; nlinarith
      · rw [hs2, hz3]; nlinarith
    · obtain ⟨hp1, hlt12, hbd⟩ := zPoly_coeff1_lt_coeff2_le_choose M (by omega)
      have hz4 : M.zPoly.coeff 4 = 1 := hr_eq ▸ hzr
      have hs3 : M.zPoly.coeff 3 = M.zPoly.coeff 1 := by
        have h := M.zPoly_coeff_symm (k := 1) (by omega)
        rw [hr_eq] at h; exact h
      have hkl : k ≤ 3 := by omega
      interval_cases k
      · rw [hz0]; nlinarith
      · rw [hs3]; nlinarith
      · rw [hs3, hz4]; nlinarith
    · obtain ⟨hp1, hlt12, hbd⟩ := zPoly_coeff1_lt_coeff2_le_choose M (by omega)
      have hz5 : M.zPoly.coeff 5 = 1 := hr_eq ▸ hzr
      have hs4 : M.zPoly.coeff 4 = M.zPoly.coeff 1 := by
        have h := M.zPoly_coeff_symm (k := 1) (by omega)
        rw [hr_eq] at h; exact h
      have hs3 : M.zPoly.coeff 3 = M.zPoly.coeff 2 := by
        have h := M.zPoly_coeff_symm (k := 2) (by omega)
        rw [hr_eq] at h; exact h
      have hkl : k ≤ 4 := by omega
      interval_cases k
      · rw [hz0]; nlinarith
      · rw [hs3]; nlinarith
      · rw [hs3, hs4]; nlinarith
      · rw [hs4, hz5]; nlinarith

/-- **Main Theorem 3 (Strict Log-Concavity of `Z_M(t)` for Ranks `2 ≤ r ≤ 5`):** -/
theorem zPoly_strictly_logConcave_of_rank_two_to_five :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (M : FinMatroid α),
      2 ≤ M.rank → M.rank ≤ 5 →
      ∀ k : ℕ, 1 ≤ k → k < M.rank →
        M.zPoly.coeff (k - 1) * M.zPoly.coeff (k + 1) < (M.zPoly.coeff k) ^ 2 := by
  intro α _ _ M hr2 hr5 k hk1 hkr
  have hz0 : M.zPoly.coeff 0 = 1 := M.zPoly_coeff_zero
  have hzr : M.zPoly.coeff M.rank = 1 := M.zPoly_coeff_top
  have hr_cases : M.rank = 2 ∨ M.rank = 3 ∨ M.rank = 4 ∨ M.rank = 5 := by omega
  rcases hr_cases with hr_eq | hr_eq | hr_eq | hr_eq
  · have hk_eq : k = 1 := by omega
    subst hk_eq
    have h1 := zPoly_rk2_coeff1_ge_two M hr_eq
    have hz2 : M.zPoly.coeff 2 = 1 := hr_eq ▸ hzr
    rw [hz0, hz2]; nlinarith
  · have h1 := zPoly_rk3_coeff1_ge_three M hr_eq
    have hz3 : M.zPoly.coeff 3 = 1 := hr_eq ▸ hzr
    have hs2 : M.zPoly.coeff 2 = M.zPoly.coeff 1 := by
      have h := M.zPoly_coeff_symm (k := 1) (by omega)
      rw [hr_eq] at h; exact h
    have hkl : k ≤ 2 := by omega
    interval_cases k
    · rw [hz0, hs2]; nlinarith
    · rw [hs2, hz3]; nlinarith
  · obtain ⟨hp1, hlt12, hbd⟩ := zPoly_coeff1_lt_coeff2_le_choose M (by omega)
    have hz4 : M.zPoly.coeff 4 = 1 := hr_eq ▸ hzr
    have hs3 : M.zPoly.coeff 3 = M.zPoly.coeff 1 := by
      have h := M.zPoly_coeff_symm (k := 1) (by omega)
      rw [hr_eq] at h; exact h
    have hkl : k ≤ 3 := by omega
    interval_cases k
    · rw [hz0]; nlinarith
    · rw [hs3]; nlinarith
    · rw [hs3, hz4]; nlinarith
  · obtain ⟨hp1, hlt12, hbd⟩ := zPoly_coeff1_lt_coeff2_le_choose M (by omega)
    have hz5 : M.zPoly.coeff 5 = 1 := hr_eq ▸ hzr
    have hs4 : M.zPoly.coeff 4 = M.zPoly.coeff 1 := by
      have h := M.zPoly_coeff_symm (k := 1) (by omega)
      rw [hr_eq] at h; exact h
    have hs3 : M.zPoly.coeff 3 = M.zPoly.coeff 2 := by
      have h := M.zPoly_coeff_symm (k := 2) (by omega)
      rw [hr_eq] at h; exact h
    have hkl : k ≤ 4 := by omega
    interval_cases k
    · rw [hz0]; nlinarith
    · rw [hs3]; nlinarith
    · rw [hs3, hs4]; nlinarith
    · rw [hs4, hz5]; nlinarith

/-! ### 4. Calibration on `U_{2, 3}` and Sharpness on Boolean `U_{r, r}` -/

/-- **Calibration Check:** On `U_{2, 3}`, `Z_M(t) = 1 + 3t + t^2`. -/
theorem zPoly_u23_calibration :
    ∀ (M : FinMatroid (Fin 3)),
      (∀ A : Finset (Fin 3), M.rk A = min 2 A.card) →
      M.zPoly = 1 + 3 * Polynomial.X + Polynomial.X ^ 2 := by
  intro M hrk
  have hrank : M.rank = 2 := by
    change M.rk Finset.univ = 2
    rw [hrk, Finset.card_univ, Fintype.card_fin]
    decide
  have hbot : M.botFlat = ∅ := by
    ext x; simp [botFlat, hrk]
  have hslice1 : M.slice M.botFlat Finset.univ 1 = {{0}, {1}, {2}} := by
    rw [hbot]
    ext F
    simp only [mem_slice_iff, Finset.empty_subset, Finset.subset_univ, true_and, M.rk_empty,
      zero_add, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hF1⟩
      rw [hrk] at hF1
      have hcard1 : F.card = 1 := by omega
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard1
      rcases a with ⟨i, hi⟩
      interval_cases i <;> simp
    · rintro (rfl | rfl | rfl) <;>
        refine ⟨fun x hx => ?_, by simp [hrk]⟩ <;>
        simp [hrk, Finset.card_insert_of_notMem hx]
  have hc0 : M.zPoly.coeff 0 = 1 := M.zPoly_coeff_zero
  have hc1 : M.zPoly.coeff 1 = 3 := by
    rw [M.zPoly_coeff_one (by omega), hrank, show 2 - 1 = 1 by decide, hslice1]
    decide
  have hc2 : M.zPoly.coeff 2 = 1 := hrank ▸ M.zPoly_coeff_top
  have hpoly_eq : (1 + 3 * Polynomial.X + Polynomial.X ^ 2 : ℤ[X]) =
      Polynomial.C 1 + Polynomial.C 3 * Polynomial.X + Polynomial.C 1 * Polynomial.X ^ 2 := by
    simp only [map_one, map_ofNat, one_mul]
  rw [hpoly_eq]
  ext k
  simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X,
    Polynomial.coeff_X_pow]
  rcases k with _ | _ | _ | k
  · simp [hc0]
  · simp [hc1]
  · simp [hc2]
  · have hgt : M.zPoly.coeff (k + 3) = 0 := M.zPoly_coeff_eq_zero_of_gt (by omega)
    rw [hgt]
    simp

/-- The Boolean matroid `U_{r, r}` on `Fin r` with `rk A = A.card`. -/
def booleanMatroid (r : ℕ) : FinMatroid (Fin r) where
  rk A := A.card
  rk_le_card _ := le_rfl
  rk_mono _ _ h := Finset.card_le_card h
  rk_submod A B := by rw [Finset.card_union_add_card_inter]

/-- **Sharpness of the Upper Bound (`r ≥ 4`):** For every `r ≥ 4`, the Boolean matroid `U_{r, r}`
attains `z_1 = r` and `2 * z_2 = z_1 * (z_1 - 1)`. -/
theorem zPoly_boolean_sharp :
    ∀ r : ℕ, 4 ≤ r →
      ∃ (M : FinMatroid (Fin r)),
        M.IsSimple ∧ M.rank = r ∧
        M.zPoly.coeff 1 = (r : ℤ) ∧
        2 * M.zPoly.coeff 2 = M.zPoly.coeff 1 * (M.zPoly.coeff 1 - 1) := by
  intro r hr
  let M := booleanMatroid r
  have hS : M.IsSimple := fun A _ => rfl
  have hrank : M.rank = r := by change (Finset.univ : Finset (Fin r)).card = r; simp
  have hflat : ∀ F : Finset (Fin r), M.IsFlat F := fun F x hx => by
    change F.card < (insert x F).card
    rw [Finset.card_insert_of_notMem hx]; omega
  have hbot : M.botFlat = ∅ := M.botFlat_eq_empty_of_isSimple hS
  have hslice_all : ∀ k : ℕ, M.slice M.botFlat Finset.univ k = Finset.univ.powersetCard k := by
    intro k
    rw [hbot]
    ext F
    simp only [mem_slice_iff, Finset.empty_subset, Finset.subset_univ, true_and, hflat,
      Finset.mem_powersetCard]
    change F.card = 0 + k ↔ F.card = k
    omega
  have hz1 : M.zPoly.coeff 1 = (r : ℤ) := by
    rw [M.zPoly_coeff_one (by omega), hrank, hslice_all, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
    have hch : Nat.choose r (r - 1) = r := by
      rw [← Nat.choose_symm (by omega : r - 1 ≤ r), show r - (r - 1) = 1 by omega,
        Nat.choose_one_right]
    rw [hch]
  have hF_cancel : ∀ F ∈ M.slice M.botFlat Finset.univ (r - 3),
      (M.slice F Finset.univ 2).card = (M.slice F Finset.univ 1).card := by
    intro F hF
    rw [hslice_all, Finset.mem_powersetCard] at hF
    have hFc : Fᶜ.card = 3 := by
      have hsum := Finset.card_add_card_compl F
      rw [Fintype.card_fin] at hsum
      omega
    have hbij : ∀ j : ℕ, (M.slice F Finset.univ j).card = Nat.choose 3 j := by
      intro j
      have hcard_eq : (M.slice F Finset.univ j).card = (Fᶜ.powersetCard j).card := by
        refine Finset.card_bij (fun H _ => H \ F) ?_ ?_ ?_
        · intro H hH
          have hh := (M.mem_slice_iff).mp hH
          refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
          · intro x hx
            rw [Finset.mem_compl]
            exact (Finset.mem_sdiff.mp hx).2
          · have hs := Finset.card_sdiff_add_card_eq_card hh.2.1
            have hHcard : H.card = F.card + j := hh.2.2.2
            omega
        · intro H₁ hH₁ H₂ hH₂ heq
          have hh1 := (M.mem_slice_iff).mp hH₁
          have hh2 := (M.mem_slice_iff).mp hH₂
          rw [← Finset.sdiff_union_of_subset hh1.2.1, ← Finset.sdiff_union_of_subset hh2.2.1, heq]
        · intro T hT
          rw [Finset.mem_powersetCard] at hT
          have hdisj : Disjoint T F := Finset.disjoint_left.mpr fun x hxT hxF =>
            (Finset.mem_compl.mp (hT.1 hxT)) hxF
          refine ⟨T ∪ F, (M.mem_slice_iff).mpr ⟨hflat _, Finset.subset_union_right,
            Finset.subset_univ _, ?_⟩, Finset.union_sdiff_cancel_right hdisj⟩
          change (T ∪ F).card = F.card + j
          rw [Finset.card_union_of_disjoint hdisj, hT.2, add_comm]
      rw [hcard_eq, Finset.card_powersetCard, hFc]
    rw [hbij 2, hbij 1]
    decide
  have hz2 : M.zPoly.coeff 2 = (Nat.choose r 2 : ℤ) := by
    rw [M.zPoly_coeff_two (by omega), hrank]
    have hzero_sum :
        ∑ F ∈ M.slice M.botFlat Finset.univ (r - 3),
          (((M.slice F Finset.univ 2).card : ℤ) - ((M.slice F Finset.univ 1).card : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun F hF => ?_
      rw [hF_cancel F hF, sub_self]
    rw [hzero_sum, add_zero, hslice_all, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.choose_symm (by omega : r - 2 ≤ r), show r - (r - 2) = 2 by omega]
  have hsharp : 2 * M.zPoly.coeff 2 = M.zPoly.coeff 1 * (M.zPoly.coeff 1 - 1) := by
    rw [hz1, hz2]
    have h := two_mul_choose_two r
    have hcast : (2 : ℤ) * (Nat.choose r 2 : ℤ) = (r : ℤ) * ((r - 1 : ℕ) : ℤ) := by
      exact_mod_cast h
    have hsub : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
    rw [hsub] at hcast
    exact hcast
  exact ⟨M, hS, hrank, hz1, hsharp⟩

end ZmRank5
