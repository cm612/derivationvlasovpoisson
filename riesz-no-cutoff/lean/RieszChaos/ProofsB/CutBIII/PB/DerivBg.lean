module

public import RieszChaos.ProofsB.CutBIII.PB.DerivStep

/-!
# Base-time derivatives of the background iterates
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.CutBIII.PB

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

noncomputable def KBgSeq (K0 Cstep : ℝ) : ℕ → ℝ
  | 0 => K0
  | t + 1 => max K0 (Cstep * KBgSeq K0 Cstep t)

lemma KBgSeq_nonneg {K0 Cstep : ℝ} (hK0 : 0 ≤ K0) (hC : 0 ≤ Cstep) :
    ∀ t : ℕ, 0 ≤ KBgSeq K0 Cstep t
  | 0 => hK0
  | t + 1 => le_trans hK0 (le_max_left _ _)

lemma KBgSeq_step {K0 Cstep : ℝ} (hK0 : 0 ≤ K0) (hC : 0 ≤ Cstep) (t : ℕ) :
    K0 ≤ KBgSeq K0 Cstep (t + 1) ∧
      Cstep * KBgSeq K0 Cstep t ≤ KBgSeq K0 Cstep (t + 1) :=
  ⟨le_max_left _ _, le_max_right _ _⟩

/-- Base-time derivative of `backgroundPath`, bounded by `KBgSeq`. -/
theorem m1_deriv_bounds_background_S
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hT : 0 < T) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (hN2 : 2 ≤ N) (n : ℕ) (i j : Fin N) (Z : Config N)
    {CE M : ℝ} (hCE0 : 0 ≤ CE)
    (hCE : ∀ t ∈ profileTimeInterval T, ∀ x : Pos, ‖rieszField α f t x‖ ≤ CE)
    (hM0 : 0 ≤ M)
    (hM : ∀ r ∈ profileTimeInterval T, ∀ s ∈ profileTimeInterval T, ∀ z z' : Phase,
      dist (Φ r s z) (Φ r s z') ≤ M * dist z z')
    (hfield : ContinuousOn (fun p : ℝ × Pos => rieszField α f p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos))) :
    let H : ℝ := signH row N
    let Lq : ℝ := qLipConst α row χ hχ N
    let K0 : ℝ := (1 + M) * (1 + CE)
    let Cstep : ℝ := 2 * Lq * H
    ∀ t : ℕ, ∀ k : Fin N, ∀ r : ℝ, r ∈ Set.Icc (0 : ℝ) H →
      ∀ σ ∈ m1Gap T H,
        HasDerivWithinAt
          (fun τ => backgroundPath α χ row Φ n τ N i j t k r Z)
          (derivWithin (fun τ => backgroundPath α χ row Φ n τ N i j t k r Z)
            (m1Gap T H) σ) (m1Gap T H) σ ∧
        ‖derivWithin (fun τ => backgroundPath α χ row Φ n τ N i j t k r Z)
            (m1Gap T H) σ‖ ≤
          KBgSeq K0 Cstep t * (1 + ∑ l : Fin N, ‖velocity (Z l)‖) := by
  intro H Lq K0 Cstep
  have hHpos : 0 < H := signH_pos'' row hN
  have hHle : H ≤ 1 := signH_le_one'' row hrow hN
  have hHlt : H < 1 := signH_lt_one_of_two_le row hrow hN2
  have hLq0 : 0 ≤ Lq := (predictionQ_lipschitz_lval_const hα hχ hrow hN).1
  have hK00 : 0 ≤ K0 := by
    dsimp [K0]
    positivity
  have hCstep0 : 0 ≤ Cstep := by
    dsimp [Cstep]
    positivity
  let V : ℝ := 1 + ∑ l : Fin N, ‖velocity (Z l)‖
  have hV0 : 0 ≤ V := by
    dsimp [V]
    have : 0 ≤ ∑ l : Fin N, ‖velocity (Z l)‖ :=
      Finset.sum_nonneg fun l _ => norm_nonneg _
    linarith
  have hV_vel : ∀ l : Fin N, ‖velocity (Z l)‖ ≤ V := by
    intro l
    have hle : ‖velocity (Z l)‖ ≤ ∑ l : Fin N, ‖velocity (Z l)‖ :=
      Finset.single_le_sum (f := fun l => ‖velocity (Z l)‖)
        (fun l _ => norm_nonneg _) (Finset.mem_univ l)
    dsimp [V]; linarith
  -- Derivative of an independent characteristic in the base time.
  have hbase_ind : ∀ (k : Fin N) (r : ℝ), r ∈ Set.Icc (0 : ℝ) H →
      ∀ σ ∈ m1Gap T H,
        HasDerivWithinAt (fun τ => independentPath Φ τ r (Z k))
          (derivWithin (fun τ => independentPath Φ τ r (Z k)) (m1Gap T H) σ)
          (m1Gap T H) σ ∧
        ‖derivWithin (fun τ => independentPath Φ τ r (Z k)) (m1Gap T H) σ‖ ≤
          K0 * V := by
    intro k r hr σ hσ
    have hσP : σ ∈ profileTimeInterval T :=
      m1Gap_subset_profile hHpos.le hHle hσ
    have huniq := m1Gap_uniqueDiff hT hHpos.le hHlt hσ
    by_cases hr0 : r = 0
    · subst hr0
      have hconst : Set.EqOn (fun τ => independentPath Φ τ 0 (Z k))
          (fun _ => Z k) (m1Gap T H) := by
        intro τ hτ
        have hτP := m1Gap_subset_profile hHpos.le hHle hτ
        simpa [independentPath] using hΦ.identity τ hτP (Z k)
      have hder0 : HasDerivWithinAt (fun τ => independentPath Φ τ 0 (Z k))
          (0 : Phase) (m1Gap T H) σ := by
        refine (hasDerivWithinAt_const σ (m1Gap T H) (Z k)).congr ?_ ?_
        · intro τ hτ
          exact hconst hτ
        · exact hconst hσ
      have hderiv_eq : derivWithin (fun τ => independentPath Φ τ 0 (Z k))
          (m1Gap T H) σ = 0 := hder0.derivWithin huniq
      refine ⟨by rw [hderiv_eq]; exact hder0, ?_⟩
      rw [hderiv_eq, norm_zero]
      exact mul_nonneg hK00 hV0
    · have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
      have hσr0 : 0 < σ + r := by linarith [hσ.1, hrpos]
      have hσr_le : σ + r ≤ T + 1 :=
        (m1Gap_add_mem hσ hr hHle).2
      have hσr1 : σ + r < T + 1 := by
        have hσ2 : σ ≤ T + (1 - H) / 2 := hσ.2
        have hr2 : r ≤ H := hr.2
        linarith
      have hσr_mem : σ + r ∈ profileTimeInterval T := ⟨le_of_lt hσr0, le_of_lt hσr1⟩
      have hderP := m1_independentPath_base_hasDerivWithinAt hΦ hσP hσr0 hσr1 (Z k)
      have hderS := hderP.mono (m1Gap_subset_profile hHpos.le hHle)
      have hderiv_eq : derivWithin (fun τ => independentPath Φ τ r (Z k))
          (m1Gap T H) σ =
          vlasovField α f (σ + r) (independentPath Φ σ r (Z k)) -
            (fderiv ℝ (fun w : Phase => Φ (σ + r) σ w) (Z k))
              (vlasovField α f σ (Z k)) := hderS.derivWithin huniq
      refine ⟨by rw [hderiv_eq]; exact hderS, ?_⟩
      rw [hderiv_eq]
      -- Bounds on the two terms.
      have hvel_ind := m1_norm_velocity_independentPath_S hfield hT hCE0 hCE hΦ hσP
        hrpos.le (le_trans hr.2 hHle) hσr_le (Z k)
      have hv1 : ‖vlasovField α f (σ + r) (independentPath Φ σ r (Z k))‖ ≤
          ‖velocity (Z k)‖ + CE := by
        rw [vlasovField, Prod.norm_def]
        refine max_le ?_ ?_
        · simpa [independentPath] using hvel_ind
        · have h := hCE (σ + r) hσr_mem (position (independentPath Φ σ r (Z k)))
          exact h.trans (by linarith [norm_nonneg (velocity (Z k))])
      have hvel0 : ‖vlasovField α f σ (Z k)‖ ≤ ‖velocity (Z k)‖ + CE := by
        rw [vlasovField, Prod.norm_def]
        refine max_le ?_ ?_
        · exact le_add_of_nonneg_right hCE0
        · have h := hCE σ hσP (position (Z k))
          exact h.trans (by linarith [norm_nonneg (velocity (Z k))])
      have hlipΦ : LipschitzWith (Real.toNNReal M)
          (fun w : Phase => Φ (σ + r) σ w) := by
        refine LipschitzWith.of_dist_le_mul (fun z z' => ?_)
        rw [Real.coe_toNNReal _ hM0, dist_eq_norm, dist_eq_norm]
        have h := hM (σ + r) hσr_mem σ hσP z z'
        simpa [dist_eq_norm] using h
      have hfdM : ‖fderiv ℝ (fun w : Phase => Φ (σ + r) σ w) (Z k)‖ ≤ M := by
        have h := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := Z k) hlipΦ
        rwa [Real.coe_toNNReal _ hM0] at h
      have hv2 : ‖(fderiv ℝ (fun w : Phase => Φ (σ + r) σ w) (Z k))
          (vlasovField α f σ (Z k))‖ ≤ M * (‖velocity (Z k)‖ + CE) := by
        calc _ ≤ ‖fderiv ℝ (fun w : Phase => Φ (σ + r) σ w) (Z k)‖ *
              ‖vlasovField α f σ (Z k)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ M * (‖velocity (Z k)‖ + CE) :=
              mul_le_mul hfdM hvel0 (norm_nonneg _) hM0
      have hcoef0 : 0 ≤ 1 + M := by linarith
      have hCE1 : ‖velocity (Z k)‖ + CE ≤ (1 + CE) * V := by
        have h1 : ‖velocity (Z k)‖ + CE ≤ 1 + ‖velocity (Z k)‖ + CE := by
          linarith [norm_nonneg (velocity (Z k))]
        have h2 : 1 + ‖velocity (Z k)‖ + CE ≤ (1 + CE) * (1 + ‖velocity (Z k)‖) := by
          nlinarith [norm_nonneg (velocity (Z k)), hCE0]
        have h3 : (1 + CE) * (1 + ‖velocity (Z k)‖) ≤ (1 + CE) * V := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          have hsumle : ‖velocity (Z k)‖ ≤ ∑ l : Fin N, ‖velocity (Z l)‖ :=
            Finset.single_le_sum (f := fun l => ‖velocity (Z l)‖)
              (fun l _ => norm_nonneg _) (Finset.mem_univ k)
          dsimp [V]; linarith
        linarith
      calc ‖vlasovField α f (σ + r) (independentPath Φ σ r (Z k)) -
            (fderiv ℝ (fun w : Phase => Φ (σ + r) σ w) (Z k))
              (vlasovField α f σ (Z k))‖
          ≤ ‖vlasovField α f (σ + r) (independentPath Φ σ r (Z k))‖ +
              ‖(fderiv ℝ (fun w : Phase => Φ (σ + r) σ w) (Z k))
                (vlasovField α f σ (Z k))‖ := norm_sub_le _ _
        _ ≤ (‖velocity (Z k)‖ + CE) + M * (‖velocity (Z k)‖ + CE) :=
            add_le_add hv1 hv2
        _ = (1 + M) * (‖velocity (Z k)‖ + CE) := by ring
        _ ≤ (1 + M) * ((1 + CE) * V) :=
            mul_le_mul_of_nonneg_left hCE1 hcoef0
        _ = K0 * V := by dsimp [K0]; ring
  -- Induction on the stage.
  intro t
  induction t with
  | zero =>
      intro k r hr σ hσ
      simpa [backgroundPath, KBgSeq, V] using hbase_ind k r hr σ hσ
  | succ t ih =>
      intro k r hr σ hσ
      have hσP : σ ∈ profileTimeInterval T :=
        m1Gap_subset_profile hHpos.le hHle hσ
      by_cases hk : k ∈ predictionIndexSet i j
      · let lval : ℝ := if (t + 1 = n) then signBPrime row N else signB row N
        have hlval : lval = signB row N ∨ lval = signBPrime row N := by
          by_cases h : t + 1 = n
          · right; simp [lval, h]
          · left; simp [lval, h]
        let rhs : ℝ → ℝ → Pos := fun τ q => ((N : ℝ)⁻¹) •
          ∑ p' ∈ predictionOmitIndex k i j,
            predictionQ α χ row N lval
              (position (backgroundPath α χ row Φ n τ N i j t k q Z -
                backgroundPath α χ row Φ n τ N i j t p' q Z))
              (velocity (backgroundPath α χ row Φ n τ N i j t k q Z -
                backgroundPath α χ row Φ n τ N i j t p' q Z))
        have hfun_eq : (fun τ => backgroundPath α χ row Φ n τ N i j (t + 1) k r Z) =
            fun τ => integralUpdate (rhs τ) (Z k) r := by
          funext τ
          simpa [rhs, lval] using (backgroundPath_succ_eq_of_mem (α := α) (n := n)
            (s := τ) (Φ := Φ) χ row hk t r Z)
        have hrhs_cont : ∀ τ ∈ m1Gap T H,
            ContinuousOn (rhs τ) (Set.Icc (0 : ℝ) H) := by
          intro τ hτ
          refine continuousOn_smul_const_fun ?_ ((N : ℝ)⁻¹)
          refine continuousOn_finsetSum _ (fun p' _ => ?_)
          exact continuousOn_predictionQ_comp hχ
            ((m1_continuousOn_backgroundPath_S hT hΦ hχ hrow hN hN2 n i j Z t k τ hτ).sub
              (m1_continuousOn_backgroundPath_S hT hΦ hχ hrow hN hN2 n i j Z t p' τ hτ))
        -- parameter derivatives of the `rhs`, with the chosen derivative
        have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
        have hKbg_nn : ∀ t : ℕ, 0 ≤ KBgSeq K0 Cstep t :=
          KBgSeq_nonneg hK00 hCstep0
        have hrhs_deriv : ∀ q : ℝ, q ∈ Set.Icc (0 : ℝ) H → ∀ τ ∈ m1Gap T H,
            HasDerivWithinAt (fun τ' => rhs τ' q)
              (derivWithin (fun τ' => rhs τ' q) (m1Gap T H) τ)
              (m1Gap T H) τ ∧
            ‖derivWithin (fun τ' => rhs τ' q) (m1Gap T H) τ‖ ≤
              2 * Lq * KBgSeq K0 Cstep t * V := by
          intro q hq τ hτ
          obtain ⟨hQdiff, hQfd⟩ : Differentiable ℝ (fun p : Phase =>
              predictionQ α χ row N lval p.1 p.2) ∧
              ∀ p : Phase, ‖fderiv ℝ (fun p : Phase =>
                predictionQ α χ row N lval p.1 p.2) p‖ ≤ Lq := by
            obtain ⟨_, hd, hf⟩ := m1_predictionQ_phase_data hα hχ hrow hN hlval
            exact ⟨hd, hf⟩
          let Qf : Phase → Pos := fun p => predictionQ α χ row N lval p.1 p.2
          let Dk : Phase := derivWithin (fun τ' =>
            backgroundPath α χ row Φ n τ' N i j t k q Z) (m1Gap T H) τ
          let Dp : Fin N → Phase := fun p' => derivWithin (fun τ' =>
            backgroundPath α χ row Φ n τ' N i j t p' q Z) (m1Gap T H) τ
          let Dfun : Fin N → Pos := fun p' =>
            if hp' : p' ∈ predictionOmitIndex k i j then
              fderiv ℝ Qf (backgroundPath α χ row Φ n τ N i j t k q Z -
                backgroundPath α χ row Φ n τ N i j t p' q Z) (Dk - Dp p')
            else 0
          have hDderiv : ∀ p' ∈ predictionOmitIndex k i j,
              HasDerivWithinAt (fun τ' => predictionQ α χ row N lval
                (position (backgroundPath α χ row Φ n τ' N i j t k q Z -
                  backgroundPath α χ row Φ n τ' N i j t p' q Z))
                (velocity (backgroundPath α χ row Φ n τ' N i j t k q Z -
                  backgroundPath α χ row Φ n τ' N i j t p' q Z)))
                (Dfun p') (m1Gap T H) τ := by
            intro p' hp'
            have hkD := ih k q hq τ hτ
            have hpD := ih p' q hq τ hτ
            have htermD := m1_predictionQ_comp_deriv_explicit (lval := lval) hχ
              hkD.1 hpD.1 hLq0 hQfd hQdiff
            have hDfun_eq : Dfun p' = fderiv ℝ Qf
                (backgroundPath α χ row Φ n τ N i j t k q Z -
                  backgroundPath α χ row Φ n τ N i j t p' q Z) (Dk - Dp p') := by
              dsimp [Dfun]; exact dif_pos hp'
            rw [hDfun_eq]
            exact htermD.1
          have hDbound : ∀ p' ∈ predictionOmitIndex k i j,
              ‖Dfun p'‖ ≤ 2 * Lq * KBgSeq K0 Cstep t * V := by
            intro p' hp'
            have hkD := ih k q hq τ hτ
            have hpD := ih p' q hq τ hτ
            have htermD := m1_predictionQ_comp_deriv_explicit (lval := lval) hχ
              hkD.1 hpD.1 hLq0 hQfd hQdiff
            have h1 := htermD.2
            have h2 : ‖derivWithin (fun τ' => backgroundPath α χ row Φ n τ' N i j t k q Z)
                  (m1Gap T H) τ‖ +
                ‖derivWithin (fun τ' => backgroundPath α χ row Φ n τ' N i j t p' q Z)
                  (m1Gap T H) τ‖ ≤ 2 * (KBgSeq K0 Cstep t * V) := by
              linarith [hkD.2, hpD.2]
            have h3 : Lq * (‖Dk‖ + ‖Dp p'‖) ≤ 2 * Lq * KBgSeq K0 Cstep t * V := by
              calc Lq * (‖Dk‖ + ‖Dp p'‖)
                  ≤ Lq * (2 * (KBgSeq K0 Cstep t * V)) :=
                    mul_le_mul_of_nonneg_left h2 hLq0
                _ = 2 * Lq * KBgSeq K0 Cstep t * V := by ring
            have hmain : ‖fderiv ℝ Qf (backgroundPath α χ row Φ n τ N i j t k q Z -
                  backgroundPath α χ row Φ n τ N i j t p' q Z) (Dk - Dp p')‖ ≤
                2 * Lq * KBgSeq K0 Cstep t * V :=
              h1.trans h3
            have hDfun_eq : Dfun p' = fderiv ℝ Qf
                (backgroundPath α χ row Φ n τ N i j t k q Z -
                  backgroundPath α χ row Φ n τ N i j t p' q Z) (Dk - Dp p') := by
              dsimp [Dfun]; exact dif_pos hp'
            rw [hDfun_eq]
            exact hmain
          have hsum_deriv : HasDerivWithinAt
              (fun τ' => ∑ p' ∈ predictionOmitIndex k i j,
                predictionQ α χ row N lval
                  (position (backgroundPath α χ row Φ n τ' N i j t k q Z -
                    backgroundPath α χ row Φ n τ' N i j t p' q Z))
                  (velocity (backgroundPath α χ row Φ n τ' N i j t k q Z -
                    backgroundPath α χ row Φ n τ' N i j t p' q Z)))
              (∑ p' ∈ predictionOmitIndex k i j, Dfun p') (m1Gap T H) τ := by
            have h := HasDerivWithinAt.sum (u := predictionOmitIndex k i j)
              (fun p' hp' => hDderiv p' hp')
            have hfun_sum : (∑ p' ∈ predictionOmitIndex k i j,
                  fun τ' : ℝ => predictionQ α χ row N lval
                    (position (backgroundPath α χ row Φ n τ' N i j t k q Z -
                      backgroundPath α χ row Φ n τ' N i j t p' q Z))
                    (velocity (backgroundPath α χ row Φ n τ' N i j t k q Z -
                      backgroundPath α χ row Φ n τ' N i j t p' q Z))) =
                fun τ' : ℝ => ∑ p' ∈ predictionOmitIndex k i j,
                  predictionQ α χ row N lval
                    (position (backgroundPath α χ row Φ n τ' N i j t k q Z -
                      backgroundPath α χ row Φ n τ' N i j t p' q Z))
                    (velocity (backgroundPath α χ row Φ n τ' N i j t k q Z -
                      backgroundPath α χ row Φ n τ' N i j t p' q Z)) := by
              funext τ'
              rw [Finset.sum_apply]
            rwa [hfun_sum] at h
          have hsm_deriv := hsum_deriv.const_smul ((N : ℝ)⁻¹)
          have hrhs_fun : (fun τ' => rhs τ' q) = fun τ' =>
              ((N : ℝ)⁻¹) • (∑ p' ∈ predictionOmitIndex k i j,
                predictionQ α χ row N lval
                  (position (backgroundPath α χ row Φ n τ' N i j t k q Z -
                    backgroundPath α χ row Φ n τ' N i j t p' q Z))
                  (velocity (backgroundPath α χ row Φ n τ' N i j t k q Z -
                    backgroundPath α χ row Φ n τ' N i j t p' q Z))) := rfl
          have hsm_fun : HasDerivWithinAt (fun τ' => rhs τ' q)
              (((N : ℝ)⁻¹) • ∑ p' ∈ predictionOmitIndex k i j, Dfun p')
              (m1Gap T H) τ := by
            rw [hrhs_fun]; exact hsm_deriv
          have huniq := m1Gap_uniqueDiff hT hHpos.le hHlt hτ
          have hderiv_eq : derivWithin (fun τ' => rhs τ' q) (m1Gap T H) τ =
              ((N : ℝ)⁻¹) • ∑ p' ∈ predictionOmitIndex k i j, Dfun p' :=
            hsm_fun.derivWithin huniq
          refine ⟨by rw [hderiv_eq]; exact hsm_fun, ?_⟩
          rw [hderiv_eq, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
          have hterm_nn : 0 ≤ 2 * Lq * KBgSeq K0 Cstep t * V := by
            have := hKbg_nn t; positivity
          have hsum_norm : ‖∑ p' ∈ predictionOmitIndex k i j, Dfun p'‖ ≤
              ((predictionOmitIndex k i j).card : ℝ) *
                (2 * Lq * KBgSeq K0 Cstep t * V) := by
            calc ‖∑ p' ∈ predictionOmitIndex k i j, Dfun p'‖
                ≤ ∑ p' ∈ predictionOmitIndex k i j, ‖Dfun p'‖ := norm_sum_le _ _
              _ ≤ ∑ _p' ∈ predictionOmitIndex k i j,
                    (2 * Lq * KBgSeq K0 Cstep t * V) :=
                  Finset.sum_le_sum hDbound
              _ = ((predictionOmitIndex k i j).card : ℝ) *
                    (2 * Lq * KBgSeq K0 Cstep t * V) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : ((predictionOmitIndex k i j).card : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (by simpa using
              Finset.card_le_univ (predictionOmitIndex k i j))
          calc (N : ℝ)⁻¹ * ‖∑ p' ∈ predictionOmitIndex k i j, Dfun p'‖
              ≤ (N : ℝ)⁻¹ * (((predictionOmitIndex k i j).card : ℝ) *
                  (2 * Lq * KBgSeq K0 Cstep t * V)) :=
                mul_le_mul_of_nonneg_left hsum_norm (inv_nonneg.mpr hNpos.le)
            _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) *
                  (2 * Lq * KBgSeq K0 Cstep t * V)) := by
                gcongr
            _ = 2 * Lq * KBgSeq K0 Cstep t * V := by
                field_simp [hNpos.ne']
        -- apply the parameter differentiation of `integralUpdate`
        let d : ℝ → ℝ → Pos := fun τ q =>
          derivWithin (fun τ' => rhs τ' q) (m1Gap T H) τ
        have hB0 : 0 ≤ 2 * Lq * KBgSeq K0 Cstep t * V := by
          have := hKbg_nn t; positivity
        have hderIU := m1_hasDerivWithinAt_integralUpdate_param
          (rhs := rhs) (S := m1Gap T H) (m1Gap_convex T H) hσ hr.1 hr.2 hHpos.le
          (fun q hq τ hτ => (hrhs_deriv q hq τ hτ).1) hB0
          (fun q hq τ hτ => (hrhs_deriv q hq τ hτ).2)
          hrhs_cont (Z k)
        have hder' : HasDerivWithinAt
            (fun τ => backgroundPath α χ row Φ n τ N i j (t + 1) k r Z)
            (integralUpdate (fun q => derivWithin (fun τ' => rhs τ' q)
              (m1Gap T H) σ) 0 r) (m1Gap T H) σ := by
          rw [hfun_eq]; exact hderIU
        have huniq := m1Gap_uniqueDiff hT hHpos.le hHlt hσ
        have hderiv_eq : derivWithin
            (fun τ => backgroundPath α χ row Φ n τ N i j (t + 1) k r Z)
            (m1Gap T H) σ =
            integralUpdate (fun q => derivWithin (fun τ' => rhs τ' q)
              (m1Gap T H) σ) 0 r := hder'.derivWithin huniq
        refine ⟨by rw [hderiv_eq]; exact hder', ?_⟩
        rw [hderiv_eq]
        have hbd : ∀ q ∈ Set.Icc (0 : ℝ) r,
            ‖derivWithin (fun τ' => rhs τ' q) (m1Gap T H) σ‖ ≤
              2 * Lq * KBgSeq K0 Cstep t * V := by
          intro q hq
          exact (hrhs_deriv q ⟨hq.1, le_trans hq.2 hr.2⟩ σ hσ).2
        have hnormIU := m1_norm_integralUpdate_zero_le (d := fun q =>
          derivWithin (fun τ' => rhs τ' q) (m1Gap T H) σ)
          hr.1 hr.2 hHpos.le hHle hB0 hbd
        have hCeq : (2 * Lq * KBgSeq K0 Cstep t * V) * H =
            Cstep * KBgSeq K0 Cstep t * V := by
          dsimp [Cstep]; ring
        have hstep_le : (2 * Lq * KBgSeq K0 Cstep t * V) * H ≤
            KBgSeq K0 Cstep (t + 1) * V := by
          rw [hCeq]
          have hle := (KBgSeq_step (K0 := K0) (Cstep := Cstep) hK00 hCstep0 t).2
          calc Cstep * KBgSeq K0 Cstep t * V
              = (Cstep * KBgSeq K0 Cstep t) * V := by ring
            _ ≤ KBgSeq K0 Cstep (t + 1) * V :=
                mul_le_mul_of_nonneg_right hle hV0
        exact hnormIU.trans hstep_le
      · have hind := hbase_ind k r hr σ hσ
        have hfun_eq2 : (fun τ => backgroundPath α χ row Φ n τ N i j (t + 1) k r Z) =
            fun τ => independentPath Φ τ r (Z k) := by
          funext τ
          exact backgroundPath_succ_eq_of_not_mem (α := α) (n := n) (s := τ)
            (Φ := Φ) χ row hk t r Z
        have hKle : K0 ≤ KBgSeq K0 Cstep (t + 1) :=
          (KBgSeq_step (K0 := K0) (Cstep := Cstep) hK00 hCstep0 t).1
        rw [hfun_eq2]
        refine ⟨hind.1, ?_⟩
        exact hind.2.trans (mul_le_mul_of_nonneg_right hKle hV0)

end RieszChaos.ProofsB.CutBIII.PB
