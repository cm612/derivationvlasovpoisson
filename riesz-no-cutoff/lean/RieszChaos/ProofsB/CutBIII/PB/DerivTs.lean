module

public import RieszChaos.ProofsB.CutBIII.PB.DerivBg

/-!
# Base-time derivatives of the tested iterates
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

noncomputable def KTsSeq (K0 Cstep KBgn : ℝ) : ℕ → ℝ
  | 0 => K0
  | t + 1 => max K0 (Cstep * (KTsSeq K0 Cstep KBgn t + KBgn))

lemma KTsSeq_nonneg {K0 Cstep KBgn : ℝ} (hK0 : 0 ≤ K0) (hC : 0 ≤ Cstep)
    (hB : 0 ≤ KBgn) : ∀ t : ℕ, 0 ≤ KTsSeq K0 Cstep KBgn t
  | 0 => hK0
  | t + 1 => le_trans hK0 (le_max_left _ _)

lemma KTsSeq_step {K0 Cstep KBgn : ℝ} (hK0 : 0 ≤ K0) (hC : 0 ≤ Cstep)
    (hB : 0 ≤ KBgn) (t : ℕ) :
    K0 ≤ KTsSeq K0 Cstep KBgn (t + 1) ∧
      Cstep * (KTsSeq K0 Cstep KBgn t + KBgn) ≤
        KTsSeq K0 Cstep KBgn (t + 1) :=
  ⟨le_max_left _ _, le_max_right _ _⟩

/-- Base-time derivative of `testedPath`, bounded by `KTsSeq`. -/
theorem m1_deriv_bounds_tested_S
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
    let KBgn : ℝ := KBgSeq K0 Cstep n
    ∀ (start : Fin N) (t : ℕ) (r : ℝ), r ∈ Set.Icc (0 : ℝ) H →
      ∀ σ ∈ m1Gap T H,
        HasDerivWithinAt
          (fun τ => testedPath α χ row Φ n τ N i j start t r Z)
          (derivWithin (fun τ => testedPath α χ row Φ n τ N i j start t r Z)
            (m1Gap T H) σ) (m1Gap T H) σ ∧
        ‖derivWithin (fun τ => testedPath α χ row Φ n τ N i j start t r Z)
            (m1Gap T H) σ‖ ≤
          KTsSeq K0 Cstep KBgn t * (1 + ∑ l : Fin N, ‖velocity (Z l)‖) := by
  intro H Lq K0 Cstep KBgn
  have hHpos : 0 < H := signH_pos'' row hN
  have hHle : H ≤ 1 := signH_le_one'' row hrow hN
  have hHlt : H < 1 := signH_lt_one_of_two_le row hrow hN2
  have hLq0 : 0 ≤ Lq := (predictionQ_lipschitz_lval_const hα hχ hrow hN).1
  have hK00 : 0 ≤ K0 := by dsimp [K0]; positivity
  have hCstep0 : 0 ≤ Cstep := by dsimp [Cstep]; positivity
  have hBgn0 : 0 ≤ KBgn := KBgSeq_nonneg hK00 hCstep0 n
  let V : ℝ := 1 + ∑ l : Fin N, ‖velocity (Z l)‖
  have hV0 : 0 ≤ V := by
    dsimp [V]
    have : 0 ≤ ∑ l : Fin N, ‖velocity (Z l)‖ :=
      Finset.sum_nonneg fun l _ => norm_nonneg _
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hbgAll := m1_deriv_bounds_background_S hT hΦ hα hχ hrow hN hN2 n i j Z
    hCE0 hCE hM0 hM hfield
  intro start t
  induction t with
  | zero =>
      intro r hr σ hσ
      have hbg0 := hbgAll 0 start r hr σ hσ
      have hfun0 : (fun τ => testedPath α χ row Φ n τ N i j start 0 r Z) =
          fun τ => backgroundPath α χ row Φ n τ N i j 0 start r Z := by
        funext τ; simp [testedPath, backgroundPath]
      rw [hfun0]
      refine ⟨hbg0.1, ?_⟩
      simpa [KTsSeq, V, KBgn, KBgSeq] using hbg0.2
  | succ t ih =>
      intro r hr σ hσ
      let rhs : ℝ → ℝ → Pos := fun τ q => ((N : ℝ)⁻¹) •
        ∑ k' ∈ predictionIndexSet i j,
          predictionQ α χ row N (signB row N)
            (position (testedPath α χ row Φ n τ N i j start t q Z -
              backgroundPath α χ row Φ n τ N i j n k' q Z))
            (velocity (testedPath α χ row Φ n τ N i j start t q Z -
              backgroundPath α χ row Φ n τ N i j n k' q Z))
      have hfun_eq : (fun τ => testedPath α χ row Φ n τ N i j start (t + 1) r Z) =
          fun τ => integralUpdate (rhs τ) (Z start) r := by
        funext τ
        exact testedPath_succ_eq α χ row Φ n τ N i j start t r Z
      have hrhs_cont : ∀ τ ∈ m1Gap T H,
          ContinuousOn (rhs τ) (Set.Icc (0 : ℝ) H) := by
        intro τ hτ
        refine continuousOn_smul_const_fun ?_ ((N : ℝ)⁻¹)
        refine continuousOn_finsetSum _ (fun k' _ => ?_)
        exact continuousOn_predictionQ_comp hχ
          ((m1_continuousOn_testedPath_S hT hΦ hχ hrow hN hN2 n i j start Z t τ hτ).sub
            (m1_continuousOn_backgroundPath_S hT hΦ hχ hrow hN hN2 n i j Z n k' τ hτ))
      have hrhs_deriv : ∀ q : ℝ, q ∈ Set.Icc (0 : ℝ) H → ∀ τ ∈ m1Gap T H,
          HasDerivWithinAt (fun τ' => rhs τ' q)
            (derivWithin (fun τ' => rhs τ' q) (m1Gap T H) τ)
            (m1Gap T H) τ ∧
          ‖derivWithin (fun τ' => rhs τ' q) (m1Gap T H) τ‖ ≤
            Lq * (KTsSeq K0 Cstep KBgn t + KBgn) * V := by
        intro q hq τ hτ
        obtain ⟨hQdiff, hQfd⟩ : Differentiable ℝ (fun p : Phase =>
            predictionQ α χ row N (signB row N) p.1 p.2) ∧
            ∀ p : Phase, ‖fderiv ℝ (fun p : Phase =>
              predictionQ α χ row N (signB row N) p.1 p.2) p‖ ≤ Lq := by
          obtain ⟨_, hd, hf⟩ := m1_predictionQ_phase_data hα hχ hrow hN
            (Or.inl rfl)
          exact ⟨hd, hf⟩
        let Qf : Phase → Pos := fun p => predictionQ α χ row N (signB row N) p.1 p.2
        let Dt : Phase := derivWithin (fun τ' =>
          testedPath α χ row Φ n τ' N i j start t q Z) (m1Gap T H) τ
        let Db : Fin N → Phase := fun k' => derivWithin (fun τ' =>
          backgroundPath α χ row Φ n τ' N i j n k' q Z) (m1Gap T H) τ
        let Dfun : Fin N → Pos := fun k' =>
          if hk' : k' ∈ predictionIndexSet i j then
            fderiv ℝ Qf (testedPath α χ row Φ n τ N i j start t q Z -
              backgroundPath α χ row Φ n τ N i j n k' q Z) (Dt - Db k')
          else 0
        have hDderiv : ∀ k' ∈ predictionIndexSet i j,
            HasDerivWithinAt (fun τ' => predictionQ α χ row N (signB row N)
              (position (testedPath α χ row Φ n τ' N i j start t q Z -
                backgroundPath α χ row Φ n τ' N i j n k' q Z))
              (velocity (testedPath α χ row Φ n τ' N i j start t q Z -
                backgroundPath α χ row Φ n τ' N i j n k' q Z)))
              (Dfun k') (m1Gap T H) τ := by
          intro k' hk'
          have htD := ih q hq τ hτ
          have hbD := hbgAll n k' q hq τ hτ
          have htermD := m1_predictionQ_comp_deriv_explicit
            (lval := signB row N) hχ htD.1 hbD.1 hLq0 hQfd hQdiff
          have hDfun_eq : Dfun k' = fderiv ℝ Qf
              (testedPath α χ row Φ n τ N i j start t q Z -
                backgroundPath α χ row Φ n τ N i j n k' q Z) (Dt - Db k') := by
            dsimp [Dfun]; exact dif_pos hk'
          rw [hDfun_eq]
          exact htermD.1
        have hDbound : ∀ k' ∈ predictionIndexSet i j,
            ‖Dfun k'‖ ≤ Lq * (KTsSeq K0 Cstep KBgn t + KBgn) * V := by
          intro k' hk'
          have htD := ih q hq τ hτ
          have hbD := hbgAll n k' q hq τ hτ
          have htermD := m1_predictionQ_comp_deriv_explicit
            (lval := signB row N) hχ htD.1 hbD.1 hLq0 hQfd hQdiff
          have h1 := htermD.2
          have h2 : ‖derivWithin (fun τ' =>
                testedPath α χ row Φ n τ' N i j start t q Z) (m1Gap T H) τ‖ +
              ‖derivWithin (fun τ' =>
                backgroundPath α χ row Φ n τ' N i j n k' q Z) (m1Gap T H) τ‖ ≤
                (KTsSeq K0 Cstep KBgn t + KBgn) * V := by
            have hsum := add_le_add htD.2 hbD.2
            calc _ ≤ (KTsSeq K0 Cstep KBgn t * V) + (KBgn * V) := by
                  simpa [KBgn] using hsum
              _ = (KTsSeq K0 Cstep KBgn t + KBgn) * V := by ring
          have hmain : ‖fderiv ℝ Qf (testedPath α χ row Φ n τ N i j start t q Z -
                backgroundPath α χ row Φ n τ N i j n k' q Z) (Dt - Db k')‖ ≤
              Lq * (KTsSeq K0 Cstep KBgn t + KBgn) * V := by
            calc _ ≤ Lq * (‖Dt‖ + ‖Db k'‖) := h1
              _ ≤ Lq * ((KTsSeq K0 Cstep KBgn t + KBgn) * V) :=
                  mul_le_mul_of_nonneg_left h2 hLq0
              _ = Lq * (KTsSeq K0 Cstep KBgn t + KBgn) * V := by ring
          have hDfun_eq : Dfun k' = fderiv ℝ Qf
              (testedPath α χ row Φ n τ N i j start t q Z -
                backgroundPath α χ row Φ n τ N i j n k' q Z) (Dt - Db k') := by
            dsimp [Dfun]; exact dif_pos hk'
          rw [hDfun_eq]
          exact hmain
        have hsum_deriv : HasDerivWithinAt
            (fun τ' => ∑ k' ∈ predictionIndexSet i j,
              predictionQ α χ row N (signB row N)
                (position (testedPath α χ row Φ n τ' N i j start t q Z -
                  backgroundPath α χ row Φ n τ' N i j n k' q Z))
                (velocity (testedPath α χ row Φ n τ' N i j start t q Z -
                  backgroundPath α χ row Φ n τ' N i j n k' q Z)))
            (∑ k' ∈ predictionIndexSet i j, Dfun k') (m1Gap T H) τ := by
          have h := HasDerivWithinAt.sum (u := predictionIndexSet i j)
            (fun k' hk' => hDderiv k' hk')
          have hfun_sum : (∑ k' ∈ predictionIndexSet i j,
                fun τ' : ℝ => predictionQ α χ row N (signB row N)
                  (position (testedPath α χ row Φ n τ' N i j start t q Z -
                    backgroundPath α χ row Φ n τ' N i j n k' q Z))
                  (velocity (testedPath α χ row Φ n τ' N i j start t q Z -
                    backgroundPath α χ row Φ n τ' N i j n k' q Z))) =
              fun τ' : ℝ => ∑ k' ∈ predictionIndexSet i j,
                predictionQ α χ row N (signB row N)
                  (position (testedPath α χ row Φ n τ' N i j start t q Z -
                    backgroundPath α χ row Φ n τ' N i j n k' q Z))
                  (velocity (testedPath α χ row Φ n τ' N i j start t q Z -
                    backgroundPath α χ row Φ n τ' N i j n k' q Z)) := by
            funext τ'
            rw [Finset.sum_apply]
          rwa [hfun_sum] at h
        have hsm_deriv := hsum_deriv.const_smul ((N : ℝ)⁻¹)
        have hrhs_fun : (fun τ' => rhs τ' q) = fun τ' =>
            ((N : ℝ)⁻¹) • (∑ k' ∈ predictionIndexSet i j,
              predictionQ α χ row N (signB row N)
                (position (testedPath α χ row Φ n τ' N i j start t q Z -
                  backgroundPath α χ row Φ n τ' N i j n k' q Z))
                (velocity (testedPath α χ row Φ n τ' N i j start t q Z -
                  backgroundPath α χ row Φ n τ' N i j n k' q Z))) := rfl
        have hsm_fun : HasDerivWithinAt (fun τ' => rhs τ' q)
            (((N : ℝ)⁻¹) • ∑ k' ∈ predictionIndexSet i j, Dfun k')
            (m1Gap T H) τ := by
          rw [hrhs_fun]; exact hsm_deriv
        have huniq := m1Gap_uniqueDiff hT hHpos.le hHlt hτ
        have hderiv_eq : derivWithin (fun τ' => rhs τ' q) (m1Gap T H) τ =
            ((N : ℝ)⁻¹) • ∑ k' ∈ predictionIndexSet i j, Dfun k' :=
          hsm_fun.derivWithin huniq
        refine ⟨by rw [hderiv_eq]; exact hsm_fun, ?_⟩
        rw [hderiv_eq, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
        have hterm_nn : 0 ≤ Lq * (KTsSeq K0 Cstep KBgn t + KBgn) * V := by
          have := KTsSeq_nonneg hK00 hCstep0 hBgn0 t; positivity
        have hsum_norm : ‖∑ k' ∈ predictionIndexSet i j, Dfun k'‖ ≤
            ((predictionIndexSet i j).card : ℝ) *
              (Lq * (KTsSeq K0 Cstep KBgn t + KBgn) * V) := by
          calc ‖∑ k' ∈ predictionIndexSet i j, Dfun k'‖
              ≤ ∑ k' ∈ predictionIndexSet i j, ‖Dfun k'‖ := norm_sum_le _ _
            _ ≤ ∑ _k' ∈ predictionIndexSet i j,
                  (Lq * (KTsSeq K0 Cstep KBgn t + KBgn) * V) :=
                Finset.sum_le_sum hDbound
            _ = ((predictionIndexSet i j).card : ℝ) *
                  (Lq * (KTsSeq K0 Cstep KBgn t + KBgn) * V) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : ((predictionIndexSet i j).card : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (by simpa using
            Finset.card_le_univ (predictionIndexSet i j))
        have hsm_bound : (N : ℝ)⁻¹ * ‖∑ k' ∈ predictionIndexSet i j, Dfun k'‖ ≤
            Lq * (KTsSeq K0 Cstep KBgn t + KBgn) * V := by
          calc (N : ℝ)⁻¹ * ‖∑ k' ∈ predictionIndexSet i j, Dfun k'‖
              ≤ (N : ℝ)⁻¹ * (((predictionIndexSet i j).card : ℝ) *
                  (Lq * (KTsSeq K0 Cstep KBgn t + KBgn) * V)) :=
                mul_le_mul_of_nonneg_left hsum_norm (inv_nonneg.mpr hNpos.le)
            _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) *
                  (Lq * (KTsSeq K0 Cstep KBgn t + KBgn) * V)) := by gcongr
            _ = Lq * (KTsSeq K0 Cstep KBgn t + KBgn) * V := by
                field_simp [hNpos.ne']
        exact hsm_bound
      let d : ℝ → ℝ → Pos := fun τ q =>
        derivWithin (fun τ' => rhs τ' q) (m1Gap T H) τ
      have hB0 : 0 ≤ Lq * (KTsSeq K0 Cstep KBgn t + KBgn) * V := by
        have := KTsSeq_nonneg hK00 hCstep0 hBgn0 t; positivity
      have hderIU := m1_hasDerivWithinAt_integralUpdate_param
        (rhs := rhs) (S := m1Gap T H) (m1Gap_convex T H) hσ hr.1 hr.2 hHpos.le
        (fun q hq τ hτ => (hrhs_deriv q hq τ hτ).1) hB0
        (fun q hq τ hτ => (hrhs_deriv q hq τ hτ).2)
        hrhs_cont (Z start)
      have hder' : HasDerivWithinAt
          (fun τ => testedPath α χ row Φ n τ N i j start (t + 1) r Z)
          (integralUpdate (fun q => derivWithin (fun τ' => rhs τ' q)
            (m1Gap T H) σ) 0 r) (m1Gap T H) σ := by
        rw [hfun_eq]; exact hderIU
      have huniq := m1Gap_uniqueDiff hT hHpos.le hHlt hσ
      have hderiv_eq : derivWithin
          (fun τ => testedPath α χ row Φ n τ N i j start (t + 1) r Z)
          (m1Gap T H) σ =
          integralUpdate (fun q => derivWithin (fun τ' => rhs τ' q)
            (m1Gap T H) σ) 0 r := hder'.derivWithin huniq
      refine ⟨by rw [hderiv_eq]; exact hder', ?_⟩
      rw [hderiv_eq]
      have hbd : ∀ q ∈ Set.Icc (0 : ℝ) r,
          ‖derivWithin (fun τ' => rhs τ' q) (m1Gap T H) σ‖ ≤
            Lq * (KTsSeq K0 Cstep KBgn t + KBgn) * V := by
        intro q hq
        exact (hrhs_deriv q ⟨hq.1, le_trans hq.2 hr.2⟩ σ hσ).2
      have hnormIU := m1_norm_integralUpdate_zero_le (d := fun q =>
        derivWithin (fun τ' => rhs τ' q) (m1Gap T H) σ)
        hr.1 hr.2 hHpos.le hHle hB0 hbd
      have hstep_le : (Lq * (KTsSeq K0 Cstep KBgn t + KBgn) * V) * H ≤
          KTsSeq K0 Cstep KBgn (t + 1) * V := by
        have hLH : Lq * H ≤ Cstep := by
          dsimp [Cstep]; nlinarith [hLq0, hHpos]
        have hcoef0 : 0 ≤ KTsSeq K0 Cstep KBgn t + KBgn := by
          have := KTsSeq_nonneg hK00 hCstep0 hBgn0 t; linarith
        have h1 : (Lq * (KTsSeq K0 Cstep KBgn t + KBgn) * V) * H =
            (Lq * H) * (KTsSeq K0 Cstep KBgn t + KBgn) * V := by ring
        rw [h1]
        have h2 : (Lq * H) * (KTsSeq K0 Cstep KBgn t + KBgn) * V ≤
            Cstep * (KTsSeq K0 Cstep KBgn t + KBgn) * V := by
          refine mul_le_mul_of_nonneg_right ?_ hV0
          exact mul_le_mul_of_nonneg_right hLH hcoef0
        have hle := (KTsSeq_step (K0 := K0) (Cstep := Cstep) (KBgn := KBgn)
          hK00 hCstep0 hBgn0 t).2
        calc (Lq * H) * (KTsSeq K0 Cstep KBgn t + KBgn) * V
            ≤ Cstep * (KTsSeq K0 Cstep KBgn t + KBgn) * V := h2
          _ = (Cstep * (KTsSeq K0 Cstep KBgn t + KBgn)) * V := by ring
          _ ≤ KTsSeq K0 Cstep KBgn (t + 1) * V :=
              mul_le_mul_of_nonneg_right hle hV0
      exact hnormIU.trans hstep_le

end RieszChaos.ProofsB.CutBIII.PB
