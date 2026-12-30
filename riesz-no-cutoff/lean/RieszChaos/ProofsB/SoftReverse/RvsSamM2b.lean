module

public import RieszChaos.ProofsB.SoftReverse.RvsSamM2a
public import RieszChaos.ProofsB.SoftReverse.RvsSamGBlock
public import RieszChaos.ProofsB.SoftReverse.RvsGsiCond

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Real Complex Set Filter Topology
open scoped BigOperators RealInnerProductSpace

namespace RieszChaos.ProofsB

/-- Conditional-expectation estimate `rvs_sam_cond` (G7b), with the Lindeberg and diagonal
inputs `hL`, `hD` as Prop hypotheses.
The conclusion is the square of the conditional error, bounded by `C (E + A⁻¹² exp(50B))`
with `E = RvsSamErr A R L (k+(l+l)) k`. Requires `1 ≤ l`. -/
theorem rvs_sam_cond (hL : RvsLindStmt) (hD : RvsDiagStmt) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m k l : ℕ) (h hp : RvsV m →L[ℝ] RvsV m) (P : Measure (RvsV m))
      [IsProbabilityMeasure P] (K R L B A : ℝ),
      1 ≤ k → 1 ≤ l → (∫ x, x ∂P = 0) →
      (∀ a b : RvsV m, ∫ x, inner ℝ x a * inner ℝ x b ∂P = inner ℝ a b) →
      (∀ᵐ x ∂P, ‖x‖ ≤ K) → RvsSymm h → RvsSymm hp → 0 ≤ R → 0 ≤ L → 1 ≤ A →
      (∀ x, ‖h x‖ ≤ (1 / 8) * ‖x‖) →
      hp.comp ((1 : RvsV m →L[ℝ] RvsV m) + (1 - (k : ℝ) / ((k : ℝ) + l)) • h)
        = ((k : ℝ) / ((k : ℝ) + l)) • h →
      (∀ᵐ x ∂P, ‖h x‖ ≤ R) → (∀ᵐ x ∂P, ‖hp x‖ ≤ R) →
      (∀ᵐ x ∂P, ∀ᵐ y ∂P, |inner ℝ x (h y)| ≤ L) →
      (∀ᵐ x ∂P, ∀ᵐ y ∂P, |inner ℝ x (hp y)| ≤ L) →
      rvsHS h ≤ R ^ 2 → rvsHS hp ≤ R ^ 2 → rvsHS h ≤ B →
      ∫ x : Fin (k + l) → RvsV m,
        (condExp (MeasurableSpace.comap
            (fun x : Fin (k + l) → RvsV m => fun i : Fin k => x (Fin.castAdd l i)) inferInstance)
            (Measure.pi fun _ : Fin (k + l) => P)
            (fun x : Fin (k + l) → RvsV m => rvsTruncGA A (-rvsM h - rvsForm h Finset.univ x)) x
          - rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ (fun i : Fin k => x (Fin.castAdd l i))))
          ^ 2 ∂(Measure.pi fun _ : Fin (k + l) => P)
        ≤ C * (RvsSamErr A R L (k + (l + l)) k + A⁻¹ ^ 2 * Real.exp (50 * B)) := by
  obtain ⟨C0, hC0, hrep⟩ := rvs_samg_replace hL hD
  refine ⟨max (4 * C0) 50, le_trans (by norm_num) (le_max_right _ _), ?_⟩
  intro m k l h hp P _ K R L B A hk hl hcent hcov hK hsym hsymp hR0 hL0 hA hop hhp
    hRh hRp hLh hLp hHSh hHSp hB
  have hn : 0 < k := by omega
  have hc1 : k ≤ (Finset.univ.map (rvsEmb1 k l)).card := by
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin]; omega
  have hc2 : k ≤ (Finset.univ.map (rvsEmb2 k l)).card := by
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin]; omega
  have hc0 : k ≤ (Finset.univ.map (rvsEmb0 k l)).card := by
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin, le_refl]
  have hD1 : |∫ x : Fin (k + (l + l)) → RvsV m,
        svA A (-rvsM h) h (Finset.univ.map (rvsEmb1 k l)) x
          * svA A (-rvsM h) h (Finset.univ.map (rvsEmb2 k l)) x ∂(Measure.pi fun _ => P)
      - ∫ x : Fin (k + (l + l)) → RvsV m,
        swA A (-rvsM h) h (Finset.univ.map (rvsEmb1 k l)) x
          * swA A (-rvsM h) h (Finset.univ.map (rvsEmb2 k l)) x
          ∂(Measure.pi fun _ => rvsGamma m)|
      ≤ C0 * RvsSamErr A R L (k + (l + l)) k :=
    hrep m (k + (l + l)) k P h h (Finset.univ.map (rvsEmb1 k l)) (Finset.univ.map (rvsEmb2 k l))
      K R L A (-rvsM h) (-rvsM h) hcent hcov hK hsym hsym hn hc1 hc2 hRh hRh hLh hLh hHSh hHSh hA
  have hD2 : |∫ x : Fin (k + (l + l)) → RvsV m,
        svA A (-rvsM h) h (Finset.univ.map (rvsEmb1 k l)) x
          * svA A (-rvsM hp) hp (Finset.univ.map (rvsEmb0 k l)) x ∂(Measure.pi fun _ => P)
      - ∫ x : Fin (k + (l + l)) → RvsV m,
        swA A (-rvsM h) h (Finset.univ.map (rvsEmb1 k l)) x
          * swA A (-rvsM hp) hp (Finset.univ.map (rvsEmb0 k l)) x
          ∂(Measure.pi fun _ => rvsGamma m)|
      ≤ C0 * RvsSamErr A R L (k + (l + l)) k :=
    hrep m (k + (l + l)) k P h hp (Finset.univ.map (rvsEmb1 k l)) (Finset.univ.map (rvsEmb0 k l))
      K R L A (-rvsM h) (-rvsM hp) hcent hcov hK hsym hsymp hn hc1 hc0 hRh hRp hLh hLp hHSh hHSp hA
  have hD3 : |∫ x : Fin (k + (l + l)) → RvsV m,
        svA A (-rvsM hp) hp (Finset.univ.map (rvsEmb0 k l)) x
          * svA A (-rvsM hp) hp (Finset.univ.map (rvsEmb0 k l)) x ∂(Measure.pi fun _ => P)
      - ∫ x : Fin (k + (l + l)) → RvsV m,
        swA A (-rvsM hp) hp (Finset.univ.map (rvsEmb0 k l)) x
          * swA A (-rvsM hp) hp (Finset.univ.map (rvsEmb0 k l)) x
          ∂(Measure.pi fun _ => rvsGamma m)|
      ≤ C0 * RvsSamErr A R L (k + (l + l)) k :=
    hrep m (k + (l + l)) k P hp hp (Finset.univ.map (rvsEmb0 k l)) (Finset.univ.map (rvsEmb0 k l))
      K R L A (-rvsM hp) (-rvsM hp) hcent hcov hK hsymp hsymp hn hc0 hc0 hRp hRp hLp hLp hHSp hHSp hA
  -- measurability and bounds of the sample and Gaussian quadratic forms
  have hF : Measurable (fun x : Fin (k + l) → RvsV m => rvsTruncGA A (-rvsM h - rvsForm h Finset.univ x)) :=
    tr_meas_form A (-rvsM h) h Finset.univ
  have hG : Measurable (fun a : Fin k → RvsV m => rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ a)) :=
    tr_meas_form A (-rvsM hp) hp Finset.univ
  have hcopy := rvs_sam_copy k l P (fun x : Fin (k + l) → RvsV m => rvsTruncGA A (-rvsM h - rvsForm h Finset.univ x)) hF
    (by linarith : (0 : ℝ) ≤ 2 * A) (fun x => trAbs2 hA _)
    (fun a : Fin k → RvsV m => rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ a)) hG
    (fun a => trAbs2 hA _)
  have hLHS : ∫ x : Fin (k + l) → RvsV m,
        (condExp (MeasurableSpace.comap
            (fun x : Fin (k + l) → RvsV m => fun i : Fin k => x (Fin.castAdd l i)) inferInstance)
            (Measure.pi fun _ : Fin (k + l) => P)
            (fun x : Fin (k + l) → RvsV m => rvsTruncGA A (-rvsM h - rvsForm h Finset.univ x)) x
          - rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ (fun i : Fin k => x (Fin.castAdd l i))))
          ^ 2 ∂(Measure.pi fun _ : Fin (k + l) => P)
      = ∫ x, @thetaP m k l A h hp x ∂(Measure.pi fun _ : Fin (k + (l + l)) => P) := by
    calc _ = _ := hcopy
      _ = ∫ z : (Fin k → RvsV m) × ((Fin l → RvsV m) × (Fin l → RvsV m)),
            @thetaP m k l A h hp (Fin.append z.1 (Fin.append z.2.1 z.2.2))
              ∂((Measure.pi fun _ : Fin k => P).prod
                ((Measure.pi fun _ : Fin l => P).prod (Measure.pi fun _ : Fin l => P))) :=
          integral_congr_ae (ae_of_all _ fun z => thetaP_copy A h hp z.1 z.2.1 z.2.2)
      _ = _ := rvs_sam_big k l P (@thetaP m k l A h hp) (thetaP_meas A h hp)
          (fun x => thetaP_bdd hA h hp x)
  -- Gaussian side: recombination to the three-block Gaussian integral
  have hΘW : ∀ x, |@thetaW m k l A h hp x| ≤ 4 * ((2 * A) * (2 * A)) := fun x => thetaW_bdd hA h hp x
  have hp0 : (0 : ℝ) ≤ (k : ℝ) / ((k : ℝ) + l) := by positivity
  have hp1 : (k : ℝ) / ((k : ℝ) + l) ≤ 1 :=
    (div_le_one (by positivity)).2 (le_add_of_nonneg_right (Nat.cast_nonneg l))
  have hiso : h.toLinearMap.IsSymmetric := fun x y => (hsym x y).symm
  have hisop : hp.toLinearMap.IsSymmetric := fun x y => (hsymp x y).symm
  have hcV := rvsVh_continuous h hA
  have hcVp := rvsVh_continuous hp hA
  have hψc : Continuous (rvsPsi h hp A ((k : ℝ) / ((k : ℝ) + l))) := by
    have c1 : Continuous (fun q : RvsV m × RvsV m × RvsV m =>
        rvsU ((k : ℝ) / ((k : ℝ) + l)) q.1 q.2.1) := by unfold rvsU; fun_prop
    have c2 : Continuous (fun q : RvsV m × RvsV m × RvsV m =>
        rvsU ((k : ℝ) / ((k : ℝ) + l)) q.1 q.2.2) := by unfold rvsU; fun_prop
    unfold rvsPsi
    exact (((hcV.comp c1).mul (hcV.comp c2)).sub
      (continuous_const.mul ((hcV.comp c1).mul (hcVp.comp continuous_fst)))).add
      ((hcVp.comp continuous_fst).pow 2)
  have hFm : Measurable (fun a : Fin k → RvsV m => (Real.sqrt (k : ℝ))⁻¹ • ∑ i, a i) := by fun_prop
  have hGm : Measurable (fun b : Fin l → RvsV m => (Real.sqrt (l : ℝ))⁻¹ • ∑ i, b i) := by fun_prop
  have hT : Measurable (Prod.map (fun a : Fin k → RvsV m => (Real.sqrt (k : ℝ))⁻¹ • ∑ i, a i)
      (Prod.map (fun b : Fin l → RvsV m => (Real.sqrt (l : ℝ))⁻¹ • ∑ i, b i)
        (fun b : Fin l → RvsV m => (Real.sqrt (l : ℝ))⁻¹ • ∑ i, b i))) :=
    hFm.prodMap (hGm.prodMap hGm)
  have hTW : ∫ x, @thetaW m k l A h hp x ∂(Measure.pi fun _ : Fin (k + (l + l)) => rvsGamma m)
      = ∫ q, rvsPsi h hp A ((k : ℝ) / ((k : ℝ) + l)) q
          ∂((rvsGamma m).prod ((rvsGamma m).prod (rvsGamma m))) := by
    calc _ = ∫ z : (Fin k → RvsV m) × ((Fin l → RvsV m) × (Fin l → RvsV m)),
            @thetaW m k l A h hp (Fin.append z.1 (Fin.append z.2.1 z.2.2))
              ∂((Measure.pi fun _ : Fin k => rvsGamma m).prod
                ((Measure.pi fun _ : Fin l => rvsGamma m).prod (Measure.pi fun _ : Fin l => rvsGamma m))) :=
          (rvs_sam_big k l (rvsGamma m) (@thetaW m k l A h hp) (thetaW_meas A h hp)
            (fun x => thetaW_bdd hA h hp x)).symm
      _ = ∫ z : (Fin k → RvsV m) × ((Fin l → RvsV m) × (Fin l → RvsV m)),
            rvsPsi h hp A ((k : ℝ) / ((k : ℝ) + l))
              (Prod.map (fun a : Fin k → RvsV m => (Real.sqrt (k : ℝ))⁻¹ • ∑ i, a i)
                (Prod.map (fun b : Fin l → RvsV m => (Real.sqrt (l : ℝ))⁻¹ • ∑ i, b i)
                  (fun b : Fin l → RvsV m => (Real.sqrt (l : ℝ))⁻¹ • ∑ i, b i)) z)
              ∂((Measure.pi fun _ : Fin k => rvsGamma m).prod
                ((Measure.pi fun _ : Fin l => rvsGamma m).prod (Measure.pi fun _ : Fin l => rvsGamma m))) :=
          integral_congr_ae (ae_of_all _ fun z => by
            have := thetaW_eq hk hl A h hp z.1 z.2.1 z.2.2
            exact this)
      _ = _ := by
          rw [← integral_map hT.aemeasurable hψc.measurable.aestronglyMeasurable,
            rvs_samg_three hk hl]
  have hΨ : |∫ q, rvsPsi h hp A ((k : ℝ) / ((k : ℝ) + l)) q
      ∂((rvsGamma m).prod ((rvsGamma m).prod (rvsGamma m)))| ≤ 50 * A⁻¹ ^ 2 * Real.exp (50 * B) := by
    have e : ∫ q, rvsPsi h hp A ((k : ℝ) / ((k : ℝ) + l)) q
        ∂((rvsGamma m).prod ((rvsGamma m).prod (rvsGamma m)))
        = ∫ q : RvsV m × RvsV m × RvsV m,
          (rvsVh h A (rvsU ((k : ℝ) / ((k : ℝ) + l)) q.1 q.2.1)
              * rvsVh h A (rvsU ((k : ℝ) / ((k : ℝ) + l)) q.1 q.2.2)
            - 2 * rvsVh h A (rvsU ((k : ℝ) / ((k : ℝ) + l)) q.1 q.2.1) * rvsVh hp A q.1
            + rvsVh hp A q.1 ^ 2)
          ∂((stdGaussian (RvsV m)).prod ((stdGaussian (RvsV m)).prod (stdGaussian (RvsV m)))) :=
      integral_congr_ae (ae_of_all _ fun q => by unfold rvsPsi; ring)
    rw [e]
    exact rvs_gsi_cond h hp hiso hisop hop _ hp0 hp1 hhp B hB A hA
  -- Assemble the three replacement differences
  have hPsplit : ∫ x, @thetaP m k l A h hp x ∂(Measure.pi fun _ : Fin (k + (l + l)) => P)
      = ∫ x, svA A (-rvsM h) h (Finset.univ.map (rvsEmb1 k l)) x
          * svA A (-rvsM h) h (Finset.univ.map (rvsEmb2 k l)) x ∂(Measure.pi fun _ => P)
        - 2 * ∫ x, svA A (-rvsM h) h (Finset.univ.map (rvsEmb1 k l)) x
          * svA A (-rvsM hp) hp (Finset.univ.map (rvsEmb0 k l)) x ∂(Measure.pi fun _ => P)
        + ∫ x, svA A (-rvsM hp) hp (Finset.univ.map (rvsEmb0 k l)) x
          * svA A (-rvsM hp) hp (Finset.univ.map (rvsEmb0 k l)) x ∂(Measure.pi fun _ => P) :=
    quad_split _ (tr_meas_form A (-rvsM h) h (Finset.univ.map (rvsEmb1 k l)))
      (tr_meas_form A (-rvsM h) h (Finset.univ.map (rvsEmb2 k l)))
      (tr_meas_form A (-rvsM hp) hp (Finset.univ.map (rvsEmb0 k l)))
      (by linarith : (0 : ℝ) ≤ 2 * A) (fun x => svA_abs hA _ _ _ x)
      (fun x => svA_abs hA _ _ _ x) (fun x => svA_abs hA _ _ _ x)
  have hWsplit : ∫ x, @thetaW m k l A h hp x ∂(Measure.pi fun _ : Fin (k + (l + l)) => rvsGamma m)
      = ∫ x, swA A (-rvsM h) h (Finset.univ.map (rvsEmb1 k l)) x
          * swA A (-rvsM h) h (Finset.univ.map (rvsEmb2 k l)) x
          ∂(Measure.pi fun _ : Fin (k + (l + l)) => rvsGamma m)
        - 2 * ∫ x, swA A (-rvsM h) h (Finset.univ.map (rvsEmb1 k l)) x
          * swA A (-rvsM hp) hp (Finset.univ.map (rvsEmb0 k l)) x
          ∂(Measure.pi fun _ : Fin (k + (l + l)) => rvsGamma m)
        + ∫ x, swA A (-rvsM hp) hp (Finset.univ.map (rvsEmb0 k l)) x
          * swA A (-rvsM hp) hp (Finset.univ.map (rvsEmb0 k l)) x
          ∂(Measure.pi fun _ : Fin (k + (l + l)) => rvsGamma m) :=
    quad_split _ (tr_meas_quad A (-rvsM h) h (Finset.univ.map (rvsEmb1 k l)))
      (tr_meas_quad A (-rvsM h) h (Finset.univ.map (rvsEmb2 k l)))
      (tr_meas_quad A (-rvsM hp) hp (Finset.univ.map (rvsEmb0 k l)))
      (by linarith : (0 : ℝ) ≤ 2 * A) (fun x => swA_abs hA _ _ _ x)
      (fun x => swA_abs hA _ _ _ x) (fun x => swA_abs hA _ _ _ x)
  have hdiff : |∫ x, @thetaP m k l A h hp x ∂(Measure.pi fun _ : Fin (k + (l + l)) => P)
      - ∫ x, @thetaW m k l A h hp x ∂(Measure.pi fun _ : Fin (k + (l + l)) => rvsGamma m)|
      ≤ 4 * (C0 * RvsSamErr A R L (k + (l + l)) k) := by
    rw [hPsplit, hWsplit]
    obtain ⟨a1, a2⟩ := abs_le.mp hD1
    obtain ⟨b1, b2⟩ := abs_le.mp hD2
    obtain ⟨c1, c2⟩ := abs_le.mp hD3
    rw [abs_le]
    constructor <;> linarith
  have hE := rvsSamErr_nonneg' A R L (k + (l + l)) k hR0
  have hX : 0 ≤ A⁻¹ ^ 2 * Real.exp (50 * B) := by positivity
  have key : |∫ x, @thetaP m k l A h hp x ∂(Measure.pi fun _ : Fin (k + (l + l)) => P)|
      ≤ 50 * A⁻¹ ^ 2 * Real.exp (50 * B) + 4 * (C0 * RvsSamErr A R L (k + (l + l)) k) := by
    have hsplit : ∫ x, @thetaP m k l A h hp x ∂(Measure.pi fun _ : Fin (k + (l + l)) => P)
        = (∫ x, @thetaP m k l A h hp x ∂(Measure.pi fun _ : Fin (k + (l + l)) => P)
            - ∫ x, @thetaW m k l A h hp x ∂(Measure.pi fun _ : Fin (k + (l + l)) => rvsGamma m))
          + ∫ q, rvsPsi h hp A ((k : ℝ) / ((k : ℝ) + l)) q
              ∂((rvsGamma m).prod ((rvsGamma m).prod (rvsGamma m))) := by
      rw [← hTW]
      ring
    calc _ = |(∫ x, @thetaP m k l A h hp x ∂(Measure.pi fun _ : Fin (k + (l + l)) => P)
            - ∫ x, @thetaW m k l A h hp x ∂(Measure.pi fun _ : Fin (k + (l + l)) => rvsGamma m))
          + ∫ q, rvsPsi h hp A ((k : ℝ) / ((k : ℝ) + l)) q
              ∂((rvsGamma m).prod ((rvsGamma m).prod (rvsGamma m)))| := by rw [← hsplit]
      _ ≤ |(∫ x, @thetaP m k l A h hp x ∂(Measure.pi fun _ : Fin (k + (l + l)) => P)
            - ∫ x, @thetaW m k l A h hp x ∂(Measure.pi fun _ : Fin (k + (l + l)) => rvsGamma m))|
          + |∫ q, rvsPsi h hp A ((k : ℝ) / ((k : ℝ) + l)) q
              ∂((rvsGamma m).prod ((rvsGamma m).prod (rvsGamma m)))| := abs_add_le _ _
      _ ≤ 50 * A⁻¹ ^ 2 * Real.exp (50 * B) + 4 * (C0 * RvsSamErr A R L (k + (l + l)) k) := by
        linarith [hdiff, hΨ]
  rw [hLHS]
  have hle := le_abs_self (∫ x, @thetaP m k l A h hp x ∂(Measure.pi fun _ : Fin (k + (l + l)) => P))
  nlinarith [key, hle, mul_le_mul_of_nonneg_right (le_max_left (4 * C0) 50) hE,
    mul_le_mul_of_nonneg_right (le_max_right (4 * C0) 50) hX]

end RieszChaos.ProofsB
