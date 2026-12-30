module

public import RieszChaos.ProofsB.SoftReverse.RvsTraDistA
public import RieszChaos.ProofsB.SoftReverse.RvsTraDistB
public import RieszChaos.ProofsB.SoftReverse.RvsMainB
public import RieszChaos.ProofsB.SoftReverse.RvsKerE
public import RieszChaos.ProofsB.SoftReverse.RvsTraLog

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators

namespace RieszChaos.ProofsB

/-- **Total-variation comparison along a sequence (2).** Under the stated convergence data for
the one-index statistic, the total variation between the `k_j`-marginal of the particle law and
the `k_j`-fold product, minus the image-law functional `∫ max(1 - V, 0)`, tends to zero. -/
theorem rvs_tra_dist
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (hφ1 : ∀ j, 1 ≤ φ j)
    (t : ℕ → ℝ) (k : ℕ → ℕ) (hk1 : ∀ j, 1 ≤ k j) (hk : ∀ j, k j ≤ φ j)
    (S : (N : ℕ) → ℝ → Config N → Config N) (fin : Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ)
    (μ : ℕ → Measure Phase) (hμ : ∀ j, μ j = oneParticleMeasure (fd (φ j) (t j)))
    (hμP : ∀ j, IsProbabilityMeasure (oneParticleMeasure (fd (φ j) (t j))))
    (hP : ∀ j, IsProbabilityMeasure (particleLaw (S (φ j)) fin (t j)))
    (m : ℕ → ℕ) (F : ∀ j, RvsFeat (μ j) (m j))
    (h hp : ∀ j, RvsV (m j) →L[ℝ] RvsV (m j))
    (a : ℕ → ℝ) (H : ∀ j, Phase → Phase → ℝ)
    (hHm : ∀ j, Measurable (fun p : Phase × Phase => H j p.1 p.2))
    (hHb : ∀ j, ∃ C : ℝ, ∀ z w, |H j z w| ≤ C)
    (ρ : ∀ j, Config (φ j) → ℝ) (hρm : ∀ j, Measurable (ρ j)) (hρ0 : ∀ j Z, 0 ≤ ρ j Z)
    (hρ1 : ∀ j, ∫ Z, ρ j Z ∂(productLaw (fd (φ j)) (t j) (φ j)) = 1)
    (hF : ∀ j, particleLaw (S (φ j)) fin (t j)
      = (productLaw (fd (φ j)) (t j) (φ j)).withDensity (fun Z => ENNReal.ofReal (ρ j Z)))
    (hlog : ∀ ε : ℝ, 0 < ε → Tendsto (fun j => (particleLaw (S (φ j)) fin (t j)
      {Z : Config (φ j) | 0 < ρ j Z ∧ ε < |Real.log (ρ j Z) - (-a j - pairKernelAverage (H j) Z)|}).toReal)
      atTop (𝓝 0))
    (hbig : Tendsto (fun j => (particleLaw (S (φ j)) fin (t j)
      {Z : Config (φ j) | (1 / 40 : ℝ) * Real.log (φ j) < Real.log (ρ j Z)}).toReal) atTop (𝓝 0))
    (happ : ∀ j, ∫ Z, (pairKernelAverage (H j) Z
        - rvsForm (h j) Finset.univ (fun i => (F j).e (Z i))) ^ 2
          ∂(productLaw (fd (φ j)) (t j) (φ j)) ≤ ((φ j : ℝ))⁻¹)
    (hM : Tendsto (fun j => rvsM (h j) - a j) atTop (𝓝 0))
    (u w : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 1)) (hw : Tendsto w atTop (𝓝 0))
    (hmean : ∀ j l, φ j = k j + l → ∫ x : Fin (k j + l) → RvsV (m j),
        rvsTruncGA ((φ j : ℝ) ^ (1 / 20 : ℝ)) (-rvsM (h j) - rvsForm (h j) Finset.univ x)
          ∂(Measure.pi fun _ : Fin (k j + l) => (μ j).map (F j).e) = u j)
    (hcond : ∀ j l, φ j = k j + l → ∫ x : Fin (k j + l) → RvsV (m j),
        (condExp (MeasurableSpace.comap
              (fun x : Fin (k j + l) → RvsV (m j) => fun i : Fin (k j) => x (Fin.castAdd l i))
              inferInstance)
            (Measure.pi fun _ : Fin (k j + l) => (μ j).map (F j).e)
            (fun x => rvsTruncGA ((φ j : ℝ) ^ (1 / 20 : ℝ))
              (-rvsM (h j) - rvsForm (h j) Finset.univ x)) x
          - rvsTruncGA ((φ j : ℝ) ^ (1 / 20 : ℝ))
              (-rvsM (hp j) - rvsForm (hp j) Finset.univ (fun i : Fin (k j) => x (Fin.castAdd l i))))
          ^ 2 ∂(Measure.pi fun _ : Fin (k j + l) => (μ j).map (F j).e) = w j) :
    Tendsto (fun j => tvDistPaper (marginalLaw (S (φ j)) fin (t j) (k j) (hk j))
        (productLaw (fd (φ j)) (t j) (k j))
      - ∫ x : Fin (k j) → RvsV (m j),
          max (1 - rvsTruncGA ((φ j : ℝ) ^ (1 / 20 : ℝ))
            (-rvsM (hp j) - rvsForm (hp j) Finset.univ x)) 0
          ∂(Measure.pi fun _ : Fin (k j) => (μ j).map (F j).e)) atTop (𝓝 0) := by
  -- basic facts
  have hμP' : ∀ j, IsProbabilityMeasure (μ j) := fun j => by rw [hμ j]; exact hμP j
  have hG : ∀ j, productLaw (fd (φ j)) (t j) (φ j) = Measure.pi (fun _ : Fin (φ j) => μ j) :=
    fun j => by rw [hμ j]; rfl
  have hGP : ∀ j, IsProbabilityMeasure (productLaw (fd (φ j)) (t j) (φ j)) := fun j => by
    rw [hG j]; haveI := hμP' j; infer_instance
  haveI hGP' : ∀ j, IsProbabilityMeasure (productLaw (fd (φ j)) (t j) (φ j)) := hGP
  have hpos : ∀ j, (0 : ℝ) < φ j := fun j => by
    have := hφ1 j
    exact_mod_cast (show 0 < φ j by omega)
  have hA1 : ∀ j, 1 ≤ (φ j : ℝ) ^ (1 / 20 : ℝ) := fun j =>
    Real.one_le_rpow (by exact_mod_cast hφ1 j) (by norm_num)
  have hAt : Tendsto (fun j => (φ j : ℝ) ^ (1 / 20 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
      (tendsto_natCast_atTop_atTop.comp hφ)
  have hlogA : ∀ j, (1 / 2 : ℝ) * Real.log ((φ j : ℝ) ^ (1 / 20 : ℝ))
      = (1 / 40 : ℝ) * Real.log (φ j) := fun j => by
    rw [Real.log_rpow (hpos j)]; ring
  have e1 : ∀ j, rvsWD (productLaw (fd (φ j)) (t j) (φ j)) (ρ j)
      = particleLaw (S (φ j)) fin (t j) := fun j => (hF j).symm
  have hfin : ∀ j (s : Set (Config (φ j))), particleLaw (S (φ j)) fin (t j) s ≠ ⊤ :=
    fun j s => by haveI := hP j; exact measure_ne_top _ _
  -- ENNReal forms of the given log-scale hypotheses
  have hbigE : Tendsto (fun j => particleLaw (S (φ j)) fin (t j)
      {Z : Config (φ j) | (1 / 40 : ℝ) * Real.log (φ j) < Real.log (ρ j Z)}) atTop (𝓝 0) :=
    rvsTra_enn_of_toReal _ (fun j => hfin j _) hbig
  have hY'E : ∀ ε : ℝ, 0 < ε → Tendsto (fun j => particleLaw (S (φ j)) fin (t j)
      {Z : Config (φ j) | 0 < ρ j Z ∧ ε < |Real.log (ρ j Z) - (-a j - pairKernelAverage (H j) Z)|})
      atTop (𝓝 0) := fun ε hε => rvsTra_enn_of_toReal _ (fun j => hfin j _) (hlog ε hε)
  have hYE : ∀ ε : ℝ, 0 < ε → Tendsto (fun j => particleLaw (S (φ j)) fin (t j)
      {Z : Config (φ j) | 0 < ρ j Z ∧ ε < |Real.log (ρ j Z) - (-rvsM (h j) - pairKernelAverage (H j) Z)|})
      atTop (𝓝 0) := by
    intro ε hε
    have hup := hY'E (ε / 2) (by positivity)
    have hev : ∀ᶠ j in atTop, |rvsM (h j) - a j| < ε / 2 :=
      ((Metric.tendsto_nhds.mp hM) (ε / 2) (by positivity)).mono fun j hj => by
        simpa [Real.dist_eq] using hj
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun j => zero_le) ?_
    filter_upwards [hev] with j hj
    apply measure_mono
    intro Z hZ
    obtain ⟨h0, hZ'⟩ := hZ
    refine ⟨h0, rvsTra_set_sub _ _ _ _ ?_ hZ'⟩
    have e2 : (-a j - pairKernelAverage (H j) Z) - (-rvsM (h j) - pairKernelAverage (H j) Z)
        = rvsM (h j) - a j := by ring
    rw [e2]
    exact hj
  -- the index identities at each `j`
  have hLE : ∀ j, ∃ l : ℕ, φ j = k j + l ∧
      (∫ Z : Fin (φ j) → Phase, rvsTruncGA ((φ j : ℝ) ^ (1 / 20 : ℝ))
          (-rvsM (h j) - rvsForm (h j) Finset.univ (fun i => (F j).e (Z i)))
            ∂(Measure.pi fun _ : Fin (φ j) => μ j)
        = ∫ x : Fin (k j + l) → RvsV (m j), rvsTruncGA ((φ j : ℝ) ^ (1 / 20 : ℝ))
            (-rvsM (h j) - rvsForm (h j) Finset.univ x)
            ∂(Measure.pi fun _ : Fin (k j + l) => (μ j).map (F j).e)) ∧
      (∫ Z : Fin (φ j) → Phase,
          (condExp (MeasurableSpace.comap (rvsRestrict (X := Phase) (hk j)) inferInstance)
              (Measure.pi fun _ : Fin (φ j) => μ j)
              (fun Z => rvsTruncGA ((φ j : ℝ) ^ (1 / 20 : ℝ))
                (-rvsM (h j) - rvsForm (h j) Finset.univ (fun i => (F j).e (Z i)))) Z
            - rvsTruncGA ((φ j : ℝ) ^ (1 / 20 : ℝ))
                (-rvsM (hp j) - rvsForm (hp j) Finset.univ
                  (fun i : Fin (k j) => (F j).e (rvsRestrict (X := Phase) (hk j) Z i)))) ^ 2
            ∂(Measure.pi fun _ : Fin (φ j) => μ j)
        = ∫ x : Fin (k j + l) → RvsV (m j),
          (condExp (MeasurableSpace.comap
                (fun x : Fin (k j + l) → RvsV (m j) => fun i : Fin (k j) => x (Fin.castAdd l i))
                inferInstance)
              (Measure.pi fun _ : Fin (k j + l) => (μ j).map (F j).e)
              (fun x => rvsTruncGA ((φ j : ℝ) ^ (1 / 20 : ℝ))
                (-rvsM (h j) - rvsForm (h j) Finset.univ x)) x
            - rvsTruncGA ((φ j : ℝ) ^ (1 / 20 : ℝ))
                (-rvsM (hp j) - rvsForm (hp j) Finset.univ
                  (fun i : Fin (k j) => x (Fin.castAdd l i)))) ^ 2
          ∂(Measure.pi fun _ : Fin (k j + l) => (μ j).map (F j).e)) ∧
      (∫ Z : Fin (φ j) → Phase, max (1 - rvsTruncGA ((φ j : ℝ) ^ (1 / 20 : ℝ))
          (-rvsM (hp j) - rvsForm (hp j) Finset.univ
            (fun i : Fin (k j) => (F j).e (rvsRestrict (X := Phase) (hk j) Z i)))) 0
          ∂(Measure.pi fun _ : Fin (φ j) => μ j)
        = ∫ x : Fin (k j) → RvsV (m j), max (1 - rvsTruncGA ((φ j : ℝ) ^ (1 / 20 : ℝ))
            (-rvsM (hp j) - rvsForm (hp j) Finset.univ x)) 0
          ∂(Measure.pi fun _ : Fin (k j) => (μ j).map (F j).e)) ∧
      (Measurable (fun Z : Fin (φ j) → Phase => rvsTruncGA ((φ j : ℝ) ^ (1 / 20 : ℝ))
          (-rvsM (hp j) - rvsForm (hp j) Finset.univ
            (fun i : Fin (k j) => (F j).e (rvsRestrict (X := Phase) (hk j) Z i))))
        ∧ (∀ Z : Fin (φ j) → Phase, 0 ≤ rvsTruncGA ((φ j : ℝ) ^ (1 / 20 : ℝ))
            (-rvsM (hp j) - rvsForm (hp j) Finset.univ
              (fun i : Fin (k j) => (F j).e (rvsRestrict (X := Phase) (hk j) Z i))))
        ∧ (∀ Z : Fin (φ j) → Phase, rvsTruncGA ((φ j : ℝ) ^ (1 / 20 : ℝ))
            (-rvsM (hp j) - rvsForm (hp j) Finset.univ
              (fun i : Fin (k j) => (F j).e (rvsRestrict (X := Phase) (hk j) Z i)))
              ≤ 2 * (φ j : ℝ) ^ (1 / 20 : ℝ))) := fun j => by
    haveI := hμP' j
    obtain ⟨l, hl, hI⟩ := rvs_tra_index_le (μ j) (F j).e (F j).meas (hk1 j) (hk j) (hA1 j)
      (h j) (hp j)
    exact ⟨l, hl, hI.1, hI.2.1, hI.2.2.1, hI.2.2.2⟩
  choose l hl hI1 hI2 hI3 hI4 using hLE
  -- measurability/integrability of the two statistics and the L² error
  have hintX : ∀ j, Integrable (fun Z : Config (φ j) =>
      ((-rvsM (h j) - pairKernelAverage (H j) Z)
        - (-rvsM (h j) - rvsForm (h j) Finset.univ (fun i => (F j).e (Z i)))) ^ 2)
      (productLaw (fd (φ j)) (t j) (φ j)) := by
    intro j
    obtain ⟨CH, hCH⟩ := hHb j
    obtain ⟨Ce, -, hCe⟩ := (F j).bdd
    have hi := rvsTra_sq_int (N := φ j) (productLaw (fd (φ j)) (t j) (φ j)) (H j) (hHm j) hCH
      (h j) (F j).e (F j).meas hCe
    exact hi.congr (ae_of_all _ fun Z => by dsimp only; ring)
  have hXY : ∀ j, ∫ Z, ((-rvsM (h j) - pairKernelAverage (H j) Z)
        - (-rvsM (h j) - rvsForm (h j) Finset.univ (fun i => (F j).e (Z i)))) ^ 2
      ∂(productLaw (fd (φ j)) (t j) (φ j)) ≤ ((φ j : ℕ) : ℝ)⁻¹ := fun j => by
    have : ∫ Z, ((-rvsM (h j) - pairKernelAverage (H j) Z)
        - (-rvsM (h j) - rvsForm (h j) Finset.univ (fun i => (F j).e (Z i)))) ^ 2
          ∂(productLaw (fd (φ j)) (t j) (φ j))
        = ∫ Z, (pairKernelAverage (H j) Z
            - rvsForm (h j) Finset.univ (fun i => (F j).e (Z i))) ^ 2
          ∂(productLaw (fd (φ j)) (t j) (φ j)) :=
      integral_congr_ae (ae_of_all _ fun Z => by dsimp only; ring)
    rw [this]
    exact happ j
  have hC : Tendsto (fun j => rvsWD (productLaw (fd (φ j)) (t j) (φ j)) (ρ j)
      {Z : Config (φ j) | (1 / 40 : ℝ) * Real.log (φ j) < Real.log (ρ j Z)}) atTop (𝓝 0) := by
    simp only [e1]; exact hbigE
  have hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun j => rvsWD (productLaw (fd (φ j)) (t j) (φ j)) (ρ j)
      {Z : Config (φ j) | 0 < ρ j Z ∧ ε < |Real.log (ρ j Z)
        - (-rvsM (h j) - pairKernelAverage (H j) Z)|}) atTop (𝓝 0) := fun ε hε => by
    simp only [e1]; exact hYE ε hε
  have hlogX := rvs_tra_log (Ω := fun j => Config (φ j))
    (fun j => productLaw (fd (φ j)) (t j) (φ j)) φ hφ (fun j => ρ j) hρm hρ0 hρ1
    (fun j Z => -rvsM (h j) - pairKernelAverage (H j) Z)
    (fun j Z => -rvsM (h j) - rvsForm (h j) Finset.univ (fun i => (F j).e (Z i)))
    (fun j => measurable_const.sub (rvsTra_pk_meas (H j) (hHm j)))
    (fun j => measurable_const.sub (rvsTra_rf_meas (N := φ j) (h j) (F j).e (F j).meas))
    hintX hXY hC hY
  -- limits of the one-index quantities
  have hbigR : Tendsto (fun j => (rvsWD (productLaw (fd (φ j)) (t j) (φ j)) (ρ j)
      {Z : Config (φ j) | (1 / 2 : ℝ) * Real.log ((φ j : ℝ) ^ (1 / 20 : ℝ))
        < Real.log (ρ j Z)}).toReal) atTop (𝓝 0) :=
    hbig.congr fun j => by rw [e1 j, hlogA j]
  have hWeq : ∀ j, ∫ ω, rvsTruncGA ((φ j : ℝ) ^ (1 / 20 : ℝ))
      (-rvsM (h j) - rvsForm (h j) Finset.univ (fun i => (F j).e (ω i)))
      ∂(productLaw (fd (φ j)) (t j) (φ j)) = u j := fun j => by
    rw [hG j, hI1 j]; exact hmean j (l j) (hl j)
  have hLeq : ∀ j, ∫ ω, (condExp (MeasurableSpace.comap (rvsRestrict (X := Phase) (hk j)) inferInstance)
        (productLaw (fd (φ j)) (t j) (φ j))
        (fun ω => rvsTruncGA ((φ j : ℝ) ^ (1 / 20 : ℝ))
          (-rvsM (h j) - rvsForm (h j) Finset.univ (fun i => (F j).e (ω i)))) ω
      - rvsTruncGA ((φ j : ℝ) ^ (1 / 20 : ℝ))
          (-rvsM (hp j) - rvsForm (hp j) Finset.univ
            (fun i : Fin (k j) => (F j).e (rvsRestrict (X := Phase) (hk j) ω i)))) ^ 2
        ∂(productLaw (fd (φ j)) (t j) (φ j)) = w j := fun j => by
    rw [hG j, hI2 j]; exact hcond j (l j) (hl j)
  have hIV : ∀ j, ∫ ω, max (1 - rvsTruncGA ((φ j : ℝ) ^ (1 / 20 : ℝ))
      (-rvsM (hp j) - rvsForm (hp j) Finset.univ
        (fun i : Fin (k j) => (F j).e (rvsRestrict (X := Phase) (hk j) ω i)))) 0
      ∂(productLaw (fd (φ j)) (t j) (φ j))
      = ∫ x : Fin (k j) → RvsV (m j), max (1 - rvsTruncGA ((φ j : ℝ) ^ (1 / 20 : ℝ))
          (-rvsM (hp j) - rvsForm (hp j) Finset.univ x)) 0
        ∂(Measure.pi fun _ : Fin (k j) => (μ j).map (F j).e) := fun j => by
    rw [hG j]; exact hI3 j
  have hlogXR : ∀ ε : ℝ, 0 < ε → Tendsto (fun j => (rvsWD (productLaw (fd (φ j)) (t j) (φ j)) (ρ j)
      {ω | 0 < ρ j ω ∧ ε < |Real.log (ρ j ω)
        - (-rvsM (h j) - rvsForm (h j) Finset.univ (fun i => (F j).e (ω i)))|}).toReal) atTop (𝓝 0) :=
    fun ε hε => by
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hlogX ε hε)
      rw [ENNReal.toReal_zero] at this
      exact this
  have hmain := rvs_main_tv (Ω := fun j => Config (φ j))
    (fun j => MeasurableSpace.comap (rvsRestrict (X := Phase) (hk j)) inferInstance)
    (G := fun j => productLaw (fd (φ j)) (t j) (φ j))
    (fun j => (rvsRestrict_measurable (X := Phase) (hk j)).comap_le)
    (fun j => ρ j) hρm hρ0 hρ1
    (fun j Z => -rvsM (h j) - rvsForm (h j) Finset.univ (fun i => (F j).e (Z i)))
    (fun j => measurable_const.sub (rvsTra_rf_meas (N := φ j) (h j) (F j).e (F j).meas))
    (fun j => (φ j : ℝ) ^ (1 / 20 : ℝ)) hA1 hAt
    (fun j Z => rvsTruncGA ((φ j : ℝ) ^ (1 / 20 : ℝ))
      (-rvsM (hp j) - rvsForm (hp j) Finset.univ
        (fun i : Fin (k j) => (F j).e (rvsRestrict (X := Phase) (hk j) Z i))))
    (fun j => (hI4 j).1) (fun j Z => (hI4 j).2.1 Z)
    (fun j => ⟨2 * (φ j : ℝ) ^ (1 / 20 : ℝ), fun Z => by
      rw [abs_of_nonneg ((hI4 j).2.1 Z)]; exact (hI4 j).2.2 Z⟩)
    hlogXR hbigR
    (Tendsto.congr (fun j => (hWeq j).symm) hu)
    (Tendsto.congr (fun j => (hLeq j).symm) hw)
  have habs : Tendsto (fun j => |tvDistPaper (marginalLaw (S (φ j)) fin (t j) (k j) (hk j))
        (productLaw (fd (φ j)) (t j) (k j))
      - ∫ x : Fin (k j) → RvsV (m j), max (1 - rvsTruncGA ((φ j : ℝ) ^ (1 / 20 : ℝ))
          (-rvsM (hp j) - rvsForm (hp j) Finset.univ x)) 0
        ∂(Measure.pi fun _ : Fin (k j) => (μ j).map (F j).e)|) atTop (𝓝 0) := by
    refine Tendsto.congr (fun j => ?_) hmain
    rw [rvsTra_tv_trim_eq (S (φ j)) fin (fd (φ j)) (t j) (k j) (hk j) (ρ j) (hρm j) (hρ0 j)
      (hρ1 j) (hF j), hIV j]
  exact squeeze_zero_norm (fun j => (Real.norm_eq_abs _).le) habs

end RieszChaos.ProofsB
