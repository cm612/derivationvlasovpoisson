module

public import VPFPChaos.Tracking.H1.PowPointwise

/-!
# H1: general-exponent per-time energy estimate

The general-`q` (`q ≥ 3`) version of the one-time bound `perU_bound`: from the
`F_δ` identity and `energy_static` at exponent `q`, for fixed slice data `g, J, Wf, w`
(and time derivative `dw`), the `z`-integrated mollified right-hand side is bounded
by the weighted energy bracket, the quadratic flux term with constant
`q(q-1)/(2σ) + q/2`, and the negative commutator/killing term.
-/

@[expose] public section

open CoulombCutoff MeasureTheory Filter Topology Metric Set Function VPFPChaos.Dynkin
open scoped NNReal ENNReal

namespace VPFPChaos.Tracking.H1

open VPFPChaos.Hierarchy

variable {k : ℕ}

theorem trkH1_perU_bound {k : ℕ} (q : ℕ) (hq : 3 ≤ q) (σ : ℝ) (hσ : 0 < σ) (b : (Fin k → Phase) → Fin k → Pos) {Lb : ℝ≥0}
    (hb : LipschitzWith Lb b) (hbx : ∀ z z' : Fin k → Phase, (∀ i, (z i).1 = (z' i).1) → b z = b z')
    (Wf : (Fin k → Phase) → ℝ) (hWm : Measurable Wf) (hW0 : ∀ z, 0 ≤ Wf z) {CW : ℝ}
    (hWb : ∀ z, Wf z ≤ CW) (δ : ℝ) (hδ : 0 < δ) {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦)
    {Cg : ℝ} (g : (Fin k → Phase) → ℝ) (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
    (hgb : ∀ z, g z ≤ Cg) (hgs : ∀ z, z ∉ 𝒦 → g z = 0)
    (J : Fin k → (Fin k → Phase) → Pos) (hJloc : ∀ i, LocallyIntegrable (J i) volume)
    (w : (Fin k → Phase) → ℝ) (hw : ContDiff ℝ 2 w) (hw0 : ∀ z, 0 < w z)
    (dw : (Fin k → Phase) → ℝ) (hdw : Continuous dw) :
    (∫ z, ((q : ℝ) * mollConv (mollifier (E := Fin k → Phase) δ hδ) g z ^ (q - 1) * Fdel σ b Wf δ hδ g J z * w z
        + mollConv (mollifier (E := Fin k → Phase) δ hδ) g z ^ q * dw z))
      ≤ (∫ z, mollConv (mollifier (E := Fin k → Phase) δ hδ) g z ^ q * w z *
            ((dw z + ∑ i, (inner ℝ (z i).2 (gradient (fun x => w (Function.update z i (x, (z i).2))) (z i).1)
                + inner ℝ (b z i) (gradient (fun v => w (Function.update z i ((z i).1, v))) (z i).2)
                + σ * Laplacian.laplacian (fun v => w (Function.update z i ((z i).1, v))) (z i).2)) / w z
              + ((q : ℝ) / 2) * ∑ i, ‖gradient (fun v => Real.log (w (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2))
        + (((q : ℝ) * ((q : ℝ) - 1) / (2 * σ) + (q : ℝ) / 2)) * ∑ i, (∫ z, mollConv (mollifier (E := Fin k → Phase) δ hδ) g z ^ (q - 2)
            * ‖mollConv (mollifier (E := Fin k → Phase) δ hδ) (J i) z‖ ^ 2 * w z)
        - ∫ z, (q : ℝ) * mollConv (mollifier (E := Fin k → Phase) δ hδ) g z ^ (q - 1) * w z *
            (commK δ hδ (Tfield b) g z + mollConv (mollifier (E := Fin k → Phase) δ hδ) (fun y => Wf y * g y) z) := by
  classical
  set G := mollConv (mollifier (E := Fin k → Phase) δ hδ) g with hGdef
  have hφcs := mollifier_hasCompactSupport (E := Fin k → Phase) δ hδ
  have hφ0c : ContDiff ℝ 0 (mollifier (E := Fin k → Phase) δ hδ) := mollifier_contDiff 0 δ hδ
  have hφ1 : ContDiff ℝ 1 (mollifier (E := Fin k → Phase) δ hδ) := mollifier_contDiff 1 δ hδ
  have hφ2 : ContDiff ℝ 2 (mollifier (E := Fin k → Phase) δ hδ) := mollifier_contDiff 2 δ hδ
  have hKc : IsCompact (Metric.cthickening δ 𝒦) := h𝒦.cthickening
  have hfb : ∀ y, |g y| ≤ Cg := fun y => abs_le.2 ⟨by linarith [hg0 y, hgb y], hgb y⟩
  have hgI : Integrable g volume :=
    integrable_of_bdd_support h𝒦 hgm.aestronglyMeasurable (c := Cg) hfb hgs
  have hGC : ContDiff ℝ 2 G := contDiff_mollConv hφ2 hφcs hgI.locallyIntegrable
  have hGs : HasCompactSupport G := hasCompactSupport_mollConv_real δ hδ h𝒦 hgs
  have hGz : ∀ z, z ∉ Metric.cthickening δ 𝒦 → G z = 0 :=
    fun z hz => mollConv_eq_zero_of_far δ hδ hgs hz
  have hG0 : ∀ z, 0 ≤ G z := fun z => mollConv_nonneg_real δ hδ hg0 z
  have hJC : ∀ i, ContDiff ℝ 1 (mollConv (mollifier (E := Fin k → Phase) δ hδ) (J i)) :=
    fun i => contDiff_mollConv hφ1 hφcs (hJloc i)
  have hbc : Continuous b := hb.continuous
  have hwc : Continuous w := hw.continuous
  have hWgs : ∀ y, y ∉ 𝒦 → Wf y * g y = 0 := fun y hy => by rw [hgs y hy, mul_zero]
  have hWgb : ∀ y, |Wf y * g y| ≤ CW * Cg := fun y => by
    rw [abs_mul, abs_of_nonneg (hW0 y), abs_of_nonneg (hg0 y)]
    exact mul_le_mul (hWb y) (hgb y) (hg0 y) ((hW0 y).trans (hWb y))
  have hWgI : Integrable (fun y => Wf y * g y) volume :=
    integrable_of_bdd_support h𝒦 (hWm.mul hgm).aestronglyMeasurable (c := CW * Cg) (fun y => by
      rw [Real.norm_eq_abs]; exact hWgb y) hWgs
  have hMc : Continuous (fun z => mollConv (mollifier (E := Fin k → Phase) δ hδ) (fun y => Wf y * g y) z) :=
    (contDiff_mollConv hφ0c hφcs hWgI.locallyIntegrable).continuous
  have hcommc := (commK_continuous_cs δ hδ (continuous_Tfield hb) (L := 1 + (Lb : ℝ)) (by positivity)
    (Tfield_lipschitz b hb) h𝒦 hgm hfb hgs).1
  have hcommS := (commK_continuous_cs δ hδ (continuous_Tfield hb) (L := 1 + (Lb : ℝ)) (by positivity)
    (Tfield_lipschitz b hb) h𝒦 hgm hfb hgs).2
  have hcs : ∀ F : (Fin k → Phase) → ℝ, Continuous F → (∀ z, z ∉ Metric.cthickening δ 𝒦 → F z = 0) →
      Integrable F := fun F hF hz => hF.integrable_of_hasCompactSupport (HasCompactSupport.intro hKc hz)
  -- continuity of the static pieces
  have hdivC : Continuous (fun z : Fin k → Phase => ∑ i, ∑ j : Fin 3,
      fderiv ℝ (fun y => inner ℝ (mollConv (mollifier (E := Fin k → Phase) δ hδ) (J i) y)
        (EuclideanSpace.basisFun (Fin 3) ℝ j)) z (Pi.single i (0, EuclideanSpace.basisFun (Fin 3) ℝ j))) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_divTerm (fun i => mollConv (mollifier (E := Fin k → Phase) δ hδ) (J i))
        (fun i => hJC i) i j
  have hSGc : Continuous (fun z : Fin k → Phase => (σ * (∑ i, Laplacian.laplacian (fun v => G (update z i ((z i).1, v))) (z i).2) - (∑ i, (inner ℝ (z i).2 (gradient (fun x => G (update z i (x, (z i).2))) (z i).1) + inner ℝ (b z i) (gradient (fun v => G (update z i ((z i).1, v))) (z i).2))) - (∑ i, ∑ j : Fin 3, fderiv ℝ (fun y => inner ℝ (mollConv (mollifier (E := Fin k → Phase) δ hδ) (J i) y) (EuclideanSpace.basisFun (Fin 3) ℝ j)) z (Pi.single i (0, EuclideanSpace.basisFun (Fin 3) ℝ j))))) :=
    ((continuous_const.mul (continuous_lapSum G hGC)).sub (continuous_innerSum G hGC b hbc)).sub hdivC
  -- the Fdel identity (pointwise)
  have hFdel : ∀ z, Fdel σ b Wf δ hδ g J z = ((σ * (∑ i, Laplacian.laplacian (fun v => G (update z i ((z i).1, v))) (z i).2) - (∑ i, (inner ℝ (z i).2 (gradient (fun x => G (update z i (x, (z i).2))) (z i).1) + inner ℝ (b z i) (gradient (fun v => G (update z i ((z i).1, v))) (z i).2))) - (∑ i, ∑ j : Fin 3, fderiv ℝ (fun y => inner ℝ (mollConv (mollifier (E := Fin k → Phase) δ hδ) (J i) y) (EuclideanSpace.basisFun (Fin 3) ℝ j)) z (Pi.single i (0, EuclideanSpace.basisFun (Fin 3) ℝ j))))) - commK δ hδ (Tfield b) g z
      - mollConv (mollifier (E := Fin k → Phase) δ hδ) (fun y => Wf y * g y) z := by
    intro z
    rw [Fdel_eq σ b hb Wf hWm hW0 hWb δ hδ hgm hfb h𝒦 hgs hJloc z]
  -- integrability of the pieces
  have hIA : Integrable (fun z => (q : ℝ) * G z ^ (q - 1) * w z * ((σ * (∑ i, Laplacian.laplacian (fun v => G (update z i ((z i).1, v))) (z i).2) - (∑ i, (inner ℝ (z i).2 (gradient (fun x => G (update z i (x, (z i).2))) (z i).1) + inner ℝ (b z i) (gradient (fun v => G (update z i ((z i).1, v))) (z i).2))) - (∑ i, ∑ j : Fin 3, fderiv ℝ (fun y => inner ℝ (mollConv (mollifier (E := Fin k → Phase) δ hδ) (J i) y) (EuclideanSpace.basisFun (Fin 3) ℝ j)) z (Pi.single i (0, EuclideanSpace.basisFun (Fin 3) ℝ j)))))) := by
    refine hcs _ ?_ fun z hz => by rw [hGz z hz, zero_pow (by omega : q - 1 ≠ 0)]; ring
    exact ((continuous_const.mul (hGC.continuous.pow (q - 1))).mul hwc).mul hSGc
  have hIB : Integrable (fun z => G z ^ q * dw z) := by
    refine hcs _ ((hGC.continuous.pow q).mul hdw) fun z hz => by rw [hGz z hz, zero_pow (by omega : q ≠ 0)]; ring
  have hIC : Integrable (fun z => (q : ℝ) * G z ^ (q - 1) * w z *
      (commK δ hδ (Tfield b) g z + mollConv (mollifier (E := Fin k → Phase) δ hδ) (fun y => Wf y * g y) z)) := by
    refine hcs _ (((continuous_const.mul (hGC.continuous.pow (q - 1))).mul hwc).mul (hcommc.add hMc))
      fun z hz => by rw [hGz z hz, zero_pow (by omega : q - 1 ≠ 0)]; ring
  have hSw : Continuous (fun z : Fin k → Phase => ∑ i,
      (inner ℝ (z i).2 (gradient (fun x => w (update z i (x, (z i).2))) (z i).1)
        + inner ℝ (b z i) (gradient (fun v => w (update z i ((z i).1, v))) (z i).2)
        + σ * Laplacian.laplacian (fun v => w (update z i ((z i).1, v))) (z i).2)) :=
    continuous_finsetSum _ fun i _ => continuous_sliceTerm w hw b hbc σ i
  have hQw : Continuous (fun z : Fin k → Phase => ∑ i,
      ‖gradient (fun v => Real.log (w (update z i ((z i).1, v)))) (z i).2‖ ^ 2) :=
    continuous_finsetSum _ fun i _ => continuous_logQ w hw hw0 i
  have hSp : Continuous (fun z : Fin k → Phase => (∑ i, (inner ℝ (z i).2 (gradient (fun x => w (update z i (x, (z i).2))) (z i).1)
        + inner ℝ (b z i) (gradient (fun v => w (update z i ((z i).1, v))) (z i).2)))
        + σ * (∑ i, Laplacian.laplacian (fun v => w (update z i ((z i).1, v))) (z i).2)) :=
    (continuous_innerSum w hw b hbc).add (continuous_const.mul (continuous_lapSum w hw))
  have hIT1 : Integrable (fun z => G z ^ q * w z * ((dw z + ∑ i,
      (inner ℝ (z i).2 (gradient (fun x => w (Function.update z i (x, (z i).2))) (z i).1)
        + inner ℝ (b z i) (gradient (fun v => w (Function.update z i ((z i).1, v))) (z i).2)
        + σ * Laplacian.laplacian (fun v => w (Function.update z i ((z i).1, v))) (z i).2)) / w z
      + ((q : ℝ) / 2) * ∑ i, ‖gradient (fun v => Real.log (w (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2)) := by
    refine hcs _ ?_ fun z hz => by rw [hGz z hz, zero_pow (by omega : q ≠ 0)]; ring
    exact ((((hGC.continuous.pow q).mul hwc)).mul
      (((hdw.add hSw).div hwc fun z => (hw0 z).ne').add (continuous_const.mul hQw)))
  have hIR : Integrable (fun z => G z ^ q * w z * ((∑ i,
      (inner ℝ (z i).2 (gradient (fun x => w (update z i (x, (z i).2))) (z i).1)
        + inner ℝ (b z i) (gradient (fun v => w (update z i ((z i).1, v))) (z i).2))
      + σ * (∑ i, Laplacian.laplacian (fun v => w (update z i ((z i).1, v))) (z i).2)) / w z
      + ((q : ℝ) / 2) * ∑ i, ‖gradient (fun v => Real.log (w (update z i ((z i).1, v)))) (z i).2‖ ^ 2)) := by
    refine hcs _ ?_ fun z hz => by rw [hGz z hz, zero_pow (by omega : q ≠ 0)]; ring
    exact (((hGC.continuous.pow q).mul hwc)).mul
      ((hSp.div hwc fun z => (hw0 z).ne').add (continuous_const.mul hQw))
  -- pointwise identities
  have hsplit : ∀ z, (q : ℝ) * G z ^ (q - 1) * Fdel σ b Wf δ hδ g J z * w z + G z ^ q * dw z
      = (q : ℝ) * G z ^ (q - 1) * w z * ((σ * (∑ i, Laplacian.laplacian (fun v => G (update z i ((z i).1, v))) (z i).2) - (∑ i, (inner ℝ (z i).2 (gradient (fun x => G (update z i (x, (z i).2))) (z i).1) + inner ℝ (b z i) (gradient (fun v => G (update z i ((z i).1, v))) (z i).2))) - (∑ i, ∑ j : Fin 3, fderiv ℝ (fun y => inner ℝ (mollConv (mollifier (E := Fin k → Phase) δ hδ) (J i) y) (EuclideanSpace.basisFun (Fin 3) ℝ j)) z (Pi.single i (0, EuclideanSpace.basisFun (Fin 3) ℝ j))))) + G z ^ q * dw z
        - (q : ℝ) * G z ^ (q - 1) * w z * (commK δ hδ (Tfield b) g z + mollConv (mollifier (E := Fin k → Phase) δ hδ) (fun y => Wf y * g y) z) := by
    intro z; rw [hFdel z]; ring
  have hTsplit : ∀ z, G z ^ q * w z * ((dw z + ∑ i,
      (inner ℝ (z i).2 (gradient (fun x => w (Function.update z i (x, (z i).2))) (z i).1)
        + inner ℝ (b z i) (gradient (fun v => w (Function.update z i ((z i).1, v))) (z i).2)
        + σ * Laplacian.laplacian (fun v => w (Function.update z i ((z i).1, v))) (z i).2)) / w z
      + ((q : ℝ) / 2) * ∑ i, ‖gradient (fun v => Real.log (w (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2)
      = G z ^ q * dw z + G z ^ q * w z * ((∑ i,
      (inner ℝ (z i).2 (gradient (fun x => w (update z i (x, (z i).2))) (z i).1)
        + inner ℝ (b z i) (gradient (fun v => w (update z i ((z i).1, v))) (z i).2))
      + σ * (∑ i, Laplacian.laplacian (fun v => w (update z i ((z i).1, v))) (z i).2)) / w z
      + ((q : ℝ) / 2) * ∑ i, ‖gradient (fun v => Real.log (w (update z i ((z i).1, v)))) (z i).2‖ ^ 2) := by
    intro z
    have hwz : w z ≠ 0 := (hw0 z).ne'
    have hsum : ∑ i, (inner ℝ (z i).2 (gradient (fun x => w (update z i (x, (z i).2))) (z i).1)
        + inner ℝ (b z i) (gradient (fun v => w (update z i ((z i).1, v))) (z i).2)
        + σ * Laplacian.laplacian (fun v => w (update z i ((z i).1, v))) (z i).2)
        = (∑ i, (inner ℝ (z i).2 (gradient (fun x => w (update z i (x, (z i).2))) (z i).1)
          + inner ℝ (b z i) (gradient (fun v => w (update z i ((z i).1, v))) (z i).2)))
          + σ * (∑ i, Laplacian.laplacian (fun v => w (update z i ((z i).1, v))) (z i).2) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsum]
    field_simp
    ring
  -- energy_static at p = q
  have hES := energy_static σ hσ q hq b hb hbx G hGC hGs hG0
    (fun i => mollConv (mollifier (E := Fin k → Phase) δ hδ) (J i)) hJC w hw hw0
  -- assemble
  have hHH : ∫ z, ((q : ℝ) * G z ^ (q - 1) * Fdel σ b Wf δ hδ g J z * w z + G z ^ q * dw z)
      = (∫ z, (q : ℝ) * G z ^ (q - 1) * w z * ((σ * (∑ i, Laplacian.laplacian (fun v => G (update z i ((z i).1, v))) (z i).2) - (∑ i, (inner ℝ (z i).2 (gradient (fun x => G (update z i (x, (z i).2))) (z i).1) + inner ℝ (b z i) (gradient (fun v => G (update z i ((z i).1, v))) (z i).2))) - (∑ i, ∑ j : Fin 3, fderiv ℝ (fun y => inner ℝ (mollConv (mollifier (E := Fin k → Phase) δ hδ) (J i) y) (EuclideanSpace.basisFun (Fin 3) ℝ j)) z (Pi.single i (0, EuclideanSpace.basisFun (Fin 3) ℝ j)))))) + (∫ z, G z ^ q * dw z)
        - ∫ z, (q : ℝ) * G z ^ (q - 1) * w z * (commK δ hδ (Tfield b) g z + mollConv (mollifier (E := Fin k → Phase) δ hδ) (fun y => Wf y * g y) z) := by
    have e1 : ∫ z, ((q : ℝ) * G z ^ (q - 1) * w z * ((σ * (∑ i, Laplacian.laplacian (fun v => G (update z i ((z i).1, v))) (z i).2) - (∑ i, (inner ℝ (z i).2 (gradient (fun x => G (update z i (x, (z i).2))) (z i).1) + inner ℝ (b z i) (gradient (fun v => G (update z i ((z i).1, v))) (z i).2))) - (∑ i, ∑ j : Fin 3, fderiv ℝ (fun y => inner ℝ (mollConv (mollifier (E := Fin k → Phase) δ hδ) (J i) y) (EuclideanSpace.basisFun (Fin 3) ℝ j)) z (Pi.single i (0, EuclideanSpace.basisFun (Fin 3) ℝ j))))) + G z ^ q * dw z
        - (q : ℝ) * G z ^ (q - 1) * w z * (commK δ hδ (Tfield b) g z + mollConv (mollifier (E := Fin k → Phase) δ hδ) (fun y => Wf y * g y) z))
        = (∫ z, ((q : ℝ) * G z ^ (q - 1) * w z * ((σ * (∑ i, Laplacian.laplacian (fun v => G (update z i ((z i).1, v))) (z i).2) - (∑ i, (inner ℝ (z i).2 (gradient (fun x => G (update z i (x, (z i).2))) (z i).1) + inner ℝ (b z i) (gradient (fun v => G (update z i ((z i).1, v))) (z i).2))) - (∑ i, ∑ j : Fin 3, fderiv ℝ (fun y => inner ℝ (mollConv (mollifier (E := Fin k → Phase) δ hδ) (J i) y) (EuclideanSpace.basisFun (Fin 3) ℝ j)) z (Pi.single i (0, EuclideanSpace.basisFun (Fin 3) ℝ j))))) + G z ^ q * dw z)) - ∫ z, (q : ℝ) * G z ^ (q - 1) * w z * (commK δ hδ (Tfield b) g z + mollConv (mollifier (E := Fin k → Phase) δ hδ) (fun y => Wf y * g y) z) :=
      integral_sub (hIA.add hIB) hIC
    have e2 : ∫ z, ((q : ℝ) * G z ^ (q - 1) * w z * ((σ * (∑ i, Laplacian.laplacian (fun v => G (update z i ((z i).1, v))) (z i).2) - (∑ i, (inner ℝ (z i).2 (gradient (fun x => G (update z i (x, (z i).2))) (z i).1) + inner ℝ (b z i) (gradient (fun v => G (update z i ((z i).1, v))) (z i).2))) - (∑ i, ∑ j : Fin 3, fderiv ℝ (fun y => inner ℝ (mollConv (mollifier (E := Fin k → Phase) δ hδ) (J i) y) (EuclideanSpace.basisFun (Fin 3) ℝ j)) z (Pi.single i (0, EuclideanSpace.basisFun (Fin 3) ℝ j))))) + G z ^ q * dw z)
        = (∫ z, (q : ℝ) * G z ^ (q - 1) * w z * ((σ * (∑ i, Laplacian.laplacian (fun v => G (update z i ((z i).1, v))) (z i).2) - (∑ i, (inner ℝ (z i).2 (gradient (fun x => G (update z i (x, (z i).2))) (z i).1) + inner ℝ (b z i) (gradient (fun v => G (update z i ((z i).1, v))) (z i).2))) - (∑ i, ∑ j : Fin 3, fderiv ℝ (fun y => inner ℝ (mollConv (mollifier (E := Fin k → Phase) δ hδ) (J i) y) (EuclideanSpace.basisFun (Fin 3) ℝ j)) z (Pi.single i (0, EuclideanSpace.basisFun (Fin 3) ℝ j)))))) + ∫ z, G z ^ q * dw z := integral_add hIA hIB
    rw [integral_congr_ae (ae_of_all _ hsplit), e1, e2]
  have hT : ∫ z, G z ^ q * w z * ((dw z + ∑ i,
      (inner ℝ (z i).2 (gradient (fun x => w (Function.update z i (x, (z i).2))) (z i).1)
        + inner ℝ (b z i) (gradient (fun v => w (Function.update z i ((z i).1, v))) (z i).2)
        + σ * Laplacian.laplacian (fun v => w (Function.update z i ((z i).1, v))) (z i).2)) / w z
      + ((q : ℝ) / 2) * ∑ i, ‖gradient (fun v => Real.log (w (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2)
      = (∫ z, G z ^ q * dw z) + ∫ z, G z ^ q * w z * ((∑ i,
      (inner ℝ (z i).2 (gradient (fun x => w (update z i (x, (z i).2))) (z i).1)
        + inner ℝ (b z i) (gradient (fun v => w (update z i ((z i).1, v))) (z i).2))
      + σ * (∑ i, Laplacian.laplacian (fun v => w (update z i ((z i).1, v))) (z i).2)) / w z
      + ((q : ℝ) / 2) * ∑ i, ‖gradient (fun v => Real.log (w (update z i ((z i).1, v)))) (z i).2‖ ^ 2) := by
    rw [integral_congr_ae (ae_of_all _ hTsplit), integral_add hIB hIR]
  linarith [hES, hHH, hT]

end VPFPChaos.Tracking.H1
