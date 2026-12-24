module
public import RepulsiveChaos.Restart.Shell.Taylor.RowConv
public import RepulsiveChaos.Likelihood.Identity
public import RepulsiveChaos.Likelihood.Outer.RawGradient

/-! The mean force of a bounded odd kernel as a row convolution (ST7 support). -/

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter Topology ContinuousLinearMap

/-- Scalar multiplication as a coefficient map `k ↦ (c ↦ c • k)`. -/
noncomputable def scalarRow : Pos →L[ℝ] ℝ →L[ℝ] Pos :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Pos →L[ℝ] Pos).flip

lemma scalarRow_apply (k : Pos) (c : ℝ) : scalarRow k c = c • k := by
  simp [scalarRow]

lemma scalarRow_bound : ∀ (k : Pos) (v : ℝ), ‖scalarRow k v‖ ≤ ‖k‖ * ‖v‖ := by
  intro k v
  rw [scalarRow_apply, norm_smul, mul_comm]

/-- The force convolution is a row convolution with the scalar coefficient map. -/
theorem forceMean_eq_rowConv {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad)
    (K : Pos → Pos) (x : Pos) :
    forceMean K f s x = rowConv K scalarRow (f s) x := by
  have hT : MeasurePreserving (fun w : Phase => (x - w.1, w.2)) volume volume := by
    rw [Measure.volume_eq_prod Pos Pos]
    exact (volume.measurePreserving_sub_left x).prod (MeasurePreserving.id volume)
  have hemb : MeasurableEmbedding (fun w : Phase => (x - w.1, w.2)) :=
    (Homeomorph.prodCongr (Homeomorph.subLeft x) (Homeomorph.refl Pos)).measurableEmbedding
  unfold forceMean rowConv
  rw [mark_integral_eq_vec hf hs]
  refine (hT.integral_comp hemb (fun z => f s z • K (x - z.1))).symm.trans ?_
  congr 1
  funext w
  simp [rowInt, scalarRow_apply, sub_sub_cancel]

/-- Norm of a second derivative as an iterated derivative. -/
lemma norm_iteratedFDeriv_two_eq {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (f : E → H) (x : E) :
    ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (f := fderiv ℝ f) (x := x)]
  exact (norm_iteratedFDeriv_fderiv (n := 1)).symm

/-- Three levels of differentiation of a row convolution with the scalar coefficient map. -/
theorem rowConv_scalar_C2 (K : Pos → Pos) {M ρ R c : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hK : Continuous K) (hKb : ∀ y, ‖K y‖ ≤ M) (hKs : ∀ y, ρ < ‖y‖ → K y = 0)
    (g : Phase → ℝ) (hg : ContDiff ℝ 2 g)
    (hgb : ∀ z, ‖g z‖ ≤ R * Real.exp (-c * ‖z.2‖))
    (hgd : ∀ z, ‖fderiv ℝ g z‖ ≤ R * Real.exp (-c * ‖z.2‖))
    (hgdd : ∀ z, ‖iteratedFDeriv ℝ 2 g z‖ ≤ R * Real.exp (-c * ‖z.2‖)) :
    ContDiff ℝ 2 (rowConv K scalarRow g) ∧
      ∀ n : ℕ, n ≤ 2 → ∀ x : Pos,
        ‖iteratedFDeriv ℝ n (rowConv K scalarRow g) x‖ ≤
          M * R * (volume.real (Metric.closedBall (0:Pos) ρ) * ∫ y : Pos, Real.exp (-c * ‖y‖)) := by
  have hL1 : ∀ (k : Pos) (D : Pos →L[ℝ] ℝ), ‖rowL scalarRow k D‖ ≤ ‖k‖ * ‖D‖ :=
    rowL_bound scalarRow scalarRow_bound
  have hL2 : ∀ (k : Pos) (E : Pos →L[ℝ] (Pos →L[ℝ] ℝ)),
      ‖rowL (rowL scalarRow) k E‖ ≤ ‖k‖ * ‖E‖ :=
    rowL_bound (rowL scalarRow) hL1
  have hgc : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hgc1 : ContDiff ℝ 1 (fun z => rowQ ℝ (fderiv ℝ g z)) := contDiff_rowQ_fderiv ℝ hg
  have hg1b : ∀ z, ‖rowQ ℝ (fderiv ℝ g z)‖ ≤ R * Real.exp (-c * ‖z.2‖) :=
    fun z => (norm_rowQ_apply_le ℝ _).trans (hgd z)
  have hg1d : ∀ z, ‖fderiv ℝ (fun z => rowQ ℝ (fderiv ℝ g z)) z‖ ≤ R * Real.exp (-c * ‖z.2‖) :=
    fun z => (norm_fderiv_rowQ_le ℝ hg z).trans (hgdd z)
  have hg2c : Continuous (fun z => rowQ (Pos →L[ℝ] ℝ)
      (fderiv ℝ (fun z => rowQ ℝ (fderiv ℝ g z)) z)) :=
    (rowQ (Pos →L[ℝ] ℝ)).continuous.comp (hgc1.continuous_fderiv (by norm_num))
  have hg2b : ∀ z, ‖rowQ (Pos →L[ℝ] ℝ) (fderiv ℝ (fun z => rowQ ℝ (fderiv ℝ g z)) z)‖ ≤
      R * Real.exp (-c * ‖z.2‖) :=
    fun z => (norm_rowQ_apply_le _ _).trans (hg1d z)
  have D0 : ∀ x, HasFDerivAt (rowConv K scalarRow g)
      (rowConv K (rowL scalarRow) (fun z => rowQ ℝ (fderiv ℝ g z)) x) x :=
    fun x => hasFDerivAt_rowConv K scalarRow g hc scalarRow_bound hM hR hK hKb hKs hgc hgb hgd x
  have D1 : ∀ x, HasFDerivAt (rowConv K (rowL scalarRow) (fun z => rowQ ℝ (fderiv ℝ g z)))
      (rowConv K (rowL (rowL scalarRow))
        (fun z => rowQ (Pos →L[ℝ] ℝ) (fderiv ℝ (fun z => rowQ ℝ (fderiv ℝ g z)) z)) x) x :=
    fun x => hasFDerivAt_rowConv K (rowL scalarRow) (fun z => rowQ ℝ (fderiv ℝ g z)) hc hL1
      hM hR hK hKb hKs hgc1 hg1b hg1d x
  have C2 : Continuous (rowConv K (rowL (rowL scalarRow))
      (fun z => rowQ (Pos →L[ℝ] ℝ) (fderiv ℝ (fun z => rowQ ℝ (fderiv ℝ g z)) z))) :=
    continuous_rowConv K (rowL (rowL scalarRow)) _ hc hL2 hM hR hK hKb hKs hg2c hg2b
  have hfd0 : fderiv ℝ (rowConv K scalarRow g) =
      fun x => rowConv K (rowL scalarRow) (fun z => rowQ ℝ (fderiv ℝ g z)) x :=
    funext fun x => (D0 x).fderiv
  have hfd1 : fderiv ℝ (rowConv K (rowL scalarRow) (fun z => rowQ ℝ (fderiv ℝ g z))) =
      fun x => rowConv K (rowL (rowL scalarRow))
        (fun z => rowQ (Pos →L[ℝ] ℝ) (fderiv ℝ (fun z => rowQ ℝ (fderiv ℝ g z)) z)) x :=
    funext fun x => (D1 x).fderiv
  have hC1 : ContDiff ℝ 1 (rowConv K (rowL scalarRow) (fun z => rowQ ℝ (fderiv ℝ g z))) := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x => (D1 x).differentiableAt, ?_⟩
    rw [hfd1]
    exact C2
  have hC2 : ContDiff ℝ 2 (rowConv K scalarRow g) := by
    refine (contDiff_succ_iff_fderiv (n := 1)).2 ⟨fun x => (D0 x).differentiableAt,
      fun h => absurd h (by norm_num), ?_⟩
    rw [hfd0]
    exact hC1
  refine ⟨hC2, fun n hn x => ?_⟩
  have B0 := norm_rowConv_le K scalarRow g hc scalarRow_bound hM hR hKb hKs hgb x
  have B1 := norm_rowConv_le K (rowL scalarRow) (fun z => rowQ ℝ (fderiv ℝ g z)) hc hL1 hM hR
    hKb hKs hg1b x
  have B2 := norm_rowConv_le K (rowL (rowL scalarRow))
    (fun z => rowQ (Pos →L[ℝ] ℝ) (fderiv ℝ (fun z => rowQ ℝ (fderiv ℝ g z)) z)) hc hL2 hM hR
    hKb hKs hg2b x
  interval_cases n
  · rw [norm_iteratedFDeriv_zero]
    exact B0
  · rw [norm_iteratedFDeriv_one, congrFun hfd0 x]
    exact B1
  · rw [norm_iteratedFDeriv_two_eq, hfd0, hfd1]
    exact B2

end RepulsiveChaos
