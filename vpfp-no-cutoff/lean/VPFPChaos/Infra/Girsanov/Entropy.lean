module

public import VPFPChaos.Infra.Girsanov.Main

/-!
# Entropy case of the comparison paths: an arbitrary initial law

Blueprint `harness/blueprint/GIRSANOV.md`, group G10 (simpler route, adopted).

* `girsanov_klDiv_gen`: the G9 bound holds for an arbitrary initial law `μ` of the initial data,
  with the driftless reference `(Pr μ W).map (compPathsM I T E id 0)`; the mesh estimate is
  `klDiv_Xmesh_le_gen`, the copy of `klDiv_Xmesh_le` with `μ` in place of the product law.
* `map_Pr_compPathsM_withDensity`: the reference for `μ` is the reference for the product law
  `f = Measure.pi (initialMeasure fIn)` with density `dμ/df` evaluated at the initial state,
  because the evaluation at time `0` (`evalZero`) of the driftless comparison paths is the
  initial configuration.
* `klDiv_le_klDiv_withDensity_add`: abstract chain rule for a density in the reference measure.
* `girsanov_klDiv_entropy`: the main theorem, with the additive entropy term.

Main declarations: `girsanov_klDiv_entropy`.
-/

@[expose] public section

namespace VPFPChaos.Girsanov

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set VPFPChaos.Dynkin
open InformationTheory
open scoped NNReal ENNReal

section density

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Pushing forward a measure with density `k ∘ g` along `g` gives the measure with density `k`
with respect to the pushforward. -/
theorem map_withDensity_comp (A : Measure α) {g : α → β} (hg : Measurable g) {k : β → ℝ≥0∞}
    (hk : Measurable k) :
    (A.withDensity fun x => k (g x)).map g = (A.map g).withDensity k := by
  ext s hs
  rw [Measure.map_apply hg hs, withDensity_apply _ (hg hs), withDensity_apply _ hs,
    Measure.restrict_map hg hs, lintegral_map hk hg]

end density

section abstractKL

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]

/-- **Chain rule for a density in the reference.** Let `e : Ω → Γ` with `R.map e = f` and
`P.map e = μ ≪ f`. Then `KL(P | R) ≤ KL(P | R.withDensity (dμ/df ∘ e)) + KL(μ | f)`. -/
theorem klDiv_le_klDiv_withDensity_add {P R : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure R] {e : Ω → Γ} (he : Measurable e) {f : Measure Γ}
    [IsProbabilityMeasure f] (hRe : R.map e = f) {μ : Measure Γ} (hμ : P.map e = μ)
    (hμf : μ ≪ f) :
    klDiv P R ≤ klDiv P (R.withDensity fun x => μ.rnDeriv f (e x)) + klDiv μ f := by
  have : IsProbabilityMeasure μ := by
    rw [← hμ]; exact (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 inferInstance
  have hρm : Measurable (μ.rnDeriv f) := Measure.measurable_rnDeriv μ f
  have hkm : Measurable fun x => μ.rnDeriv f (e x) := hρm.comp he
  have hρμ : f.withDensity (μ.rnDeriv f) = μ := Measure.withDensity_rnDeriv_eq μ f hμf
  have hQuniv : (R.withDensity fun x => μ.rnDeriv f (e x)) univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h1 : ∫⁻ x, μ.rnDeriv f (e x) ∂R = ∫⁻ y, μ.rnDeriv f y ∂f := by
      rw [← lintegral_map hρm he, hRe]
    have h2 : ∫⁻ y, μ.rnDeriv f y ∂f = μ univ := by
      have := congrArg (fun m : Measure Γ => m univ) hρμ
      simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using this
    rw [h1, h2, measure_univ]
  have hQr : (R.withDensity fun x => μ.rnDeriv f (e x)).real univ = 1 := by
    rw [measureReal_def, hQuniv, ENNReal.toReal_one]
  have : IsProbabilityMeasure (R.withDensity fun x => μ.rnDeriv f (e x)) := ⟨hQuniv⟩
  have hRr : R.real univ = 1 := by rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  have hPr : P.real univ = 1 := by rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  have hμr : μ.real univ = 1 := by rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  have hfr : f.real univ = 1 := by rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  by_cases hPQ : klDiv P (R.withDensity fun x => μ.rnDeriv f (e x)) = ⊤
  · rw [hPQ, top_add]; exact le_top
  by_cases hμK : klDiv μ f = ⊤
  · rw [hμK, add_top]; exact le_top
  obtain ⟨hPQac, hPQint⟩ := klDiv_ne_top_iff.1 hPQ
  obtain ⟨-, hμint⟩ := klDiv_ne_top_iff.1 hμK
  have hQR : (R.withDensity fun x => μ.rnDeriv f (e x)) ≪ R := withDensity_absolutelyContinuous _ _
  have hPR : P ≪ R := hPQac.trans hQR
  have hLmap : Integrable (llr μ f) (P.map e) := by rw [hμ]; exact hμint
  have hLe : Integrable (fun x => llr μ f (e x)) P :=
    (integrable_map_measure hLmap.aestronglyMeasurable he.aemeasurable).1 hLmap
  have h1 : ∀ᵐ x ∂R, P.rnDeriv R x
      = P.rnDeriv (R.withDensity fun x => μ.rnDeriv f (e x)) x
        * (R.withDensity fun x => μ.rnDeriv f (e x)).rnDeriv R x := by
    filter_upwards [Measure.rnDeriv_mul_rnDeriv hPQac] with x hx
    exact hx.symm
  have h2 : ∀ᵐ x ∂R, (R.withDensity fun x => μ.rnDeriv f (e x)).rnDeriv R x
      = μ.rnDeriv f (e x) := by
    filter_upwards [Measure.rnDeriv_withDensity R hkm] with x hx
    exact hx
  have h3 : ∀ᵐ x ∂P, P.rnDeriv R x
      = P.rnDeriv (R.withDensity fun x => μ.rnDeriv f (e x)) x * μ.rnDeriv f (e x) :=
    hPR.ae_le (by filter_upwards [h1, h2] with x hx1 hx2; rw [hx1, hx2])
  have hpos : ∀ᵐ x ∂P, 0 < P.rnDeriv (R.withDensity fun x => μ.rnDeriv f (e x)) x :=
    Measure.rnDeriv_pos hPQac
  have hfin : ∀ᵐ x ∂P, P.rnDeriv (R.withDensity fun x => μ.rnDeriv f (e x)) x < ∞ :=
    hPQac.ae_le (Measure.rnDeriv_lt_top P _)
  have hkpos : ∀ᵐ x ∂P, 0 < μ.rnDeriv f (e x) := by
    refine ae_of_ae_map he.aemeasurable (p := fun y => 0 < μ.rnDeriv f y) ?_
    rw [hμ]; exact Measure.rnDeriv_pos hμf
  have hkfin : ∀ᵐ x ∂P, μ.rnDeriv f (e x) < ∞ := by
    refine ae_of_ae_map he.aemeasurable (p := fun y => μ.rnDeriv f y < ∞) ?_
    rw [hμ]; exact hμf.ae_le (Measure.rnDeriv_lt_top μ f)
  have hPae : ∀ᵐ x ∂P, llr P R x
      = llr P (R.withDensity fun x => μ.rnDeriv f (e x)) x + llr μ f (e x) := by
    filter_upwards [h3, hpos, hfin, hkpos, hkfin] with x hx1 hx2 hx3 hx4 hx5
    have ha : (P.rnDeriv (R.withDensity fun x => μ.rnDeriv f (e x)) x).toReal ≠ 0 :=
      (ENNReal.toReal_pos hx2.ne' hx3.ne).ne'
    have hb : (μ.rnDeriv f (e x)).toReal ≠ 0 := (ENNReal.toReal_pos hx4.ne' hx5.ne).ne'
    show Real.log (P.rnDeriv R x).toReal = Real.log _ + Real.log (μ.rnDeriv f (e x)).toReal
    rw [hx1, ENNReal.toReal_mul, Real.log_mul ha hb]
  have hLR : Integrable (llr P R) P := by
    refine Integrable.congr (hPQint.add hLe) ?_
    filter_upwards [hPae] with x hx using hx.symm
  have hint : ∫ x, llr P R x ∂P
      = ∫ x, llr P (R.withDensity fun x => μ.rnDeriv f (e x)) x ∂P
        + ∫ x, llr μ f (e x) ∂P := by
    rw [integral_congr_ae hPae, integral_add hPQint hLe]
  have hL_map : ∫ x, llr μ f (e x) ∂P = ∫ y, llr μ f y ∂μ := by
    have := integral_map he.aemeasurable hLmap.aestronglyMeasurable
    rw [hμ] at this
    exact this.symm
  rw [klDiv_of_ac_of_integrable hPR hLR, klDiv_of_ac_of_integrable hPQac hPQint,
    klDiv_of_ac_of_integrable hμf hμint, hint, hL_map, hRr, hQr, hPr, hμr, hfr]
  refine (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le

end abstractKL

section entropy

variable {U : Type*} [MeasurableSpace U] {N : ℕ} {ν : Measure U} [IsProbabilityMeasure ν]
  {W : Measure C(ℝ≥0, Pos)}

/-- The time `0` as a point of the interval `[0, T]`. -/
def zeroPt (T : ℝ≥0) : Set.Icc (0 : ℝ) (T : ℝ) := ⟨0, Set.left_mem_Icc.2 (NNReal.coe_nonneg T)⟩

/-- The initial configuration of a family of comparison paths: evaluation at time `0`. -/
noncomputable def evalZero (T : ℝ≥0) {N : ℕ} (X : Fin N → C(Set.Icc (0 : ℝ) (T : ℝ), Phase)) :
    Config N :=
  fun i => X i (zeroPt T)

/-- Evaluation at time `0` is measurable. -/
theorem measurable_evalZero (T : ℝ≥0) (N : ℕ) : Measurable (evalZero (N := N) T) :=
  measurable_pi_iff.2 fun i =>
    (ContinuousMap.measurable_eval (zeroPt T)).comp (measurable_pi_apply i)

/-- A one-particle path with noise vanishing at `0` starts at its initial state. -/
theorem onePath_zeroPt (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) (z : Phase) {w : C(ℝ≥0, Pos)} (hw0 : w 0 = 0) :
    onePath I T E z w (zeroPt T) = z := by
  obtain ⟨γ', hγ'sol, -⟩ := onePath_exists_unique hF hw0 z
  have hγ'eq := (isOneParticleSol_iff hF hw0 z γ').1 hγ'sol
  rw [onePath_apply_eq hF hw0 hγ'eq.1 hγ'eq.2 (zeroPt T)]
  exact hγ'eq.2

/-- The evaluation at time `0` of the comparison paths is the initial data. -/
theorem evalZero_compPathsM (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) (z0 : U → Config N)
    (δ : ℝ≥0 → Samp U N → Fin N → Pos) (p : Samp U N) :
    evalZero T (compPathsM I T E z0 δ p) = z0 p.1 := by
  funext i
  exact onePath_zeroPt I hF (z0 p.1 i) (shiftZero_zero _)

/-- The driftless comparison paths are measurable. -/
theorem measurable_compPathsM_zero (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos}
    {ℓ : ℝ → ℝ} (hF : OneField (T : ℝ) E ℓ) :
    Measurable (compPathsM I T E (id : Config N → Config N) (fun _ _ _ => (0 : Pos))) :=
  measurable_compPathsM I hF id measurable_id (Cδ := 0) measurable_const (fun _ _ _ => by simp)

/-- The image of the driftless reference under the first coordinate. -/
theorem map_fst_Pr (hW : IsWienerMeasure W) (ν' : Measure U) [IsProbabilityMeasure ν'] :
    (Pr (N := N) ν' W).map Prod.fst = ν' := by
  haveI := hW.isProbabilityMeasure
  rw [Pr, Measure.map_fst_prod, measure_univ, one_smul]

/-- **G10a. The G9 mesh estimate for an arbitrary initial law `μ`.** Same as `klDiv_Xmesh_le`,
with the reference started from `μ` instead of the product law. -/
theorem klDiv_Xmesh_le_gen (hW : IsWienerMeasure W) (I : Interaction) {T : ℝ≥0} (hT : T ≠ 0)
    {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ} (hF : OneField (T : ℝ) E ℓ) (z0 : U → Config N)
    (hz0 : Measurable z0) {μ : Measure (Config N)} [IsProbabilityMeasure μ]
    (hz0law : ν.map z0 = μ)
    (δ : ℝ≥0 → Samp U N → Fin N → Pos) (hδP : IsProg δ)
    (hδ : Measurable fun q : ℝ≥0 × Samp U N => δ q.1 q.2) {Cδ : ℝ}
    (hb : ∀ u p i, ‖δ u p i‖ ≤ Cδ) {n : ℕ} (hn : 0 < n) :
    klDiv ((Pr (N := N) ν W).map (Xmesh I T E z0 δ n))
        ((Pr (N := N) μ W).map (Xref I T E n))
      ≤ ENNReal.ofReal (meshEnergy ν W T δ n) := by
  haveI := hW.isProbabilityMeasure
  have hbA : ∀ m p i, ‖avgDrift δ T n m p i‖ ≤ Cδ := fun m p i =>
    norm_winAvg_le (fun v => hb v.toNNReal p i) T hn m
  have hG7 := klDiv_meshPaths_le (ν := ν) I hF hW hT z0 hz0 hn (avgDrift δ T n)
    (fun m => measurable_avgDrift hδP T n m) hbA
  have hRef : (Pr (N := N) μ W).map (Xref I T E n)
      = (ν.prod (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin N => gaussPos (T / n))).map
          (meshPaths I T E n z0) := by
    unfold Xref
    rw [show (fun p : Samp (Config N) N => meshPaths I T E n id
          (meshVec T n (fun _ _ _ => (0 : Pos)) p))
        = (meshPaths I T E n id ∘ meshVec T n (fun _ _ _ => (0 : Pos))) from rfl,
      ← Measure.map_map (measurable_meshPaths I hF n id measurable_id)
        (measurable_meshVec T n _ fun _ => measurable_const),
      map_meshVec_zero hW hT hn, ← hz0law]
    exact map_prod_meshPaths I hF z0 hz0 n _
  rw [hRef]
  refine hG7.trans_eq (congrArg ENNReal.ofReal ?_)
  unfold meshEnergy
  rw [integral_energy_sum hW hδP hb hn, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- **G10b. The G9 bound for an arbitrary initial law `μ`.** The law of the comparison paths
relative to the driftless reference started from `μ` has entropy at most `driftEnergy / 2`. -/
theorem girsanov_klDiv_gen (hW : IsWienerMeasure W) (I : Interaction) {T : ℝ≥0} (hT : T ≠ 0)
    {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ} (hF : OneField (T : ℝ) E ℓ) (z0 : U → Config N)
    (hz0 : Measurable z0) {μ : Measure (Config N)} [IsProbabilityMeasure μ]
    (hz0law : ν.map z0 = μ)
    (δ : ℝ≥0 → Samp U N → Fin N → Pos) (hδP : IsProg δ)
    (hδ : Measurable fun q : ℝ≥0 × Samp U N => δ q.1 q.2) {Cδ : ℝ}
    (hb : ∀ u p i, ‖δ u p i‖ ≤ Cδ) :
    klDiv ((Pr (N := N) ν W).map (compPaths I T E z0 δ))
        ((Pr (N := N) μ W).map (compPathsM I T E id (fun _ _ _ => (0 : Pos))))
      ≤ ENNReal.ofReal (driftEnergy ν W T δ / 2) := by
  haveI := hW.isProbabilityMeasure
  haveI : IsProbabilityMeasure (Pr (N := N) μ W) := inferInstance
  set δ0 : ℝ≥0 → Samp (Config N) N → Fin N → Pos := fun _ _ _ => (0 : Pos) with hδ0def
  have hδ0P : IsProg δ0 := fun _ => measurable_const
  have hδ0m : Measurable fun q : ℝ≥0 × Samp (Config N) N => δ0 q.1 q.2 := measurable_const
  have hb0 : ∀ (u : ℝ≥0) (p : Samp (Config N) N) (i : Fin N), ‖δ0 u p i‖ ≤ (0 : ℝ) :=
    fun u p i => by simp [δ0]
  have hav : ∀ n : ℕ, avgDrift δ0 T n = fun _ _ _ => (0 : Pos) := fun n => by
    funext m p j
    simp [avgDrift, winAvg, δ0]
  have hconv' : TendstoInMeasure (Pr (N := N) μ W)
      (fun k => Xref I T E (k + 1)) atTop (compPathsM I T E id δ0) := by
    have h2 := tendstoInMeasure_meshPaths (U := Config N)
      (ν := μ) I hF hW hT id measurable_id hδ0P hδ0m hb0
    have hfun : (fun n (p : Samp (Config N) N) =>
        meshPaths I T E n id (meshVec T n (avgDrift δ0 T n) p))
        = fun n p => Xref I T E n p := by
      funext n p
      simp only [Xref, hav]
    rw [hfun] at h2
    exact fun ε hε => (h2 ε hε).comp (tendsto_add_atTop_nat 1)
  have hconv : TendstoInMeasure (Pr (N := N) ν W) (fun k => Xmesh I T E z0 δ (k + 1)) atTop
      (compPathsM I T E z0 δ) :=
    fun ε hε => ((tendstoInMeasure_meshPaths I hF hW hT z0 hz0 hδP hδ hb) ε hε).comp
      (tendsto_add_atTop_nat 1)
  have hc : Tendsto (fun k => meshEnergy ν W T δ (k + 1)) atTop
      (𝓝 (driftEnergy ν W T δ / 2)) :=
    (meshEnergy_tendsto hW hT hδP hδ hb).comp (tendsto_add_atTop_nat 1)
  have hP := VPFPChaos.klDiv_law_le_of_tendstoInMeasure_pair
    (fun k => measurable_Xmesh I hF z0 hz0 hδP (k + 1))
    (measurable_compPathsM I hF z0 hz0 hδ hb)
    (fun k => measurable_Xref I hF (k + 1))
    (measurable_compPathsM I hF id measurable_id hδ0m hb0)
    hconv hconv' hc
    (fun k => klDiv_Xmesh_le_gen hW I hT hF z0 hz0 hz0law δ hδP hδ hb (Nat.succ_pos k))
  rw [Measure.map_congr (compPaths_ae_eq hW I T E z0 hδ hb)]
  exact hP

/-- **G10c. The reference density.** For `μ ≪ f = Measure.pi (initialMeasure fIn)`, the driftless
reference law of `μ` is the reference law of `f` with density `dμ/df ∘ evalZero`. -/
theorem map_Pr_compPathsM_withDensity (hW : IsWienerMeasure W) (I : Interaction) {fIn : Phase → ℝ}
    [IsProbabilityMeasure (initialMeasure fIn)] {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) {μ : Measure (Config N)} [IsProbabilityMeasure μ]
    (hμ : μ ≪ Measure.pi fun _ : Fin N => initialMeasure fIn) :
    (Pr (N := N) μ W).map (compPathsM I T E id (fun _ _ _ => (0 : Pos)))
      = ((Pr (N := N) (Measure.pi fun _ : Fin N => initialMeasure fIn) W).map
          (compPathsM I T E id (fun _ _ _ => (0 : Pos)))).withDensity
        (fun X => μ.rnDeriv (Measure.pi fun _ : Fin N => initialMeasure fIn)
          (evalZero (N := N) T X)) := by
  haveI := hW.isProbabilityMeasure
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : Config N → ℝ≥0∞,
      ρ = μ.rnDeriv (Measure.pi fun _ : Fin N => initialMeasure fIn) := ⟨_, rfl⟩
  have hρm : Measurable ρ := by rw [hρdef]; exact Measure.measurable_rnDeriv _ _
  have hρμ : (Measure.pi fun _ : Fin N => initialMeasure fIn).withDensity ρ = μ := by
    rw [hρdef]; exact Measure.withDensity_rnDeriv_eq μ _ hμ
  have hPr : Pr (N := N) μ W
      = (Pr (N := N) (Measure.pi fun _ : Fin N => initialMeasure fIn) W).withDensity
        (fun z => ρ z.1) := by
    rw [← hρμ]
    unfold Pr
    rw [prod_withDensity_left hρm]
  have hdens : (fun z : Samp (Config N) N => ρ z.1)
      = fun z => (fun X => ρ (evalZero (N := N) T X))
          (compPathsM I T E id (fun _ _ _ => (0 : Pos)) z) := by
    funext z
    show ρ z.1 = ρ (evalZero (N := N) T (compPathsM I T E id (fun _ _ _ => (0 : Pos)) z))
    rw [evalZero_compPathsM I hF id (fun _ _ _ => (0 : Pos)) z]
    rfl
  have hk : Measurable fun X : Fin N → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) =>
      ρ (evalZero (N := N) T X) := hρm.comp (measurable_evalZero T N)
  rw [← hρdef, hPr, hdens]
  exact map_withDensity_comp _ (measurable_compPathsM_zero I hF) hk

/-- **G10. Entropy case.** For an arbitrary initial law `μ` of the initial data with finite
relative entropy with respect to the product of the one-particle initial laws, the law of the
comparison paths has entropy at most `KL(μ | f^N) + driftEnergy / 2` with respect to the
product law of the one-particle laws.

Deviation from the blueprint: the hypothesis `hT : T ≠ 0` is added, as in `girsanov_klDiv`. -/
theorem girsanov_klDiv_entropy (hW : IsWienerMeasure W) (I : Interaction) {fIn : Phase → ℝ}
    [IsProbabilityMeasure (initialMeasure fIn)] {T : ℝ≥0} (hT : T ≠ 0) {E : ℝ → Pos → Pos}
    {ℓ : ℝ → ℝ} (hF : OneField T E ℓ) (z0 : U → Config N) (hz0 : Measurable z0)
    (μ : Measure (Config N)) [IsProbabilityMeasure μ] (hz0law : ν.map z0 = μ)
    (hent : klDiv μ (Measure.pi fun _ : Fin N => initialMeasure fIn) ≠ ⊤)
    (δ : ℝ≥0 → Samp U N → Fin N → Pos) (hδ : IsProg δ)
    (hmeas : Measurable fun q : ℝ≥0 × Samp U N => δ q.1 q.2) {Cδ : ℝ}
    (hb : ∀ u p i, ‖δ u p i‖ ≤ Cδ) :
    klDiv ((Pr ν W).map (compPaths I T E z0 δ))
        (Measure.pi fun _ : Fin N => onePathLaw I T fIn E W)
      ≤ ENNReal.ofReal ((klDiv μ (Measure.pi fun _ : Fin N => initialMeasure fIn)).toReal
          + driftEnergy ν W T δ / 2) := by
  haveI := hW.isProbabilityMeasure
  have hF' : OneField (T : ℝ) E ℓ := hF
  have hμf : μ ≪ Measure.pi fun _ : Fin N => initialMeasure fIn := (klDiv_ne_top_iff.1 hent).1
  have hcomp : (Pr (N := N) ν W).map (compPaths I T E z0 δ)
      = (Pr (N := N) ν W).map (compPathsM I T E z0 δ) :=
    Measure.map_congr (compPaths_ae_eq hW I T E z0 hmeas hb)
  have hgP : Measurable (compPathsM I T E z0 δ) := measurable_compPathsM I hF' z0 hz0 hmeas hb
  have hgR : Measurable (compPathsM I T E id (fun _ _ _ => (0 : Pos))) :=
    measurable_compPathsM_zero (N := N) I hF'
  have hPe : ((Pr (N := N) ν W).map (compPaths I T E z0 δ)).map (evalZero (N := N) T) = μ := by
    rw [hcomp, Measure.map_map (measurable_evalZero T N) hgP]
    have hfun : evalZero (N := N) T ∘ compPathsM I T E z0 δ = fun p => z0 p.1 :=
      funext fun p => evalZero_compPathsM I hF' z0 δ p
    rw [hfun, ← hz0law, show (fun p : Samp U N => z0 p.1) = z0 ∘ Prod.fst from rfl,
      ← Measure.map_map hz0 measurable_fst, map_fst_Pr hW ν]
  have hRe : ((Pr (N := N) (Measure.pi fun _ : Fin N => initialMeasure fIn) W).map
      (compPathsM I T E id (fun _ _ _ => (0 : Pos)))).map (evalZero (N := N) T)
      = Measure.pi fun _ : Fin N => initialMeasure fIn := by
    rw [Measure.map_map (measurable_evalZero T N) hgR]
    have hfun : evalZero (N := N) T ∘ compPathsM I T E id (fun _ _ _ => (0 : Pos))
        = Prod.fst :=
      funext fun p => evalZero_compPathsM I hF' id (fun _ _ _ => (0 : Pos)) p
    rw [hfun, map_fst_Pr hW _]
  have hAbs := klDiv_le_klDiv_withDensity_add (P := (Pr (N := N) ν W).map (compPaths I T E z0 δ))
    (R := (Pr (N := N) (Measure.pi fun _ : Fin N => initialMeasure fIn) W).map
      (compPathsM I T E id (fun _ _ _ => (0 : Pos))))
    (measurable_evalZero T N) hRe hPe hμf
  have hdens := map_Pr_compPathsM_withDensity hW I hF' hμf
  have hi := girsanov_klDiv_gen hW I hT hF' z0 hz0 hz0law δ hδ hmeas hb
  have hnn : 0 ≤ driftEnergy ν W T δ / 2 := by
    have : 0 ≤ driftEnergy ν W T δ := by
      unfold driftEnergy
      exact integral_nonneg fun p => intervalIntegral.integral_nonneg (NNReal.coe_nonneg T)
        fun u _ => Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  rw [← map_compPathsM_zero I hF' hW (fIn := fIn)]
  refine le_trans hAbs ?_
  rw [← hdens]
  refine le_trans (add_le_add hi le_rfl) ?_
  conv_lhs => rw [← ENNReal.ofReal_toReal hent]
  rw [← ENNReal.ofReal_add hnn ENNReal.toReal_nonneg]
  exact le_of_eq (congrArg ENNReal.ofReal (add_comm _ _))

end entropy

end VPFPChaos.Girsanov
