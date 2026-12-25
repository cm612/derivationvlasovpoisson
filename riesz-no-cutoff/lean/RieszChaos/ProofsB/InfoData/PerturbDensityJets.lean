module

public import RieszChaos.ProofsB.InfoData.PerturbWeightedTransport
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Parametric integrals (V0)

Differentiation under the integral sign of every order, for integrals over the velocity variable
`v ∈ Pos` with the dominated-derivative hypotheses of the plan (wrapping Mathlib's
`hasFTaylorSeriesUpToOn_integral_of_le_bound`).
-/

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ContDiff

/-- On an open set, the Taylor series `ftaylorSeriesWithin` is the family of iterated derivatives. -/
theorem ftaylor_eq_iteratedFDeriv {P G : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set P} (hU : IsOpen U) (f : P → G) {x : P}
    (hx : x ∈ U) (i : ℕ) :
    ftaylorSeriesWithin ℝ f U x i = iteratedFDeriv ℝ i f x :=
  iteratedFDerivWithin_of_isOpen i hU hx

/-- (V0) Parametric integral over `v ∈ Pos` by dominated differentiation of every order, wrapping
Mathlib's `hasFTaylorSeriesUpToOn_integral_of_le_bound` (Analysis/Calculus/ParametricIntegral.lean):
take the Taylor series `p x a i = iteratedFDeriv ℝ i (F · a) x` (`ContDiffOn.ftaylorSeries`-style, on the open set `U`,
`iteratedFDerivWithin_of_isOpen`), get `HasFTaylorSeriesUpToOn n (∫ F · v) (∫ p · v) U`, hence `ContDiffOn`
(`HasFTaylorSeriesUpToOn.contDiffOn`) and the formula for `iteratedFDeriv` (uniqueness of the series on an open set).
Used for `ρ(t,x) = ∫ f(t,x,v) dv` (`P = ℝ × Pos` or `Pos`) and for the convolution in stream J
(`P = ℝ × Pos`, integrand `ρ(t, x - y) K(y)`: only a.e. `y` is needed, `y ≠ 0`).  [~80 lines] -/
theorem contDiffOn_integral_of_dom {P G : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {U : Set P}
    (hU : IsOpen U) {n : ℕ} {F : P → Pos → G}
    (hF : ∀ᵐ v : Pos ∂(volume : Measure Pos), ContDiffOn ℝ n (fun p => F p v) U)
    (hmeas : ∀ j ≤ n, ∀ p ∈ U, AEStronglyMeasurable
      (fun v : Pos => iteratedFDeriv ℝ j (fun q => F q v) p) volume)
    (hbd : ∀ j ≤ n, ∃ g : Pos → ℝ, Integrable g volume ∧
      ∀ᵐ v : Pos ∂(volume : Measure Pos), ∀ p ∈ U, ‖iteratedFDeriv ℝ j (fun q => F q v) p‖ ≤ g v) :
    ContDiffOn ℝ n (fun p => ∫ v : Pos, F p v) U ∧
      ∀ j ≤ n, ∀ p ∈ U, iteratedFDeriv ℝ j (fun p => ∫ v : Pos, F p v) p =
        ∫ v : Pos, iteratedFDeriv ℝ j (fun q => F q v) p := by
  choose! g hgi hgb using hbd
  have hall : ∀ᵐ v : Pos ∂(volume : Measure Pos), ∀ i, i ≤ n → ∀ x ∈ U,
      ‖ftaylorSeriesWithin ℝ (fun q => F q v) U x i‖ ≤ g i v := by
    rw [ae_all_iff]
    intro i
    by_cases hi : i ≤ n
    · filter_upwards [hgb i hi] with v hv
      intro _ x hx
      rw [ftaylor_eq_iteratedFDeriv hU _ hx i]
      exact hv x hx
    · exact ae_of_all _ fun v h => absurd h hi
  have hT : HasFTaylorSeriesUpToOn (n : ℕ∞ω) (fun p => ∫ v : Pos, F p v)
      (fun p i => ∫ v : Pos, ftaylorSeriesWithin ℝ (fun q => F q v) U p i ∂volume) U := by
    apply hasFTaylorSeriesUpToOn_integral_of_le_bound (bound := g) hU
    · intro x hx i hi
      have hi' : i ≤ n := by exact_mod_cast hi
      refine (hmeas i hi' x hx).congr (ae_of_all _ fun v => ?_)
      exact (ftaylor_eq_iteratedFDeriv hU _ hx i).symm
    · filter_upwards [hall] with v hv using fun x hx i hi => hv i (by exact_mod_cast hi) x hx
    · intro i hi
      exact hgi i (by exact_mod_cast hi)
    · filter_upwards [hF] with v hv using hv.ftaylorSeriesWithin hU.uniqueDiffOn
  refine ⟨hT.contDiffOn, fun j hj p hp => ?_⟩
  have h1 := hT.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := j) (by exact_mod_cast hj)
    hU.uniqueDiffOn hp
  have e1 := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := fun p => ∫ v : Pos, F p v) j hU hp
  rw [← e1, ← h1]
  exact integral_congr_ae (ae_of_all _ fun v => ftaylor_eq_iteratedFDeriv hU _ hp j)

theorem partial_eq {F : Phase → ℝ} {n : ℕ} (hF : ContDiff ℝ n F) {j : ℕ} (hj : j ≤ n)
    (v p : Pos) :
    iteratedFDeriv ℝ j (fun q => F (q, v)) p =
      (iteratedFDeriv ℝ j F (p, v)).compContinuousLinearMap
        (fun _ : Fin j => (ContinuousLinearMap.inl ℝ Pos Pos : Pos →L[ℝ] Phase)) := by
  have hcomp : (fun q : Pos => F (q, v)) =
      (fun z : Phase => F ((0, v) + z)) ∘ (ContinuousLinearMap.inl ℝ Pos Pos : Pos →L[ℝ] Phase) := by
    funext q
    simp
  have hF' : ContDiff ℝ n (fun z : Phase => F ((0, v) + z)) :=
    hF.comp (contDiff_const.add contDiff_id)
  rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_right _ hF' p (by exact_mod_cast hj),
    iteratedFDeriv_comp_add_left]
  have hpt : (0, v) + (ContinuousLinearMap.inl ℝ Pos Pos : Pos →L[ℝ] Phase) p = ((p, v) : Phase) := by
    simp
  rw [hpt]

/-- Helper: the partial derivative is bounded by the full one. -/
theorem partial_norm_le {F : Phase → ℝ} {n : ℕ} (hF : ContDiff ℝ n F) {j : ℕ} (hj : j ≤ n)
    (v p : Pos) :
    ‖iteratedFDeriv ℝ j (fun q => F (q, v)) p‖ ≤ ‖iteratedFDeriv ℝ j F (p, v)‖ := by
  rw [partial_eq hF hj v p]
  have hinl : ‖(ContinuousLinearMap.inl ℝ Pos Pos : Pos →L[ℝ] Phase)‖ ≤ 1 :=
    ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∏ _i : Fin j, ‖(ContinuousLinearMap.inl ℝ Pos Pos : Pos →L[ℝ] Phase)‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hinl
  calc _ ≤ ‖iteratedFDeriv ℝ j F (p, v)‖ * 1 := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = _ := mul_one _


/-- Separable majorant for the manuscript's weight <z>^10. -/
noncomputable def w1PosWeight (x : Pos) : ℝ := ((1+‖x‖)^4)⁻¹

theorem w1_pos_weight_integrable : Integrable w1PosWeight := by
  have ht : Integrable (fun x : Pos=>(1+‖x‖)^(-(4:ℝ))) := by
    apply integrable_one_add_norm
    rw [finrank_euclideanSpace_fin]
    norm_num
  convert ht using 1
  funext x
  unfold w1PosWeight
  rw [Real.rpow_neg (by positivity),show (4:ℝ)=(4:ℕ) from rfl,Real.rpow_natCast]

theorem w1_pos_weight_nonneg (x : Pos) : 0 ≤ w1PosWeight x := by
  unfold w1PosWeight; positivity

theorem w1_pos_weight_le_one (x : Pos) : w1PosWeight x≤1 := by
  unfold w1PosWeight
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg x]) (n:=4))

theorem w1_phase_weight_product (x v : Pos) :
    (japaneseBracket ((x,v):Phase)^10)⁻¹ ≤ 256*w1PosWeight x*w1PosWeight v := by
  let J := japaneseBracket ((x,v):Phase)
  have hJ : 1 ≤ J := (le_max_left _ _).trans (w1_jb_norm_comparison ((x,v):Phase)).1
  have hJp : 0 < J := zero_lt_one.trans_le hJ
  have hc := w1_jb_component_le ((x,v):Phase)
  have hx : 1+‖x‖ ≤ 2*J := by linarith [hc.1]
  have hv : 1+‖v‖ ≤ 2*J := by linarith [hc.2]
  have hprod : (1+‖x‖)^4*(1+‖v‖)^4 ≤ 256*J^10 := by
    calc
      _ ≤ (2*J)^4*(2*J)^4 := mul_le_mul
        (pow_le_pow_left₀ (by positivity) hx _) (pow_le_pow_left₀ (by positivity) hv _)
        (by positivity) (by positivity)
      _ = 256*J^8 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ (by omega)) (by norm_num)
  change (J^10)⁻¹ ≤ 256*((1+‖x‖)^4)⁻¹*((1+‖v‖)^4)⁻¹
  rw [←div_eq_mul_inv,←div_eq_mul_inv,div_div]
  rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  simpa using hprod

/-- Velocity integration of every finite-order derivative under the
actual X_r weight. Both the supremum and L¹ bounds are linear in
the weighted derivative bound, uniformly in x and in the parameters. -/
theorem w1_weighted_density_jets (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ) (f : Phase → ℝ), 0 ≤ A → ContDiff ℝ r f →
      (∀ j ≤ r,∀ z,japaneseBracket z^10*‖iteratedFDeriv ℝ j f z‖≤A) →
      ContDiff ℝ r (fun x : Pos=>∫ v : Pos,f (x,v)) ∧
      (∀ j ≤ r,∀ x,‖iteratedFDeriv ℝ j (fun x : Pos=>∫ v : Pos,f (x,v)) x‖≤C*A) ∧
      (∀ j ≤ r,Integrable (fun x : Pos=>iteratedFDeriv ℝ j (fun x : Pos=>∫ v : Pos,f (x,v)) x)) ∧
      (∀ j ≤ r,∫ x : Pos,‖iteratedFDeriv ℝ j (fun x : Pos=>∫ v : Pos,f (x,v)) x‖≤C*A) := by
  let I := ∫ v : Pos,w1PosWeight v
  have hI : 0 ≤ I := integral_nonneg w1_pos_weight_nonneg
  let C := 256*(I+I^2)
  refine ⟨C,by unfold C; positivity,?_⟩
  intro A f hA hf hbd
  have hp (j : ℕ) (hj : j ≤ r) (x v : Pos) :
      ‖iteratedFDeriv ℝ j (fun q=>f (q,v)) x‖ ≤ 256*A*w1PosWeight x*w1PosWeight v := by
    refine (partial_norm_le hf hj v x).trans ?_
    have hb := hbd j hj (x,v)
    have hh : ‖iteratedFDeriv ℝ j f (x,v)‖ ≤ A*(japaneseBracket ((x,v):Phase)^10)⁻¹ := by
      rw [←div_eq_mul_inv,le_div_iff₀ (pow_pos (japaneseBracket_pos _) _),mul_comm]
      exact hb
    exact hh.trans ((mul_le_mul_of_nonneg_left (w1_phase_weight_product x v) hA).trans_eq (by ring))
  have hmeas (j : ℕ) (hj : j ≤ r) (x : Pos) :
      AEStronglyMeasurable (fun v : Pos=>iteratedFDeriv ℝ j (fun q=>f (q,v)) x) volume := by
    have hcont : Continuous (fun v : Pos=>iteratedFDeriv ℝ j f (x,v)) :=
      (hf.continuous_iteratedFDeriv (by exact_mod_cast hj)).comp (continuous_const.prodMk continuous_id)
    have hcl := (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin j => (ContinuousLinearMap.inl ℝ Pos Pos : Pos →L[ℝ] Phase))).continuous.comp hcont
    exact (hcl.congr fun v=>(partial_eq hf hj v x).symm).aestronglyMeasurable
  obtain ⟨hc,hformula⟩ := contDiffOn_integral_of_dom (U:=(Set.univ:Set Pos)) isOpen_univ
    (F:=fun x v=>f (x,v)) (n:=r)
    (ae_of_all _ fun v=>(hf.comp (contDiff_id.prodMk contDiff_const)).contDiffOn)
    (fun j hj x _=>hmeas j hj x)
    (fun j hj=>⟨fun v=>256*A*w1PosWeight v,w1_pos_weight_integrable.const_mul _,
      ae_of_all _ fun v x _=>(hp j hj x v).trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) (w1_pos_weight_le_one x)) (w1_pos_weight_nonneg v))⟩)
  have hc' := contDiffOn_univ.mp hc
  have hρ (j : ℕ) (hj : j ≤ r) (x : Pos) :
      ‖iteratedFDeriv ℝ j (fun x : Pos=>∫ v : Pos,f (x,v)) x‖ ≤ 256*A*I*w1PosWeight x := by
    rw [hformula j hj x (mem_univ _)]
    calc
      _ ≤ ∫ v : Pos,‖iteratedFDeriv ℝ j (fun q=>f (q,v)) x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v : Pos,256*A*w1PosWeight x*w1PosWeight v := integral_mono_of_nonneg
        (ae_of_all _ fun _=>norm_nonneg _) (w1_pos_weight_integrable.const_mul _)
        (ae_of_all _ fun v=>hp j hj x v)
      _ = _ := by rw [integral_const_mul]; unfold I; ring
  have hi (j : ℕ) (hj : j ≤ r) :
      Integrable (fun x : Pos=>iteratedFDeriv ℝ j (fun x : Pos=>∫ v : Pos,f (x,v)) x) :=
    (w1_pos_weight_integrable.const_mul _).mono'
      (hc'.continuous_iteratedFDeriv (by exact_mod_cast hj)).aestronglyMeasurable
      (ae_of_all _ fun x=>hρ j hj x)
  refine ⟨hc',?_,hi,?_⟩
  · intro j hj x
    exact (hρ j hj x).trans ((mul_le_of_le_one_right (by positivity) (w1_pos_weight_le_one x)).trans
      (by unfold C; nlinarith [mul_nonneg hA (sq_nonneg I)]))
  · intro j hj
    calc
      _ ≤ ∫ x : Pos,256*A*I*w1PosWeight x := integral_mono (hi j hj).norm
        (w1_pos_weight_integrable.const_mul _) (hρ j hj)
      _ = 256*A*I^2 := by rw [integral_const_mul]; unfold I; ring
      _ ≤ C*A := by unfold C; nlinarith [mul_nonneg hA hI]

end RieszChaos.ProofsB
