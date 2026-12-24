module
public import RepulsiveChaos.Step.Shapes.Grid
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set
open Classical
open scoped ENNReal

/-- The one-particle law of the density at time `t`. -/
noncomputable def oneLaw (f : ℝ → Phase → ℝ) (t : ℝ) : Measure Phase :=
  (volume : Measure Phase).withDensity (fun z => ENNReal.ofReal (f t z))

/-- Union of the closed cubes of a finite set of cells. -/
def Ucube (d : ℝ) (U : Finset GridCell) : Set Pos := ⋃ c ∈ U, closedCube d c

/-- Anchor weight: the indicator of one cube times `exp ψ`. -/
noncomputable def anchorW (d : ℝ) (c : GridCell) (ψ : Phase → ℝ) (z : Phase) : ℝ :=
  (closedCube d c).indicator (fun _ => (1:ℝ)) z.1 * Real.exp (ψ z)

/-- Non-anchor weight: `exp ψ` on the union of the cubes, `1` elsewhere. -/
noncomputable def hW (d : ℝ) (U : Finset GridCell) (ψ : Phase → ℝ) (z : Phase) : ℝ :=
  Real.exp (if z.1 ∈ Ucube d U then ψ z else 0)

lemma oneLaw_integral {f : ℝ → Phase → ℝ} {t : ℝ} (hm : Measurable (f t))
    (hnn : ∀ z, 0 ≤ f t z) (g : Phase → ℝ) :
    ∫ z, g z ∂(oneLaw f t) = ∫ z, f t z * g z := by
  unfold oneLaw
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun z => ENNReal.ofReal_lt_top) g]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (hnn z), smul_eq_mul, mul_comm]

lemma oneLaw_integrable {f : ℝ → Phase → ℝ} {t : ℝ} (hm : Measurable (f t))
    (hnn : ∀ z, 0 ≤ f t z) {g : Phase → ℝ} (hg : Integrable (fun z => f t z * g z) volume) :
    Integrable g (oneLaw f t) := by
  unfold oneLaw
  rw [integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
    (ae_of_all _ fun z => ENNReal.ofReal_lt_top)]
  refine hg.congr (ae_of_all _ fun z => ?_)
  simp only [ENNReal.toReal_ofReal (hnn z), smul_eq_mul, mul_comm]

lemma closedCube_indicator_measurable (d : ℝ) (c : GridCell) :
    Measurable (fun z : Phase => (closedCube d c).indicator (fun _ => (1:ℝ)) z.1) :=
  (measurable_const.indicator (closedCube_measurableSet d c)).comp measurable_fst

lemma Ucube_measurableSet (d : ℝ) (U : Finset GridCell) : MeasurableSet (Ucube d U) :=
  Finset.measurableSet_biUnion U fun c _ => closedCube_measurableSet d c

lemma hW_measurable (d : ℝ) (U : Finset GridCell) {ψ : Phase → ℝ} (hψm : Measurable ψ) :
    Measurable (hW d U ψ) := by
  unfold hW
  refine Real.measurable_exp.comp ?_
  refine Measurable.ite ?_ hψm measurable_const
  exact (Ucube_measurableSet d U).preimage measurable_fst

lemma anchorW_measurable (d : ℝ) (c : GridCell) {ψ : Phase → ℝ} (hψm : Measurable ψ) :
    Measurable (anchorW d c ψ) :=
  (closedCube_indicator_measurable d c).mul (Real.measurable_exp.comp hψm)

lemma ind_cube_le_one (d : ℝ) (c : GridCell) (x : Pos) :
    (closedCube d c).indicator (fun _ => (1:ℝ)) x ≤ 1 := by
  by_cases h : x ∈ closedCube d c <;> simp [h]

lemma ind_cube_nonneg (d : ℝ) (c : GridCell) (x : Pos) :
    0 ≤ (closedCube d c).indicator (fun _ => (1:ℝ)) x := by
  by_cases h : x ∈ closedCube d c <;> simp [h]

lemma anchorW_nonneg (d : ℝ) (c : GridCell) (ψ : Phase → ℝ) (z : Phase) :
    0 ≤ anchorW d c ψ z :=
  mul_nonneg (ind_cube_nonneg d c z.1) (Real.exp_pos _).le

lemma hW_nonneg (d : ℝ) (U : Finset GridCell) (ψ : Phase → ℝ) (z : Phase) :
    0 ≤ hW d U ψ z :=
  (Real.exp_pos _).le

lemma oneLaw_finite {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad Cd cd f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) : IsFiniteMeasure (oneLaw f t) :=
  isFiniteMeasure_withDensity_ofReal (hf.probability t ht).1.2

/-- Integrability of `f · anchorW` on phase space. -/
lemma anchor_integrable {T pad Cd cd L₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {ψ : Phase → ℝ} (hψm : Measurable ψ) (hψ : ∀ z, ψ z ≤ L₀ + cd / 2 * ‖z.2‖)
    (d : ℝ) (c : GridCell) :
    Integrable (fun z => f t z * anchorW d c ψ z) volume := by
  have hcd : 0 < cd := hf.c_pos
  have hbd : Integrable (fun z : Phase => Cd * Real.exp L₀ *
      (Real.exp (-cd * ‖z.1‖) * Real.exp (-(cd / 2) * ‖z.2‖))) := by
    rw [Measure.volume_eq_prod]
    exact ((expNorm_integrable hcd).mul_prod (expNorm_integrable (half_pos hcd))).const_mul _
  refine Integrable.mono' hbd ?_ ?_
  · exact ((density_continuous hf ht).measurable.mul
      (anchorW_measurable d c hψm)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z => ?_
    have hfz := (density_bound hf ht z).1
    have h0 : 0 ≤ f t z * anchorW d c ψ z := mul_nonneg hfz.le (anchorW_nonneg d c ψ z)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    calc f t z * anchorW d c ψ z ≤ f t z * Real.exp (ψ z) :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.exp_pos _).le
            (ind_cube_le_one d c z.1)) hfz.le
      _ = Real.exp (ψ z) * f t z := mul_comm _ _
      _ ≤ _ := weight_density_bound hf ht hψ z

/-- The one-particle cube bound in the form used for anchors. -/
lemma anchor_integral_le {T pad Cd cd L₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {ψ : Phase → ℝ} (hψm : Measurable ψ) (hψ : ∀ z, ψ z ≤ L₀ + cd / 2 * ‖z.2‖)
    {d : ℝ} (hd : 0 < d) (c : GridCell) :
    ∫ z, anchorW d c ψ z ∂(oneLaw f t) ≤
      (Cd * Real.exp L₀ * ∫ v : Pos, Real.exp (-(cd / 2) * ‖v‖)) * d ^ 3 := by
  rw [oneLaw_integral (density_continuous hf ht).measurable (fun z => (hf.positive t ht z).le)]
  refine le_of_eq_of_le ?_ (cube_moment hf ht hψm hψ hd c)
  congr 1
  funext z
  unfold anchorW
  ring

/-- Pointwise domination of the non-anchor weight. -/
lemma hW_le_sum (d : ℝ) (U : Finset GridCell) (ψ : Phase → ℝ) (z : Phase) :
    hW d U ψ z ≤ 1 + ∑ c ∈ U, anchorW d c ψ z := by
  have hsum_nonneg : 0 ≤ ∑ c ∈ U, anchorW d c ψ z :=
    Finset.sum_nonneg fun c _ => anchorW_nonneg d c ψ z
  unfold hW
  by_cases h : z.1 ∈ Ucube d U
  · rw [if_pos h]
    obtain ⟨c, hcU, hzc⟩ := mem_iUnion₂.1 h
    have hle : anchorW d c ψ z ≤ ∑ c ∈ U, anchorW d c ψ z :=
      Finset.single_le_sum (f := fun c => anchorW d c ψ z) (fun c _ => anchorW_nonneg d c ψ z) hcU
    have hind : (closedCube d c).indicator (fun _ => (1:ℝ)) z.1 = 1 := by simp [hzc]
    have hval : anchorW d c ψ z = Real.exp (ψ z) := by
      unfold anchorW; rw [hind, one_mul]
    linarith [hval ▸ hle, Real.exp_pos (ψ z)]
  · rw [if_neg h, Real.exp_zero]
    linarith

lemma hW_integrable {T pad Cd cd L₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {ψ : Phase → ℝ} (hψm : Measurable ψ) (hψ : ∀ z, ψ z ≤ L₀ + cd / 2 * ‖z.2‖)
    (d : ℝ) (U : Finset GridCell) :
    Integrable (fun z => f t z * hW d U ψ z) volume := by
  have hmaj : Integrable (fun z => f t z + ∑ c ∈ U, f t z * anchorW d c ψ z) volume :=
    (hf.probability t ht).1.add (integrable_finsetSum U fun c _ =>
      anchor_integrable hf ht hψm hψ d c)
  refine Integrable.mono' hmaj ?_ ?_
  · exact ((density_continuous hf ht).measurable.mul
      (hW_measurable d U hψm)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z => ?_
    have hfz := (hf.positive t ht z).le
    have h0 : 0 ≤ f t z * hW d U ψ z := mul_nonneg hfz (hW_nonneg d U ψ z)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    calc f t z * hW d U ψ z ≤ f t z * (1 + ∑ c ∈ U, anchorW d c ψ z) :=
          mul_le_mul_of_nonneg_left (hW_le_sum d U ψ z) hfz
      _ = f t z + ∑ c ∈ U, f t z * anchorW d c ψ z := by rw [mul_add, mul_one, Finset.mul_sum]
      _ ≤ _ := le_rfl

/-- Integral of the non-anchor weight against the one-particle law. -/
lemma hW_integral_le {T pad Cd cd L₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {ψ : Phase → ℝ} (hψm : Measurable ψ) (hψ : ∀ z, ψ z ≤ L₀ + cd / 2 * ‖z.2‖)
    {d : ℝ} (hd : 0 < d) (U : Finset GridCell) :
    ∫ z, hW d U ψ z ∂(oneLaw f t) ≤
      1 + U.card * ((Cd * Real.exp L₀ * ∫ v : Pos, Real.exp (-(cd / 2) * ‖v‖)) * d ^ 3) := by
  have := oneLaw_finite hf ht
  have hm : Measurable (f t) := (density_continuous hf ht).measurable
  have hnn : ∀ z, 0 ≤ f t z := fun z => (hf.positive t ht z).le
  have hWint : Integrable (hW d U ψ) (oneLaw f t) :=
    oneLaw_integrable hm hnn (hW_integrable hf ht hψm hψ d U)
  have hmaj : Integrable (fun z => 1 + ∑ c ∈ U, anchorW d c ψ z) (oneLaw f t) :=
    (integrable_const _).add (integrable_finsetSum U fun c _ =>
      oneLaw_integrable hm hnn (anchor_integrable hf ht hψm hψ d c))
  calc ∫ z, hW d U ψ z ∂(oneLaw f t)
      ≤ ∫ z, (1 + ∑ c ∈ U, anchorW d c ψ z) ∂(oneLaw f t) :=
        integral_mono hWint hmaj (fun z => hW_le_sum d U ψ z)
    _ = 1 + ∑ c ∈ U, ∫ z, anchorW d c ψ z ∂(oneLaw f t) := by
        have h1 : ∫ z, (1:ℝ) ∂(oneLaw f t) = 1 := by
          rw [oneLaw_integral hm hnn]
          simpa using (hf.probability t ht).2
        rw [integral_add (integrable_const _) (integrable_finsetSum U fun c _ =>
          oneLaw_integrable hm hnn (anchor_integrable hf ht hψm hψ d c)), h1,
          integral_finsetSum U fun c _ =>
          oneLaw_integrable hm hnn (anchor_integrable hf ht hψm hψ d c)]
    _ ≤ 1 + ∑ c ∈ U, (Cd * Real.exp L₀ * ∫ v : Pos, Real.exp (-(cd / 2) * ‖v‖)) * d ^ 3 := by
        gcongr with c hc
        exact anchor_integral_le hf ht hψm hψ hd c
    _ = 1 + U.card * ((Cd * Real.exp L₀ * ∫ v : Pos, Real.exp (-(cd / 2) * ‖v‖)) * d ^ 3) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Per-particle factor of an anchored family. -/
noncomputable def particleW {m N : ℕ} (d : ℝ) (i : Fin m → Fin N) (c : Fin m → GridCell)
    (U : Finset GridCell) (ψ : Phase → ℝ) (j : Fin N) (z : Phase) : ℝ :=
  (∏ l, if i l = j then anchorW d (c l) ψ z else 1) *
    (if ∃ l, i l = j then 1 else hW d U ψ z)

lemma particleW_nonneg {m N : ℕ} (d : ℝ) (i : Fin m → Fin N) (c : Fin m → GridCell)
    (U : Finset GridCell) (ψ : Phase → ℝ) (j : Fin N) (z : Phase) :
    0 ≤ particleW d i c U ψ j z := by
  unfold particleW
  refine mul_nonneg (Finset.prod_nonneg fun l _ => ?_) ?_
  · by_cases h : i l = j
    · simp only [h, if_true]; exact anchorW_nonneg d (c l) ψ z
    · simp [h]
  · by_cases h : ∃ l, i l = j
    · simp [h]
    · simp only [h, if_false]; exact hW_nonneg d U ψ z

lemma particleW_anchor {m N : ℕ} (d : ℝ) {i : Fin m → Fin N} (hi : Function.Injective i)
    (c : Fin m → GridCell) (U : Finset GridCell) (ψ : Phase → ℝ) (l : Fin m) (z : Phase) :
    particleW d i c U ψ (i l) z = anchorW d (c l) ψ z := by
  unfold particleW
  have hp : ∃ l', i l' = i l := ⟨l, rfl⟩
  rw [if_pos hp, mul_one, Finset.prod_eq_single l]
  · rw [if_pos rfl]
  · intro l' _ hl'
    rw [if_neg]
    intro h
    exact hl' (hi h)
  · intro h
    exact absurd (Finset.mem_univ l) h

lemma particleW_nonanchor {m N : ℕ} (d : ℝ) (i : Fin m → Fin N) (c : Fin m → GridCell)
    (U : Finset GridCell) (ψ : Phase → ℝ) (j : Fin N) (h : ¬ ∃ l, i l = j) (z : Phase) :
    particleW d i c U ψ j z = hW d U ψ z := by
  unfold particleW
  rw [Finset.prod_eq_one (fun l _ => if_neg (fun e => h ⟨l, e⟩)), one_mul, if_neg h]

lemma integrand_eq_prod {m N : ℕ} (d : ℝ) (i : Fin m → Fin N) (c : Fin m → GridCell)
    (U : Finset GridCell) (ψ : Phase → ℝ) (Z : Fin N → Phase) :
    (∏ l, anchorW d (c l) ψ (Z (i l))) *
        ∏ j, (if ∃ l, i l = j then (1:ℝ) else hW d U ψ (Z j)) =
      ∏ j, particleW d i c U ψ j (Z j) := by
  unfold particleW
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp

/-- Anchored product bound (S5): the expectation of the factorised anchored weight is at most
the product of the anchor integrals times `exp (N · |U| · K d³)`. -/
theorem anchored_integral_le {T pad Cd cd L₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {ψ : Phase → ℝ} (hψm : Measurable ψ) (hψ : ∀ z, ψ z ≤ L₀ + cd / 2 * ‖z.2‖)
    {d : ℝ} (hd : 0 < d) {N m : ℕ} (i : Fin m → Fin N) (hi : Function.Injective i)
    (c : Fin m → GridCell) (U : Finset GridCell) :
    ∫ Z : Fin N → Phase, (∏ l, anchorW d (c l) ψ (Z (i l))) *
        ∏ j, (if ∃ l, i l = j then (1:ℝ) else hW d U ψ (Z j))
        ∂(Measure.pi fun _ : Fin N => oneLaw f t) ≤
      (∏ l, ∫ z, anchorW d (c l) ψ z ∂(oneLaw f t)) *
        Real.exp ((N:ℝ) * ((U.card:ℝ) *
          ((Cd * Real.exp L₀ * ∫ v : Pos, Real.exp (-(cd / 2) * ‖v‖)) * d ^ 3))) := by
  have hK : 0 ≤ Cd * Real.exp L₀ * ∫ v : Pos, Real.exp (-(cd / 2) * ‖v‖) := by
    refine mul_nonneg (mul_nonneg hf.C_pos.le (Real.exp_pos _).le) (integral_nonneg fun v => ?_)
    exact (Real.exp_pos _).le
  have hX : 0 ≤ (U.card:ℝ) * ((Cd * Real.exp L₀ * ∫ v : Pos, Real.exp (-(cd / 2) * ‖v‖)) * d ^ 3) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hK (pow_nonneg hd.le 3))
  have := oneLaw_finite hf ht
  simp only [integrand_eq_prod]
  rw [integral_fintype_prod_eq_prod (fun j z => particleW d i c U ψ j z)]
  set I : Fin m → ℝ := fun l => ∫ z, anchorW d (c l) ψ z ∂(oneLaw f t) with hIdef
  set a : Fin N → ℝ := fun j => ∫ z, particleW d i c U ψ j z ∂(oneLaw f t) with ha
  have hI0 : ∀ l, 0 ≤ I l := fun l => integral_nonneg fun z => anchorW_nonneg d (c l) ψ z
  have ha0 : ∀ j, 0 ≤ a j := fun j => integral_nonneg fun z => particleW_nonneg d i c U ψ j z
  have hanch : ∀ l, a (i l) = I l := by
    intro l
    simp only [ha, hIdef]
    congr 1
    funext z
    exact particleW_anchor d hi c U ψ l z
  have hnon : ∀ j, ¬ (∃ l, i l = j) → a j ≤ Real.exp ((U.card:ℝ) *
      ((Cd * Real.exp L₀ * ∫ v : Pos, Real.exp (-(cd / 2) * ‖v‖)) * d ^ 3)) := by
    intro j hj
    have h1 : a j = ∫ z, hW d U ψ z ∂(oneLaw f t) := by
      simp only [ha]
      congr 1
      funext z
      exact particleW_nonanchor d i c U ψ j hj z
    rw [h1]
    refine le_trans (hW_integral_le hf ht hψm hψ hd U) ?_
    have := Real.add_one_le_exp ((U.card:ℝ) *
      ((Cd * Real.exp L₀ * ∫ v : Pos, Real.exp (-(cd / 2) * ‖v‖)) * d ^ 3))
    linarith
  have hfilt : (Finset.univ.filter (fun j => ∃ l, i l = j)) = Finset.univ.image i := by
    ext j
    simp [eq_comm]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => ∃ l, i l = j) a]
  rw [hfilt, Finset.prod_image (fun l _ l' _ h => hi h)]
  have hprodI : ∏ l, a (i l) = ∏ l, I l := Finset.prod_congr rfl fun l _ => hanch l
  rw [hprodI]
  have hrest : ∏ j ∈ Finset.univ.filter (fun j => ¬ ∃ l, i l = j), a j ≤
      Real.exp ((N:ℝ) * ((U.card:ℝ) *
          ((Cd * Real.exp L₀ * ∫ v : Pos, Real.exp (-(cd / 2) * ‖v‖)) * d ^ 3))) := by
    have hle : ∏ j ∈ Finset.univ.filter (fun j => ¬ ∃ l, i l = j), a j ≤
        ∏ j ∈ Finset.univ.filter (fun j => ¬ ∃ l, i l = j),
          Real.exp ((U.card:ℝ) * ((Cd * Real.exp L₀ * ∫ v : Pos, Real.exp (-(cd / 2) * ‖v‖)) * d ^ 3)) :=
      Finset.prod_le_prod₀ (fun j _ => ha0 j) fun j hj => hnon j (by simpa using hj)
    rw [Finset.prod_const, ← Real.exp_natCast_mul] at hle
    refine le_trans hle (Real.exp_le_exp.2 ?_)
    have hcard : ((Finset.univ.filter (fun j => ¬ ∃ l, i l = j)).card : ℝ) ≤ (N:ℝ) := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin N)) (fun j => ¬ ∃ l, i l = j)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have hX' := hX
    nlinarith [hcard, hX']
  exact mul_le_mul_of_nonneg_left hrest (Finset.prod_nonneg fun l _ => hI0 l)

end RepulsiveChaos
