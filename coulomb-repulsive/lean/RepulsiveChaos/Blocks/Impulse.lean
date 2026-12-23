module
public import RepulsiveChaos.Blocks.Rescale
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

noncomputable def regularCrossImpulse {N : ℕ} (b : PhysicalBlock N)
    (es : List (GroupEntry N)) (a t : ℝ) (i : Fin N) : ℝ :=
  ∫ u in Icc a t, if i ∈ blockActive b es u then 0 else
    ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
      ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧
      pairDist (blockPath b u) i j ≤ groupRadius N),
        physicalPairForce b.δ b.σ (blockPath b u) i j

noncomputable def regularCrossWork {N : ℕ} (b : PhysicalBlock N)
    (es : List (GroupEntry N)) (a t : ℝ) (i : Fin N) : ℝ :=
  ∫ u in Icc a t, if i ∈ blockActive b es u then 0 else
    ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
      ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N),
      |inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ
        ((blockPath b u i).1-(blockPath b u j).1))
        (score b.f (b.t₀+u) (blockPath b u i)-score b.f (b.t₀+u) (blockPath b u j))|

/-- B5: co-moving regular cross-group impulse/work. B3/B4 produce occupation
and regular velocity guard. The far force bound is used for exterior impulse,
not in the projected pair calculation. -/
theorem regular_crossing (δ σ T pad Cdata cdata Cocc : ℝ)
    (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hocc : 0 < Cocc) :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ C₀ Cstar : ℝ, 0 < C₀ → 0 < Cstar →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.C₀=C₀ → b.Cstar=Cstar → b.tuning=tuning →
      RepulsiveData T pad Cdata cdata b.f → b.initial ∈ goodInitial δ σ →
      b.t₀ ∈ Icc 0 T → b.t₀+b.len ≤ T → 0 ≤ b.len → b.len ≤ blockH N →
    ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
      RegularOccupation b es t Cocc → (blockActive b es t).card ≤ blockBudget b →
      (∀ u ∈ Icc 0 t, ∀ x : Pos,
        ((Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
          ‖freePosition (blockInitial b) u j-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cocc*(logScale N)^3) →
      (∀ u ∈ Icc 0 t, ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧
        stepSide tuning N ≤ pairDist (blockPath b u) i j), physicalPairForce δ σ (blockPath b u) i j ≤ Cocc) →
      (∀ a v, a ∈ Icc 0 t → v ∈ Icc a t → ∀ i,
        regularCrossImpulse b es a v i ≤ C*logScale N^K*(scatterS δ N)^2*
          ((bumpW δ N)⁻¹+(v-a)/groupRadius N) ∧
        regularCrossWork b es a v i ≤ C*logScale N^K*(scatterS δ N)^2*
          (1+(v-a)/groupRadius N)) ∧
      blockExterior b es t ≤ C*(blockBudget b*blockH N+mixedImpulse b es t) := by
  sorry

/-- B6: continuation of initially regular source after entry; use initial
velocity, match the actual entry position. -/
noncomputable def enterMoment {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N))
    (j : Fin N) : ℝ :=
  sInf ({b.len} ∪ {u ∈ Icc 0 b.len | j ∈ blockActive b es u})

noncomputable def continuedPosition {N : ℕ} (b : PhysicalBlock N)
    (es : List (GroupEntry N)) (u : ℝ) (j : Fin N) : Pos :=
  if u ≤ enterMoment b es j then (blockPath b u j).1
  else (blockPath b (enterMoment b es j) j).1 +
    (u-enterMoment b es j) • (blockInitial b j).2

noncomputable def radialLog (ε : ℝ) (x : Pos) : Pos :=
  if x = 0 then 0 else (Real.log (1+‖x‖/ε)/‖x‖) • x

noncomputable def velocityJ (W : ℝ) (v : Pos) : Pos :=
  (W^2+‖v‖^2)⁻¹ • v

noncomputable def mixedTest {N : ℕ} (χ : ℝ → ℝ) (b : PhysicalBlock N)
    (es : List (GroupEntry N)) (u : ℝ) : ℝ :=
  (scatterS b.δ N)^2 *
    ∑ i ∈ blockActive b es u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ initialBlockSet b),
      let x := (blockPath b u i).1-continuedPosition b es u j
      let v := (blockPath b u i).2-(blockInitial b j).2
      χ (‖x‖/groupRadius N)*inner ℝ (radialLog (coreRadius b.δ N) x) (velocityJ (bumpW b.δ N) v)

/-- Scalar profile of `radialLog`: `c a = log(1+a/ε)/a` for `a ≠ 0`, with limit `ε⁻¹` at `0`. -/
noncomputable def rlogCoef (ε a : ℝ) : ℝ :=
  if a = 0 then ε⁻¹ else Real.log (1 + a/ε) / a

lemma rlog_eq_coef (ε : ℝ) (x : Pos) : radialLog ε x = rlogCoef ε ‖x‖ • x := by
  by_cases hx : x = 0
  · subst hx; simp [radialLog, rlogCoef]
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    simp [radialLog, rlogCoef, hx, hn]

lemma rlogCoef_mul (ε a : ℝ) : rlogCoef ε a * a = Real.log (1 + a/ε) := by
  by_cases h : a = 0
  · subst h; simp [rlogCoef]
  · simp only [rlogCoef, if_neg h]; field_simp

lemma rlogCoef_bounds (ε : ℝ) (hε : 0 < ε) (a : ℝ) (ha : 0 ≤ a) :
    1/(ε+a) ≤ rlogCoef ε a ∧ rlogCoef ε a ≤ ε⁻¹ := by
  by_cases h : a = 0
  · subst h; simp [rlogCoef]
  · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm h)
    unfold rlogCoef
    rw [if_neg h]
    have hae : 0 ≤ a/ε := div_nonneg ha hε.le
    have hu : 0 < 1 + a/ε := by linarith
    have hl1 : (a/ε)/(1 + a/ε) ≤ Real.log (1 + a/ε) := by
      have h1 := Real.one_sub_inv_le_log_of_pos hu
      have e : 1 - (1 + a/ε)⁻¹ = (a/ε)/(1 + a/ε) := by field_simp; ring
      linarith
    have hl2 : Real.log (1 + a/ε) ≤ a/ε := by
      have h1 := Real.log_le_sub_one_of_pos hu
      linarith
    constructor
    · rw [div_le_div_iff₀ (by linarith) ha']
      have key : a/ε ≤ Real.log (1 + a/ε) * (1 + a/ε) := (div_le_iff₀ hu).1 hl1
      have e1 : ε + a = ε * (1 + a/ε) := by field_simp
      have e3 : ε * (a/ε) = a := by field_simp
      rw [e1]
      nlinarith [mul_le_mul_of_nonneg_left key hε.le]
    · rw [div_le_iff₀ ha']
      have e : ε⁻¹ * a = a/ε := by ring
      rw [e]; exact hl2

lemma rlog_inv_sub_le (ε a : ℝ) (hε : 0 < ε) (ha : 0 ≤ a) :
    ε⁻¹ - 1/(ε+a) ≤ a/ε^2 := by
  have hpos : 0 < ε + a := by linarith
  have e : ε⁻¹ - 1/(ε+a) = a/(ε*(ε+a)) := by field_simp; ring
  rw [e]
  apply div_le_div_of_nonneg_left ha (by positivity)
  nlinarith

lemma rlog_mono_aux (ε : ℝ) (hε : 0 < ε) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ (a - b) * (Real.log (1 + a/ε) - Real.log (1 + b/ε)) := by
  rcases le_total a b with h | h
  · have hl : Real.log (1 + a/ε) ≤ Real.log (1 + b/ε) :=
      Real.log_le_log (by have := div_nonneg ha hε.le; linarith)
        (by have := div_le_div_of_nonneg_right h hε.le; linarith)
    nlinarith
  · have hl : Real.log (1 + b/ε) ≤ Real.log (1 + a/ε) :=
      Real.log_le_log (by have := div_nonneg hb hε.le; linarith)
        (by have := div_le_div_of_nonneg_right h hε.le; linarith)
    nlinarith

lemma rlog_monotone (ε : ℝ) (hε : 0 < ε) (x y : Pos) :
    0 ≤ inner ℝ (x - y) (radialLog ε x - radialLog ε y) := by
  rw [rlog_eq_coef ε x, rlog_eq_coef ε y]
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  obtain ⟨hp1, _⟩ := rlogCoef_bounds ε hε ‖x‖ hx
  obtain ⟨hq1, _⟩ := rlogCoef_bounds ε hε ‖y‖ hy
  have hp : 0 ≤ rlogCoef ε ‖x‖ := le_trans (div_nonneg zero_le_one (by linarith)) hp1
  have hq : 0 ≤ rlogCoef ε ‖y‖ := le_trans (div_nonneg zero_le_one (by linarith)) hq1
  have hpa := rlogCoef_mul ε ‖x‖
  have hqb := rlogCoef_mul ε ‖y‖
  have hI : inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  have hyx : inner ℝ y x = inner ℝ x y := real_inner_comm x y
  have hexp : inner ℝ (x - y) (rlogCoef ε ‖x‖ • x - rlogCoef ε ‖y‖ • y)
      = rlogCoef ε ‖x‖ * ‖x‖^2 - rlogCoef ε ‖x‖ * inner ℝ x y - rlogCoef ε ‖y‖ * inner ℝ x y
        + rlogCoef ε ‖y‖ * ‖y‖^2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hyx]
    ring
  rw [hexp]
  have hX := rlog_mono_aux ε hε ‖x‖ ‖y‖ hx hy
  have hX' : 0 ≤ (‖x‖ - ‖y‖) * (rlogCoef ε ‖x‖ * ‖x‖ - rlogCoef ε ‖y‖ * ‖y‖) := by
    rw [hpa, hqb]; exact hX
  nlinarith [mul_nonneg (add_nonneg hp hq) (sub_nonneg.2 hI)]

lemma rlogCoef_hasDerivAt (ε : ℝ) (hε : 0 < ε) (a : ℝ) (ha : 0 < a) :
    HasDerivAt (rlogCoef ε) ((1/(ε+a) - rlogCoef ε a)/a) a := by
  have hev : (fun s : ℝ => Real.log (1 + s/ε) / s) =ᶠ[nhds a] rlogCoef ε := by
    filter_upwards [isOpen_ne.mem_nhds (ne_of_gt ha)] with s hs
    simp only [rlogCoef, if_neg (show s ≠ 0 from hs)]
  have h1 : HasDerivAt (fun s : ℝ => 1 + s/ε) (1/ε) a := by
    simpa using ((hasDerivAt_id' a).div_const ε).const_add 1
  have hae : 0 ≤ a/ε := div_nonneg ha.le hε.le
  have hlog : HasDerivAt (fun s : ℝ => Real.log (1 + s/ε)) ((1/ε)/(1 + a/ε)) a :=
    h1.log (ne_of_gt (by linarith))
  have hdiv := hlog.div (hasDerivAt_id' a) ha.ne'
  convert hdiv.congr_of_eventuallyEq hev.symm using 1
  simp only [rlogCoef, if_neg ha.ne']
  have hpos : ε + a ≠ 0 := by linarith
  field_simp

lemma norm_hasFDerivAt_ne (x : Pos) (hx : x ≠ 0) :
    HasFDerivAt (fun y : Pos => ‖y‖) ((‖x‖⁻¹) • innerSL ℝ x) x := by
  have hx2 : ‖x‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  have h1 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).sqrt hx2
  have hfun : (fun y : Pos => ‖y‖) = fun y => √(‖y‖^2) :=
    funext fun y => (Real.sqrt_sq (norm_nonneg y)).symm
  rw [hfun]
  convert h1 using 1
  rw [Real.sqrt_sq (norm_nonneg x)]
  ext w
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  simp [innerSL_apply_apply, smul_eq_mul]
  try field_simp

lemma fderiv_rlog_apply_ne (ε : ℝ) (hε : 0 < ε) (x : Pos) (hx : x ≠ 0) (w : Pos) :
    fderiv ℝ (radialLog ε) x w = rlogCoef ε ‖x‖ • w +
      (((1/(ε+‖x‖) - rlogCoef ε ‖x‖)/‖x‖) * ‖x‖⁻¹ * inner ℝ x w) • x := by
  have ha : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hc := (rlogCoef_hasDerivAt ε hε ‖x‖ ha).comp_hasFDerivAt x (norm_hasFDerivAt_ne x hx)
  have hf := hc.smul (hasFDerivAt_id x)
  have hfun : radialLog ε = fun y : Pos => rlogCoef ε ‖y‖ • y := funext (rlog_eq_coef ε)
  rw [hfun]
  change fderiv ℝ ((rlogCoef ε ∘ fun y : Pos => ‖y‖) • (id : Pos → Pos)) x w = _
  rw [hf.fderiv]
  simp [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, mul_assoc, one_div]

lemma rlog_hessian_ne (ε : ℝ) (hε : 0 < ε) (x w : Pos) (hx : x ≠ 0) :
    ‖w‖^2/(ε+‖x‖) ≤ inner ℝ w (fderiv ℝ (radialLog ε) x w) := by
  rw [fderiv_rlog_apply_ne ε hε x hx w]
  have ha : 0 < ‖x‖ := norm_pos_iff.2 hx
  obtain ⟨hcd, -⟩ := rlogCoef_bounds ε hε ‖x‖ ha.le
  have hI2 : (inner ℝ x w)^2 ≤ ‖x‖^2 * ‖w‖^2 := by
    have h1 := abs_real_inner_le_norm x w
    have h2 : (inner ℝ x w)^2 ≤ (‖x‖*‖w‖)^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [h2]
  have htW : (inner ℝ x w)^2/‖x‖^2 ≤ ‖w‖^2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [hI2]
  have hK : ((1/(ε+‖x‖) - rlogCoef ε ‖x‖)/‖x‖ * ‖x‖⁻¹ * inner ℝ x w) * inner ℝ w x
      = (1/(ε+‖x‖) - rlogCoef ε ‖x‖) * ((inner ℝ x w)^2/‖x‖^2) := by
    rw [real_inner_comm x w]
    field_simp
  have hdW : ‖w‖^2/(ε+‖x‖) = (1/(ε+‖x‖)) * ‖w‖^2 := by
    rw [div_eq_mul_one_div]; ring
  rw [hdW]
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hK]
  nlinarith [mul_nonneg (sub_nonneg.2 hcd) (sub_nonneg.2 htW)]

lemma rlog_hasFDerivAt_zero (ε : ℝ) (hε : 0 < ε) :
    HasFDerivAt (radialLog ε) (ε⁻¹ • ContinuousLinearMap.id ℝ Pos) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨c * ε^2, by positivity, fun h hh => ?_⟩
  have hf : radialLog ε (0 + h) - radialLog ε 0 - (ε⁻¹ • ContinuousLinearMap.id ℝ Pos) h
      = (rlogCoef ε ‖h‖ - ε⁻¹) • h := by
    rw [zero_add, rlog_eq_coef ε h, rlog_eq_coef ε 0]
    simp [sub_smul]
  have hh' : ‖h‖ < c * ε^2 := by simpa [dist_zero_right] using hh
  obtain ⟨h1, h2⟩ := rlogCoef_bounds ε hε ‖h‖ (norm_nonneg h)
  have hsub := rlog_inv_sub_le ε ‖h‖ hε (norm_nonneg h)
  have hd : |rlogCoef ε ‖h‖ - ε⁻¹| ≤ ‖h‖ / ε^2 := by
    rw [abs_le]
    constructor
    · have : ε⁻¹ - 1/(ε+‖h‖) ≤ ‖h‖/ε^2 := hsub
      have h3 : 0 ≤ ‖h‖/ε^2 := by positivity
      linarith
    · have h3 : 0 ≤ ‖h‖/ε^2 := by positivity
      linarith
  have hdc : ‖h‖ / ε^2 ≤ c := by
    rw [div_le_iff₀ (by positivity)]; linarith
  show ‖radialLog ε (0 + h) - radialLog ε 0 - (ε⁻¹ • ContinuousLinearMap.id ℝ Pos) h‖ ≤ c * ‖h‖
  rw [hf, norm_smul, Real.norm_eq_abs]
  calc |rlogCoef ε ‖h‖ - ε⁻¹| * ‖h‖ ≤ (‖h‖ / ε^2) * ‖h‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg _)
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hdc (norm_nonneg _)

lemma rlog_contDiffAt_ne (ε : ℝ) (hε : 0 < ε) (y : Pos) (hy : y ≠ 0) :
    ContDiffAt ℝ 2 (radialLog ε) y := by
  have hn : ContDiffAt ℝ 2 (fun z : Pos => ‖z‖) y := contDiffAt_norm ℝ hy
  have hnum : ContDiffAt ℝ 2 (fun z : Pos => Real.log (1 + ‖z‖/ε)) y := by
    refine ContDiffAt.log ?_ ?_
    · exact contDiffAt_const.add (hn.div_const ε)
    · have := div_nonneg (norm_nonneg y) hε.le
      exact ne_of_gt (by linarith)
  have hc : ContDiffAt ℝ 2 (fun z : Pos => Real.log (1 + ‖z‖/ε) / ‖z‖) y :=
    hnum.div hn (norm_ne_zero_iff.2 hy)
  have hs : ContDiffAt ℝ 2 (fun z : Pos => (Real.log (1 + ‖z‖/ε) / ‖z‖) • z) y :=
    hc.smul contDiffAt_id
  refine hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
  unfold radialLog
  by_cases hz : z = 0 <;> simp [hz]

lemma rlog_fderiv_sub_bound (ε : ℝ) (hε : 0 < ε) (y w : Pos) :
    ‖(fderiv ℝ (radialLog ε) y - ε⁻¹ • ContinuousLinearMap.id ℝ Pos) w‖
      ≤ 2*‖y‖/ε^2 * ‖w‖ := by
  by_cases hy : y = 0
  · subst hy
    rw [(rlog_hasFDerivAt_zero ε hε).fderiv]
    simp
  · have ha : 0 < ‖y‖ := norm_pos_iff.2 hy
    obtain ⟨hcd, hcu⟩ := rlogCoef_bounds ε hε ‖y‖ ha.le
    have hsub := rlog_inv_sub_le ε ‖y‖ hε ha.le
    have hsplit : (fderiv ℝ (radialLog ε) y - ε⁻¹ • ContinuousLinearMap.id ℝ Pos) w
        = fderiv ℝ (radialLog ε) y w - ε⁻¹ • w := by simp
    rw [hsplit, fderiv_rlog_apply_ne ε hε y hy w]
    have e : rlogCoef ε ‖y‖ • w + ((((1/(ε+‖y‖) - rlogCoef ε ‖y‖)/‖y‖) * ‖y‖⁻¹ * inner ℝ y w) • y)
        - ε⁻¹ • w = (rlogCoef ε ‖y‖ - ε⁻¹) • w
          + ((((1/(ε+‖y‖) - rlogCoef ε ‖y‖)/‖y‖) * ‖y‖⁻¹ * inner ℝ y w)) • y := by
      rw [sub_smul]; abel
    rw [e]
    set c := rlogCoef ε ‖y‖ with hc
    set d := 1/(ε+‖y‖) with hd
    set K := (d - c)/‖y‖ * ‖y‖⁻¹ with hK
    set I := inner ℝ y w with hI
    have hKa : K * ‖y‖^2 = d - c := by
      rw [hK]; field_simp
    have hKabs : |K| * ‖y‖^2 = |d - c| := by
      have h0 := congrArg abs hKa
      rwa [abs_mul, abs_of_nonneg (sq_nonneg ‖y‖)] at h0
    have hpos : 0 ≤ ‖y‖/ε^2 := by positivity
    have h1 : |c - ε⁻¹| ≤ ‖y‖/ε^2 := by
      rw [abs_le]; constructor <;> linarith
    have h2 : |d - c| ≤ ‖y‖/ε^2 := by
      rw [abs_le]; constructor <;> linarith
    have hIb : |I| ≤ ‖y‖ * ‖w‖ := abs_real_inner_le_norm y w
    have hn1 : ‖(c - ε⁻¹) • w + (K * I) • y‖ ≤ |c - ε⁻¹| * ‖w‖ + |K| * |I| * ‖y‖ := by
      calc ‖(c - ε⁻¹) • w + (K * I) • y‖ ≤ ‖(c - ε⁻¹) • w‖ + ‖(K * I) • y‖ := norm_add_le _ _
        _ = |c - ε⁻¹| * ‖w‖ + |K| * |I| * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have hn2 : |K| * |I| * ‖y‖ ≤ |d - c| * ‖w‖ := by
      calc |K| * |I| * ‖y‖ ≤ |K| * (‖y‖ * ‖w‖) * ‖y‖ := by gcongr
        _ = (|K| * ‖y‖^2) * ‖w‖ := by ring
        _ = |d - c| * ‖w‖ := by rw [hKabs]
    have hfin : |c - ε⁻¹| * ‖w‖ + |d - c| * ‖w‖ ≤ 2*‖y‖/ε^2 * ‖w‖ := by
      have k1 := mul_le_mul_of_nonneg_right h1 (norm_nonneg w)
      have k2 := mul_le_mul_of_nonneg_right h2 (norm_nonneg w)
      have e2 : 2*‖y‖/ε^2*‖w‖ = ‖y‖/ε^2*‖w‖ + ‖y‖/ε^2*‖w‖ := by ring
      linarith
    linarith [hn1, hn2, hfin]

lemma rlog_fderiv_continuousAt_zero (ε : ℝ) (hε : 0 < ε) :
    ContinuousAt (fderiv ℝ (radialLog ε)) 0 := by
  rw [ContinuousAt, (rlog_hasFDerivAt_zero ε hε).fderiv, tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous (fun y : Pos => 2*‖y‖/ε^2) := by fun_prop
  have hb : Filter.Tendsto (fun y : Pos => 2*‖y‖/ε^2) (nhds 0) (nhds 0) := by
    simpa using hc.tendsto (0 : Pos)
  refine squeeze_zero (fun y => norm_nonneg _) (fun y => ?_) hb
  exact ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (by positivity) (sq_nonneg ε))
    (fun w => rlog_fderiv_sub_bound ε hε y w)

lemma radialLog_contDiff (ε : ℝ) (hε : 0 < ε) : ContDiff ℝ 1 (radialLog ε) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun y => ?_, continuous_iff_continuousAt.2 fun y => ?_⟩
  · by_cases hy : y = 0
    · subst hy; exact (rlog_hasFDerivAt_zero ε hε).differentiableAt
    · exact (rlog_contDiffAt_ne ε hε y hy).differentiableAt (by norm_num)
  · by_cases hy : y = 0
    · subst hy; exact rlog_fderiv_continuousAt_zero ε hε
    · exact ((rlog_contDiffAt_ne ε hε y hy).fderiv_right (m := 0) (by norm_num)).continuousAt

lemma velocityJ_fderiv (W : ℝ) (hW : 0 < W) (v h : Pos) :
    fderiv ℝ (velocityJ W) v h =
      (W^2+‖v‖^2)⁻¹ • h - (2*inner ℝ v h/(W^2+‖v‖^2)^2) • v := by
  have hpos : 0 < W^2 + ‖v‖^2 := by nlinarith [sq_nonneg ‖v‖, pow_pos hW 2]
  have hg : HasFDerivAt (fun y : Pos => W^2 + ‖y‖^2) (2 • innerSL ℝ v) v :=
    (hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_add (W^2)
  have hinv := (hasDerivAt_inv hpos.ne').comp_hasFDerivAt v hg
  have hf := hinv.smul (hasFDerivAt_id v)
  change fderiv ℝ (((fun s : ℝ => s⁻¹) ∘ fun z : Pos => W^2 + ‖z‖^2) • (id : Pos → Pos)) v h = _
  rw [hf.fderiv]
  simp [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [sub_eq_add_neg]
  congr 1
  rw [← neg_smul, ← neg_smul]
  congr 1
  ring

/-- B6: radial monotonicity, derivative at zero and exact derivative of J.
These are deterministic calculus lemmas, including x=0. -/
theorem radialLog_facts (ε W : ℝ) (hε : 0 < ε) (hW : 0 < W) :
    ContDiff ℝ 1 (radialLog ε) ∧
    (∀ x y, inner ℝ (x-y) (radialLog ε x-radialLog ε y) ≥ 0) ∧
    (∀ x w, ‖w‖^2/(ε+‖x‖) ≤ inner ℝ w (fderiv ℝ (radialLog ε) x w)) ∧
    (∀ v h, fderiv ℝ (velocityJ W) v h =
      (W^2+‖v‖^2)⁻¹ • h -
        (2*inner ℝ v h/(W^2+‖v‖^2)^2) • v) := by
  refine ⟨radialLog_contDiff ε hε, fun x y => rlog_monotone ε hε x y, fun x w => ?_,
    fun v h => velocityJ_fderiv W hW v h⟩
  by_cases hx : x = 0
  · subst hx
    rw [(rlog_hasFDerivAt_zero ε hε).fderiv]
    simp [div_eq_inv_mul]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  · exact rlog_hessian_ne ε hε x w hx

/-- B7 (D32 complete calculation in BLOCKING-D2b): mixed impulse absorption
on capped prefix. Input block exterior and absolute work supplied by B5,D16;
continued source packing follows from B3/B4. The explicit RHS is II:eq:Y. -/
theorem mixed_impulse_bound (δ σ Cstar C₀ Cocc Cext Cwork : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCs : 0 < Cstar) (hC₀ : 0 < C₀) (hocc : 0 < Cocc) (hext : 0 < Cext) (hw : 0 < Cwork) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.Cstar=Cstar → b.C₀=C₀ →
      b.initial ∈ goodInitial δ σ → 0 ≤ b.len → b.len ≤ blockH N →
    ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
      (blockActive b es t).card ≤ blockBudget b →
      mixedImpulse b es t ≤ blockBudget b*blockH N →
      RegularOccupation b es t Cocc →
      (∀ u ∈ Icc 0 t, ∀ x : Pos,
        ((Finset.univ.filter (fun j => j ∉ initialBlockSet b ∧
            ‖x-continuedPosition b es u j‖ ≤ 2*groupRadius N)).card:ℝ) ≤ Cocc*(logScale N)^3) →
      blockExterior b es t ≤ Cext*blockBudget b*blockH N →
      blockImpulse b es t ≤ Cwork*(blockBudget b:ℝ)^2*bumpW δ N*scatterS δ N →
      let k := (blockBudget b:ℝ)
      let W := bumpW δ N
      let s := scatterS δ N
      let lam := localLambda δ N
      mixedImpulse b es t ≤ C*logScale N^K*k*blockH N*
        (s^2/(W*blockH N)+(1+k*lam)*s^2/groupRadius N+lam+k*lam*s/blockH N) := by
  sorry

end RepulsiveChaos
