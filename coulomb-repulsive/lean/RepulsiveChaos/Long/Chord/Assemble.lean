module
public import RepulsiveChaos.Long.Chord.Base
public import RepulsiveChaos.Long.Chord.Close
public import RepulsiveChaos.Long.Chord.Leave

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Finset
open scoped ENNReal
open Classical

/-- The tent cell of `t` with height `h = heightUnit`-scale lies inside `(0, Hs)`:
the extended long cell has margin `3U > 2U > h`. -/
theorem base_of_cell {h t H s : ℝ} (hh : 0 < h)
    (hE : longCellExtended (heightUnit (heightIndex h)) (longCellIndex (heightUnit (heightIndex h)) t)
      ⊆ Icc 0 (H*s)) : Icc (t-h) (t+h) ⊆ Ioo 0 (H*s) := by
  have hhU : h < 2 * heightUnit (heightIndex h) := norm_height_lt h hh.le
  have hUpos : 0 < heightUnit (heightIndex h) := by unfold heightUnit; positivity
  set U := heightUnit (heightIndex h) with hUdef
  have hLpos : 0 < cellLength U := by unfold cellLength longTheta; positivity
  set L := cellLength U with hLdef
  set c := longCellIndex U t with hcdef
  have hc1 : (c:ℝ) ≤ t / L := by
    rw [hcdef, longCellIndex]; exact Int.floor_le _
  have hc2 : t / L < (c:ℝ) + 1 := by
    rw [hcdef, longCellIndex]; exact Int.lt_floor_add_one _
  have hcL : (c:ℝ) * L ≤ t := (le_div_iff₀ hLpos).1 hc1
  have htL : t < ((c:ℝ) + 1) * L := (div_lt_iff₀ hLpos).1 hc2
  have hA : (c:ℝ) * L - 3 * U ∈ longCellExtended U c :=
    ⟨le_refl _, by nlinarith⟩
  have hB : ((c:ℝ) + 1) * L + 3 * U ∈ longCellExtended U c :=
    ⟨by nlinarith, le_refl _⟩
  have hA0 : 0 ≤ (c:ℝ) * L - 3 * U := (hE hA).1
  have hB0 : ((c:ℝ) + 1) * L + 3 * U ≤ H * s := (hE hB).2
  intro u hu
  exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- The observation measure on a strip, in affine form, with the label weight
(zero on the own label, where the density vanishes). -/
theorem obs_formula {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s t : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i : Fin n)
    (hh : 0 < tentHeight p a H s t i) (C : Fin n → Set ℝ) (hC : ∀ k, MeasurableSet (C k))
    (hCs : ∀ k, C k ⊆ Icc (t - tentHeight p a H s t i) (t + tentHeight p a H s t i))
    (hbase : Icc (t - tentHeight p a H s t i) (t + tentHeight p a H s t i) ⊆ Icc 0 (H*s)) :
    observations p a H s t i {z | z.1 ∈ C z.2} =
      ∑ k, ∫⁻ y, ((fun y : ℝ => t + tentHeight p a H s t i * y) ⁻¹' C k).indicator
        (fun y => if k = i then 0 else ENNReal.ofReal
          (ell p H * tentHeight p a H s t i ^ 2 / tentEta p * (1 - |y|) *
            (1 + scaledR a H (t + tentHeight p a H s t i * y) i k) ^ (-3:ℝ))) y := by
  rw [observations_affine_formula p a ha H s t hH hs i hh C hC hCs]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr (fun y => ?_)
  by_cases hk : k = i
  · subst hk
    have hd : ∀ τ, observationDensity p a H s t k (τ, k) = 0 := by
      intro τ; unfold observationDensity; simp
    simp [Set.indicator_apply, hd]
  · by_cases hy : y ∈ (fun y : ℝ => t + tentHeight p a H s t i * y) ⁻¹' C k
    · have hyI := hCs k hy
      have hyI' : t + tentHeight p a H s t i * y ∈ Icc (t - tentHeight p a H s t i)
          (t + tentHeight p a H s t i) := hyI
      obtain ⟨h1, h2⟩ := hyI'
      have hyy : y ∈ Icc (-1:ℝ) 1 := by
        constructor <;> nlinarith
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, if_neg hk]
      exact density_affine_label p a H s t i k hk y hyy
        (hbase ⟨by linarith, by linarith⟩) hh.le
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]

/-- Total label weight is at most one (L1 mass bound). -/
theorem obs_mass_le_one {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s t : ℝ) (hSp : speedScale p H) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i : Fin n)
    (hh : 0 < tentHeight p a H s t i)
    (hbase : Icc (t - tentHeight p a H s t i) (t + tentHeight p a H s t i) ⊆ Icc 0 (H*s)) :
    ∑ k, ∫⁻ y, (fun y => if k = i then 0 else ENNReal.ofReal
          (ell p H * tentHeight p a H s t i ^ 2 / tentEta p * (1 - |y|) *
            (1 + scaledR a H (t + tentHeight p a H s t i * y) i k) ^ (-3:ℝ))) y ≤ 1 := by
  set h := tentHeight p a H s t i with hhdef
  have hA : 0 ≤ ell p H * h ^ 2 / tentEta p :=
    div_nonneg (mul_nonneg (ell_pos ha H hH).le (sq_nonneg _)) (tentEta_pos ha).le
  have e := obs_formula p a ha H s t hH hs i hh (fun _ => Icc (t-h) (t+h))
    (fun _ => isClosed_Icc.measurableSet) (fun _ => subset_rfl) hbase
  have hpt : ∀ k y, ((fun y : ℝ => t + h * y) ⁻¹' Icc (t-h) (t+h)).indicator
      (fun y => if k = i then 0 else ENNReal.ofReal
        (ell p H * h ^ 2 / tentEta p * (1 - |y|) *
          (1 + scaledR a H (t + h * y) i k) ^ (-3:ℝ))) y =
      (fun y => if k = i then 0 else ENNReal.ofReal
        (ell p H * h ^ 2 / tentEta p * (1 - |y|) *
          (1 + scaledR a H (t + h * y) i k) ^ (-3:ℝ))) y := by
    intro k y
    by_cases hy : y ∈ (fun y : ℝ => t + h * y) ⁻¹' Icc (t-h) (t+h)
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      have hy1 : ¬ |y| ≤ 1 := fun hc => hy ⟨by nlinarith [(abs_le.1 hc).1],
        by nlinarith [(abs_le.1 hc).2]⟩
      split_ifs with hk
      · rfl
      · symm
        apply ENNReal.ofReal_of_nonpos
        have h1 : ell p H * h ^ 2 / tentEta p * (1 - |y|) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hA (by linarith [not_le.1 hy1])
        exact mul_nonpos_of_nonpos_of_nonneg h1
          (Real.rpow_nonneg (by linarith [scaledR_nonneg a H (t + h * y) i k]) _)
  have hsum : ∑ k, ∫⁻ y, (fun y => if k = i then 0 else ENNReal.ofReal
          (ell p H * h ^ 2 / tentEta p * (1 - |y|) *
            (1 + scaledR a H (t + h * y) i k) ^ (-3:ℝ))) y =
      observations p a H s t i {z | z.1 ∈ (fun _ => Icc (t-h) (t+h)) z.2} := by
    rw [e]
    exact Finset.sum_congr rfl fun k _ => lintegral_congr fun y => (hpt k y).symm
  rw [hsum]
  refine le_trans (measure_mono (subset_univ _)) ?_
  rw [observations_univ_eq p a ha H s hH hs t i hh.le]
  apply ENNReal.ofReal_le_one.2
  have ht := ((tent_height_facts p a ha H s hSp hs i).2 t).2.2.1
  rw [div_mul_eq_mul_div, div_le_one (tentEta_pos ha)]
  linarith

/-- Observation mass of the radius ball, bounded by label-wise strip sets (L1). -/
theorem obs_le_sum {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s t : ℝ) (hSp : speedScale p H) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i : Fin n)
    (hh : 0 < tentHeight p a H s t i)
    (hbase : Icc (t - tentHeight p a H s t i) (t + tentHeight p a H s t i) ⊆ Icc 0 (H*s))
    (ρ : ℝ) :
    observations p a H s t i {z | scaledR a H z.1 i z.2 ≤ ρ} ≤
      ∑ k, ∫⁻ y, ({y | scaledR a H (t + tentHeight p a H s t i * y) i k ≤ ρ}).indicator
        (fun y => if k = i then 0 else ENNReal.ofReal
          (ell p H * tentHeight p a H s t i ^ 2 / tentEta p * (1 - |y|) *
            (1 + scaledR a H (t + tentHeight p a H s t i * y) i k) ^ (-3:ℝ))) y := by
  set h := tentHeight p a H s t i with hhdef
  have hcont : ∀ k, ContinuousOn (fun τ => scaledR a H τ i k) (Icc (t-h) (t+h)) :=
    fun k => (scaledR_continuousOn p a ha H s hH hs i k).mono hbase
  set C : Fin n → Set ℝ := fun k => Icc (t-h) (t+h) ∩ (fun τ => scaledR a H τ i k) ⁻¹' Iic ρ
    with hCdef
  have hCm : ∀ k, MeasurableSet (C k) := fun k =>
    ((hcont k).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).measurableSet
  have hCs : ∀ k, C k ⊆ Icc (t-h) (t+h) := fun k => inter_subset_left
  have hsub : {z : ℝ × Fin n | scaledR a H z.1 i z.2 ≤ ρ} ⊆
      {z | z.1 ∈ C z.2} ∪ {z | z.1 ∈ (Icc (t-h) (t+h))ᶜ} := by
    intro z hz
    by_cases hz1 : z.1 ∈ Icc (t-h) (t+h)
    · exact Or.inl ⟨hz1, hz⟩
    · exact Or.inr hz1
  have hout := observations_outside_strip p a ha H s t hH hs i
  refine le_trans (measure_mono hsub) ?_
  refine le_trans (measure_union_le _ _) ?_
  rw [hout, add_zero, obs_formula p a ha H s t hH hs i hh C hCm hCs hbase]
  refine Finset.sum_le_sum fun k _ => lintegral_mono fun y => ?_
  refine Set.indicator_le_indicator_of_subset ?_ (fun _ => by positivity) y
  intro y hy
  exact show scaledR a H (t + h * y) i k ≤ ρ from hy.2

/-- Positions of a full stress configuration at a time in `[0,T]`: scaled relative distance. -/
theorem scaledR_eq_full {n : ℕ} {p : StressParams} {a : StressPaths n} (full : FullStress p a)
    (hfull : full.Valid p a) (H τ : ℝ) (hτ : τ / H ∈ Icc 0 p.T) (i k : Fin n) :
    scaledR a H τ i k = ‖full.paths.x (τ/H) (full.embed i) - full.paths.x (τ/H) (full.embed k)‖ := by
  unfold FullStress.Valid at hfull
  obtain ⟨-, hrest⟩ := hfull
  obtain ⟨-, -, hax⟩ := hrest (τ/H) hτ
  unfold scaledR relR relX
  rw [(hax i).1, (hax k).1]

theorem scaledR_pos_full {n : ℕ} {p : StressParams} {a : StressPaths n} (full : FullStress p a)
    (hfull : full.Valid p a) (H τ : ℝ) (hτ : τ / H ∈ Icc 0 p.T) {i k : Fin n} (hik : i ≠ k) :
    0 < scaledR a H τ i k := by
  have hV := hfull
  unfold FullStress.Valid at hV
  obtain ⟨-, hrest⟩ := hV
  obtain ⟨hd, -, -⟩ := hrest (τ/H) hτ
  rw [scaledR_eq_full full hfull H τ hτ i k]
  exact hd (full.embed i) (full.embed k) (fun h => hik (full.embed.injective h))

/-- Global time-interval membership: `τ ∈ [0, H s]` gives `τ/H ∈ [0, T]`. -/
theorem div_mem_T {p : StressParams} {H s τ : ℝ} (hH : 0 < H) (hs : s ∈ Icc 0 p.T)
    (hτ : τ ∈ Icc 0 (H*s)) : τ / H ∈ Icc 0 p.T := by
  refine ⟨div_nonneg hτ.1 hH.le, ?_⟩
  rw [div_le_iff₀ hH]
  linarith [hτ.2, hs.2, mul_comm H s, mul_le_mul_of_nonneg_left hs.2 hH.le]

/-- Second derivative of a norm of a `C²` curve away from zero. -/
theorem norm_C2_facts {X : ℝ → Pos} (hX : ContDiff ℝ 2 X) {y : ℝ} (hy : X y ≠ 0) :
    HasDerivAt (fun u => ‖X u‖) (deriv (fun u => ‖X u‖) y) y ∧
    HasDerivAt (deriv (fun u => ‖X u‖)) (deriv (deriv (fun u => ‖X u‖)) y) y := by
  set O := {u | X u ≠ 0} with hO
  have hOopen : IsOpen O := isOpen_ne_fun hX.continuous continuous_const
  have hC : ContDiffOn ℝ 2 (fun u => ‖X u‖) O := fun u hu => (ContDiffAt.norm ℝ hX.contDiffAt hu).contDiffWithinAt
  have hD : ContDiffOn ℝ 1 (deriv (fun u => ‖X u‖)) O := hC.deriv_of_isOpen hOopen (by norm_num)
  have hyO : y ∈ O := hy
  constructor
  · exact ((hC.differentiableOn (by norm_num) y hyO).differentiableAt (hOopen.mem_nhds hyO)).hasDerivAt
  · exact ((hD.differentiableOn (by norm_num) y hyO).differentiableAt (hOopen.mem_nhds hyO)).hasDerivAt

/-- Change of variable in the second derivative of an affine reparametrisation. -/
theorem deriv_deriv_affine {F : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (t h : ℝ) {y : ℝ} (hy : t + h * y ∈ U) :
    deriv (deriv (fun y => F (t + h * y))) y = h * h * deriv (deriv F) (t + h * y) := by
  have hcont : Continuous (fun y : ℝ => t + h * y) := by fun_prop
  have hV : IsOpen ((fun y : ℝ => t + h * y) ⁻¹' U) := hU.preimage hcont
  have hVy : y ∈ (fun y : ℝ => t + h * y) ⁻¹' U := hy
  have hFd : ∀ u ∈ U, HasDerivAt F (deriv F u) u := fun u hu =>
    ((hF.differentiableOn (by norm_num) u hu).differentiableAt (hU.mem_nhds hu)).hasDerivAt
  have hDd : ∀ u ∈ U, HasDerivAt (deriv F) (deriv (deriv F) u) u := by
    intro u hu
    have hD : ContDiffOn ℝ 1 (deriv F) U := hF.deriv_of_isOpen hU (by norm_num)
    exact ((hD.differentiableOn (by norm_num) u hu).differentiableAt (hU.mem_nhds hu)).hasDerivAt
  have hφ : ∀ z, HasDerivAt (fun y : ℝ => t + h * y) h z := fun z => by
    simpa using ((hasDerivAt_id z).const_mul h).const_add t
  have h1 : (deriv (fun y => F (t + h * y))) =ᶠ[nhds y] (fun z => deriv F (t + h * z) * h) := by
    filter_upwards [hV.mem_nhds hVy] with z hz
    exact ((hFd _ hz).comp z (hφ z)).deriv
  have h2 : HasDerivAt (fun z => deriv F (t + h * z) * h)
      (deriv (deriv F) (t + h * y) * h * h) y := by
    have := ((hDd _ hy).comp y (hφ y)).mul_const h
    exact this
  rw [h1.deriv_eq, h2.deriv]
  ring

/-- Rank-counting function of the labels is measurable when the distances are continuous. -/
theorem rank_measurable {n : ℕ} (i : Fin n) (v : Fin n → ℝ → ℝ) (hv : ∀ j, Continuous (v j))
    (l : Fin n) :
    Measurable (fun y => ((univ.filter (fun j => j ≠ i ∧ v j y ≤ v l y)).card : ℝ)) := by
  have hfun : (fun y => ((univ.filter (fun j => j ≠ i ∧ v j y ≤ v l y)).card : ℝ)) =
      fun y => ∑ j, (if j ≠ i ∧ v j y ≤ v l y then (1:ℝ) else 0) := by
    funext y
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [hfun]
  refine Finset.measurable_sum _ fun j _ => ?_
  exact Measurable.ite ((MeasurableSet.const (j ≠ i)).inter
      (measurableSet_le (hv j).measurable (hv l).measurable))
    measurable_const measurable_const

/-- The prefix mass is nonnegative. -/
theorem prefixFullM_nonneg {n : ℕ} (p : StressParams) (a : StressPaths n)
    (full : FullStress p a) (H s τ : ℝ) (i : Fin n) : 0 ≤ prefixFullM p a full H s τ i := by
  unfold prefixFullM
  split_ifs
  · unfold localCountM
    exact Finset.sum_nonneg fun j _ =>
      Real.rpow_nonneg (by linarith [scaledR_nonneg full.paths H τ (full.embed i) j]) _
  · exact le_rfl

/-- A point of `[-1,1]` where a continuous function exceeds `c` can be moved into `(-1,1)`. -/
theorem exists_interior_gt {f : ℝ → ℝ} (hf : Continuous f) {c y0 : ℝ}
    (hy0 : y0 ∈ Icc (-1:ℝ) 1) (hc : c < f y0) : ∃ y ∈ Ioo (-1:ℝ) 1, c < f y := by
  have hcl : y0 ∈ closure (Ioo (-1:ℝ) 1) := by
    rw [closure_Ioo (by norm_num)]; exact hy0
  have hev : ∀ᶠ y in nhds y0, c < f y :=
    continuousAt_const.eventually_lt hf.continuousAt hc
  obtain ⟨y, hyt, hyI⟩ := mem_closure_iff_nhds.1 hcl _ hev
  exact ⟨y, hyI, hyt⟩

/-- Labels that stay close (L5/L6 for one label): the dyadic volume with the Green function. -/
theorem label_good_volume (σ c C a0 η α ρ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1) (hc : 0 < c)
    (ha0 : 0 < a0) (hη : 0 < η) (hα : 0 < α) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (r M N : ℝ → ℝ)
    (hr : ∀ y ∈ Icc (-1:ℝ) 1, 0 < r y)
    (hrd : ∀ y ∈ Icc (-1:ℝ) 1, HasDerivAt r (deriv r y) y ∧
      HasDerivAt (deriv r) (deriv (deriv r) y) y)
    (hM : ContinuousOn M (Icc (-1:ℝ) 1)) (hM0 : ∀ y ∈ Icc (-1:ℝ) 1, 0 ≤ M y)
    (hsmall : ∫ y in Icc (-1:ℝ) 1, (1-|y|) * (C*a0*M y) ≤ 1/2)
    (hN : ∀ y ∈ Icc (-1:ℝ) 1, 0 ≤ N y) (hNm : MeasurableSet {y : ℝ | α*η ≤ a0 * N y})
    (hsec : ∀ y ∈ Ioo (-1:ℝ) 1, deriv (deriv r) y ≥
      c*a0*N y*(r y)^(1-σ) - C*a0*M y*r y) :
    volume {y | y ∈ Ioo (-1:ℝ) 1 ∧ r y ≤ ρ ∧ α*η ≤ a0*N y} ≤
      ENNReal.ofReal ((8 + 4/c)/(1-(1/2:ℝ)^(σ/2)) * ρ^(σ/2) / √(α*η)) := by
  have hf : ContinuousOn (fun y => C*a0*M y) (Icc (-1:ℝ) 1) := continuousOn_const.mul hM
  have hfpos : ∀ y ∈ Icc (-1:ℝ) 1, 0 ≤ C*a0*M y := fun y hy =>
    mul_nonneg (mul_nonneg hC ha0.le) (hM0 y hy)
  obtain ⟨g, hg, -, -, hg3, hgeq⟩ := green_neumann (fun y => C*a0*M y) hf hfpos hsmall
  have hg2 : ∀ y, HasDerivAt g (deriv g y) y ∧ HasDerivAt (deriv g) (deriv (deriv g) y) y := by
    intro y
    have hd1 : Differentiable ℝ g := hg.differentiable (by norm_num)
    have hd2 := ((contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1+1) g from hg)).2.2).differentiable
      (by norm_num)
    exact ⟨(hd1 y).hasDerivAt, (hd2 y).hasDerivAt⟩
  exact label_dyadic σ c C a0 η α ρ hσ hσ1 hc ha0 hη hα hρ r g M N hr hrd hg2
    (fun y hy => ⟨(hg3 y hy).1, (hg3 y hy).2.1⟩) hgeq hN hsec hNm

/-- Second derivative along an affine reparametrisation, from a `C²` function on an open set. -/
theorem deriv_deriv_of_eventually {r F : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 2 F U) (t h : ℝ) {y : ℝ} (hy : t + h * y ∈ U)
    (hr : r =ᶠ[nhds y] fun y' => F (t + h * y')) :
    deriv (deriv r) y = h * h * deriv (deriv F) (t + h * y) := by
  rw [hr.deriv.deriv_eq]
  exact deriv_deriv_affine hU hF t h hy

/-- Leaving labels (L8) with the constant weight `A` pulled out. -/
theorem leave_label {X : ℝ → Pos} (hX : ContDiff ℝ 2 X) {δ ρ A : ℝ} (hA : 0 ≤ A)
    (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) (hsm : ρ + δ ≤ 1/8)
    (hint : ∀ b d : ℝ, -1 ≤ b → b < d → d ≤ 1 → (∀ y ∈ Ioo b d, ‖X y‖ < 1/4) →
      ∫ y in Icc b d, (1-|y|) * ‖deriv (deriv X) y‖ ≤ δ)
    (hout : ∃ y ∈ Ioo (-1:ℝ) 1, 1/4 < ‖X y‖) :
    ∫⁻ y, {y | ‖X y‖ ≤ ρ}.indicator
        (fun y => ENNReal.ofReal (A*(1-|y|)*(1+‖X y‖)^(-3:ℝ))) y ≤
      ENNReal.ofReal (128*(ρ+δ)) * ∫⁻ y, ENNReal.ofReal (A*(1-|y|)*(1+‖X y‖)^(-3:ℝ)) := by
  set g : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal ((1-|y|)*(1+‖X y‖)^(-3:ℝ)) with hg
  have hfg : ∀ y, ENNReal.ofReal (A*(1-|y|)*(1+‖X y‖)^(-3:ℝ)) = ENNReal.ofReal A * g y := by
    intro y
    rw [hg]; simp only
    rw [← ENNReal.ofReal_mul hA]; congr 1; ring
  have hSm : MeasurableSet {y | ‖X y‖ ≤ ρ} :=
    measurableSet_le (continuous_norm.comp hX.continuous).measurable measurable_const
  have hIm : MeasurableSet (Ioo (-1:ℝ) 1) := measurableSet_Ioo
  have hzero : ∀ y, y ∉ Ioo (-1:ℝ) 1 → g y = 0 := by
    intro y hy
    have h1 : 1 ≤ |y| := by
      by_contra hc
      push_neg at hc
      exact hy (abs_lt.1 hc)
    rw [hg]; simp only
    apply ENNReal.ofReal_of_nonpos
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (Real.rpow_nonneg (by positivity) _)
  have hI1 : ∫⁻ y, {y | ‖X y‖ ≤ ρ}.indicator
      (fun y => ENNReal.ofReal (A*(1-|y|)*(1+‖X y‖)^(-3:ℝ))) y =
      ∫⁻ y in Ioo (-1:ℝ) 1 ∩ {y | ‖X y‖ ≤ ρ}, ENNReal.ofReal A * g y := by
    rw [← lintegral_indicator (hIm.inter hSm)]
    refine lintegral_congr (fun y => ?_)
    by_cases hy : y ∈ Ioo (-1:ℝ) 1
    · by_cases hyS : ‖X y‖ ≤ ρ
      · simp only [Set.indicator_of_mem (show y ∈ {y | ‖X y‖ ≤ ρ} from hyS),
          Set.indicator_of_mem (show y ∈ Ioo (-1:ℝ) 1 ∩ {y | ‖X y‖ ≤ ρ} from ⟨hy, hyS⟩), hfg]
      · simp only [Set.indicator_of_notMem (show y ∉ {y | ‖X y‖ ≤ ρ} from hyS),
          Set.indicator_of_notMem (show y ∉ Ioo (-1:ℝ) 1 ∩ {y | ‖X y‖ ≤ ρ} from
            fun h => hyS h.2)]
    · have hn : y ∉ Ioo (-1:ℝ) 1 ∩ {y | ‖X y‖ ≤ ρ} := fun h => hy h.1
      simp only [Set.indicator_of_notMem hn]
      rw [Set.indicator_apply]
      split_ifs with hyS
      · rw [hfg, hzero y hy, mul_zero]
      · rfl
  have hI2 : ∫⁻ y, ENNReal.ofReal (A*(1-|y|)*(1+‖X y‖)^(-3:ℝ)) =
      ∫⁻ y in Ioo (-1:ℝ) 1, ENNReal.ofReal A * g y := by
    rw [← lintegral_indicator hIm]
    refine lintegral_congr (fun y => ?_)
    by_cases hy : y ∈ Ioo (-1:ℝ) 1
    · rw [Set.indicator_of_mem hy, hfg]
    · rw [Set.indicator_of_notMem hy, hfg, hzero y hy, mul_zero]
  have hL := leave_weight hX hρ hδ hsm hint hout
  rw [hI1, hI2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ENNReal.ofReal A * ∫⁻ y in Ioo (-1:ℝ) 1 ∩ {y | ‖X y‖ ≤ ρ}, g y
      ≤ ENNReal.ofReal A * (ENNReal.ofReal (128*(ρ+δ)) * ∫⁻ y in Ioo (-1:ℝ) 1, g y) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
    _ = ENNReal.ofReal (128*(ρ+δ)) * (ENNReal.ofReal A * ∫⁻ y in Ioo (-1:ℝ) 1, g y) := by ring

/-- Hint for `affine_green_error` on a component `(b,d)` where `‖X‖ < 1/4`. -/
theorem hint_of_bound {X : ℝ → Pos} (hX : ContDiff ℝ 2 X) {M : ℝ → ℝ}
    (hM : ContinuousOn M (Icc (-1:ℝ) 1)) (hM0 : ∀ y ∈ Icc (-1:ℝ) 1, 0 ≤ M y)
    {K δ0 : ℝ} (hK : 0 ≤ K)
    (hbd_r : ∀ y ∈ Icc (-1:ℝ) 1, ‖X y‖ ≤ 1/4 → ‖deriv (deriv X) y‖ ≤ K * M y)
    (hbud : ∫ y in Icc (-1:ℝ) 1, (1-|y|) * M y ≤ δ0) :
    ∀ b d : ℝ, -1 ≤ b → b < d → d ≤ 1 → (∀ y ∈ Ioo b d, ‖X y‖ < 1/4) →
      ∫ y in Icc b d, (1-|y|) * ‖deriv (deriv X) y‖ ≤ K * δ0 := by
  intro b d hb hbd hd hlt
  refine chord_hint_bound hX hM hM0 hK hb hbd hd (fun y hy => ?_) hbud
  have hsub : Icc b d ⊆ closure (Ioo b d) := by rw [closure_Ioo hbd.ne]
  have hcont : Continuous (fun y => ‖X y‖) := continuous_norm.comp hX.continuous
  have hle : y ∈ closure {x | ‖X x‖ < 1/4} :=
    closure_mono (fun z hz => hlt z hz) (hsub hy)
  have hyr : ‖X y‖ ≤ 1/4 := closure_lt_subset_le hcont continuous_const hle
  exact hbd_r y ⟨by linarith [hy.1], by linarith [hy.2]⟩ hyr

/-- Counting labels: `#G ≤ 4/A` from the mass bound and the lower weight on `[-1/2,1/2]`. -/
theorem card_le_of_mass {n : ℕ} (G : Finset (Fin n)) (W : Fin n → ℝ → ℝ≥0∞) {A : ℝ} (hA : 0 < A)
    (hG : ∀ k ∈ G, ∀ y ∈ Icc (-1/2:ℝ) (1/2), ENNReal.ofReal (A/4) ≤ W k y)
    (hmass : ∑ k, ∫⁻ y, W k y ≤ 1) :
    (G.card : ℝ) ≤ 4 / A := by
  have hJ : ∀ k ∈ G, ENNReal.ofReal (A/4) ≤ ∫⁻ y, W k y := by
    intro k hk
    have h1 : ∫⁻ y in Icc (-1/2:ℝ) (1/2), ENNReal.ofReal (A/4) ≤
        ∫⁻ y in Icc (-1/2:ℝ) (1/2), W k y :=
      setLIntegral_mono' measurableSet_Icc (fun y hy => hG k hk y hy)
    rw [setLIntegral_const, Real.volume_Icc] at h1
    have h2 : ∫⁻ y in Icc (-1/2:ℝ) (1/2), W k y ≤ ∫⁻ y, W k y :=
      MeasureTheory.setLIntegral_le_lintegral _ _
    have hv : ENNReal.ofReal (1/2 - -1/2) = 1 := by norm_num
    rw [hv, mul_one] at h1
    exact h1.trans h2
  have hsum : ∑ k ∈ G, ∫⁻ y, W k y ≤ 1 :=
    (Finset.sum_le_sum_of_subset (Finset.subset_univ G)).trans hmass
  have hG2 : ∑ k ∈ G, ENNReal.ofReal (A/4) ≤ 1 :=
    (Finset.sum_le_sum hJ).trans hsum
  rw [Finset.sum_const, nsmul_eq_mul] at hG2
  have hc : ((G.card : ℝ≥0∞)) * ENNReal.ofReal (A/4) = ENNReal.ofReal ((G.card : ℝ) * (A/4)) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [hc] at hG2
  have hr := ENNReal.ofReal_le_one.1 hG2
  rw [le_div_iff₀ hA]
  linarith

end RepulsiveChaos
