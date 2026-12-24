module

public import VPFPChaos.Remark3.Approx
public import VPFPChaos.Remark3.Trace
public import VPFPChaos.Remark3.Weak
public import VPFPChaos.Remark3.Field

/-! # Moment bounds of Remark 3 (L303-318 of `VPFP-rev1.tex`)

The truncated tenth moment `m_R`, its integral inequality, its bounds, its rate bound, continuity,
initial value, and the Riccati comparison. Statements are copied verbatim from
`harness/blueprint/lean/Remark3.lean`. -/

@[expose] public section

namespace VPFPChaos.Remark3

open CoulombCutoff MeasureTheory Set Filter Topology Asymptotics
open VPFPChaos
open scoped NNReal ENNReal

variable {I : Interaction} {T : ℝ≥0} {fIn : Phase → ℝ} {h : ℝ → Phase → ℝ}


/-- A nonnegative measurable function with finite lintegral on the domain is integrable there. -/
lemma integrable_dom_of_lintegral {G : Geometry} {f : Phase → ℝ} (hm : Measurable f) (h0 : ∀ z, 0 ≤ f z)
    (hfin : ∫⁻ z in G.domain, ENNReal.ofReal (f z) ≠ ⊤) :
    Integrable f (volume.restrict G.domain) := by
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)]
  exact lt_top_iff_ne_top.2 hfin

/-- The integral over the domain of a nonnegative integrable function with unit lintegral is `1`. -/
lemma integral_dom_eq_one_of {G : Geometry} {f : Phase → ℝ} (hi : Integrable f (volume.restrict G.domain))
    (h0 : ∀ z, 0 ≤ f z) (h1 : ∫⁻ z in G.domain, ENNReal.ofReal (f z) = 1) :
    ∫ z in G.domain, f z = 1 := by
  have key := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)
  rw [h1] at key
  exact ENNReal.ofReal_eq_one.1 key

/-- The weight `phiR` is nonnegative. -/
lemma phiR_nonneg (R : ℝ) (z : Phase) : 0 ≤ phiR R z := le_max_left _ _

/-- The weight `phiR` is bounded by `R ^ 10`. -/
lemma phiR_le (R : ℝ) (z : Phase) : phiR R z ≤ R ^ 10 := by
  unfold phiR
  refine max_le (by positivity) ?_
  linarith [show (0 : ℝ) ≤ ‖z.2‖ ^ 10 from pow_nonneg (norm_nonneg _) 10]

/-- Pointwise identity: `phiR (min a Λ) = R^10 q - |v|^10 q` with `q` the truncation `qTr`. -/
lemma phiR_min_eq (Λ R : ℝ) (hR : 2 ≤ R) (h : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) :
    phiR R z * min (h t z) Λ = R ^ 10 * qTr Λ R h t z - ‖z.2‖ ^ 10 * qTr Λ R h t z := by
  unfold phiR qTr
  by_cases hv : ‖z.2‖ < R
  · have h1 : ‖z.2‖ ^ 10 ≤ R ^ 10 := pow_le_pow_left₀ (norm_nonneg _) hv.le 10
    rw [if_pos hv, max_eq_right (by linarith)]
    ring
  · have hv' : R ≤ ‖z.2‖ := le_of_not_gt hv
    have h1 : R ^ 10 ≤ ‖z.2‖ ^ 10 := pow_le_pow_left₀ (by linarith) hv' 10
    rw [if_neg hv, max_eq_left (by linarith)]
    ring

/-- The truncation `qTr` is bounded by `h` and nonnegative. -/
lemma qTr_le_h {Λ R : ℝ} (hΛ : 0 < Λ) {h : ℝ → Phase → ℝ} {t : ℝ} (hh0 : ∀ z, 0 ≤ h t z) (z : Phase) :
    0 ≤ qTr Λ R h t z ∧ qTr Λ R h t z ≤ h t z := by
  unfold qTr
  split_ifs
  · exact ⟨le_min (hh0 z) hΛ.le, min_le_left _ _⟩
  · exact ⟨le_rfl, hh0 z⟩

/-- `|min g Λ| ≤ |g|` for `Λ ≥ 0`. -/
lemma abs_min_le_abs' {Λ : ℝ} (hΛ : 0 ≤ Λ) (g : ℝ) : |min g Λ| ≤ |g| := by
  rw [abs_le]
  exact ⟨le_min (neg_abs_le g) (by linarith [abs_nonneg g]), (min_le_left g Λ).trans (le_abs_self g)⟩

/-- Weighted L¹ stability: `g ↦ ∫ phiR · min(g, Λ)` is continuous for L¹ convergence (`Λ ≥ 0`). -/
lemma phiR_min_tendsto {G : Geometry} {Λ R : ℝ} (hΛ : 0 ≤ Λ) {ι : Type*} {l : Filter ι}
    {u : ι → Phase → ℝ} {v : Phase → ℝ} (hv : Integrable v (volume.restrict G.domain)) (hvm : Measurable v)
    (hu : ∀ᶠ t in l, Integrable (u t) (volume.restrict G.domain) ∧ Measurable (u t))
    (hL1 : Tendsto (fun t => ∫ z in G.domain, |u t z - v z|) l (𝓝 0)) :
    Tendsto (fun t => ∫ z in G.domain, phiR R z * min (u t z) Λ) l
      (𝓝 (∫ z in G.domain, phiR R z * min (v z) Λ)) := by
  have hphim : Measurable (phiR R) :=
    measurable_const.max (measurable_const.sub ((measurable_snd.norm).pow_const 10))
  have hFint : ∀ g : Phase → ℝ, Integrable g (volume.restrict G.domain) → Measurable g →
      Integrable (fun z => phiR R z * min (g z) Λ) (volume.restrict G.domain) := by
    intro g hg hgm
    refine Integrable.mono' (hg.abs.const_mul (R ^ 10))
      (hphim.mul (hgm.min measurable_const)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (phiR_nonneg R z)]
    exact mul_le_mul (phiR_le R z) (abs_min_le_abs' hΛ (g z)) (abs_nonneg _) (by positivity)
  have pt : ∀ (a b : ℝ) (z : Phase), ‖phiR R z * min a Λ - phiR R z * min b Λ‖ ≤ R ^ 10 * |a - b| := by
    intro a b z
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (phiR_nonneg R z)]
    refine mul_le_mul (phiR_le R z) ?_ (abs_nonneg _) (by positivity)
    exact (abs_min_sub_min_le_max _ _ _ _).trans (by rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)])
  rw [← tendsto_sub_nhds_zero_iff]
  have hbd : ∀ᶠ t in l, ‖(∫ z in G.domain, phiR R z * min (u t z) Λ)
      - ∫ z in G.domain, phiR R z * min (v z) Λ‖ ≤ R ^ 10 * ∫ z in G.domain, |u t z - v z| := by
    filter_upwards [hu] with t ht
    have hI : Integrable (fun z => |u t z - v z|) (volume.restrict G.domain) := (ht.1.sub hv).abs
    rw [← integral_sub (hFint _ ht.1 ht.2) (hFint _ hv hvm), ← integral_const_mul]
    calc _ ≤ ∫ z in G.domain, ‖phiR R z * min (u t z) Λ - phiR R z * min (v z) Λ‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z in G.domain, R ^ 10 * |u t z - v z| :=
          integral_mono_of_nonneg (ae_of_all _ fun z => norm_nonneg _) (hI.const_mul _)
            (ae_of_all _ fun z => pt _ _ z)
  have hlim : Tendsto (fun t => R ^ 10 * ∫ z in G.domain, |u t z - v z|) l (𝓝 0) := by
    simpa using hL1.const_mul (R ^ 10)
  exact squeeze_zero_norm' hbd hlim

/-- Integrability and measurability on the domain of the slice `h s` for `s ∈ (0,T)`. -/
lemma slice_integrable_meas (hS : IsSmoothProbSolution I T fIn h) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) T) :
    Integrable (h s) (volume.restrict I.geom.domain) ∧ Measurable (h s) := by
  have hm : Measurable (h s) := (slice_contDiff hS hs).continuous.measurable
  exact ⟨integrable_dom_of_lintegral hm (hS.nonneg s hs)
    (by rw [hS.mass s hs]; exact ENNReal.one_ne_top), hm⟩

/-- For a smooth solution, `s ↦ h s` is `L¹` continuous at each `t0 ∈ (0,T)` on the domain. -/
lemma L1_slice_cont (hS : IsSmoothProbSolution I T fIn h) {t0 : ℝ} (ht0 : t0 ∈ Ioo (0 : ℝ) T) :
    Tendsto (fun s => ∫ z in I.geom.domain, |h s z - h t0 z|) (𝓝[Ioo 0 T] t0) (𝓝 0) := by
  have hpt : ∀ a b : ℝ, |a - b| = a + b - 2 * min a b := by
    intro a b
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab, abs_sub_comm, abs_of_nonneg (by linarith)]; ring
    · rw [min_eq_right hab, abs_of_nonneg (by linarith)]; ring
  have hh0 : ∀ s ∈ Ioo (0 : ℝ) T, ∀ z, 0 ≤ h s z := fun s hs => hS.nonneg s hs
  have hm : ∀ s ∈ Ioo (0 : ℝ) T, Measurable (h s) := fun s hs => (slice_contDiff hS hs).continuous.measurable
  have hint : ∀ s ∈ Ioo (0 : ℝ) T, Integrable (h s) (volume.restrict I.geom.domain) := fun s hs =>
    integrable_dom_of_lintegral (hm s hs) (hh0 s hs) (by rw [hS.mass s hs]; exact ENNReal.one_ne_top)
  have hmass : ∀ s ∈ Ioo (0 : ℝ) T, ∫ z in I.geom.domain, h s z = 1 := fun s hs =>
    integral_dom_eq_one_of (hint s hs) (hh0 s hs) (hS.mass s hs)
  have hmin_int : ∀ s ∈ Ioo (0 : ℝ) T,
      Integrable (fun z => min (h s z) (h t0 z)) (volume.restrict I.geom.domain) := by
    intro s hs
    refine Integrable.mono' (hint t0 ht0) ((hm s hs).min (hm t0 ht0)).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (le_min (hh0 s hs z) (hh0 t0 ht0 z))]
    exact min_le_right _ _
  have hEq : ∀ᶠ s in 𝓝[Ioo 0 T] t0, ∫ z in I.geom.domain, |h s z - h t0 z|
      = 1 + 1 - 2 * ∫ z in I.geom.domain, min (h s z) (h t0 z) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hA : Integrable (fun z => h s z + h t0 z) (volume.restrict I.geom.domain) :=
      (hint s hs).add (hint t0 ht0)
    have hB : Integrable (fun z => 2 * min (h s z) (h t0 z)) (volume.restrict I.geom.domain) :=
      (hmin_int s hs).const_mul 2
    simp_rw [hpt]
    rw [integral_sub hA hB, integral_add (hint s hs) (hint t0 ht0), integral_const_mul,
      hmass s hs, hmass t0 ht0]
  have hDCT : Tendsto (fun s => ∫ z in I.geom.domain, min (h s z) (h t0 z)) (𝓝[Ioo 0 T] t0)
      (𝓝 (∫ z in I.geom.domain, min (h t0 z) (h t0 z))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => h t0 z) ?_ ?_ (hint t0 ht0) ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ((hm s hs).min (hm t0 ht0)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      refine ae_of_all _ fun z => ?_
      rw [Real.norm_of_nonneg (le_min (hh0 s hs z) (hh0 t0 ht0 z))]
      exact min_le_right _ _
    · refine ae_of_all _ fun z => ?_
      have hc : Tendsto (fun s => h s z) (𝓝[Ioo 0 T] t0) (𝓝 (h t0 z)) := by
        have hcs : ContinuousOn (fun s => h s z) (Ioo 0 T) :=
          (hS.smooth.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
            (fun s hs => ⟨hs, mem_univ _⟩))
        exact hcs t0 ht0
      exact hc.min tendsto_const_nhds
  have hlim : Tendsto (fun s => 1 + 1 - 2 * ∫ z in I.geom.domain, min (h s z) (h t0 z)) (𝓝[Ioo 0 T] t0)
      (𝓝 (1 + 1 - 2 * ∫ z in I.geom.domain, min (h t0 z) (h t0 z))) :=
    (tendsto_const_nhds (x := (1 : ℝ) + 1)).sub (hDCT.const_mul 2)
  have hval : (1 : ℝ) + 1 - 2 * ∫ z in I.geom.domain, min (h t0 z) (h t0 z) = 0 := by
    simp only [min_self]
    rw [hmass t0 ht0]
    norm_num
  rw [hval] at hlim
  exact hlim.congr' (by filter_upwards [hEq] with s hs; exact hs.symm)

/-- The weight `phiR R` is measurable. -/
lemma phiR_measurable (R : ℝ) : Measurable (phiR R) :=
  measurable_const.max (measurable_const.sub ((measurable_snd.norm).pow_const 10))

/-- The closed interval between two points of `(0,T)` lies in `(0,T)` (real version). -/
lemma uIcc_mem_Ioo_real {a b T : ℝ} (ha : a ∈ Ioo (0 : ℝ) T) (hb : b ∈ Ioo (0 : ℝ) T) :
    uIcc a b ⊆ Ioo (0 : ℝ) T := by
  intro y hy
  rw [Set.mem_uIcc] at hy
  rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

/-- `deriv (deriv Φ) = iteratedDeriv 2 Φ` for real functions. -/
lemma deriv_deriv_eq_iter2 (Φ : ℝ → ℝ) (s : ℝ) : deriv (deriv Φ) s = iteratedDeriv 2 Φ s := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

/-- First derivative of `a · Φ ∘ g` in a direction. -/
lemma fderiv_chain1 (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (a : ℝ) (g : Pos → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (y b : Pos) :
    fderiv ℝ (fun w => a * Φ (g w)) y b = a * (deriv Φ (g y) * fderiv ℝ g y b) := by
  have hΦd : Differentiable ℝ Φ := hΦ.differentiable (by simp)
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have h1 : HasFDerivAt (fun w => Φ (g w)) (deriv Φ (g y) • fderiv ℝ g y) y :=
    (hΦd (g y)).hasDerivAt.comp_hasFDerivAt y (hgd y).hasFDerivAt
  rw [(h1.const_mul a).fderiv]
  simp [smul_eq_mul]

/-- Second directional derivative of `a · Φ ∘ g`. -/
lemma fderiv_fderiv_chain (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (a : ℝ) (g : Pos → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (v b : Pos) :
    fderiv ℝ (fderiv ℝ (fun w => a * Φ (g w))) v b b
      = a * (deriv (deriv Φ) (g v) * (fderiv ℝ g v b) ^ 2
          + deriv Φ (g v) * fderiv ℝ (fderiv ℝ g) v b b) := by
  have hW : ContDiff ℝ (⊤ : ℕ∞) (fun w => a * Φ (g w)) := contDiff_const.mul (hΦ.comp hg)
  have hΦ' : ContDiff ℝ (⊤ : ℕ∞) (deriv Φ) := (contDiff_infty_iff_deriv.1 hΦ).2
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hgfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) := hg.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  have hA : HasFDerivAt (fun y => deriv Φ (g y)) (deriv (deriv Φ) (g v) • fderiv ℝ g v) v :=
    ((hΦ'.differentiable (by simp)) (g v)).hasDerivAt.comp_hasFDerivAt v (hgd v).hasFDerivAt
  have hB := (hgfd.differentiable (by simp) v).hasFDerivAt.clm_apply (hasFDerivAt_const b v)
  have hP : HasFDerivAt (fun y => deriv Φ (g y) * fderiv ℝ g y b) _ v := hA.mul hB
  have hfin := hP.const_mul a
  rw [← fderiv_apply_self _ hW v b]
  have hfun : (fun y => fderiv ℝ (fun w => a * Φ (g w)) y b)
      = fun y => a * (deriv Φ (g y) * fderiv ℝ g y b) := funext fun y => fderiv_chain1 Φ hΦ a g hg y b
  rw [hfun, hfin.fderiv]
  simp [smul_eq_mul, mul_add, mul_left_comm]
  ring


/-- Derivative of `x ↦ (‖x‖^2)^k`. -/
lemma normsq_pow_hasFDerivAt (k : ℕ) (w : Pos) :
    HasFDerivAt (fun x : Pos => (‖x‖ ^ 2) ^ k) ((k * (‖w‖ ^ 2) ^ (k - 1) * 2) • innerSL ℝ w) w := by
  have h := ((hasFDerivAt_id w).norm_sq).pow k
  refine h.congr_fderiv ?_
  ext u
  simp [innerSL_apply_apply]
  ring

lemma norm10_eq (x : Pos) : ‖x‖ ^ 10 = (‖x‖ ^ 2) ^ 5 := by rw [← pow_mul]

lemma norm8_eq (x : Pos) : ‖x‖ ^ 8 = (‖x‖ ^ 2) ^ 4 := by rw [← pow_mul]

lemma norm6_eq (x : Pos) : ‖x‖ ^ 6 = (‖x‖ ^ 2) ^ 3 := by rw [← pow_mul]

/-- First derivative of `c(w) = R^10 - ‖w‖^10`. -/
lemma fderiv_c (R : ℝ) (w b : Pos) :
    fderiv ℝ (fun x : Pos => R ^ 10 - ‖x‖ ^ 10) w b = -(10 * ‖w‖ ^ 8 * inner ℝ w b) := by
  have e : (fun x : Pos => R ^ 10 - ‖x‖ ^ 10) = fun x => R ^ 10 - (‖x‖ ^ 2) ^ 5 :=
    funext fun x => by rw [norm10_eq]
  rw [e, ((normsq_pow_hasFDerivAt 5 w).const_sub (R ^ 10)).fderiv]
  simp only [innerSL_apply_apply, norm8_eq]
  simp
  left
  ring

/-- Second directional derivative of `c(w) = R^10 - ‖w‖^10`. -/
lemma fderiv_fderiv_c (R : ℝ) (w b : Pos) :
    fderiv ℝ (fderiv ℝ (fun x : Pos => R ^ 10 - ‖x‖ ^ 10)) w b b
      = -(10 * (8 * ‖w‖ ^ 6 * (inner ℝ w b) ^ 2 + ‖w‖ ^ 8 * ‖b‖ ^ 2)) := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => R ^ 10 - ‖x‖ ^ 10) := by
    refine contDiff_const.sub ?_
    have e : (fun x : Pos => ‖x‖ ^ 10) = fun x => (‖x‖ ^ 2) ^ 5 := funext norm10_eq
    rw [e]
    exact ((contDiff_norm_sq ℝ).pow 5)
  rw [← fderiv_apply_self _ hc w b]
  have hfun : (fun y => fderiv ℝ (fun x : Pos => R ^ 10 - ‖x‖ ^ 10) y b)
      = fun y => -(10 * ((‖y‖ ^ 2) ^ 4 * inner ℝ y b)) := by
    funext y
    rw [fderiv_c R y b, norm8_eq]
    ring
  rw [hfun]
  have hI : HasFDerivAt (fun y : Pos => inner ℝ y b) (innerSL ℝ b) w := by
    have e : (fun y : Pos => inner ℝ y b) = fun y => innerSL ℝ b y :=
      funext fun y => real_inner_comm b y
    rw [e]
    exact (innerSL ℝ b).hasFDerivAt
  have hP : HasFDerivAt (fun y : Pos => -(10 * ((‖y‖ ^ 2) ^ 4 * inner ℝ y b))) _ w :=
    (((normsq_pow_hasFDerivAt 4 w).mul hI).const_mul (10 : ℝ)).neg
  rw [hP.fderiv]
  simp [innerSL_apply_apply, real_inner_self_eq_norm_sq, norm6_eq]
  ring

/-- Parseval: `∑ ⟪v, b_i⟫² = ‖v‖²` in the standard orthonormal basis. -/
lemma parseval_sq (v : Pos) :
    ∑ i, (inner ℝ v (stdOrthonormalBasis ℝ Pos i)) ^ 2 = ‖v‖ ^ 2 := by
  have h := (stdOrthonormalBasis ℝ Pos).sum_inner_mul_inner v v
  rw [real_inner_self_eq_norm_sq] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm, sq]

/-- The Laplacian of `c(w) = R^10 - ‖w‖^10` is `-110 ‖v‖^8`. -/
lemma laplacian_c (R : ℝ) (v : Pos) :
    Laplacian.laplacian (fun x : Pos => R ^ 10 - ‖x‖ ^ 10) v = -110 * ‖v‖ ^ 8 := by
  rw [laplacian_eq_sum_second]
  simp only [fderiv_fderiv_c]
  have hn : ∑ i, ‖stdOrthonormalBasis ℝ Pos i‖ ^ 2 = 3 := by
    have hfr : Module.finrank ℝ Pos = 3 := finrank_euclideanSpace_fin
    simp [OrthonormalBasis.norm_eq_one, hfr]
  have hs : ∑ i, (-(10 * (8 * ‖v‖ ^ 6 * (inner ℝ v (stdOrthonormalBasis ℝ Pos i)) ^ 2
      + ‖v‖ ^ 8 * ‖stdOrthonormalBasis ℝ Pos i‖ ^ 2)))
      = -(10 * (8 * ‖v‖ ^ 6 * ∑ i, (inner ℝ v (stdOrthonormalBasis ℝ Pos i)) ^ 2
        + ‖v‖ ^ 8 * ∑ i, ‖stdOrthonormalBasis ℝ Pos i‖ ^ 2)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [hs, parseval_sq, hn]
  have : ‖v‖ ^ 6 * ‖v‖ ^ 2 = ‖v‖ ^ 8 := by ring
  linear_combination (-10 : ℝ) * (8 * this)


/-- Laplacian of `a · Φ(c(w))`, `c(w) = R^10 - ‖w‖^10`, in the standard basis. -/
lemma laplacian_chain_c (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (a R : ℝ) (v : Pos) :
    Laplacian.laplacian (fun w : Pos => a * Φ (R ^ 10 - ‖w‖ ^ 10)) v
      = a * (deriv (deriv Φ) (R ^ 10 - ‖v‖ ^ 10)
            * ∑ i, (fderiv ℝ (fun x : Pos => R ^ 10 - ‖x‖ ^ 10) v (stdOrthonormalBasis ℝ Pos i)) ^ 2
          + deriv Φ (R ^ 10 - ‖v‖ ^ 10) * (-110 * ‖v‖ ^ 8)) := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => R ^ 10 - ‖x‖ ^ 10) := by
    refine contDiff_const.sub ?_
    have e : (fun x : Pos => ‖x‖ ^ 10) = fun x => (‖x‖ ^ 2) ^ 5 := funext norm10_eq
    rw [e]
    exact ((contDiff_norm_sq ℝ).pow 5)
  have hL := laplacian_eq_sum_second (fun x : Pos => R ^ 10 - ‖x‖ ^ 10) v
  rw [laplacian_c] at hL
  rw [laplacian_eq_sum_second]
  have key : ∀ i, fderiv ℝ (fderiv ℝ (fun w : Pos => a * Φ (R ^ 10 - ‖w‖ ^ 10))) v
      (stdOrthonormalBasis ℝ Pos i) (stdOrthonormalBasis ℝ Pos i)
      = a * (deriv (deriv Φ) (R ^ 10 - ‖v‖ ^ 10)
          * (fderiv ℝ (fun x : Pos => R ^ 10 - ‖x‖ ^ 10) v (stdOrthonormalBasis ℝ Pos i)) ^ 2
        + deriv Φ (R ^ 10 - ‖v‖ ^ 10)
          * fderiv ℝ (fderiv ℝ (fun x : Pos => R ^ 10 - ‖x‖ ^ 10)) v
              (stdOrthonormalBasis ℝ Pos i) (stdOrthonormalBasis ℝ Pos i)) :=
    fun i => fderiv_fderiv_chain Φ hΦ a (fun x : Pos => R ^ 10 - ‖x‖ ^ 10) hc v _
  rw [Finset.sum_congr rfl fun i _ => key i]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← hL]

/-- `Φ' = 0` on `(-∞, 0]` when `Φ = 0` there and `Φ'` is continuous. -/
lemma deriv_eq_zero_of_le (Φ : ℝ → ℝ) (hΦc : Continuous (deriv Φ)) (hΦ0 : ∀ s, s ≤ 0 → Φ s = 0)
    (s : ℝ) (hs : s ≤ 0) : deriv Φ s = 0 := by
  rcases lt_or_eq_of_le hs with hlt | heq
  · have hev : Φ =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      exact hΦ0 x (le_of_lt hx)
    rw [hev.deriv_eq, deriv_const]
  · subst heq
    have h1 : Tendsto (deriv Φ) (𝓝[<] 0) (𝓝 (deriv Φ 0)) :=
      (hΦc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (deriv Φ) (𝓝[<] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hev : Φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds (show x < 0 from hx)] with y hy
        exact hΦ0 y (le_of_lt hy)
      exact (hev.deriv_eq.trans (deriv_const x 0)).symm
    exact tendsto_nhds_unique h1 h2

/-- For `0 ≤ s`: `0 ≤ Φ s ≤ s` when `Φ = 0` on `(-∞,0]` and `0 ≤ Φ' ≤ 1`. -/
lemma Phi_bounds (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ0 : ∀ s, s ≤ 0 → Φ s = 0)
    (hΦ1 : ∀ s, 0 ≤ deriv Φ s ∧ deriv Φ s ≤ 1) (s : ℝ) (hs : 0 ≤ s) :
    0 ≤ Φ s ∧ Φ s ≤ s := by
  have hd : Differentiable ℝ Φ := hΦ.differentiable (by simp)
  have hmono : MonotoneOn Φ (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hd.continuous.continuousOn hd.differentiableOn
      (fun x _ => (hΦ1 x).1)
  have hf : ∀ x, deriv (fun y => y - Φ y) x = 1 - deriv Φ x := fun x =>
    ((hasDerivAt_id' x).sub (hd x).hasDerivAt).deriv
  have hmono2 : MonotoneOn (fun y => y - Φ y) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (differentiable_id.sub hd).continuous.continuousOn
      (differentiable_id.sub hd).differentiableOn (fun x _ => by rw [hf]; linarith [(hΦ1 x).2])
  have h0 := hΦ0 0 le_rfl
  constructor
  · have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hs) hs
    linarith
  · have := hmono2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hs) hs
    simp only at this
    linarith


/-- `χ · Y ≥ -N` for `0 ≤ χ ≤ 1`, `N ≥ 0`, `Y ≥ -N`. -/
lemma mul_bound_aux {χ Y N : ℝ} (h0 : 0 ≤ χ) (h1 : χ ≤ 1) (hN : 0 ≤ N) (hY : -N ≤ Y) :
    -N ≤ χ * Y := by
  nlinarith [mul_nonneg h0 (show 0 ≤ Y + N by linarith), mul_nonneg (sub_nonneg.2 h1) hN]


/-- Pointwise lower bound for `pdeOp` of the test `χ(x) Φ(R^{10} - |v|^{10})`: the Laplacian of the test has the favourable
sign on the boundary (`Φ'' ≥ 0`) and `Δ|v|^{10} = 110 |v|^8`. -/
theorem pdeOp_lower (I : Interaction) (R : ℝ) (hR : 0 ≤ R) (Φ : ℝ → ℝ) (E : Pos → Pos) (χ' : Pos → ℝ)
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ0 : ∀ s, s ≤ 0 → Φ s = 0) (hΦ1 : ∀ s, 0 ≤ deriv Φ s ∧ deriv Φ s ≤ 1)
    (hΦ2 : ∀ s, 0 ≤ iteratedDeriv 2 Φ s) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ') (hχ0 : ∀ x, 0 ≤ χ' x) (hχ1 : ∀ x, χ' x ≤ 1)
    (z : Phase) :
    -(if ‖z.2‖ < R then R ^ 11 * ‖gradient χ' z.1‖ + 10 * ‖E z.1‖ * ‖z.2‖ ^ 9 + 110 * I.σ * ‖z.2‖ ^ 8 else 0)
      ≤ pdeOp I E (fun w : Phase => χ' w.1 * Φ (R ^ 10 - ‖w.2‖ ^ 10)) z := by
  have hΦc : Continuous (deriv Φ) := hΦ.continuous_deriv (by simp)
  have hχd : Differentiable ℝ χ' := hχ.differentiable (by simp)
  have hcg : ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => R ^ 10 - ‖x‖ ^ 10) := by
    refine contDiff_const.sub ?_
    have e : (fun x : Pos => ‖x‖ ^ 10) = fun x => (‖x‖ ^ 2) ^ 5 := funext norm10_eq
    rw [e]
    exact ((contDiff_norm_sq ℝ).pow 5)
  have hσ : 0 ≤ I.σ := I.σ_pos.le
  have hDD : ∀ s, 0 ≤ deriv (deriv Φ) s := fun s => by
    rw [deriv_deriv_eq_iter2]
    exact hΦ2 s
  have hSnn : ∀ v : Pos, 0 ≤ ∑ i, (fderiv ℝ (fun x : Pos => R ^ 10 - ‖x‖ ^ 10) v
      (stdOrthonormalBasis ℝ Pos i)) ^ 2 := fun v => Finset.sum_nonneg fun i _ => sq_nonneg _
  unfold pdeOp
  dsimp only
  rw [inner_gradient_eq_fderiv, inner_gradient_eq_fderiv]
  have hT1 : fderiv ℝ (fun y : Pos => χ' y * Φ (R ^ 10 - ‖z.2‖ ^ 10)) z.1 z.2
      = Φ (R ^ 10 - ‖z.2‖ ^ 10) * fderiv ℝ χ' z.1 z.2 := by
    rw [fderiv_mul_const (hχd z.1)]
    rfl
  have hT2 : fderiv ℝ (fun u : Pos => χ' z.1 * Φ (R ^ 10 - ‖u‖ ^ 10)) z.2 (E z.1)
      = χ' z.1 * (deriv Φ (R ^ 10 - ‖z.2‖ ^ 10) * (-(10 * ‖z.2‖ ^ 8 * inner ℝ z.2 (E z.1)))) := by
    have h := fderiv_chain1 Φ hΦ (χ' z.1) (fun w : Pos => R ^ 10 - ‖w‖ ^ 10) hcg z.2 (E z.1)
    rw [h, fderiv_c]
  have hT3 : Laplacian.laplacian (fun u : Pos => χ' z.1 * Φ (R ^ 10 - ‖u‖ ^ 10)) z.2
      = χ' z.1 * (deriv (deriv Φ) (R ^ 10 - ‖z.2‖ ^ 10)
          * ∑ i, (fderiv ℝ (fun x : Pos => R ^ 10 - ‖x‖ ^ 10) z.2 (stdOrthonormalBasis ℝ Pos i)) ^ 2
        + deriv Φ (R ^ 10 - ‖z.2‖ ^ 10) * (-110 * ‖z.2‖ ^ 8)) :=
    laplacian_chain_c Φ hΦ (χ' z.1) R z.2
  rw [hT1, hT2, hT3]
  by_cases hvR : ‖z.2‖ < R
  · rw [if_pos hvR]
    have hpow : ‖z.2‖ ^ 10 ≤ R ^ 10 := pow_le_pow_left₀ (norm_nonneg _) hvR.le 10
    have hcnn : 0 ≤ R ^ 10 - ‖z.2‖ ^ 10 := by linarith
    obtain ⟨hΦc0, hΦc1⟩ := Phi_bounds Φ hΦ hΦ0 hΦ1 _ hcnn
    have hΦcR : Φ (R ^ 10 - ‖z.2‖ ^ 10) ≤ R ^ 10 :=
      hΦc1.trans (by linarith [pow_nonneg (norm_nonneg z.2) 10])
    have hD0 := (hΦ1 (R ^ 10 - ‖z.2‖ ^ 10)).1
    have hD1 := (hΦ1 (R ^ 10 - ‖z.2‖ ^ 10)).2
    have hg0 : 0 ≤ ‖gradient χ' z.1‖ := norm_nonneg _
    have hE0 : 0 ≤ ‖E z.1‖ := norm_nonneg _
    have hv0 : 0 ≤ ‖z.2‖ := norm_nonneg _
    -- term 1
    have hT1b : -(R ^ 11 * ‖gradient χ' z.1‖) ≤ Φ (R ^ 10 - ‖z.2‖ ^ 10) * fderiv ℝ χ' z.1 z.2 := by
      rw [← inner_gradient_eq_fderiv]
      have hcs := abs_real_inner_le_norm z.2 (gradient χ' z.1)
      have hneg : -(‖z.2‖ * ‖gradient χ' z.1‖) ≤ inner ℝ z.2 (gradient χ' z.1) := by
        have := (abs_le.1 hcs).1
        linarith
      have h1 := mul_le_mul_of_nonneg_left hneg hΦc0
      have h2 : Φ (R ^ 10 - ‖z.2‖ ^ 10) * (‖z.2‖ * ‖gradient χ' z.1‖)
          ≤ R ^ 10 * (R * ‖gradient χ' z.1‖) :=
        mul_le_mul hΦcR (mul_le_mul_of_nonneg_right hvR.le hg0) (mul_nonneg hv0 hg0) (by positivity)
      have e11 : R ^ 11 * ‖gradient χ' z.1‖ = R ^ 10 * (R * ‖gradient χ' z.1‖) := by ring
      nlinarith
    -- term 2
    have hK0 : 0 ≤ χ' z.1 * deriv Φ (R ^ 10 - ‖z.2‖ ^ 10) := mul_nonneg (hχ0 _) hD0
    have hK1 : χ' z.1 * deriv Φ (R ^ 10 - ‖z.2‖ ^ 10) ≤ 1 :=
      (mul_le_of_le_one_right (hχ0 _) hD1).trans (hχ1 _)
    have hp : inner ℝ z.2 (E z.1) ≤ ‖z.2‖ * ‖E z.1‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have hM0 : 0 ≤ 10 * ‖E z.1‖ * ‖z.2‖ ^ 9 := by positivity
    have hmlow : -(10 * ‖E z.1‖ * ‖z.2‖ ^ 9) ≤ -(10 * ‖z.2‖ ^ 8 * inner ℝ z.2 (E z.1)) := by
      have h1 := mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ 10 * ‖z.2‖ ^ 8)
      nlinarith
    have hT2b : -(10 * ‖E z.1‖ * ‖z.2‖ ^ 9)
        ≤ χ' z.1 * (deriv Φ (R ^ 10 - ‖z.2‖ ^ 10) * (-(10 * ‖z.2‖ ^ 8 * inner ℝ z.2 (E z.1)))) := by
      have h3 := mul_le_mul_of_nonneg_left hmlow hK0
      have h4 := mul_le_of_le_one_left hM0 hK1
      have e : χ' z.1 * (deriv Φ (R ^ 10 - ‖z.2‖ ^ 10) * (-(10 * ‖z.2‖ ^ 8 * inner ℝ z.2 (E z.1))))
          = (χ' z.1 * deriv Φ (R ^ 10 - ‖z.2‖ ^ 10)) * (-(10 * ‖z.2‖ ^ 8 * inner ℝ z.2 (E z.1))) := by ring
      rw [e]
      nlinarith
    -- term 3
    have hS0 := hSnn z.2
    have hN0 : 0 ≤ 110 * ‖z.2‖ ^ 8 := by positivity
    have hY : -(110 * ‖z.2‖ ^ 8) ≤ deriv (deriv Φ) (R ^ 10 - ‖z.2‖ ^ 10)
          * ∑ i, (fderiv ℝ (fun x : Pos => R ^ 10 - ‖x‖ ^ 10) z.2 (stdOrthonormalBasis ℝ Pos i)) ^ 2
        + deriv Φ (R ^ 10 - ‖z.2‖ ^ 10) * (-110 * ‖z.2‖ ^ 8) := by
      have h1 := mul_nonneg (hDD (R ^ 10 - ‖z.2‖ ^ 10)) hS0
      have h2 := mul_le_of_le_one_left hN0 hD1
      nlinarith
    have hχY := mul_bound_aux (hχ0 z.1) (hχ1 z.1) hN0 hY
    have hT3b := mul_le_mul_of_nonneg_left hχY hσ
    nlinarith
  · rw [if_neg hvR]
    have hpow2 : R ^ 10 ≤ ‖z.2‖ ^ 10 := pow_le_pow_left₀ hR (le_of_not_gt hvR) 10
    have hc0 : R ^ 10 - ‖z.2‖ ^ 10 ≤ 0 := by linarith
    have hΦz : Φ (R ^ 10 - ‖z.2‖ ^ 10) = 0 := hΦ0 _ hc0
    have hDz : deriv Φ (R ^ 10 - ‖z.2‖ ^ 10) = 0 := deriv_eq_zero_of_le Φ hΦc hΦ0 _ hc0
    rw [hΦz, hDz]
    have := mul_nonneg hσ (mul_nonneg (hχ0 z.1) (mul_nonneg (hDD (R ^ 10 - ‖z.2‖ ^ 10)) (hSnn z.2)))
    simp only [zero_mul, mul_zero, add_zero, zero_add, neg_zero]
    linarith

/-- Elementary facts on `m_R`: `0 ≤ m_R ≤ R^{10}`, `∫ q ≤ 1`, `∫ |v|^{10} q ≤ m_R`, `R^{10} ∫ (h - q) ≤ m_R`
(L303-304: the two expressions of `m_R`). -/
theorem mR_bounds (hS : IsSmoothProbSolution I T fIn h) {Λ : ℝ} (hΛ : 0 < Λ) {R : ℝ} (hR : 2 ≤ R)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    0 ≤ mR I.geom Λ R h t ∧ mR I.geom Λ R h t ≤ R ^ 10 ∧
      ∫⁻ z in I.geom.domain, ENNReal.ofReal (qTr Λ R h t z) ≤ 1 ∧
      ∫⁻ z in I.geom.domain, ENNReal.ofReal (‖z.2‖ ^ 10 * qTr Λ R h t z) ≤ ENNReal.ofReal (mR I.geom Λ R h t) ∧
      ENNReal.ofReal (R ^ 10) * ∫⁻ z in I.geom.domain, ENNReal.ofReal (h t z - qTr Λ R h t z)
        ≤ ENNReal.ofReal (mR I.geom Λ R h t) := by
  have hcont : Continuous (h t) := (slice_contDiff hS ht).continuous
  have hm : Measurable (h t) := hcont.measurable
  have hh0 : ∀ z, 0 ≤ h t z := hS.nonneg t ht
  have hhI : Integrable (h t) (volume.restrict I.geom.domain) :=
    integrable_dom_of_lintegral hm hh0 (by rw [hS.mass t ht]; exact ENNReal.one_ne_top)
  have hH1 : ∫ z in I.geom.domain, h t z = 1 := integral_dom_eq_one_of hhI hh0 (hS.mass t ht)
  set q : Phase → ℝ := qTr Λ R h t with hqdef
  have hq0 : ∀ z, 0 ≤ q z := fun z => (qTr_le_h hΛ hh0 z).1
  have hqh : ∀ z, q z ≤ h t z := fun z => (qTr_le_h hΛ hh0 z).2
  have hqm : Measurable q := by
    rw [hqdef]
    unfold qTr
    exact Measurable.ite (measurableSet_lt measurable_snd.norm measurable_const) (hm.min measurable_const)
      measurable_const
  have hqI : Integrable q (volume.restrict I.geom.domain) :=
    hhI.mono' hqm.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (hq0 z)]
      exact hqh z)
  have hg1m : Measurable (fun z : Phase => ‖z.2‖ ^ 10 * q z) :=
    ((measurable_snd.norm).pow_const 10).mul hqm
  have hg1nn : ∀ z : Phase, 0 ≤ ‖z.2‖ ^ 10 * q z := fun z => mul_nonneg (pow_nonneg (norm_nonneg _) 10) (hq0 z)
  have hvq : ∀ z, ‖z.2‖ ^ 10 * q z ≤ R ^ 10 * q z := by
    intro z
    rw [hqdef]
    unfold qTr
    split_ifs with hv
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hv.le 10) (le_min (hh0 z) hΛ.le)
    · simp
  have hg1I : Integrable (fun z : Phase => ‖z.2‖ ^ 10 * q z) (volume.restrict I.geom.domain) :=
    (hqI.const_mul (R ^ 10)).mono' hg1m.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (hg1nn z)]
      exact hvq z)
  have hpt : ∀ z, phiR R z * min (h t z) Λ = R ^ 10 * q z - ‖z.2‖ ^ 10 * q z :=
    fun z => phiR_min_eq Λ R hR h t z
  have hmR : mR I.geom Λ R h t = R ^ 10 * (1 - ∫ z in I.geom.domain, q z)
      + ∫ z in I.geom.domain, ‖z.2‖ ^ 10 * q z := by
    unfold mR
    simp_rw [hpt]
    rw [integral_sub (hqI.const_mul _) hg1I, integral_const_mul]
    ring
  have hQ0 : 0 ≤ ∫ z in I.geom.domain, q z := integral_nonneg hq0
  have hQ1 : ∫ z in I.geom.domain, q z ≤ 1 := by
    rw [← hH1]
    exact integral_mono hqI hhI (fun z => hqh z)
  have hM0 : 0 ≤ ∫ z in I.geom.domain, ‖z.2‖ ^ 10 * q z := integral_nonneg hg1nn
  have hMQ : ∫ z in I.geom.domain, ‖z.2‖ ^ 10 * q z ≤ R ^ 10 * ∫ z in I.geom.domain, q z := by
    rw [← integral_const_mul]
    exact integral_mono hg1I ((hqI.const_mul (R ^ 10))) (fun z => hvq z)
  have hRQ : R ^ 10 * (1 - ∫ z in I.geom.domain, q z) = R ^ 10 - R ^ 10 * ∫ z in I.geom.domain, q z := by ring
  have hR10 : 0 ≤ R ^ 10 := pow_nonneg (by linarith) 10
  have hmR0 : 0 ≤ mR I.geom Λ R h t := by
    rw [hmR]
    have : 0 ≤ R ^ 10 * (1 - ∫ z in I.geom.domain, q z) := mul_nonneg hR10 (by linarith)
    linarith
  have hmRle : mR I.geom Λ R h t ≤ R ^ 10 := by
    rw [hmR, hRQ]
    linarith
  have hMmR : ∫ z in I.geom.domain, ‖z.2‖ ^ 10 * q z ≤ mR I.geom Λ R h t := by
    rw [hmR]
    have : 0 ≤ R ^ 10 * (1 - ∫ z in I.geom.domain, q z) := mul_nonneg hR10 (by linarith)
    linarith
  refine ⟨hmR0, hmRle, ?_, ?_, ?_⟩
  · calc ∫⁻ z in I.geom.domain, ENNReal.ofReal (q z)
        ≤ ∫⁻ z in I.geom.domain, ENNReal.ofReal (h t z) :=
          lintegral_mono (fun z => ENNReal.ofReal_le_ofReal (hqh z))
      _ = 1 := hS.mass t ht
  · rw [← ofReal_integral_eq_lintegral_ofReal hg1I (ae_of_all _ hg1nn)]
    exact ENNReal.ofReal_le_ofReal hMmR
  · have hdi : Integrable (fun z => h t z - q z) (volume.restrict I.geom.domain) := hhI.sub hqI
    have hnn : 0 ≤ᵐ[volume.restrict I.geom.domain] (fun z => h t z - q z) :=
      ae_of_all _ (fun z => sub_nonneg.2 (hqh z))
    have hdiff : ∫⁻ z in I.geom.domain, ENNReal.ofReal (h t z - q z)
        = ENNReal.ofReal (1 - ∫ z in I.geom.domain, q z) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hdi hnn]
      congr 1
      rw [integral_sub hhI hqI, hH1]
    rw [hdiff, ← ENNReal.ofReal_mul hR10]
    apply ENNReal.ofReal_le_ofReal
    have : R ^ 10 * (1 - ∫ z in I.geom.domain, q z) ≤ mR I.geom Λ R h t := by
      rw [hmR]
      have : 0 ≤ ∫ z in I.geom.domain, ‖z.2‖ ^ 10 * q z := hM0
      linarith
    exact this

/-- `t ↦ m_R(t)` is continuous on `(0,T)` (Scheffé: `h_s → h_t` pointwise, equal masses). -/
theorem mR_continuousOn (hS : IsSmoothProbSolution I T fIn h) (Λ R : ℝ) :
    ContinuousOn (mR I.geom Λ R h) (Ioo (0 : ℝ) T) := by
  rcases le_total 0 Λ with hΛ | hΛ
  · intro t0 ht0
    have hL := phiR_min_tendsto (G := I.geom) (R := R) hΛ (slice_integrable_meas hS ht0).1
      (slice_integrable_meas hS ht0).2
      (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => slice_integrable_meas hS hs)
      (L1_slice_cont hS ht0)
    show Tendsto (fun s => R ^ 10 - ∫ z in I.geom.domain, phiR R z * min (h s z) Λ) (𝓝[Ioo 0 T] t0)
      (𝓝 (R ^ 10 - ∫ z in I.geom.domain, phiR R z * min (h t0 z) Λ))
    exact hL.const_sub (R ^ 10)
  · have hc : ∀ t ∈ Ioo (0 : ℝ) T, mR I.geom Λ R h t = R ^ 10 - ∫ z in I.geom.domain, phiR R z * Λ := by
      intro t ht
      have hmin : ∀ z, phiR R z * min (h t z) Λ = phiR R z * Λ := fun z => by
        rw [min_eq_right (le_trans hΛ (hS.nonneg t ht z))]
      simp only [mR]
      simp_rw [hmin]
    exact continuousOn_const.congr (fun t ht => hc t ht)

/-- The initial value of `m_R` (L318: "uniformly bounded initial values"): `m_R(t) → ∫ min(R^{10}, |v|^{10}) f_in` as
`t → 0`, by `trace_L1` and `f_in ≤ Λ` (so `f_in ∧ Λ = f_in`). -/
theorem mR_initial {α Mα Λ : ℝ} (hfI : IsInitialDensity I.geom α Mα Λ fIn)
    (hS : IsSmoothProbSolution I T fIn h) (hT : 0 < T) (R : ℝ) :
    Tendsto (mR I.geom Λ R h) (𝓝[>] 0)
      (𝓝 (∫ z in I.geom.domain, min (R ^ 10) (‖z.2‖ ^ 10) * fIn z)) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hΛ : 0 ≤ Λ := le_trans (hfI.2.1 0) (hfI.2.2.1 0)
  have hfm : Measurable fIn := hfI.1
  have hf0 : ∀ z, 0 ≤ fIn z := hfI.2.1
  have hfΛ : ∀ z, fIn z ≤ Λ := hfI.2.2.1
  have hfdom : ∫⁻ z in I.geom.domain, ENNReal.ofReal (fIn z) = 1 := by
    rw [setLIntegral_eq_of_support_subset]
    · exact hfI.2.2.2.2.1
    · intro z hz
      by_contra hz'
      exact hz (by simp [hfI.2.2.2.1 z hz'])
  have hfI1 : Integrable fIn (volume.restrict I.geom.domain) :=
    integrable_dom_of_lintegral hfm hf0 (by rw [hfdom]; exact ENNReal.one_ne_top)
  have hfdom1 : ∫ z in I.geom.domain, fIn z = 1 := integral_dom_eq_one_of hfI1 hf0 hfdom
  have hL1 : Tendsto (fun t => ∫ z in I.geom.domain, |h t z - fIn z|) (𝓝[>] 0) (𝓝 0) := by
    have htr := trace_L1 hT hfI hS
    have heq : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∫ z in I.geom.domain, |h t z - fIn z|
        = (∫⁻ z in I.geom.domain, ENNReal.ofReal |h t z - fIn z|).toReal := by
      filter_upwards [Ioo_mem_nhdsGT hT'] with t ht
      refine integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => abs_nonneg _) ?_
      exact (continuous_abs.measurable.comp ((slice_integrable_meas hS ht).2.sub hfm)).aestronglyMeasurable
    have hd : Tendsto (fun t => (∫⁻ z in I.geom.domain, ENNReal.ofReal |h t z - fIn z|).toReal)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have := (ENNReal.tendsto_toReal (a := 0) ENNReal.zero_ne_top).comp htr
      rw [ENNReal.toReal_zero] at this
      exact this
    exact hd.congr' (by filter_upwards [heq] with t ht; exact ht.symm)
  have hconv := phiR_min_tendsto (G := I.geom) (R := R) hΛ hfI1 hfm
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT hT') fun t ht => slice_integrable_meas hS ht) hL1
  have hmin_f : ∀ z, min (fIn z) Λ = fIn z := fun z => min_eq_left (hfΛ z)
  simp_rw [hmin_f] at hconv
  have hkey : ∫ z in I.geom.domain, min (R ^ 10) (‖z.2‖ ^ 10) * fIn z
      = R ^ 10 - ∫ z in I.geom.domain, phiR R z * fIn z := by
    have hpt : ∀ z, min (R ^ 10) (‖z.2‖ ^ 10) * fIn z = R ^ 10 * fIn z - phiR R z * fIn z := by
      intro z
      unfold phiR
      rcases le_total (R ^ 10) (‖z.2‖ ^ 10) with hab | hab
      · rw [min_eq_left hab, max_eq_left (by linarith)]
        ring
      · rw [min_eq_right hab, max_eq_right (by linarith)]
        ring
    have hB : Integrable (fun z => phiR R z * fIn z) (volume.restrict I.geom.domain) := by
      refine Integrable.mono' (hfI1.const_mul (R ^ 10))
        (((phiR_measurable R).mul hfm).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (phiR_nonneg R z) (hf0 z))]
      exact mul_le_mul_of_nonneg_right (phiR_le R z) (hf0 z)
    simp_rw [hpt]
    rw [integral_sub (hfI1.const_mul (R ^ 10)) hB, integral_const_mul, hfdom1, mul_one]
  have hval : Tendsto (fun t => R ^ 10 - ∫ z in I.geom.domain, phiR R z * min (h t z) Λ) (𝓝[>] 0)
      (𝓝 (R ^ 10 - ∫ z in I.geom.domain, phiR R z * fIn z)) :=
    hconv.const_sub (R ^ 10)
  rw [hkey]
  exact hval

/-- **Riccati comparison** (L318: "`m_R' ≲ (1 + m_R)²` with uniformly bounded initial values", on a short interval). -/
theorem riccati_bound {m : ℝ → ℝ} {T C M0 m0 : ℝ} (hC : 0 < C) (hM0 : 0 ≤ M0)
    (hcont : ContinuousOn m (Ioo 0 T)) (hnn : ∀ t ∈ Ioo 0 T, 0 ≤ m t) (hbdd : ∃ B, ∀ t ∈ Ioo 0 T, m t ≤ B)
    (hint : ∀ s t : ℝ, 0 < s → s < t → t < T → m t ≤ m s + C * ∫ τ in s..t, (1 + m τ) ^ 2)
    (h0 : Tendsto m (𝓝[>] 0) (𝓝 m0)) (hm0 : m0 ≤ M0) :
    ∀ t ∈ Ioo 0 T, t ≤ 1 / (4 * C * (1 + M0)) → 1 + m t ≤ 2 * (1 + M0) := by
  intro t ht htτ
  obtain ⟨ht0, htT⟩ := ht
  have hM0' : 0 ≤ M0 := hM0
  set K : ℝ := 1 + M0 with hK
  have hKpos : 0 < K := by linarith
  -- choose a starting time `s ∈ (0,t)` where `1 + m s ≤ 4K/3`
  have hc : m0 < 4 * K / 3 - 1 := by linarith
  obtain ⟨s, hsm, hs0, hst⟩ := ((h0.eventually (Iio_mem_nhds hc)).and (Ioo_mem_nhdsGT ht0)).exists
  have hsm' : m s < 4 * K / 3 - 1 := hsm
  have hsT : s < T := lt_trans hst htT
  have hsIoo : s ∈ Ioo (0 : ℝ) T := ⟨hs0, hsT⟩
  have hPpos : ∀ x ∈ Ioo (0 : ℝ) T, 0 < 1 + m x := fun x hx => by linarith [hnn x hx]
  have hcontP : ContinuousOn (fun x => (1 + m x) ^ 2) (Ioo (0 : ℝ) T) :=
    (continuousOn_const.add hcont).pow 2
  set G : ℝ → ℝ := fun u => (1 + m s) + C * ∫ y in s..u, (1 + m y) ^ 2 with hG
  have hderivG : ∀ x ∈ Ioo (0 : ℝ) T, HasDerivAt G (C * (1 + m x) ^ 2) x := by
    intro x hx
    have hsx : s ∈ Ioo (0 : ℝ) T := hsIoo
    have hIntD : HasDerivAt (fun u => ∫ y in s..u, (1 + m y) ^ 2) ((1 + m x) ^ 2) x :=
      intervalIntegral.integral_hasDerivAt_right
        ((hcontP.mono (uIcc_mem_Ioo_real hsx hx)).intervalIntegrable)
        ((hcontP.stronglyMeasurableAtFilter isOpen_Ioo x hx))
        (hcontP.continuousAt (isOpen_Ioo.mem_nhds hx))
    have h2 := (hasDerivAt_const x (1 + m s)).add (hIntD.const_mul C)
    have e0 : (0 : ℝ) + C * (1 + m x) ^ 2 = C * (1 + m x) ^ 2 := zero_add _
    rw [e0] at h2
    exact h2
  have hIge : ∀ u, s ≤ u → 0 ≤ ∫ y in s..u, (1 + m y) ^ 2 := fun u hu =>
    intervalIntegral.integral_nonneg hu (fun y _ => sq_nonneg _)
  have hGge : ∀ u, s ≤ u → 1 + m s ≤ G u := by
    intro u hu
    have := mul_nonneg hC.le (hIge u hu)
    show 1 + m s ≤ (1 + m s) + C * ∫ y in s..u, (1 + m y) ^ 2
    linarith
  have hGs : G s = 1 + m s := by
    show (1 + m s) + C * ∫ y in s..s, (1 + m y) ^ 2 = 1 + m s
    rw [intervalIntegral.integral_same]
    ring
  have hPleG : ∀ u ∈ Icc s t, 1 + m u ≤ G u := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h | h
    · rw [← h, hGs]
    · have huT : u < T := lt_of_le_of_lt hu.2 htT
      have := hint s u hs0 h huT
      show 1 + m u ≤ (1 + m s) + C * ∫ y in s..u, (1 + m y) ^ 2
      linarith
  have hGpos : ∀ x, s ≤ x → 0 < G x := fun x hx => lt_of_lt_of_le (hPpos s hsIoo) (hGge x hx)
  set F : ℝ → ℝ := fun u => (G u)⁻¹ + C * u with hF
  have hFderiv : ∀ x ∈ Ioo s t, HasDerivAt F (-(C * (1 + m x) ^ 2) / (G x) ^ 2 + C * 1) x := by
    intro x hx
    have hxI : x ∈ Ioo (0 : ℝ) T := ⟨lt_trans hs0 hx.1, lt_trans hx.2 htT⟩
    have hGne : G x ≠ 0 := (hGpos x hx.1.le).ne'
    exact ((hderivG x hxI).inv hGne).add ((hasDerivAt_id' x).const_mul C)
  have hFcont : ContinuousOn F (Icc s t) := by
    intro x hx
    have hxI : x ∈ Ioo (0 : ℝ) T := ⟨lt_of_lt_of_le hs0 hx.1, lt_of_le_of_lt hx.2 htT⟩
    have hGne : G x ≠ 0 := (hGpos x hx.1).ne'
    exact (((hderivG x hxI).continuousAt.inv₀ hGne).add
      ((continuous_const.mul continuous_id).continuousAt)).continuousWithinAt
  have hmono : MonotoneOn F (Icc s t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc s t) hFcont
    · rw [interior_Icc]
      intro x hx
      exact (hFderiv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hFderiv x hx).deriv]
      have hxI : x ∈ Ioo (0 : ℝ) T := ⟨lt_trans hs0 hx.1, lt_trans hx.2 htT⟩
      have hP2 : (1 + m x) ^ 2 ≤ (G x) ^ 2 :=
        pow_le_pow_left₀ (hPpos x hxI).le (hPleG x ⟨hx.1.le, hx.2.le⟩) 2
      have hq : (1 + m x) ^ 2 / (G x) ^ 2 ≤ 1 := (div_le_one (pow_pos (hGpos x hx.1.le) 2)).2 hP2
      have e : -(C * (1 + m x) ^ 2) / (G x) ^ 2 = -(C * ((1 + m x) ^ 2 / (G x) ^ 2)) := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_left hq hC.le
      linarith
  have hFs : F s ≤ F t := hmono ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩ hst.le
  have hFs' : (G s)⁻¹ + C * s ≤ (G t)⁻¹ + C * t := hFs
  rw [hGs] at hFs'
  have hsle : 1 + m s ≤ 4 * K / 3 := by linarith
  have hA : 3 * (4 * K)⁻¹ ≤ (1 + m s)⁻¹ := by
    have h1 := one_div_le_one_div_of_le (hPpos s hsIoo) hsle
    simp only [one_div] at h1
    have e1 : (4 * K / 3)⁻¹ = 3 * (4 * K)⁻¹ := by field_simp
    rw [e1] at h1
    exact h1
  have hCt : C * t ≤ (4 * K)⁻¹ := by
    have hCne : C ≠ 0 := hC.ne'
    have hKne : K ≠ 0 := hKpos.ne'
    have h1 := mul_le_mul_of_nonneg_left htτ hC.le
    have e2 : C * (1 / (4 * C * K)) = (4 * K)⁻¹ := by field_simp
    linarith
  have hCs : 0 ≤ C * s := mul_nonneg hC.le hs0.le
  have hGt : 2 * (4 * K)⁻¹ ≤ (G t)⁻¹ := by linarith
  have e3 : (2 * K)⁻¹ = 2 * (4 * K)⁻¹ := by field_simp; ring
  have hGtle : G t ≤ 2 * K := by
    have hpos : 0 < 2 * K := by linarith
    rw [← e3] at hGt
    exact (inv_le_inv₀ hpos (hGpos t hst.le)).1 hGt
  calc 1 + m t ≤ G t := hPleG t ⟨hst.le, le_rfl⟩
    _ ≤ 2 * K := hGtle


end VPFPChaos.Remark3
