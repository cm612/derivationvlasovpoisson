module
public import RepulsiveChaos.Likelihood.Outer.Regularity
public import RepulsiveChaos.Likelihood.TransportProof
public import RepulsiveChaos.Stress.Rest.Growing.Defs
public import RepulsiveChaos.Stress.Rest.Removable.Packed

@[expose] public section
namespace RepulsiveChaos.ScoreSplit
open MeasureTheory Set

/-- The physical time of the rescaled time `u`. -/
noncomputable def tau (c W t₀ u : ℝ) : ℝ := t₀ + c * u / W

/-- The physical phase point of a rescaled phase point. -/
noncomputable def physPt (c W : ℝ) (z : Phase) : Phase := (c • z.1, W • z.2)

/-- `g₀ (u,z) = -W⁻² log f (τ u, physPt z)`  (the formula of RS9). -/
noncomputable def g0 (c W t₀ : ℝ) (f : ℝ → Phase → ℝ) (q : ℝ × Phase) : ℝ :=
  -(W ^ 2)⁻¹ * Real.log (f (tau c W t₀ q.1) (physPt c W q.2))

/-- `g = χ(u) g₀`. -/
noncomputable def gcut (c W t₀ : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ) (q : ℝ × Phase) : ℝ :=
  χ q.1 * g0 c W t₀ f q

/-- `M(t,y) = D_v s (t,y) = (fderiv (score f t) y) ∘ inr`  (`= -D_v² log f`). -/
noncomputable def scoreHess (f : ℝ → Phase → ℝ) (q : ℝ × Phase) : Pos →L[ℝ] Pos :=
  (fderiv ℝ (score f q.1) q.2).comp (ContinuousLinearMap.inr ℝ Pos Pos)

/-- (SC3) A smooth function times a `C^n` function that is supported inside the open set of regularity is globally `C^n`. -/
theorem contDiff_mul_of_tsupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U)
    {h φ : E → ℝ} {n : ℕ} (hh : ContDiffOn ℝ n h U) (hφ : ContDiff ℝ n φ) (hs : tsupport φ ⊆ U) :
    ContDiff ℝ n (fun q => φ q * h q) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hφ.contDiffAt.mul (hh.contDiffAt (hU.mem_nhds hx))
  · have h0 : φ =ᶠ[nhds x] fun _ => (0:ℝ) :=
      notMem_tsupport_iff_eventuallyEq.1 (fun h => hx (hs h))
    have h1 : (fun q => φ q * h q) =ᶠ[nhds x] fun _ => (0:ℝ) := by
      filter_upwards [h0] with q hq
      simp [hq]
    exact contDiffAt_const.congr_of_eventuallyEq h1

/-- (SC2) `g₀` is `C⁴` on the open set where `τ u` lies in the padded window. -/
theorem g0_contDiffOn {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f) (c W t₀ : ℝ) :
    IsOpen {q : ℝ × Phase | tau c W t₀ q.1 ∈ paddedWindow T pad} ∧
    ContDiffOn ℝ 4 (g0 c W t₀ f) {q : ℝ × Phase | tau c W t₀ q.1 ∈ paddedWindow T pad} := by
  have hcont : Continuous (fun q : ℝ × Phase => tau c W t₀ q.1) := by
    unfold tau; fun_prop
  have hopen : IsOpen {q : ℝ × Phase | tau c W t₀ q.1 ∈ paddedWindow T pad} :=
    isOpen_Ioo.preimage hcont
  refine ⟨hopen, ?_⟩
  have hFne : ∀ p ∈ paddedWindow T pad ×ˢ (univ : Set Phase), f p.1 p.2 ≠ 0 :=
    fun p hp => (hf.positive p.1 hp.1 p.2).ne'
  have hL : ContDiffOn ℝ 4 (fun p : ℝ × Phase => Real.log (f p.1 p.2))
      (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    hf.smooth.log hFne
  have hrmap : ContDiff ℝ 4 (fun q : ℝ × Phase => (tau c W t₀ q.1, physPt c W q.2)) := by
    unfold tau physPt; fun_prop
  have hmaps : Set.MapsTo (fun q : ℝ × Phase => (tau c W t₀ q.1, physPt c W q.2))
      {q : ℝ × Phase | tau c W t₀ q.1 ∈ paddedWindow T pad} (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    fun q hq => ⟨hq, mem_univ _⟩
  have hcomp := hL.comp hrmap.contDiffOn hmaps
  exact (contDiffOn_const (c := -(W^2)⁻¹)).mul hcomp

/-- (SC4) `g = χ g₀` is globally `C⁴` if `χ` is smooth and vanishes outside `[lo,hi]`, on which `τ` stays in the padded window. -/
theorem gcut_contDiff {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f) (c W t₀ lo hi : ℝ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ0 : ∀ u, u ∉ Icc lo hi → χ u = 0)
    (hwin : ∀ u ∈ Icc lo hi, tau c W t₀ u ∈ paddedWindow T pad) :
    ContDiff ℝ 4 (gcut c W t₀ f χ) := by
  obtain ⟨hopen, hg⟩ := g0_contDiffOn hf c W t₀
  have hφ : ContDiff ℝ 4 (fun q : ℝ × Phase => χ q.1) :=
    (hχ.comp contDiff_fst).of_le (by simp)
  have hts : tsupport (fun q : ℝ × Phase => χ q.1)
      ⊆ {q : ℝ × Phase | tau c W t₀ q.1 ∈ paddedWindow T pad} := by
    have hcl : tsupport (fun q : ℝ × Phase => χ q.1) ⊆ Icc lo hi ×ˢ (univ : Set Phase) := by
      apply closure_minimal _ (isClosed_Icc.prod isClosed_univ)
      intro q hq
      refine ⟨?_, mem_univ _⟩
      by_contra hn
      exact hq (hχ0 q.1 hn)
    exact fun q hq => hwin q.1 (hcl hq).1
  exact contDiff_mul_of_tsupport hopen hg hφ hts

/-- (SC6) For `g ∈ C³`: `velGrad g` and `velHess g` are `C¹` jointly in `(t,z)`.
Taken from `StressRest.velDerivs_contDiff` (`Stress/Rest/Removable/Packed.lean`, RS2), which is stronger. -/
theorem velDerivs_contDiff {g : ℝ × Phase → ℝ} (hg : ContDiff ℝ 3 g) :
    ContDiff ℝ 1 (fun z : ℝ × Phase => velGrad g z.1 z.2) ∧
      ContDiff ℝ 1 (fun z : ℝ × Phase => velHess g z.1 z.2) := by
  obtain ⟨h1, h2⟩ := StressRest.velDerivs_contDiff hg
  exact ⟨h1.of_le (by norm_num), h2⟩

/-- (SC5) Where `χ = 1`, the cut-off disappears from all the derivatives used by `StressScore`. -/
theorem gcut_eq_g0_on_slab (c W t₀ : ℝ) (f : ℝ → Phase → ℝ) {χ : ℝ → ℝ} {lo hi : ℝ}
    (hχ1 : ∀ u ∈ Ioo lo hi, χ u = 1) (t : ℝ) (ht : t ∈ Ioo lo hi) (z : Phase) :
    velGrad (gcut c W t₀ f χ) t z = velGrad (g0 c W t₀ f) t z ∧
    velHess (gcut c W t₀ f χ) t z = velHess (g0 c W t₀ f) t z ∧
    fderiv ℝ (fun v => velHess (gcut c W t₀ f χ) t (z.1, v)) z.2 =
      fderiv ℝ (fun v => velHess (g0 c W t₀ f) t (z.1, v)) z.2 ∧
    fderiv ℝ (fun x => velGrad (gcut c W t₀ f χ) t (x, z.2)) z.1 =
      fderiv ℝ (fun x => velGrad (g0 c W t₀ f) t (x, z.2)) z.1 ∧
    fderiv ℝ (fun y : ℝ × Phase => velHess (gcut c W t₀ f χ) y.1 y.2) (t, z) =
      fderiv ℝ (fun y : ℝ × Phase => velHess (g0 c W t₀ f) y.1 y.2) (t, z) := by
  have hslice : ∀ u, χ u = 1 → ∀ w : Phase, gcut c W t₀ f χ (u, w) = g0 c W t₀ f (u, w) := by
    intro u hu w
    simp [gcut, hu]
  have hvG : ∀ u, χ u = 1 → ∀ z : Phase,
      velGrad (gcut c W t₀ f χ) u z = velGrad (g0 c W t₀ f) u z := by
    intro u hu z
    unfold velGrad
    congr 1
    funext v
    exact hslice u hu _
  have hvH : ∀ u, χ u = 1 → ∀ z : Phase,
      velHess (gcut c W t₀ f χ) u z = velHess (g0 c W t₀ f) u z := by
    intro u hu z
    unfold velHess
    congr 1
    funext v
    exact hvG u hu _
  have ht1 : χ t = 1 := hχ1 t ht
  refine ⟨hvG t ht1 z, hvH t ht1 z, ?_, ?_, ?_⟩
  · congr 1
    funext v
    exact hvH t ht1 _
  · congr 1
    funext x
    exact hvG t ht1 _
  · apply Filter.EventuallyEq.fderiv_eq
    have hopen : IsOpen {y : ℝ × Phase | y.1 ∈ Ioo lo hi} := isOpen_Ioo.preimage continuous_fst
    filter_upwards [hopen.mem_nhds (show (t, z) ∈ {y : ℝ × Phase | y.1 ∈ Ioo lo hi} from ht)] with y hy
    exact hvH y.1 (hχ1 y.1 hy) y.2

/-- (SC1) Smooth cut-off: `χ = 1` on `[a-ε/2, b+ε/2]`, `χ = 0` outside `[a-ε, b+ε]`. -/
theorem timeCutoff_exists (a b ε : ℝ) (hε : 0 < ε) (hab : a ≤ b) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ u ∈ Icc (a - ε/2) (b + ε/2), χ u = 1) ∧
      ∀ u, u ∉ Icc (a - ε) (b + ε) → χ u = 0 := by
  refine ⟨fun u => Real.smoothTransition ((u - (a - ε)) / (ε/2))
    * Real.smoothTransition (((b + ε) - u) / (ε/2)), ?_, ?_, ?_⟩
  · apply ContDiff.mul
    · exact Real.smoothTransition.contDiff.comp (by fun_prop)
    · exact Real.smoothTransition.contDiff.comp (by fun_prop)
  · intro u hu
    obtain ⟨h1, h2⟩ := hu
    have e1 : 1 ≤ (u - (a - ε)) / (ε/2) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have e2 : 1 ≤ ((b + ε) - u) / (ε/2) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    simp only [Real.smoothTransition.one_of_one_le e1, Real.smoothTransition.one_of_one_le e2, mul_one]
  · intro u hu
    rcases lt_or_ge u (a - ε) with h | h
    · have hn : (u - (a - ε)) / (ε/2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      simp only [Real.smoothTransition.zero_of_nonpos hn, zero_mul]
    · have h2 : b + ε < u := by
        by_contra hc
        exact hu ⟨h, not_lt.1 hc⟩
      have hn : ((b + ε) - u) / (ε/2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      simp only [Real.smoothTransition.zero_of_nonpos hn, mul_zero]

end RepulsiveChaos.ScoreSplit
