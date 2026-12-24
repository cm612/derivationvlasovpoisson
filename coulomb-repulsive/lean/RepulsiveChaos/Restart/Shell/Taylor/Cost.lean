module
public import RepulsiveChaos.Restart.Shell.Taylor.Annulus

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter
open scoped Topology ENNReal

/-- Measurability of the clamped visit integrand in the lag variable, for fixed second mark. -/
lemma visitG_slice_measurable {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {a b t : ℝ} (ha : a ∈ paddedWindow T pad)
    (hb : b ∈ paddedWindow T pad) (hab : a ≤ b) (ht : t ∈ paddedWindow T pad)
    (ball r ell : ℝ) (z z' : Phase) :
    Measurable (fun u : ℝ => visitG φ a b t ball r ell z u z') :=
  Measurable.comp (g := fun p : ℝ × Phase => visitG φ a b t ball r ell z p.1 p.2)
    (f := fun u : ℝ => (u, z')) (visitG_measurable hφ ha hb hab ht ball r ell z)
    (Measurable.prodMk measurable_id measurable_const)

/-- The visit weight as the mass term plus the clamped lag integral. -/
lemma shellVisit_eq_lag {T pad : ℝ} (δ : ℝ) (N : ℕ) (late : Bool) (r ball : ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z z' : Phase)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hS0 : 0 ≤ lagStart δ N late) (hLp : lagEnd δ N late ≤ pad / 2) :
    shellVisit δ N late r ball φ t z z' = shellMass δ N late r / N +
      r⁻¹ * ∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
        visitG φ 0 (T + pad/2) t ball r (shellEll δ N late r) z u z' := by
  unfold shellVisit
  simp only [relRefPos, relRefVel]
  congr 1
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc (fun u hu => ?_)
  exact (visitG_on_lag φ ball r (shellEll δ N late r) z z'
    (by linarith [hu.1]) (by linarith [hu.2])).symm

/-- Pointwise domination of the annulus integrand by the visit integrand (same clamped flow,
the annulus event implies the ball event). -/
lemma annG_le_visitG (φ : ℝ → ℝ → Phase → Phase) (a b t ball r ell v : ℝ) (z z' : Phase) (u : ℝ)
    (hr : 0 ≤ r) (hell0 : 0 ≤ ell) :
    annG φ a b t ball r ell v z u z' ≤ visitG φ a b t ball r ell z u z' := by
  unfold annG visitG
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd h1.2 h2
  · exact add_nonneg hell0 (le_min zero_le_one (add_nonneg hr (norm_nonneg _)))
  · exact le_rfl

/-- Pointwise comparison (ST5 input): the annulus term is nonnegative and at most the visit
weight minus its mass term, which is itself nonnegative. -/
lemma shellAnnulus_le_visit {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) (δ : ℝ) (N : ℕ) (late : Bool) (sh : RestartShell) (ball : ℝ)
    (t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T) (hT : 0 ≤ T) (hP : 0 < pad) (z z' : Phase) (v : ℝ)
    (hr0 : 0 < sh.r) (hrL : sh.r ≤ lagEnd δ N late) (hS0 : 0 ≤ lagStart δ N late)
    (hSL : lagStart δ N late ≤ lagEnd δ N late) (hLp : lagEnd δ N late ≤ pad / 2) :
    0 ≤ shellAnnulus δ N late sh ball φ t z z' v ∧
    shellAnnulus δ N late sh ball φ t z z' v ≤
      shellVisit δ N late sh.r ball φ t z z' - shellMass δ N late sh.r / N ∧
    0 ≤ shellVisit δ N late sh.r ball φ t z z' - shellMass δ N late sh.r / N := by
  have ha : (0:ℝ) ∈ paddedWindow T pad := ⟨by linarith, by linarith⟩
  have hb : T + pad/2 ∈ paddedWindow T pad := ⟨by linarith, by linarith⟩
  have hab : (0:ℝ) ≤ T + pad/2 := by linarith
  have ht : t ∈ paddedWindow T pad := ⟨by linarith, by linarith⟩
  have hL0 : 0 < lagEnd δ N late := lt_of_lt_of_le hr0 hrL
  have hell0 : 0 ≤ shellEll δ N late sh.r := by
    unfold shellEll; exact div_nonneg hr0.le hL0.le
  have hell1 : shellEll δ N late sh.r ≤ 1 := by
    unfold shellEll; exact (div_le_one hL0).2 hrL
  have hD := shellVisit_eq_lag δ N late sh.r ball φ t z z' (T := T) (pad := pad) ht0 htT hS0 hLp
  have hint0 : 0 ≤ ∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
      visitG φ 0 (T + pad/2) t ball sh.r (shellEll δ N late sh.r) z u z' :=
    setIntegral_nonneg measurableSet_Icc (fun u _ =>
      (visitG_bounds φ 0 (T + pad/2) t ball sh.r (shellEll δ N late sh.r) z z' u hr0 hell0 hell1).1)
  have hDiff : shellVisit δ N late sh.r ball φ t z z' - shellMass δ N late sh.r / N
      = sh.r⁻¹ * ∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
        visitG φ 0 (T + pad/2) t ball sh.r (shellEll δ N late sh.r) z u z' := by
    rw [hD]; ring
  have hnn : 0 ≤ shellVisit δ N late sh.r ball φ t z z' - shellMass δ N late sh.r / N := by
    rw [hDiff]; exact mul_nonneg (inv_nonneg.2 hr0.le) hint0
  by_cases hc : sh.crossesCore = true
  · have hfun : shellAnnulus δ N late sh ball φ t z z' v =
        sh.r⁻¹ * ∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
          annG φ 0 (T + pad/2) t ball sh.r (shellEll δ N late sh.r) v z u z' := by
      unfold shellAnnulus
      simp only [hc, ↓reduceIte, relRefPos]
      congr 1
      refine setIntegral_congr_fun measurableSet_Icc (fun u hu => ?_)
      exact (annG_on_lag φ ball sh.r (shellEll δ N late sh.r) v z z'
        (by linarith [hu.1]) (by linarith [hu.2])).symm
    have hVint : ∀ z' : Phase, Integrable (fun u : ℝ =>
        visitG φ 0 (T + pad/2) t ball sh.r (shellEll δ N late sh.r) z u z')
        (volume.restrict (Icc (lagStart δ N late) (lagEnd δ N late))) := fun z' =>
      Integrable.of_bound (visitG_slice_measurable hφ ha hb hab ht ball sh.r
        (shellEll δ N late sh.r) z z').aestronglyMeasurable 2
        (ae_of_all _ fun u => by
          rw [Real.norm_of_nonneg (visitG_bounds φ 0 (T + pad/2) t ball sh.r
            (shellEll δ N late sh.r) z z' u hr0 hell0 hell1).1]
          exact (visitG_bounds φ 0 (T + pad/2) t ball sh.r (shellEll δ N late sh.r) z z' u hr0
            hell0 hell1).2)
    refine ⟨?_, ?_, hnn⟩
    · rw [hfun]
      exact mul_nonneg (inv_nonneg.2 hr0.le) (setIntegral_nonneg measurableSet_Icc (fun u _ =>
        (annG_bounds φ 0 (T + pad/2) t ball sh.r (shellEll δ N late sh.r) v z z' u hr0 hell0 hell1).1))
    · rw [hfun, hDiff]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hr0.le)
      refine integral_mono_of_nonneg (ae_of_all _ fun u =>
        (annG_bounds φ 0 (T + pad/2) t ball sh.r (shellEll δ N late sh.r) v z z' u hr0 hell0 hell1).1)
        (hVint z') (ae_of_all _ fun u => annG_le_visitG φ 0 (T + pad/2) t ball sh.r
          (shellEll δ N late sh.r) v z z' u hr0.le hell0)
  · have hc' : sh.crossesCore = false := by simpa using hc
    have hz0 : shellAnnulus δ N late sh ball φ t z z' v = 0 := by
      simp only [shellAnnulus, hc', Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, hnn⟩
    · rw [hz0]
    · rw [hz0]; exact hnn


theorem shell_cost_bounds (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh)
    (ball : ℝ) (hball : 4 ≤ ball) :
    ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      (∀ (z z' : Phase) (w : ℝ), 0 ≤ w →
        0 ≤ shellTaylorCost δ N late sh ball φ t z z' w ∧
        shellTaylorCost δ N late sh ball φ t z z' w ≤
          B*shellU δ N sh.r*w*shellVisit δ N late sh.r ball φ t z z') ∧
      (∀ (z : Phase) (w : ℝ), 0 ≤ w →
        Integrable (fun z' => shellTaylorCost δ N late sh ball φ t z z' w) (markLaw f t) ∧
        (∫ z', shellTaylorCost δ N late sh ball φ t z z' w ∂markLaw f t) ≤
          B*shellU δ N sh.r*w^2*shellMass δ N late sh.r/N) := by
  rcases le_or_gt pad 0 with hp | hp
  · exact ⟨1, one_pos, 0, fun N f φ t late sh _ hS => absurd hS.data.pad_pos (not_lt.2 hp)⟩
  obtain ⟨Bv, hBv, Nv, hv⟩ := shell_visit_mean δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh ball
    (by linarith)
  obtain ⟨Ba, hBa, Na, ha⟩ := shell_annulus_mean δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh ball
    (by linarith)
  obtain ⟨N₀, hN₀⟩ := outer_avgTau_eventually δ hδ' (pad/2) (by linarith)
  refine ⟨2 + Bv + Ba, by linarith, max (max Nv Na) N₀, ?_⟩
  intro N f φ t late sh hN hS
  have hNv : Nv ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNa : Na ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN₀' : N₀ ≤ N := le_trans (le_max_right _ _) hN
  have hτ : avgTau δ N ≤ pad/2 := hN₀ N hN₀'
  have hf := hS.data
  have hflow := hS.flow.1
  have hr0 : 0 < sh.r := hS.valid.1
  have hrR : sh.r ≤ radiusR δ N := hS.valid.2.1
  have hNpos : (1:ℝ) ≤ N := by exact_mod_cast (by have := hS.two_le; omega : 1 ≤ N)
  have hRτ : radiusR δ N ≤ avgTau δ N := by
    unfold radiusR avgTau
    exact Real.rpow_le_rpow_of_exponent_le hNpos (by linarith)
  have hR0 : 0 ≤ radiusR δ N := by unfold radiusR; positivity
  have hS0 : 0 ≤ lagStart δ N late := by unfold lagStart; split_ifs <;> linarith
  have hSL : lagStart δ N late ≤ lagEnd δ N late := by
    unfold lagStart lagEnd; split_ifs <;> linarith
  have hLp : lagEnd δ N late ≤ pad / 2 := by unfold lagEnd; split_ifs <;> linarith
  have hrL : sh.r ≤ lagEnd δ N late := by unfold lagEnd; split_ifs <;> linarith
  have hL0 : 0 ≤ lagEnd δ N late := le_trans hr0.le hrL
  have hmass0 : 0 ≤ shellMass δ N late sh.r / N := by
    unfold shellMass
    exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hL0) (sq_nonneg _))
      (Nat.cast_nonneg _)
  have hU : 0 ≤ shellU δ N sh.r := by
    unfold shellU charge
    exact div_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) hr0.le) (sq_nonneg _)
  have ht0 : 0 ≤ t := hS.time.1
  have htT : t ≤ T := hS.time.2
  have hT0 : 0 ≤ T := hf.T_pos.le
  have hP : 0 < pad := hf.pad_pos
  refine ⟨?_, ?_⟩
  · intro z z' w hw
    obtain ⟨hA0, hA1, hI0⟩ := shellAnnulus_le_visit hflow δ N late sh ball t ht0 htT hT0 hP z z'
      (min w 1) hr0 hrL hS0 hSL hLp
    have hI : 0 ≤ shellVisit δ N late sh.r ball φ t z z' := by linarith
    have hv1 : min w 1 ≤ 1 := min_le_right _ _
    have hv0 : 0 ≤ min w 1 := le_min hw zero_le_one
    have hUw : 0 ≤ shellU δ N sh.r * w := mul_nonneg hU hw
    have hUwI : 0 ≤ shellU δ N sh.r * w * shellVisit δ N late sh.r ball φ t z z' :=
      mul_nonneg hUw hI
    have h1 : min w 1 * shellVisit δ N late sh.r ball φ t z z' ≤ shellVisit δ N late sh.r ball φ t z z' :=
      mul_le_of_le_one_left hI hv1
    have h3 : shellU δ N sh.r * w * (min w 1 * shellVisit δ N late sh.r ball φ t z z' +
        shellAnnulus δ N late sh ball φ t z z' (min w 1)) ≤
        shellU δ N sh.r * w * (shellVisit δ N late sh.r ball φ t z z' +
          shellVisit δ N late sh.r ball φ t z z') :=
      mul_le_mul_of_nonneg_left (by linarith) hUw
    unfold shellTaylorCost
    refine ⟨mul_nonneg hUw (add_nonneg (mul_nonneg hv0 hI) hA0), ?_⟩
    nlinarith [mul_nonneg (add_nonneg hBv.le hBa.le) hUwI]
  · intro z w hw
    have hv0 : 0 ≤ min w 1 := le_min hw zero_le_one
    have hv1 : min w 1 ∈ Icc (0:ℝ) 1 := ⟨hv0, min_le_right _ _⟩
    have hvw : min w 1 ≤ w := min_le_left _ _
    have hw0 : 0 ≤ w := hw
    obtain ⟨hIint, hIbd⟩ := hv N f φ t late sh hNv hS z
    obtain ⟨hAint, hAbd⟩ := ha N f φ t late sh hNa hS (min w 1) hv1 z
    have hUw : 0 ≤ shellU δ N sh.r * w := mul_nonneg hU hw0
    have hfun : (fun z' => shellTaylorCost δ N late sh ball φ t z z' w) =
        fun z' => shellU δ N sh.r * w * (min w 1 * shellVisit δ N late sh.r ball φ t z z' +
          shellAnnulus δ N late sh ball φ t z z' (min w 1)) := rfl
    rw [hfun]
    refine ⟨((hIint.const_mul (min w 1)).add hAint).const_mul _, ?_⟩
    rw [integral_const_mul, integral_add (hIint.const_mul _) hAint, integral_const_mul]
    rw [mul_div_assoc] at hIbd hAbd ⊢
    have hX : 0 ≤ shellMass δ N late sh.r / N := hmass0
    have s1 : min w 1 * ∫ z', shellVisit δ N late sh.r ball φ t z z' ∂markLaw f t
        ≤ w * (Bv * (shellMass δ N late sh.r / N)) :=
      calc min w 1 * ∫ z', shellVisit δ N late sh.r ball φ t z z' ∂markLaw f t
          ≤ min w 1 * (Bv * (shellMass δ N late sh.r / N)) :=
            mul_le_mul_of_nonneg_left hIbd hv0
        _ ≤ w * (Bv * (shellMass δ N late sh.r / N)) :=
            mul_le_mul_of_nonneg_right hvw (mul_nonneg hBv.le hX)
    have s2 : ∫ z', shellAnnulus δ N late sh ball φ t z z' (min w 1) ∂markLaw f t
        ≤ w * (Ba * (shellMass δ N late sh.r / N)) :=
      calc _ ≤ Ba * min w 1 * (shellMass δ N late sh.r / N) := hAbd
        _ = min w 1 * (Ba * (shellMass δ N late sh.r / N)) := by ring
        _ ≤ w * (Ba * (shellMass δ N late sh.r / N)) :=
            mul_le_mul_of_nonneg_right hvw (mul_nonneg hBa.le hX)
    have s3 := mul_le_mul_of_nonneg_left (add_le_add s1 s2) hUw
    have hq : 0 ≤ shellU δ N sh.r * w ^ 2 * (shellMass δ N late sh.r / N) :=
      mul_nonneg (mul_nonneg hU (sq_nonneg w)) hX
    refine s3.trans ?_
    nlinarith [hq, mul_nonneg hBv.le hq, mul_nonneg hBa.le hq]

end RepulsiveChaos
