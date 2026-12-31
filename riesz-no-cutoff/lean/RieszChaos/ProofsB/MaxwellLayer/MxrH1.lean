module

public import RieszChaos.ProofsB.MaxwellLayer.MxrF5
public import RieszChaos.ProofsB.MaxwellLayer.MxrG

/-! # Decay of the density increments and the product rule with decay

A rapidly decaying family times a polynomially bounded jet decays rapidly. The time derivative of
a classical density is the Vlasov generator, and its time integral gives the density increment,
which decays with one more power of time (`MxrDensityDiff`). -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped Real BigOperators ContDiff InnerProductSpace
open RieszChaos

namespace RieszChaos.ProofsB.Mxw

open RieszChaos.ProofsB

/-- A decaying family is a jet of the same order. -/
theorem mxr_decay_to_jet {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {j : ℕ}
    {G : ℝ → Phase → F} (hG : MxrDecay T j G) : MxrJet T j G := by
  refine ⟨hG.smooth, hG.cont, fun n => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hG.bound n 0
  refine ⟨0, C, hC0, fun s hs z => ?_⟩
  simpa using hC s hs z

/-- The derivative of a decaying family decays with the same weight. -/
theorem mxr_decay_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {j : ℕ}
    {G : ℝ → Phase → F} (hG : MxrDecay T j G) :
    MxrDecay T j (fun s z => fderiv ℝ (G s) z) := by
  have hJ := mxr_deriv (mxr_decay_to_jet hG)
  refine ⟨hJ.smooth, hJ.cont, fun n k => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hG.bound (n + 1) k
  refine ⟨C, hC0, fun s hs z => ?_⟩
  calc japaneseBracket z ^ k * ‖iteratedFDeriv ℝ n (fun y => fderiv ℝ (G s) y) z‖
      = japaneseBracket z ^ k * ‖iteratedFDeriv ℝ (n + 1) (G s) z‖ := by
        rw [norm_iteratedFDeriv_fderiv]
    _ ≤ C * s ^ j := hC s hs z

/-- A product of a decaying family with a bounded jet, through a continuous bilinear map. -/
theorem mxr_decay_bilin {E F K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup K] [NormedSpace ℝ K]
    {T : ℝ} {j : ℕ} {G : ℝ → Phase → E} {H : ℝ → Phase → F}
    (b : E →L[ℝ] F →L[ℝ] K) (hT : 0 < T) (hG : MxrDecay T j G) (hH : MxrJet T 0 H) :
    MxrDecay T j (fun s z => b (G s z) (H s z)) := by
  have hJ := mxr_bilin b hT (mxr_decay_to_jet hG) hH
  refine ⟨hJ.smooth, hJ.cont, fun n k => ?_⟩
  choose kH CH hCH0 hCH using hH.bound
  have hGm : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ (k + kH (n - m)) * ‖iteratedFDeriv ℝ m (G s) z‖ ≤ C * s ^ j :=
    fun m => hG.bound m (k + kH (n - m))
  choose CG hCG0 hCG using hGm
  refine ⟨‖b‖ * ∑ m ∈ Finset.range (n + 1), ((n.choose m : ℝ) * CG m * CH (n - m)), ?_,
    fun s hs z => ?_⟩
  · exact mul_nonneg (norm_nonneg b) (Finset.sum_nonneg fun m _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCG0 m)) (hCH0 (n - m)))
  have hs0 : 0 ≤ s := hs.1
  have hbz : 0 ≤ japaneseBracket z := zero_le_one.trans (mxr_one_le_bracket z)
  have hbound := ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear b
    (hG.smooth s hs) (hH.smooth s hs) z (N := (⊤ : ℕ∞)) (n := n) (by exact_mod_cast le_top)
  have hterm : ∀ m ∈ Finset.range (n + 1),
      japaneseBracket z ^ k * ((n.choose m : ℝ) * ‖iteratedFDeriv ℝ m (G s) z‖ *
        ‖iteratedFDeriv ℝ (n - m) (H s) z‖) ≤
        ((n.choose m : ℝ) * CG m * CH (n - m)) * s ^ j := by
    intro m _
    have hX := hCG m s hs z
    have hY := hCH (n - m) s hs z
    simp only [pow_zero, mul_one] at hY
    have hX0 : 0 ≤ ‖iteratedFDeriv ℝ m (G s) z‖ := norm_nonneg _
    have hc : (0 : ℝ) ≤ (n.choose m : ℝ) := Nat.cast_nonneg _
    have hY0 : 0 ≤ ‖iteratedFDeriv ℝ (n - m) (H s) z‖ := norm_nonneg _
    have hpk : japaneseBracket z ^ k * japaneseBracket z ^ kH (n - m) =
        japaneseBracket z ^ (k + kH (n - m)) := (pow_add _ _ _).symm
    calc japaneseBracket z ^ k * ((n.choose m : ℝ) * ‖iteratedFDeriv ℝ m (G s) z‖ *
          ‖iteratedFDeriv ℝ (n - m) (H s) z‖)
        ≤ japaneseBracket z ^ k * ((n.choose m : ℝ) * ‖iteratedFDeriv ℝ m (G s) z‖ *
          (CH (n - m) * japaneseBracket z ^ kH (n - m))) := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hbz k)
          exact mul_le_mul_of_nonneg_left hY (mul_nonneg hc hX0)
      _ = (n.choose m : ℝ) * CH (n - m) *
          (japaneseBracket z ^ (k + kH (n - m)) * ‖iteratedFDeriv ℝ m (G s) z‖) := by
          rw [← hpk]; ring
      _ ≤ (n.choose m : ℝ) * CH (n - m) * (CG m * s ^ j) :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg hc (hCH0 (n - m)))
      _ = ((n.choose m : ℝ) * CG m * CH (n - m)) * s ^ j := by ring
  calc japaneseBracket z ^ k * ‖iteratedFDeriv ℝ n (fun y => b (G s y) (H s y)) z‖
      ≤ japaneseBracket z ^ k * (‖b‖ * ∑ m ∈ Finset.range (n + 1),
          (n.choose m : ℝ) * ‖iteratedFDeriv ℝ m (G s) z‖ *
            ‖iteratedFDeriv ℝ (n - m) (H s) z‖) :=
        mul_le_mul_of_nonneg_left hbound (pow_nonneg hbz k)
    _ = ‖b‖ * ∑ m ∈ Finset.range (n + 1), japaneseBracket z ^ k *
          ((n.choose m : ℝ) * ‖iteratedFDeriv ℝ m (G s) z‖ *
            ‖iteratedFDeriv ℝ (n - m) (H s) z‖) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
    _ ≤ ‖b‖ * ∑ m ∈ Finset.range (n + 1),
          ((n.choose m : ℝ) * CG m * CH (n - m)) * s ^ j :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (norm_nonneg b)
    _ = ‖b‖ * ((∑ m ∈ Finset.range (n + 1), ((n.choose m : ℝ) * CG m * CH (n - m))) * s ^ j) := by
        rw [Finset.sum_mul]
    _ = ‖b‖ * (∑ m ∈ Finset.range (n + 1), ((n.choose m : ℝ) * CG m * CH (n - m))) * s ^ j := by
        ring

/-- Two decaying families that agree on the time interval have the same decay. -/
theorem mxr_decay_congr {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {j : ℕ}
    {G G' : ℝ → Phase → F} (hG : MxrDecay T j G)
    (heq : ∀ s ∈ profileTimeInterval T, ∀ z : Phase, G s z = G' s z) : MxrDecay T j G' := by
  have hfun : ∀ s ∈ profileTimeInterval T, G s = G' s := fun s hs => funext (heq s hs)
  refine ⟨fun s hs => ?_, fun n => ?_, fun n k => ?_⟩
  · rw [← hfun s hs]
    exact hG.smooth s hs
  · refine (hG.cont n).congr ?_
    rintro ⟨s, z⟩ hp
    show iteratedFDeriv ℝ n (G' s) z = iteratedFDeriv ℝ n (G s) z
    rw [hfun s hp.1]
  · obtain ⟨C, hC0, hC⟩ := hG.bound n k
    refine ⟨C, hC0, fun s hs z => ?_⟩
    rw [← hfun s hs]
    exact hC s hs z

/-- The velocity part plus the field part of the Vlasov vector is a jet of order zero. -/
theorem mxr_vlasov_jet {f : ℝ → Phase → ℝ} {T : ℝ} (hT : 0 < T)
    (hE : MxrJet T 0 (fun s z => rieszField 2 f s (position z))) :
    MxrJet T 0 (fun s z => vlasovField 2 f s z) := by
  have h1 := mxr_jet_clm_phase T ((ContinuousLinearMap.inl ℝ Pos Pos).comp
    (ContinuousLinearMap.snd ℝ Pos Pos))
  have h2 := mxr_jet_clm_value hT (ContinuousLinearMap.inr ℝ Pos Pos) hE
  have h3 := mxr_add hT h1 h2
  have e : (fun s z => vlasovField 2 f s z) = fun s z =>
      ((ContinuousLinearMap.inl ℝ Pos Pos).comp (ContinuousLinearMap.snd ℝ Pos Pos)) z +
        (ContinuousLinearMap.inr ℝ Pos Pos) (rieszField 2 f s (position z)) := by
    funext s z
    refine Prod.ext ?_ ?_ <;> simp [vlasovField, velocity]
  rw [e]
  exact h3

/-- The time derivative of a classical solution at an interior time, in the `fderivWithin`
sense. -/
theorem mxr_f_time_eq {T : ℝ} {f : ℝ → Phase → ℝ}
    (hcl : IsClassicalVlasovOnInterval 2 T f) {r : ℝ} (hr : r ∈ profileTimeInterval T) (z : Phase) :
    mxrTimeDeriv T f r z (1, 0) = mxtGen f r (fun w => f r w) z := by
  set S := profileTimeInterval T ×ˢ (univ : Set Phase) with hS
  have hF : DifferentiableWithinAt ℝ (fun p : ℝ × Phase => f p.1 p.2) S (r, z) :=
    (hcl.contDiffOn.differentiableOn (by norm_num)) (r, z) ⟨hr, mem_univ _⟩
  have hsl : HasFDerivWithinAt (fun w : Phase => f r w)
      ((mxrTimeDeriv T f r z).comp (ContinuousLinearMap.inr ℝ ℝ Phase)) univ z := by
    have hin : HasFDerivWithinAt (fun w : Phase => ((r, w) : ℝ × Phase))
        (ContinuousLinearMap.inr ℝ ℝ Phase) univ z :=
      ((hasFDerivAt_const r z).prodMk (hasFDerivAt_id z)).hasFDerivWithinAt
    have hmap : MapsTo (fun w : Phase => ((r, w) : ℝ × Phase)) univ S :=
      fun w _ => ⟨hr, mem_univ _⟩
    exact (hF.hasFDerivWithinAt.comp z hin hmap)
  have hslA := hasFDerivWithinAt_univ.mp hsl
  have heq : mxrTimeDeriv T f r z (1, vlasovField 2 f r z) = 0 := by
    unfold mxrTimeDeriv
    exact hcl.equation r hr z
  have hsplit : mxrTimeDeriv T f r z (1, vlasovField 2 f r z) =
      mxrTimeDeriv T f r z (1, 0) + mxrTimeDeriv T f r z (0, vlasovField 2 f r z) := by
    rw [← map_add]
    congr 1
    exact Prod.ext (by simp) (by simp)
  unfold mxtGen
  rw [hslA.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  linarith [heq, hsplit]

/-- The time derivative of `t ↦ f_t(z)` at an interior time is the Vlasov generator of `f`. -/
theorem mxr_f_time_hasDeriv {T : ℝ} {f : ℝ → Phase → ℝ}
    (hcl : IsClassicalVlasovOnInterval 2 T f) {r : ℝ} (hr : r ∈ Ioo 0 (T + 1)) (z : Phase) :
    HasDerivAt (fun t => f t z) (mxtGen f r (fun w => f r w) z) r := by
  have hIo : r ∈ profileTimeInterval T := Ioo_subset_Icc_self hr
  have hnb : profileTimeInterval T ×ˢ (univ : Set Phase) ∈ 𝓝 (r, z) := by
    refine Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hr, mem_univ _⟩) ?_
    exact prod_mono Ioo_subset_Icc_self subset_rfl
  have hdiff : DifferentiableAt ℝ (fun p : ℝ × Phase => f p.1 p.2) (r, z) :=
    (hcl.contDiffOn.differentiableOn (by norm_num)).differentiableAt hnb
  have hFD : HasFDerivAt (fun p : ℝ × Phase => f p.1 p.2) (mxrTimeDeriv T f r z) (r, z) := by
    unfold mxrTimeDeriv
    rw [fderivWithin_of_mem_nhds hnb]
    exact hdiff.hasFDerivAt
  have hcurve : HasDerivAt (fun t : ℝ => ((t, z) : ℝ × Phase)) ((1, 0) : ℝ × Phase) r :=
    (hasDerivAt_id' r).prodMk (hasDerivAt_const r z)
  have htime : HasDerivAt ((fun p : ℝ × Phase => f p.1 p.2) ∘ fun t : ℝ => ((t, z) : ℝ × Phase))
      (mxtGen f r (fun w => f r w) z) r := by
    have h := HasFDerivAt.comp_hasDerivAt r hFD hcurve
    rw [← mxr_f_time_eq hcl hIo z]
    exact h
  exact htime

/-- The density increment is the time integral of the Vlasov generator of the density. -/
theorem mxr_f_increment {T : ℝ} {f : ℝ → Phase → ℝ}
    (hcl : IsClassicalVlasovOnInterval 2 T f)
    (hG : MxrDecay T 0 (fun r z => mxtGen f r (fun w => f r w) z))
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (z : Phase) :
    f s z - f 0 z = ∫ r in (0 : ℝ)..s, mxtGen f r (fun w => f r w) z := by
  have hs0 : 0 ≤ s := hs.1
  have hsT : s ≤ T + 1 := hs.2
  have hsub : Icc 0 s ⊆ profileTimeInterval T := Icc_subset_Icc le_rfl hsT
  have hcont : ContinuousOn (fun t => f t z) (Icc 0 s) := by
    have hmap : ContinuousOn (fun t : ℝ => ((t, z) : ℝ × Phase)) (Icc 0 s) :=
      (continuous_id.prodMk continuous_const).continuousOn
    exact hcl.contDiffOn.continuousOn.comp hmap (fun t ht => ⟨hsub ht, mem_univ _⟩)
  have hderiv : ∀ x ∈ Ioo 0 s,
      HasDerivAt (fun t => f t z) (mxtGen f x (fun w => f x w) z) x :=
    fun x hx => mxr_f_time_hasDeriv hcl ⟨hx.1, lt_of_lt_of_le hx.2 hsT⟩ z
  have hG0 : ContinuousOn (fun p : ℝ × Phase => mxtGen f p.1 (fun w => f p.1 w) p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    (mxr_cont_zero_iff (T := T) (G := fun r z => mxtGen f r (fun w => f r w) z)).mp (hG.cont 0)
  have hint : IntervalIntegrable (fun r => mxtGen f r (fun w => f r w) z) volume 0 s := by
    have hmap : ContinuousOn (fun r : ℝ => ((r, z) : ℝ × Phase)) (Icc 0 s) :=
      (continuous_id.prodMk continuous_const).continuousOn
    have hc : ContinuousOn (fun r => mxtGen f r (fun w => f r w) z) (uIcc 0 s) := by
      rw [uIcc_of_le hs0]
      exact hG0.comp hmap (fun r hr => ⟨hsub hr, mem_univ _⟩)
    exact hc.intervalIntegrable
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs0 hcont hderiv hint
  exact key.symm

/-- The density increment `f_s - f_0` decays like the density with one more power of time. -/
theorem mxr_density_diff (hden : MxrDensity) : MxrDensityDiff := by
  intro β T ρ₀ f h
  have hT : 0 < T := h.hT
  have hfD : MxrDecay T 0 f := hden h
  have hV : MxrJet T 0 (fun s z => vlasovField 2 f s z) :=
    mxr_vlasov_jet hT (mxr_field hT hfD)
  have hG : MxrDecay T 0 (fun r z => mxtGen f r (fun w => f r w) z) := by
    have hb := mxr_decay_bilin (-((ContinuousLinearMap.apply ℝ ℝ (E' := Phase)).flip)) hT
      (mxr_decay_deriv hfD) hV
    refine mxr_decay_congr hb (fun s _ z => ?_)
    simp [mxtGen]
  have hI := mxr_int_decay hT hG
  refine mxr_decay_congr hI (fun s hs z => ?_)
  exact (mxr_f_increment h.classical hG hs z).symm

end RieszChaos.ProofsB.Mxw
