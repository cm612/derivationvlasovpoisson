module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs
public import RieszChaos.ProofsB.Cut.SymbolLogJets
public import RieszChaos.ProofsB.FlatVlasovFrame

/-! # Flatness, the Vlasov frame and mass one at every time, for a polynomial profile

A polynomial profile is flat at time zero, so the Vlasov frame of the flat theory exists for it,
and the frame transports the probability measure `f_0 dz` to every `f_t dz`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos

namespace ProofsB.Mxw

/-- The logarithm of a polynomial profile is smooth in the phase variables on the interval. -/
theorem mxe_log_contDiff {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => Real.log (f t z)) :=
  (h.schwartz.contDiff t ht).log (fun z => ne_of_gt (h.positive t ht z))

/-- The density derivatives are bounded by a polynomial weight times the density. -/
theorem mxe_density_jets {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) (n : ℕ) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖iteratedFDeriv ℝ n (f t) z‖ ≤ C * japaneseBracket z ^ k * f t z := by
  obtain ⟨k, C, hC, H⟩ := cut_symbol_log_jets h.log_poly n
  refine ⟨k * n, (n.factorial : ℝ) * C ^ n, by positivity, ?_⟩
  intro t ht z
  let g := fun w => Real.log (f t w)
  have he : Real.exp ∘ g = f t := funext fun w => Real.exp_log (h.positive t ht w)
  have hexp (j : ℕ) (_ : j ≤ n) : ‖iteratedFDeriv ℝ j Real.exp (g z)‖ ≤ f t z := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
      show g z = Real.log (f t z) from rfl, Real.exp_log (h.positive t ht z),
      Real.norm_eq_abs, abs_of_pos (h.positive t ht z)]
  have hd := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (n := n) (N := (⊤ : ℕ∞))
    (g := Real.exp) (f := g) Real.contDiff_exp (mxe_log_contDiff h ht) (by simp) z
    (C := f t z) (D := C * japaneseBracket z ^ k) hexp (H t ht z)
  rw [he, mul_pow, ← pow_mul] at hd
  exact hd.trans_eq (by ring)

/-- The derivatives of a polynomial profile are bounded by `A f_t^(1-ℓ)` for every `ℓ > 0`. -/
theorem mxe_fractional_jet {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) (n : ℕ)
    {l : ℝ} (hl : 0 < l) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖iteratedFDeriv ℝ n (f t) z‖ ≤ A * (f t z) ^ (1 - l) := by
  obtain ⟨k, C, hC, H⟩ := mxe_density_jets h n
  obtain ⟨N, hN⟩ := exists_nat_gt ((k : ℝ) / l)
  obtain ⟨M, hM, B⟩ := h.schwartz.bound 0 N
  refine ⟨C * M ^ l, by positivity, ?_⟩
  intro t ht z
  have hz := one_le_japaneseBracket z
  have hpz := h.positive t ht z
  have hb : japaneseBracket z ^ N * f t z ≤ M := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos hpz] using B t ht z
  have hL : japaneseBracket z ^ k * (f t z) ^ l ≤ M ^ l := by
    have hbr : 0 ≤ japaneseBracket z := zero_le_one.trans hz
    have h' := Real.rpow_le_rpow (by positivity) hb hl.le
    rw [Real.mul_rpow (pow_nonneg hbr _) hpz.le, ← Real.rpow_natCast_mul hbr] at h'
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hpz.le l)) h'
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hz ((div_lt_iff₀ hl).mp hN).le
  refine (H t ht z).trans ?_
  calc
    _ = C * (japaneseBracket z ^ k * (f t z) ^ l) * (f t z) ^ (1 - l) := by
      rw [mul_assoc C, mul_assoc, mul_assoc (japaneseBracket z ^ k), ← Real.rpow_add hpz,
        show l + (1 - l) = 1 by ring, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL hC) (by positivity)

/-- A polynomial profile is a flat profile (with exponent `2`). -/
theorem mxe_flat {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) : FlatProfile 2 T f where
  hT := h.hT
  nonnegative := fun t ht z => (h.positive t ht z).le
  classical := h.classical
  schwartz := h.schwartz
  initial_mass_one := h.initial_mass_one
  flat := fun n hn ell hl => by
    obtain ⟨A, hA, H⟩ := mxe_fractional_jet h n (l := ell) hl.1
    exact ⟨A, hA, fun z => H 0 ⟨le_rfl, by linarith [h.hT]⟩ z⟩

/-- The Riesz exponent `2` is admissible. -/
theorem mxe_isRieszExponent_two : IsRieszExponent 2 := ⟨by norm_num, by norm_num⟩

/-- A polynomial profile has a Vlasov frame. -/
theorem mxe_frame {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) :
    ∃ Φ : ℝ → ℝ → Phase → Phase, IsVlasovFrame 2 T f Φ :=
  RieszChaos.FlatM4.exists_vlasovFrame_proof (mxe_flat h) mxe_isRieszExponent_two

/-- The time-zero density of a polynomial profile is a probability density. -/
theorem mxe_prob_zero {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) :
    IsProbabilityMeasure (vlasovMeasure f 0) := by
  constructor
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [h.hT]⟩
  rw [vlasovMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint : Integrable (f 0) (volume : Measure Phase) := h.classical.integrable 0 h0
  have hnn : 0 ≤ᵐ[volume] f 0 := by
    filter_upwards with z
    exact (h.positive 0 h0 z).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, h.initial_mass_one]
  simp

/-- A polynomial profile has the mass one at every time of the interval: the Vlasov frame
transports `f_0 dz` to `f_t dz`. -/
theorem mxe_prob {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame 2 T f Φ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    IsProbabilityMeasure (vlasovMeasure f t) := by
  have := mxe_prob_zero h
  have hmp := hΦ.pushes_measure t ht
  rw [← hmp.map_eq]
  infer_instance

end ProofsB.Mxw
end RieszChaos
