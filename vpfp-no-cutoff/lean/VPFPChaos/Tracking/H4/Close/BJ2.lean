module

public import VPFPChaos.Tracking.H4.Close.BJ1

/-!
# The flux majorant and the scalar flux test

The flux vector of one label is bounded, on the support of the weight, by the majorant
`B + N^{-1} Σ_{j ≥ k} |A(x_i - x_j)|`. Testing the weak flux identity against `ψ e_l` with
`ψ ≥ 0` gives a bound of the scalar pairing by the lintegral of `wt · ψ · majorant`.

Main declarations: `trkH4b_fluxMaj`, `trkH4b_flux_test`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- The pointwise flux majorant `B + N^{-1} Σ_{j ≥ k} |A(x_i - x_j)|` of label `i`. -/
noncomputable def trkH4b_fluxMaj (φ : Pos → ℝ) (b : ℝ) (N : ℕ) {n k : ℕ} (hk : k ≤ n)
    (i : Fin k) (y : Fin n → Phase) : ℝ :=
  trkH2_B b N + (N : ℝ)⁻¹ * ∑ j : Fin n,
    if k ≤ (j : ℕ) then ‖trkH2_A φ (trkH2_a N) ((y (Fin.castLE hk i)).1 - (y j).1)‖ else 0

/-- The norm of the flux vector is at most the majorant, when the `c`-value is at most `B`. -/
theorem trkH4b_vec_norm_le (φ : Pos → ℝ) (b : ℝ) (N : ℕ) {n k : ℕ} (hk : k ≤ n) (i : Fin k)
    (y : Fin n → Phase) (c : Pos) (hc : ‖c‖ ≤ trkH2_B b N) :
    ‖c + (N : ℝ)⁻¹ • ∑ j : Fin n, if k ≤ (j : ℕ) then
        trkH2_A φ (trkH2_a N) ((y (Fin.castLE hk i)).1 - (y j).1) else 0‖
      ≤ trkH4b_fluxMaj φ b N hk i y := by
  unfold trkH4b_fluxMaj
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)]
  have hsum : ‖∑ j : Fin n, if k ≤ (j : ℕ) then
        trkH2_A φ (trkH2_a N) ((y (Fin.castLE hk i)).1 - (y j).1) else 0‖
      ≤ ∑ j : Fin n, if k ≤ (j : ℕ) then
        ‖trkH2_A φ (trkH2_a N) ((y (Fin.castLE hk i)).1 - (y j).1)‖ else 0 := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    split_ifs <;> simp
  have hN : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsum hN]

/-- Testing the weak flux identity against `ψ e_l` with `ψ ≥ 0` bounds the scalar pairing by the
lintegral of `wt · ψ · majorant`, provided that lintegral is finite. -/
theorem trkH4b_flux_test {φ : Pos → ℝ} {m b M0 T : ℝ} {E : ℝ → Pos → Pos} {N n k : ℕ}
    (hk : k ≤ n) {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {α : ℝ} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {Z : Config n × Noise n → ℝ → Config n} {t s : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ T)
    (i : Fin k) (J : (Fin k → Phase) → Pos)
    (hflux : ∀ Ψ : (Fin k → Phase) → Pos, Continuous Ψ → HasCompactSupport Ψ →
      ∫ z, inner ℝ (J z) (Ψ z) = trkH4c_fluxVec φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s i Ψ)
    (ψ : (Fin k → Phase) → ℝ) (hψc : Continuous ψ) (hψs : HasCompactSupport ψ)
    (hψ0 : ∀ z, 0 ≤ ψ z) (l : Fin 3)
    (hfin : (∫⁻ ω, ENNReal.ofReal (trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω
        * ψ (fun j : Fin k => Z ω s (Fin.castLE hk j))
        * trkH4b_fluxMaj φ b N hk i (Z ω s)) ∂(sampleLaw n fIn W)) ≠ ⊤) :
    |∫ z, inner ℝ (J z) (trkH4d_e l) * ψ z|
      ≤ (∫⁻ ω, ENNReal.ofReal (trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω
        * ψ (fun j : Fin k => Z ω s (Fin.castLE hk j))
        * trkH4b_fluxMaj φ b N hk i (Z ω s)) ∂(sampleLaw n fIn W)).toReal := by
  set e := trkH4d_e l with he
  have hΨc : Continuous (fun z => ψ z • e) := hψc.smul continuous_const
  have hΨs : HasCompactSupport (fun z => ψ z • e) :=
    HasCompactSupport.smul_right (f' := fun _ => e) hψs
  have hpair : ∫ z, inner ℝ (J z) (trkH4d_e l) * ψ z
      = ∫ z, inner ℝ (J z) (ψ z • e) := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [real_inner_smul_right]
    ring
  rw [hpair, hflux _ hΨc hΨs]
  unfold trkH4c_fluxVec
  refine (norm_integral_le_lintegral_norm (fun ω => trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω
      * inner ℝ (trkH2_c φ (trkH2_a N) N E (Z ω) s (Fin.castLE hk i)
        + (N : ℝ)⁻¹ • ∑ j : Fin n, if k ≤ (j : ℕ) then
            trkH2_A φ (trkH2_a N) ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1) else 0)
        (ψ (fun j : Fin k => Z ω s (Fin.castLE hk j)) • e))).trans (ENNReal.toReal_mono hfin ?_)
  refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
  by_cases hw : trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω = 0
  · simp [hw]
  · obtain ⟨hc, -⟩ := trkH4b_alive_pt hk ω hs0 hsT hw
    have hwt := trkH4b_weight_nonneg (φ := φ) (m := m) (b := b) (M0 := M0) (T := T) (E := E)
      (N := N) hk (α := α) (u := u) (Gfun := Gfun) (mfun := mfun) (Z := Z) (t := t) (s := s) ω
    have hvec := trkH4b_vec_norm_le φ b N hk i (Z ω s)
      (trkH2_c φ (trkH2_a N) N E (Z ω) s (Fin.castLE hk i)) (hc (Fin.castLE hk i))
    have hinner : |inner ℝ (trkH2_c φ (trkH2_a N) N E (Z ω) s (Fin.castLE hk i)
          + (N : ℝ)⁻¹ • ∑ j : Fin n, if k ≤ (j : ℕ) then
              trkH2_A φ (trkH2_a N) ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1) else 0)
          e|
        ≤ trkH4b_fluxMaj φ b N hk i (Z ω s) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [he, trkH4d_e_norm, mul_one]
      exact hvec
    rw [real_inner_smul_right, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (hψ0 _), abs_of_nonneg hwt]
    have hψ := hψ0 (fun j : Fin k => Z ω s (Fin.castLE hk j))
    calc trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω
          * (ψ (fun j : Fin k => Z ω s (Fin.castLE hk j))
            * |inner ℝ (trkH2_c φ (trkH2_a N) N E (Z ω) s (Fin.castLE hk i)
          + (N : ℝ)⁻¹ • ∑ j : Fin n, if k ≤ (j : ℕ) then
              trkH2_A φ (trkH2_a N) ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1) else 0) e|)
        ≤ trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω
          * (ψ (fun j : Fin k => Z ω s (Fin.castLE hk j))
            * trkH4b_fluxMaj φ b N hk i (Z ω s)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner hψ) hwt
      _ = _ := by ring

end VPFPChaos.Tracking.H4.Close
