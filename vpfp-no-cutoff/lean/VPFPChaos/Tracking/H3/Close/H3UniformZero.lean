module
public import VPFPChaos.Tracking.H3.H3InitialZero
public import VPFPChaos.Tracking.H3.H3InitialZeroMeasure
public import VPFPChaos.Tracking.H3.H3InitialZeroAux
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-!
# Block H3: the initial bound at `α = 0`
This module closes the `α = 0` case of the first conjunct of `trkH3All`: for the
stopped weighted marginal `h_k` at time `0`, the density bound of
`H3InitialZeroMeasure` and the retained-set potential bound of `H3InitialZeroAux`
give `Y_k(0) ≤ C^k`, with `C` independent of `N, ν, k, q, λ, Z`.
-/
@[expose] public section
namespace VPFPChaos.Tracking.H3
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

variable {C₀' : ℝ}
/-- From the `IsData` bound and unit mass, the density constant `C₀` is positive. -/
lemma trkH3CloseU_trkH3_init0_C0_pos {T C0 m κ ν : ℝ} {N : ℕ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : Interface.trkP3_RefData T C0 m κ ν C₀' N fIn W E γ) : 0 < C0 := by
  by_contra h
  have hC0 : C0 ≤ 0 := le_of_not_gt h
  have hzero : ∀ z : Phase, fIn z = 0 := by
    intro z
    set A : ℝ := (1 + ‖z.1‖ ^ 2) ^ (-(m / 2))
    set B : ℝ := Real.exp (-(κ * ‖z.2‖ ^ 2))
    have hA : 0 ≤ A := by positivity
    have hB : 0 ≤ B := (Real.exp_pos _).le
    have hle : C0 * A * B ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hC0 hA) hB
    have hb := hD.bound z
    have hle' : fIn z ≤ 0 := hb.trans hle
    exact le_antisymm hle' (hD.nonneg z)
  have hmass0 : (∫⁻ z : Phase, ENNReal.ofReal (fIn z)) = 0 := by
    simp [hzero]
  rw [hD.mass] at hmass0
  exact one_ne_zero hmass0
/-- **H3 initial bound at `α = 0`.**  The first conjunct of `trkH3All` holds when
`α = 0`, with the explicit constant
`C = exp M₀ * max 1 C₀ * max 1 (Xint m * Vint κ)`. -/
theorem trkH3Close_initial_zero_uniform
    (T C0 m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (φ : Pos → ℝ) (hφ : Interface.trkH3_Mollifier φ)
    (M0 : ℝ) (hM0 : 0 < M0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (b : ℝ), 0 < b →
      ∀ (L0 : ℝ), 2 * b + 1 < L0 →
      ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
      ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
        (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
        ∀ (C₀' : ℝ), 0 < C₀' →
        Interface.trkP3_RefData T C0 m κ ν C₀' N fIn W E γ →
      ∀ (n : ℕ), (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) → (n : ℝ) ≤ (N : ℝ) →
      ∀ Z : Config n × Noise n → ℝ → Config n,
        (∀ᵐ ω ∂(sampleLaw n fIn W), Interface.trkH3_IsSolN N ν T ω.1 ω.2 (Z ω)) →
      ∀ (q : ℕ), 4 ≤ q → q = Interface.trkH3_q N →
      ∀ (lam : ℝ → ℝ), (∀ s ∈ Icc (0 : ℝ) T, 0 < lam s) →
      lam 0 < min (κ / 2) (1 / 2) →
      ∀ (t : ℝ), t ∈ Icc (0 : ℝ) T →
      ∀ (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos),
        Interface.trkH3_Backward ν t E u Gfun →
      ∀ (y0 : Pos) (jc0 : Fin 3) (mfun : ℝ → ℝ),
        (∀ z : Phase, u t z = Interface.trkH3_Ja φ (Interface.trkH3_a N) y0 z.1 jc0) →
        (∀ r ∈ Icc (0 : ℝ) T,
          mfun r = Interface.trkH3_m φ (Interface.trkH3_a N) fIn W γ r y0 jc0) →
      ∀ (k : ℕ) (hk : k ≤ n) (α : ℝ),
        (α = 0 ∨ α = (Interface.trkH3_a N) ^ 2 ∨ α = -((Interface.trkH3_a N) ^ 2)) →
        α = 0 →
        Interface.trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t 0 ≤
          C ^ k * Real.exp (C * (N : ℝ) * α ^ 2 / Interface.trkH3_a N) := by
  classical
  refine ⟨Real.exp M0 * max 1 C0 *
      max 1 (trkH3_init0_Xint m * trkH3_init0_Vint κ), ?_, ?_⟩
  · have h1 : (0 : ℝ) < max 1 C0 := lt_of_lt_of_le one_pos (le_max_left _ _)
    have h2 : (0 : ℝ) < max 1 (trkH3_init0_Xint m * trkH3_init0_Vint κ) :=
      lt_of_lt_of_le one_pos (le_max_left _ _)
    exact mul_pos (mul_pos (Real.exp_pos M0) h1) h2
  intro b hb L0 hL0 N ν hN hrange fIn W E γ C₀' hC₀' hD n hnlo hnhi Z hZ q hq4 hqeq
      lam hlam hlam0 t ht u Gfun hB y0 jc0 mfun hu hmf k hk α hα hα0
  subst α
  set a : ℝ := Interface.trkH3_a N with hadef
  have ha : 0 < a := by rw [hadef]; exact trkH3_a_pos hN
  have hC0pos : 0 < C0 := trkH3CloseU_trkH3_init0_C0_pos hD
  have hC0nn : 0 ≤ C0 := hC0pos.le
  have hXnn : 0 ≤ trkH3_init0_Xint m := trkH3_init0_Xint_nonneg m
  have hVnn : 0 ≤ trkH3_init0_Vint κ := trkH3_init0_Vint_nonneg κ
  set XV : ℝ := trkH3_init0_Xint m * trkH3_init0_Vint κ with hXVdef
  have hXVnn : 0 ≤ XV := mul_nonneg hXnn hVnn
  set Mv : ℝ := max 1 XV with hMvdef
  have hMv_ge1 : 1 ≤ Mv := le_max_left _ _
  have hMv_pos : 0 < Mv := lt_of_lt_of_le one_pos hMv_ge1
  have hMvXV : XV ≤ Mv := le_max_right _ _
  have hC0le : C0 ≤ max 1 C0 := le_max_right _ _
  set Cinit : ℝ := Real.exp M0 * max 1 C0 * Mv with hCinitdef
  have hCinit_pos : 0 < Cinit := by
    have h1 : (0 : ℝ) < max 1 C0 := lt_of_lt_of_le one_pos (le_max_left _ _)
    exact mul_pos (mul_pos (Real.exp_pos M0) h1) hMv_pos
  have hlam_nn : 0 ≤ lam 0 := (hlam 0 ⟨le_rfl, hT.le⟩).le
  have hlam_lt_half : lam 0 < 1 / 2 := lt_of_lt_of_le hlam0 (min_le_right _ _)
  have hlam_lt_kappa : lam 0 < κ / 2 := lt_of_lt_of_le hlam0 (min_le_left _ _)
  obtain ⟨hfin, hdens_le⟩ := trkH3_init0_hk_density_le (T := T) (C0 := C0) (m := m)
    (κ := κ) (ν := ν) hT (φ := φ) (b := b) (M0 := M0) (N := N) hN (fIn := fIn)
    (W := W) (E := E) (γ := γ) hD n hnlo hnhi Z hZ k hk u Gfun mfun t
  set S : Set (Fin k → Phase) :=
    {z | trkH3_init0_retainedOK N M0 (fun i => (z i).1)} with hSdef
  have hdens_real_le : ∀ᵐ z ∂(volume : Measure (Fin k → Phase)),
      Interface.trkH3_hdens φ m N b M0 T E k hk 0 u Gfun mfun fIn W Z t 0 z ≤
        if z ∈ S then (∏ i : Fin k, fIn (z i)) else 0 := by
    filter_upwards [hdens_le] with z hz
    unfold Interface.trkH3_hdens
    by_cases hzS : z ∈ S
    · rw [Set.indicator_of_mem hzS] at hz
      rw [if_pos hzS]
      have hprod_eq : (∏ i : Fin k, ENNReal.ofReal (fIn (z i))) =
          ENNReal.ofReal (∏ i : Fin k, fIn (z i)) := by
        simpa using (ENNReal.ofReal_prod_of_nonneg
          (s := Finset.univ) (f := fun i : Fin k => fIn (z i))
          (fun i _ => hD.nonneg (z i))).symm
      rw [hprod_eq] at hz
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hz
      rwa [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => hD.nonneg (z i))] at hto
    · rw [Set.indicator_of_notMem hzS] at hz
      rw [if_neg hzS]
      have h0 : ENNReal.toReal ((Interface.trkH3_hk φ m N b M0 T E k hk 0 u Gfun mfun
          fIn W Z t 0).rnDeriv (volume : Measure (Fin k → Phase)) z) ≤ 0 := by
        calc ENNReal.toReal ((Interface.trkH3_hk φ m N b M0 T E k hk 0 u Gfun mfun
              fIn W Z t 0).rnDeriv (volume : Measure (Fin k → Phase)) z)
            ≤ ENNReal.toReal (0 : ℝ≥0∞) := ENNReal.toReal_mono (by simp) hz
          _ = 0 := ENNReal.toReal_zero
      exact h0
  let h1 : Phase → ℝ := fun x =>
    Real.exp ((q : ℝ) * lam 0 * ‖x.2‖ ^ 2) * (fIn x) ^ q *
      (1 + ‖x.1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2)
  let g : (Fin k → Phase) → ℝ := fun z =>
    (Real.exp (lam 0 * Interface.trkH3_Hk φ N k z) *
        Interface.trkH3_hdens φ m N b M0 T E k hk 0 u Gfun mfun fIn W Z t 0 z) ^ q *
      Interface.trkH3_Wcal m q k z
  let F : (Fin k → Phase) → ℝ := fun z =>
    Real.exp ((q : ℝ) * M0 * (k : ℝ)) * ∏ i : Fin k, h1 (z i)
  have hfIn_nn : ∀ x : Phase, 0 ≤ fIn x := hD.nonneg
  have hh1_nn : ∀ x : Phase, 0 ≤ h1 x := by
    intro x
    have hA : 0 ≤ Real.exp ((q : ℝ) * lam 0 * ‖x.2‖ ^ 2) := (Real.exp_pos _).le
    have hB : 0 ≤ (fIn x) ^ q := pow_nonneg (hfIn_nn x) q
    have hC : 0 ≤ (1 + ‖x.1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2) :=
      Real.rpow_nonneg (by positivity) _
    exact mul_nonneg (mul_nonneg hA hB) hC
  have hWcal_nn : ∀ z : Fin k → Phase, 0 ≤ Interface.trkH3_Wcal m q k z := by
    intro z
    unfold Interface.trkH3_Wcal
    exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by positivity) _
  have hg_nn : ∀ z : Fin k → Phase, 0 ≤ g z := by
    intro z
    have hhd : 0 ≤ Interface.trkH3_hdens φ m N b M0 T E k hk 0 u Gfun mfun
        fIn W Z t 0 z := ENNReal.toReal_nonneg
    have hexp : 0 ≤ Real.exp (lam 0 * Interface.trkH3_Hk φ N k z) *
        Interface.trkH3_hdens φ m N b M0 T E k hk 0 u Gfun mfun fIn W Z t 0 z :=
      mul_nonneg (Real.exp_pos _).le hhd
    exact mul_nonneg (pow_nonneg hexp q) (hWcal_nn z)
  have hF_nn : ∀ z : Fin k → Phase, 0 ≤ F z := by
    intro z
    have hp : 0 ≤ ∏ i : Fin k, h1 (z i) := Finset.prod_nonneg fun i _ => hh1_nn (z i)
    exact mul_nonneg (Real.exp_pos _).le hp
  have hg_le_F : g ≤ᵐ[volume] F := by
    filter_upwards [hdens_real_le] with z hz
    by_cases hzS : z ∈ S
    · have hHk := trkH3_init0_Hk_le φ hφ hN hM0 (k := k) hzS
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hexp_le : lam 0 * Interface.trkH3_Hk φ N k z ≤
          lam 0 * (∑ i : Fin k, ‖(z i).2‖ ^ 2) + M0 * (k : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hHk hlam_nn
        have hpot : lam 0 * (2 * (k : ℝ) * M0) ≤ M0 * (k : ℝ) := by
          have h2 : lam 0 * 2 ≤ 1 := by linarith
          have hkM : 0 ≤ (k : ℝ) * M0 := mul_nonneg hk_nn hM0.le
          calc lam 0 * (2 * (k : ℝ) * M0)
              = (lam 0 * 2) * ((k : ℝ) * M0) := by ring
            _ ≤ 1 * ((k : ℝ) * M0) := mul_le_mul_of_nonneg_right h2 hkM
            _ = M0 * (k : ℝ) := by ring
        calc lam 0 * Interface.trkH3_Hk φ N k z
            ≤ lam 0 * ((∑ i : Fin k, ‖(z i).2‖ ^ 2) + 2 * (k : ℝ) * M0) := hmul
          _ = lam 0 * (∑ i : Fin k, ‖(z i).2‖ ^ 2) + lam 0 * (2 * (k : ℝ) * M0) := by ring
          _ ≤ lam 0 * (∑ i : Fin k, ‖(z i).2‖ ^ 2) + M0 * (k : ℝ) := by linarith
      have hexp_q_le : Real.exp (lam 0 * Interface.trkH3_Hk φ N k z) ^ q ≤
          Real.exp ((q : ℝ) * M0 * (k : ℝ)) *
            ∏ i : Fin k, Real.exp ((q : ℝ) * lam 0 * ‖(z i).2‖ ^ 2) := by
        have hExp := Real.exp_natCast_mul q (lam 0 * Interface.trkH3_Hk φ N k z)
        have hExp' : Real.exp ((q : ℝ) * (lam 0 * Interface.trkH3_Hk φ N k z)) =
            Real.exp (lam 0 * Interface.trkH3_Hk φ N k z) ^ q := hExp
        rw [← hExp']
        have hq_nn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
        have harg : (q : ℝ) * (lam 0 * Interface.trkH3_Hk φ N k z) ≤
            (q : ℝ) * M0 * (k : ℝ) +
              ∑ i : Fin k, (q : ℝ) * lam 0 * ‖(z i).2‖ ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hexp_le hq_nn
          have hsum : (q : ℝ) * (lam 0 * ∑ i : Fin k, ‖(z i).2‖ ^ 2) =
              ∑ i : Fin k, (q : ℝ) * lam 0 * ‖(z i).2‖ ^ 2 := by
            rw [show (q : ℝ) * (lam 0 * ∑ i : Fin k, ‖(z i).2‖ ^ 2) =
                ((q : ℝ) * lam 0) * ∑ i : Fin k, ‖(z i).2‖ ^ 2 by ring]
            rw [Finset.mul_sum]
          calc (q : ℝ) * (lam 0 * Interface.trkH3_Hk φ N k z)
              ≤ (q : ℝ) * (lam 0 * (∑ i : Fin k, ‖(z i).2‖ ^ 2) + M0 * (k : ℝ)) := h1
            _ = (q : ℝ) * (lam 0 * ∑ i : Fin k, ‖(z i).2‖ ^ 2) +
                  (q : ℝ) * M0 * (k : ℝ) := by ring
            _ = (q : ℝ) * M0 * (k : ℝ) +
                  ∑ i : Fin k, (q : ℝ) * lam 0 * ‖(z i).2‖ ^ 2 := by
                rw [hsum]; ring
        calc Real.exp ((q : ℝ) * (lam 0 * Interface.trkH3_Hk φ N k z))
            ≤ Real.exp ((q : ℝ) * M0 * (k : ℝ) +
                ∑ i : Fin k, (q : ℝ) * lam 0 * ‖(z i).2‖ ^ 2) :=
              Real.exp_le_exp.mpr harg
          _ = Real.exp ((q : ℝ) * M0 * (k : ℝ)) *
                Real.exp (∑ i : Fin k, (q : ℝ) * lam 0 * ‖(z i).2‖ ^ 2) :=
              Real.exp_add _ _
          _ = Real.exp ((q : ℝ) * M0 * (k : ℝ)) *
                ∏ i : Fin k, Real.exp ((q : ℝ) * lam 0 * ‖(z i).2‖ ^ 2) := by
              rw [Real.exp_sum]
      have hdens_q_le : (Interface.trkH3_hdens φ m N b M0 T E k hk 0 u Gfun mfun
            fIn W Z t 0 z) ^ q ≤ (∏ i : Fin k, (fIn (z i)) ^ q) := by
        rw [if_pos hzS] at hz
        have hprod_nn : 0 ≤ ∏ i : Fin k, fIn (z i) :=
          Finset.prod_nonneg fun i _ => hfIn_nn (z i)
        have hpow := pow_le_pow_left₀ ENNReal.toReal_nonneg hz q
        calc (Interface.trkH3_hdens φ m N b M0 T E k hk 0 u Gfun mfun
              fIn W Z t 0 z) ^ q
            ≤ (∏ i : Fin k, fIn (z i)) ^ q := hpow
          _ = ∏ i : Fin k, (fIn (z i)) ^ q := by
            simpa using (Finset.prod_pow (Finset.univ : Finset (Fin k)) q
              (fun i : Fin k => fIn (z i))).symm
      have hAq_le : (Real.exp (lam 0 * Interface.trkH3_Hk φ N k z) *
            Interface.trkH3_hdens φ m N b M0 T E k hk 0 u Gfun mfun fIn W Z t 0 z) ^ q ≤
          Real.exp ((q : ℝ) * M0 * (k : ℝ)) *
            ∏ i : Fin k,
              (Real.exp ((q : ℝ) * lam 0 * ‖(z i).2‖ ^ 2) * (fIn (z i)) ^ q) := by
        rw [mul_pow]
        have hright_nn : 0 ≤ Real.exp ((q : ℝ) * M0 * (k : ℝ)) *
            ∏ i : Fin k, Real.exp ((q : ℝ) * lam 0 * ‖(z i).2‖ ^ 2) :=
          mul_nonneg (Real.exp_pos _).le
            (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)
        have hstep : Real.exp (lam 0 * Interface.trkH3_Hk φ N k z) ^ q *
              (Interface.trkH3_hdens φ m N b M0 T E k hk 0 u Gfun mfun fIn W Z t 0 z) ^ q
            ≤ (Real.exp ((q : ℝ) * M0 * (k : ℝ)) *
                ∏ i : Fin k, Real.exp ((q : ℝ) * lam 0 * ‖(z i).2‖ ^ 2)) *
              (∏ i : Fin k, (fIn (z i)) ^ q) :=
          mul_le_mul hexp_q_le hdens_q_le (pow_nonneg ENNReal.toReal_nonneg q) hright_nn
        calc Real.exp (lam 0 * Interface.trkH3_Hk φ N k z) ^ q *
              (Interface.trkH3_hdens φ m N b M0 T E k hk 0 u Gfun mfun fIn W Z t 0 z) ^ q
            ≤ (Real.exp ((q : ℝ) * M0 * (k : ℝ)) *
                ∏ i : Fin k, Real.exp ((q : ℝ) * lam 0 * ‖(z i).2‖ ^ 2)) *
              (∏ i : Fin k, (fIn (z i)) ^ q) := hstep
          _ = Real.exp ((q : ℝ) * M0 * (k : ℝ)) *
                ((∏ i : Fin k, Real.exp ((q : ℝ) * lam 0 * ‖(z i).2‖ ^ 2)) *
                  ∏ i : Fin k, (fIn (z i)) ^ q) := by ring
          _ = Real.exp ((q : ℝ) * M0 * (k : ℝ)) *
                ∏ i : Fin k,
                  (Real.exp ((q : ℝ) * lam 0 * ‖(z i).2‖ ^ 2) * (fIn (z i)) ^ q) := by
              rw [Finset.prod_mul_distrib]
      calc g z = (Real.exp (lam 0 * Interface.trkH3_Hk φ N k z) *
              Interface.trkH3_hdens φ m N b M0 T E k hk 0 u Gfun mfun fIn W Z t 0 z) ^ q *
            Interface.trkH3_Wcal m q k z := rfl
        _ ≤ (Real.exp ((q : ℝ) * M0 * (k : ℝ)) *
              ∏ i : Fin k,
                (Real.exp ((q : ℝ) * lam 0 * ‖(z i).2‖ ^ 2) * (fIn (z i)) ^ q)) *
              Interface.trkH3_Wcal m q k z :=
            mul_le_mul_of_nonneg_right hAq_le (hWcal_nn z)
        _ = Real.exp ((q : ℝ) * M0 * (k : ℝ)) * ∏ i : Fin k, h1 (z i) := by
            rw [mul_assoc]
            congr 1
            unfold Interface.trkH3_Wcal
            rw [← Finset.prod_mul_distrib]
        _ = F z := rfl
    · rw [if_neg hzS] at hz
      have hhd0 : Interface.trkH3_hdens φ m N b M0 T E k hk 0 u Gfun mfun
          fIn W Z t 0 z = 0 := le_antisymm hz ENNReal.toReal_nonneg
      simp only [g, hhd0, mul_zero, zero_pow (by omega : q ≠ 0), zero_mul]
      exact hF_nn z
  have hh1_meas : Measurable h1 := by
    have hE : Measurable (fun x : Phase => Real.exp ((q : ℝ) * lam 0 * ‖x.2‖ ^ 2)) :=
      Real.measurable_exp.comp (by fun_prop)
    have hFq : Measurable (fun x : Phase => (fIn x) ^ q) :=
      hD.measurable.pow_const q
    have hexp_nonneg : 0 ≤ m * ((q : ℝ) - 1) / 2 := by
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
      have hmpos : 0 < m := by linarith
      nlinarith
    have hW : Measurable (fun x : Phase =>
        (1 + ‖x.1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2)) :=
      (Real.continuous_rpow_const (q := m * ((q : ℝ) - 1) / 2) hexp_nonneg).measurable.comp
        (by fun_prop)
    exact (hE.mul hFq).mul hW
  have hF_ofReal : ∀ z : Fin k → Phase,
      ENNReal.ofReal (F z) =
        ENNReal.ofReal (Real.exp ((q : ℝ) * M0 * (k : ℝ))) *
          ∏ i : Fin k, ENNReal.ofReal (h1 (z i)) := by
    intro z
    unfold F
    have hc : 0 ≤ Real.exp ((q : ℝ) * M0 * (k : ℝ)) := (Real.exp_pos _).le
    rw [ENNReal.ofReal_mul hc]
    congr 1
    simpa using (ENNReal.ofReal_prod_of_nonneg
      (s := Finset.univ) (f := fun i : Fin k => h1 (z i))
      (fun i _ => hh1_nn (z i)))
  have hprod_meas : Measurable (fun z : Fin k → Phase =>
      ∏ i : Fin k, ENNReal.ofReal (h1 (z i))) :=
    Finset.measurable_prod _ fun i _ =>
      (ENNReal.measurable_ofReal.comp hh1_meas).comp (measurable_pi_apply i)
  have hIntF_eq : ∫⁻ z : Fin k → Phase, ENNReal.ofReal (F z) ∂volume =
      ENNReal.ofReal (Real.exp ((q : ℝ) * M0 * (k : ℝ))) *
        ∏ i : Fin k, ∫⁻ x : Phase, ENNReal.ofReal (h1 x) ∂volume := by
    simp_rw [hF_ofReal]
    rw [lintegral_const_mul _ hprod_meas]
    congr 1
    exact trkH3_init0_lintegral_pi_prod k (fun _ x => ENNReal.ofReal (h1 x))
      (fun _ => ENNReal.measurable_ofReal.comp hh1_meas)
  set B1 : ℝ := C0 ^ q * XV with hB1def
  have hB1nn : 0 ≤ B1 := mul_nonneg (pow_nonneg hC0nn q) hXVnn
  have hone : ∀ i : Fin k, ∫⁻ x : Phase, ENNReal.ofReal (h1 x) ∂volume ≤
      ENNReal.ofReal B1 := by
    intro _
    have h := trkH3_init0_one_particle_lintegral_le (C0 := C0) (m := m) (κ := κ)
      (lam0 := lam 0) hC0nn hm hκ (q := q) hq4
      (hlam 0 ⟨le_rfl, hT.le⟩) hlam0 (fIn := fIn) hfIn_nn hD.bound
    simpa [h1, B1, XV, mul_assoc] using h
  have hprod_le : ∏ i : Fin k, ∫⁻ x : Phase, ENNReal.ofReal (h1 x) ∂volume ≤
      (ENNReal.ofReal B1) ^ k := by
    calc ∏ i : Fin k, ∫⁻ x : Phase, ENNReal.ofReal (h1 x) ∂volume
        ≤ ∏ _i : Fin k, ENNReal.ofReal B1 :=
          Finset.prod_le_prod (fun i _ => hone i)
      _ = (ENNReal.ofReal B1) ^ k := by
          simpa using Finset.prod_const (s := (Finset.univ : Finset (Fin k)))
            (b := ENNReal.ofReal B1)
  set Bbig : ℝ := Real.exp ((q : ℝ) * M0 * (k : ℝ)) * B1 ^ k with hBbigdef
  have hBbig_nn : 0 ≤ Bbig :=
    mul_nonneg (Real.exp_pos _).le (pow_nonneg hB1nn k)
  have hIntF_le : ∫⁻ z : Fin k → Phase, ENNReal.ofReal (F z) ∂volume ≤
      ENNReal.ofReal Bbig := by
    rw [hIntF_eq]
    calc ENNReal.ofReal (Real.exp ((q : ℝ) * M0 * (k : ℝ))) *
          ∏ i : Fin k, ∫⁻ x : Phase, ENNReal.ofReal (h1 x) ∂volume
        ≤ ENNReal.ofReal (Real.exp ((q : ℝ) * M0 * (k : ℝ))) *
            (ENNReal.ofReal B1) ^ k :=
          mul_le_mul_of_nonneg_left hprod_le
            (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ((q : ℝ) * M0 * (k : ℝ))))
      _ = ENNReal.ofReal (Real.exp ((q : ℝ) * M0 * (k : ℝ))) *
            ENNReal.ofReal (B1 ^ k) := by rw [ENNReal.ofReal_pow hB1nn]
      _ = ENNReal.ofReal Bbig := by
          rw [hBbigdef, ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hlint_g_le : ∫⁻ z : Fin k → Phase, ENNReal.ofReal (g z) ∂volume ≤
      ENNReal.ofReal Bbig := by
    have h1le : ∫⁻ z : Fin k → Phase, ENNReal.ofReal (g z) ∂volume ≤
        ∫⁻ z : Fin k → Phase, ENNReal.ofReal (F z) ∂volume := by
      refine lintegral_mono_ae ?_
      filter_upwards [hg_le_F] with z hz
      exact ENNReal.ofReal_le_ofReal hz
    exact h1le.trans hIntF_le
  let gnn : (Fin k → Phase) → ℝ≥0 := fun z => Real.toNNReal (g z)
  have hgnn_cast : ∀ z, ((gnn z : ℝ≥0) : ℝ) = g z := fun z =>
    Real.coe_toNNReal (g z) (hg_nn z)
  have hgnn_enn : ∀ z, ((gnn z : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (g z) := by
    intro z
    change ((Real.toNNReal (g z) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (g z)
    rw [Real.toNNReal_of_nonneg (hg_nn z)]
    exact (ENNReal.ofReal_eq_coe_nnreal (hg_nn z)).symm
  have hlint_gnn : ∫⁻ z : Fin k → Phase, ((gnn z : ℝ≥0) : ℝ≥0∞) ∂volume ≤
      (Real.toNNReal Bbig : ℝ≥0∞) := by
    have hEq : ∫⁻ z : Fin k → Phase, ((gnn z : ℝ≥0) : ℝ≥0∞) ∂volume =
        ∫⁻ z : Fin k → Phase, ENNReal.ofReal (g z) ∂volume :=
      lintegral_congr fun z => hgnn_enn z
    rw [hEq]
    have hof : ENNReal.ofReal Bbig = (Real.toNNReal Bbig : ℝ≥0∞) := by
      rw [Real.toNNReal_of_nonneg hBbig_nn]
      exact ENNReal.ofReal_eq_coe_nnreal hBbig_nn
    rw [← hof]
    exact hlint_g_le
  have hInt_real_le : ∫ z : Fin k → Phase, g z ∂volume ≤ Bbig := by
    have h := integral_coe_le_of_lintegral_coe_le
      (μ := (volume : Measure (Fin k → Phase))) hlint_gnn
    have hcast : ∫ z : Fin k → Phase, ((gnn z : ℝ≥0) : ℝ) ∂volume =
        ∫ z : Fin k → Phase, g z ∂volume :=
      integral_congr_ae (Filter.Eventually.of_forall fun z => hgnn_cast z)
    have hb : ((Real.toNNReal Bbig : ℝ≥0) : ℝ) = Bbig :=
      Real.coe_toNNReal Bbig hBbig_nn
    rw [hcast, hb] at h
    exact h
  have hY_eq : Interface.trkH3_Y φ m N b M0 T E k hk q 0 u Gfun mfun fIn W Z lam t 0 =
      (∫ z : Fin k → Phase, g z ∂volume) ^ (1 / (q : ℝ) : ℝ) := by
    unfold Interface.trkH3_Y
    rfl
  have hInt_nn : 0 ≤ ∫ z : Fin k → Phase, g z ∂volume := integral_nonneg hg_nn
  have hYpow : (Interface.trkH3_Y φ m N b M0 T E k hk q 0 u Gfun mfun fIn W Z lam t 0) ^ q =
      ∫ z : Fin k → Phase, g z ∂volume := by
    rw [hY_eq, one_div]
    exact Real.rpow_inv_natCast_pow hInt_nn (by omega : q ≠ 0)
  have hpow_swap : ∀ (x : ℝ) (a b : ℕ), (x ^ a) ^ b = (x ^ b) ^ a := by
    intro x a b
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hExpEq : Real.exp ((q : ℝ) * M0 * (k : ℝ)) = (Real.exp M0 ^ q) ^ k := by
    have harg : (q : ℝ) * M0 * (k : ℝ) = ((q * k : ℕ) : ℝ) * M0 := by
      push_cast
      ring
    rw [harg, Real.exp_natCast_mul, pow_mul]
  have hBbig_eq : Bbig = ((Real.exp M0 ^ q * C0 ^ q) * XV) ^ k := by
    rw [hBbigdef, hB1def, hExpEq, ← mul_pow]
    congr 1
    ring
  have hCinit_eq : (Cinit ^ k) ^ q =
      ((Real.exp M0 ^ q * (max 1 C0) ^ q) * Mv ^ q) ^ k := by
    rw [hCinitdef]
    rw [show Real.exp M0 * max 1 C0 * Mv = Real.exp M0 * ((max 1 C0) * Mv) by ring]
    rw [mul_pow, mul_pow]
    rw [mul_pow, mul_pow]
    rw [hpow_swap (Real.exp M0) k q, hpow_swap (max 1 C0) k q, hpow_swap Mv k q]
    rw [← mul_pow, ← mul_pow]
    congr 1
    ring
  have hbase_le : (Real.exp M0 ^ q * C0 ^ q) * XV ≤
      (Real.exp M0 ^ q * (max 1 C0) ^ q) * Mv ^ q := by
    have hC0q : C0 ^ q ≤ (max 1 C0) ^ q := pow_le_pow_left₀ hC0nn hC0le q
    have hMvq : XV ≤ Mv ^ q := by
      refine hMvXV.trans ?_
      calc Mv = Mv ^ 1 := by rw [pow_one]
        _ ≤ Mv ^ q := pow_le_pow_right₀ hMv_ge1 (by omega : 1 ≤ q)
    have heMnn : 0 ≤ Real.exp M0 ^ q := pow_nonneg (Real.exp_pos M0).le q
    have hMCnn : 0 ≤ (max 1 C0) ^ q :=
      pow_nonneg (lt_of_lt_of_le one_pos (le_max_left _ _)).le q
    have h1 : Real.exp M0 ^ q * C0 ^ q ≤ Real.exp M0 ^ q * (max 1 C0) ^ q :=
      mul_le_mul_of_nonneg_left hC0q heMnn
    have h2 : (Real.exp M0 ^ q * C0 ^ q) * XV ≤
        (Real.exp M0 ^ q * (max 1 C0) ^ q) * XV :=
      mul_le_mul_of_nonneg_right h1 hXVnn
    exact h2.trans (mul_le_mul_of_nonneg_left hMvq (mul_nonneg heMnn hMCnn))
  have hBbig_le : Bbig ≤ (Cinit ^ k) ^ q := by
    rw [hBbig_eq, hCinit_eq]
    have hbase_nn : 0 ≤ (Real.exp M0 ^ q * C0 ^ q) * XV :=
      mul_nonneg (mul_nonneg (pow_nonneg (Real.exp_pos M0).le q) (pow_nonneg hC0nn q)) hXVnn
    exact pow_le_pow_left₀ hbase_nn hbase_le k
  have hgoal : Interface.trkH3_Y φ m N b M0 T E k hk q 0 u Gfun mfun fIn W Z lam t 0 ≤
      Cinit ^ k := by
    have hYq_le : (Interface.trkH3_Y φ m N b M0 T E k hk q 0 u Gfun mfun fIn W Z lam t 0) ^ q ≤
        (Cinit ^ k) ^ q := by
      calc (Interface.trkH3_Y φ m N b M0 T E k hk q 0 u Gfun mfun fIn W Z lam t 0) ^ q
          = ∫ z : Fin k → Phase, g z ∂volume := hYpow
        _ ≤ Bbig := hInt_real_le
        _ ≤ (Cinit ^ k) ^ q := hBbig_le
    exact le_of_pow_le_pow_left₀ (by omega : q ≠ 0) (pow_nonneg hCinit_pos.le k) hYq_le
  simpa [hCinitdef, hMvdef, hXVdef] using hgoal
end VPFPChaos.Tracking.H3
