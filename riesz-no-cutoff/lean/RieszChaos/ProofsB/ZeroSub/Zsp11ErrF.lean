module

public import RieszChaos.ProofsB.ZeroSub.Zsp11ErrE

/-! # zsp_11_err, part F: the cross term `m3` of `beErr`

`m3 z z' = ∫ w, Q z w * linearisedKernel w z'`. The pointwise bound
`|Q z w · L(w,z')| ≤ W Cψ · h(z,w) G(w)^(-1/512) · (‖K(w-z')‖ + CE)` is integrated by a Tonelli swap
(`z'` first, with the row bound), then `zsp11e_hh` with `κ = 1` on the pair `(z,w)`. -/

@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped ENNReal

namespace RieszChaos.ProofsB

variable {α : ℝ} {F : ℕ → ℝ → Phase → ℝ} {I : Set ℝ}

theorem zsp11e_h_nonneg {G : Phase → ℝ} (hG : ∀ z, 0 ≤ G z) (N : ℕ) (z z' : Phase) :
    0 ≤ zsp11e_h G N z z' := by
  unfold zsp11e_h
  refine mul_nonneg (mul_nonneg ?_ (Real.rpow_nonneg (hG z) _)) (Real.rpow_nonneg (hG z') _)
  split_ifs <;> positivity

theorem zsp11e_m3_split (G : Phase → ℝ) (N : ℕ) (z w : Phase) (hw : 0 < G w) :
    zsp11e_h G N z w * G w ^ (-(1 / 512 : ℝ)) =
      (if G z < 2 * (N : ℝ) ^ (-(8 : ℝ)) then G z ^ (-(1 / 64 : ℝ)) else 0)
          * G w ^ (-(9 / 512 : ℝ))
        + G z ^ (-(1 / 64 : ℝ)) *
          (if G w < 2 * (N : ℝ) ^ (-(8 : ℝ)) then G w ^ (-(9 / 512 : ℝ)) else 0)
        + (N : ℝ) ^ (-(2 : ℝ)) * (G z ^ (-(1 / 64 : ℝ)) * G w ^ (-(9 / 512 : ℝ))) := by
  have key : G w ^ (-(1 / 64 : ℝ)) * G w ^ (-(1 / 512 : ℝ)) = G w ^ (-(9 / 512 : ℝ)) := by
    rw [← Real.rpow_add hw]; norm_num
  unfold zsp11e_h
  rw [← key]
  split_ifs <;> ring

/-- The cross term `m3(z,z') = ∫ Q(z,w) · linearisedKernel(w,z') dμ(w)`. -/
noncomputable def zsp11e_m3 (α : ℝ) (f : ℝ → Phase → ℝ) (s : ℝ) (Q : Phase → Phase → ℝ)
    (z z' : Phase) : ℝ :=
  ∫ w, Q z w * linearisedKernel α f s w z' ∂(vlasovMeasure f s)

/-- Measurability of the inner `w`-integral, for any finite measure on phase space. -/
theorem zsp11e_m3_meas {ν : Measure Phase} [SFinite ν] (α : ℝ) (f : ℝ → Phase → ℝ) (s : ℝ)
    (Q : Phase → Phase → ℝ) (hQ : Measurable (fun p : Phase × Phase => Q p.1 p.2))
    (hL : Measurable (fun p : Phase × Phase => linearisedKernel α f s p.1 p.2)) :
    Measurable (fun p : Phase × Phase => ∫ w, Q p.1 w * linearisedKernel α f s w p.2 ∂ν) := by
  have hq : Measurable (fun q : (Phase × Phase) × Phase => Q q.1.1 q.2) :=
    Measurable.comp (g := fun p : Phase × Phase => Q p.1 p.2)
      (f := fun q : (Phase × Phase) × Phase => ((q.1.1, q.2) : Phase × Phase))
      hQ ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hl : Measurable (fun q : (Phase × Phase) × Phase =>
      linearisedKernel α f s q.2 q.1.2) :=
    Measurable.comp (g := fun p : Phase × Phase => linearisedKernel α f s p.1 p.2)
      (f := fun q : (Phase × Phase) × Phase => ((q.2, q.1.2) : Phase × Phase))
      hL (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hF : Measurable (fun q : (Phase × Phase) × Phase =>
      Q q.1.1 q.2 * linearisedKernel α f s q.2 q.1.2) := hq.mul hl
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

/-- **The cross term `m3`.** -/
theorem zsp11e_m3_bound (hS : Zsp11Setting α F I) (hα0 : 0 < α) (hα3 : α < 3) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ, 2 ≤ N → ∀ s ∈ I, ∀ (Q : Phase → Phase → ℝ) (W : ℝ), 0 ≤ W →
      ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2) →
      (∀ z z', |Q z z'| ≤ W * zsp11e_h (F N s) N z z' ∧
        ‖beG Q z z'‖ ≤ W * zsp11e_h (F N s) N z z') →
      Integrable (fun p : Phase × Phase => zsp11e_m3 α (F N) s Q p.1 p.2)
        ((vlasovMeasure (F N) s).prod (vlasovMeasure (F N) s)) ∧
      ∫ p, |zsp11e_m3 α (F N) s Q p.1 p.2|
          ∂((vlasovMeasure (F N) s).prod (vlasovMeasure (F N) s))
        ≤ A * W * (N : ℝ) ^ (-(2 : ℝ)) := by
  obtain ⟨Cψ, hCψ, hψ⟩ := hS.score
  obtain ⟨CE, hCE, hfield⟩ := hS.field
  obtain ⟨c0, hc0, hw0⟩ := zsp11e_weight hS hα0 hα3 (q := 0) (by norm_num) (by norm_num)
  obtain ⟨c64, hc64, hw64⟩ := zsp11e_weight hS hα0 hα3 (q := 1 / 64) (by norm_num) (by norm_num)
  obtain ⟨c9, hc9, hw9⟩ := zsp11e_weight hS hα0 hα3 (q := 9 / 512) (by norm_num) (by norm_num)
  obtain ⟨cs64, hcs64, hs64⟩ := zsp11e_small hS hα0 hα3 (p := 1 / 64) (by norm_num) (by norm_num)
  obtain ⟨cs9, hcs9, hs9⟩ := zsp11e_small hS hα0 hα3 (p := 9 / 512) (by norm_num) (by norm_num)
  have hRow := zsp11e_RowC_nonneg α
  have hT0 : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  set C64 : ENNReal := ENNReal.ofReal c64 with hC64
  set C9 : ENNReal := ENNReal.ofReal c9 with hC9
  set Cs64 : ENNReal := ENNReal.ofReal cs64 with hCs64
  set Cs9 : ENNReal := ENNReal.ofReal cs9 with hCs9
  set T : ENNReal := ENNReal.ofReal ((2 : ℝ) ^ (1 / 4 : ℝ)) with hT
  set Kc : ENNReal := Cs64 * T * C9 + C64 * Cs9 * T + C64 * C9 with hKc
  have hKc_ne : Kc ≠ ⊤ := by
    simp [hKc, hC64, hC9, hCs64, hCs9, hT, ENNReal.mul_eq_top, ENNReal.add_eq_top]
  set R0 : ENNReal := ENNReal.ofReal c0 * ENNReal.ofReal (zsp11e_RowC α + CE) with hR0
  refine ⟨Cψ * Kc.toReal * c0 * (zsp11e_RowC α + CE),
    by have : (0 : ℝ) ≤ zsp11e_RowC α + CE := by linarith
       positivity, fun N hN s hs Q W hW hQc hQ => ?_⟩
  have hN1 : 1 ≤ N := by omega
  haveI : IsProbabilityMeasure (vlasovMeasure (F N) s) := hS.prob N hN1 s hs
  set μ := vlasovMeasure (F N) s with hμ
  set E := rieszField α (F N) s with hE
  have hFm : Measurable (F N s) := (hS.smooth N hN1 s hs).continuous.measurable
  have hF0 : ∀ z, 0 ≤ F N s z := fun z => (hS.pos N hN1 s hs z).le
  have hEm : Measurable E := hS.field_meas N hN1 s hs
  have hKm : Measurable (fun u : Pos => RieszChaos.rieszKernel α u) :=
    RieszChaos.Proofs.pr_rieszKernel_measurable α
  have hQm : Measurable (fun p : Phase × Phase => Q p.1 p.2) := hQc.continuous.measurable
  have hx : Measurable (fun p : Phase × Phase => p.1.1) := measurable_fst.comp measurable_fst
  have hy : Measurable (fun p : Phase × Phase => p.2.1) := measurable_fst.comp measurable_snd
  have hLm : Measurable (fun p : Phase × Phase => linearisedKernel α (F N) s p.1 p.2) := by
    unfold linearisedKernel linearisedForceKernel
    exact Measurable.inner ((hS.score_meas N hN1 s hs).comp measurable_fst)
      ((hKm.comp (hx.sub hy)).sub (hEm.comp hx))
  have hKE : ∀ a b : Phase, ‖RieszChaos.rieszKernel α (a.1 - b.1) - E a.1‖
      ≤ ‖RieszChaos.rieszKernel α (a.1 - b.1)‖ + CE := by
    intro a b
    have hE' : ‖E a.1‖ ≤ CE := hfield N hN1 s hs a.1
    calc ‖RieszChaos.rieszKernel α (a.1 - b.1) - E a.1‖
        ≤ ‖RieszChaos.rieszKernel α (a.1 - b.1)‖ + ‖E a.1‖ := norm_sub_le _ _
      _ ≤ ‖RieszChaos.rieszKernel α (a.1 - b.1)‖ + CE := by linarith
  have hκm : Measurable (fun p : Phase × Phase =>
      ENNReal.ofReal (‖RieszChaos.rieszKernel α (p.1.1 - p.2.1)‖ + CE)) :=
    ENNReal.measurable_ofReal.comp ((((hKm.comp (hx.sub hy))).norm).add_const _)
  -- kernel row bound: `∫ z', κ(w,z') ≤ R0`
  have hrow : ∀ w : Phase, ∫⁻ z', ENNReal.ofReal (‖RieszChaos.rieszKernel α (w.1 - z'.1)‖ + CE) ∂μ
      ≤ R0 := by
    intro w
    have h := (hw0 CE hCE N hN1 s hs).2 w.1
    simp only [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at h
    rw [hR0]
    exact h
  -- the ENNReal pointwise bound for the integrand
  set C : Phase × Phase → ENNReal := fun p =>
    ENNReal.ofReal (W * Cψ) * ENNReal.ofReal (zsp11e_h (F N s) N p.1 p.2 *
      F N s p.2 ^ (-(1 / 512 : ℝ))) with hC_def
  set κ : Phase × Phase → ENNReal := fun p =>
    ENNReal.ofReal (‖RieszChaos.rieszKernel α (p.1.1 - p.2.1)‖ + CE) with hκ_def
  have hg_m : Measurable (fun p : Phase × Phase => F N s p.2 ^ (-(1 / 512 : ℝ))) :=
    (hFm.comp measurable_snd).pow_const _
  have hCm : Measurable C :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp
      ((zsp11e_h_meas hFm N).mul hg_m))
  have hpt : ∀ z w z' : Phase, ENNReal.ofReal |Q z w * linearisedKernel α (F N) s w z'|
      ≤ C (z, w) * κ (w, z') := by
    intro z w z'
    have hb := hQ z w
    have hz : 0 < F N s w := hS.pos N hN1 s hs w
    have hhn : 0 ≤ zsp11e_h (F N s) N z w := zsp11e_h_nonneg hF0 N z w
    have hLk : |linearisedKernel α (F N) s w z'| ≤
        Cψ * F N s w ^ (-(1 / 512 : ℝ)) * (‖RieszChaos.rieszKernel α (w.1 - z'.1)‖ + CE) := by
      unfold linearisedKernel
      have hpsi := hψ N hN1 s hs w
      have hK := hKE w z'
      calc |inner ℝ (velocityScore (F N) s w) (linearisedForceKernel α (F N) s w z')|
          ≤ ‖velocityScore (F N) s w‖ * ‖linearisedForceKernel α (F N) s w z'‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (Cψ * F N s w ^ (-(1 / 512 : ℝ))) *
              (‖RieszChaos.rieszKernel α (w.1 - z'.1)‖ + CE) :=
            mul_le_mul hpsi hK (norm_nonneg _) (le_trans (norm_nonneg _) hpsi)
        _ = Cψ * F N s w ^ (-(1 / 512 : ℝ)) * (‖RieszChaos.rieszKernel α (w.1 - z'.1)‖ + CE) := by
            ring
    have hk : 0 ≤ ‖RieszChaos.rieszKernel α (w.1 - z'.1)‖ + CE := by positivity
    have hg : 0 ≤ F N s w ^ (-(1 / 512 : ℝ)) := Real.rpow_nonneg (hF0 w) _
    have hreal : |Q z w * linearisedKernel α (F N) s w z'| ≤
        (W * Cψ) * ((zsp11e_h (F N s) N z w * F N s w ^ (-(1 / 512 : ℝ)))
          * (‖RieszChaos.rieszKernel α (w.1 - z'.1)‖ + CE)) := by
      calc |Q z w * linearisedKernel α (F N) s w z'|
          = |Q z w| * |linearisedKernel α (F N) s w z'| := abs_mul _ _
        _ ≤ (W * zsp11e_h (F N s) N z w) *
              (Cψ * F N s w ^ (-(1 / 512 : ℝ)) * (‖RieszChaos.rieszKernel α (w.1 - z'.1)‖ + CE)) :=
            mul_le_mul hb.1 hLk (abs_nonneg _) (le_trans (abs_nonneg _) hb.1)
        _ = (W * Cψ) * ((zsp11e_h (F N s) N z w * F N s w ^ (-(1 / 512 : ℝ)))
              * (‖RieszChaos.rieszKernel α (w.1 - z'.1)‖ + CE)) := by ring
    have hWC : 0 ≤ W * Cψ := mul_nonneg hW hCψ
    calc ENNReal.ofReal |Q z w * linearisedKernel α (F N) s w z'|
        ≤ ENNReal.ofReal ((W * Cψ) * ((zsp11e_h (F N s) N z w * F N s w ^ (-(1 / 512 : ℝ)))
          * (‖RieszChaos.rieszKernel α (w.1 - z'.1)‖ + CE))) := ENNReal.ofReal_le_ofReal hreal
      _ = C (z, w) * κ (w, z') := by
          simp only [hC_def, hκ_def]
          rw [ENNReal.ofReal_mul hWC, ENNReal.ofReal_mul (mul_nonneg hhn hg), mul_assoc]
  have hm3le : ∀ z z' : Phase, ENNReal.ofReal |zsp11e_m3 α (F N) s Q z z'|
      ≤ ∫⁻ w, C (z, w) * κ (w, z') ∂μ := by
    intro z z'
    unfold zsp11e_m3
    calc ENNReal.ofReal |∫ w, Q z w * linearisedKernel α (F N) s w z' ∂μ|
        = ‖∫ w, Q z w * linearisedKernel α (F N) s w z' ∂μ‖ₑ := (Real.enorm_eq_ofReal_abs _).symm
      _ ≤ ∫⁻ w, ‖Q z w * linearisedKernel α (F N) s w z'‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ w, ENNReal.ofReal |Q z w * linearisedKernel α (F N) s w z'| ∂μ :=
          lintegral_congr fun w => (Real.enorm_eq_ofReal_abs _)
      _ ≤ ∫⁻ w, C (z, w) * κ (w, z') ∂μ := lintegral_mono fun w => hpt z w z'
  have hκz : ∀ w : Phase, Measurable (fun z' : Phase => κ (w, z')) :=
    fun w => hκm.comp (measurable_const.prodMk measurable_id)
  have hstepA : ∀ z : Phase, ∫⁻ z', ∫⁻ w, C (z, w) * κ (w, z') ∂μ ∂μ ≤ (∫⁻ w, C (z, w) ∂μ) * R0 := by
    intro z
    have hCz : Measurable (fun w : Phase => C (z, w)) := hCm.comp (measurable_const.prodMk measurable_id)
    have hJ : AEMeasurable (Function.uncurry (fun z' w => C (z, w) * κ (w, z'))) (μ.prod μ) :=
      ((hCz.comp measurable_snd).mul (hκm.comp (measurable_snd.prodMk measurable_fst))).aemeasurable
    rw [lintegral_lintegral_swap (f := fun z' w => C (z, w) * κ (w, z')) hJ]
    rw [← lintegral_mul_const _ hCz]
    refine lintegral_mono fun w => ?_
    calc ∫⁻ z', C (z, w) * κ (w, z') ∂μ = C (z, w) * ∫⁻ z', κ (w, z') ∂μ :=
          lintegral_const_mul _ (hκz w)
      _ ≤ C (z, w) * R0 := mul_le_mul' le_rfl (hrow w)
  set ε : ENNReal := ENNReal.ofReal ((N : ℝ) ^ (-(2 : ℝ))) with hε
  set β : ℝ := 2 * (N : ℝ) ^ (-(8 : ℝ)) with hβ
  have hβ0 : 0 ≤ β := by positivity
  set uz : Phase → ENNReal := fun z => ENNReal.ofReal (F N s z ^ (-(1 / 64 : ℝ))) with huz_def
  set vz : Phase → ENNReal := fun z => ENNReal.ofReal
    (if F N s z < β then F N s z ^ (-(1 / 64 : ℝ)) else 0) with hvz_def
  set uw : Phase → ENNReal := fun z => ENNReal.ofReal (F N s z ^ (-(9 / 512 : ℝ))) with huw_def
  set vw : Phase → ENNReal := fun z => ENNReal.ofReal
    (if F N s z < β then F N s z ^ (-(9 / 512 : ℝ)) else 0) with hvw_def
  have hu_z : Measurable uz := ENNReal.measurable_ofReal.comp (hFm.pow_const _)
  have hv_z : Measurable vz := ENNReal.measurable_ofReal.comp
    (Measurable.ite (measurableSet_lt hFm measurable_const) (hFm.pow_const _) measurable_const)
  have hu_w : Measurable uw := ENNReal.measurable_ofReal.comp (hFm.pow_const _)
  have hv_w : Measurable vw := ENNReal.measurable_ofReal.comp
    (Measurable.ite (measurableSet_lt hFm measurable_const) (hFm.pow_const _) measurable_const)
  have hbq : ENNReal.ofReal ((2 * (N : ℝ) ^ (-(8 : ℝ))) ^ (1 / 4 : ℝ)) = T * ε := by
    rw [zsp11e_beta_quarter hN1, ENNReal.ofReal_mul hT0]
  have hCeq : ∀ p : Phase × Phase, C p = ENNReal.ofReal (W * Cψ) *
      (vz p.1 * uw p.2 + uz p.1 * vw p.2 + ε * (uz p.1 * uw p.2)) := by
    intro p
    have hsp := zsp11e_m3_split (F N s) N p.1 p.2 (hS.pos N hN1 s hs p.2)
    have ha : 0 ≤ (if F N s p.1 < β then F N s p.1 ^ (-(1 / 64 : ℝ)) else 0) := by
      split_ifs
      · exact Real.rpow_nonneg (hF0 _) _
      · exact le_rfl
    have hd : 0 ≤ (if F N s p.2 < β then F N s p.2 ^ (-(9 / 512 : ℝ)) else 0) := by
      split_ifs
      · exact Real.rpow_nonneg (hF0 _) _
      · exact le_rfl
    have hexp := zsp11e_ofReal_expand ha (Real.rpow_nonneg (hF0 p.2) (-(9 / 512 : ℝ)))
      (Real.rpow_nonneg (hF0 p.1) (-(1 / 64 : ℝ))) hd
      (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (-(2 : ℝ))) zero_le_one zero_le_one
    simp only [one_mul, mul_one, ENNReal.ofReal_one] at hexp
    show ENNReal.ofReal (W * Cψ) * ENNReal.ofReal (zsp11e_h (F N s) N p.1 p.2 *
      F N s p.2 ^ (-(1 / 512 : ℝ))) = _
    rw [hsp, hexp]
  have hYm : Measurable (fun p : Phase × Phase =>
      vz p.1 * uw p.2 + uz p.1 * vw p.2 + ε * (uz p.1 * uw p.2)) :=
    (((hv_z.comp measurable_fst).mul (hu_w.comp measurable_snd)).add
      ((hu_z.comp measurable_fst).mul (hv_w.comp measurable_snd))).add
      (measurable_const.mul ((hu_z.comp measurable_fst).mul (hu_w.comp measurable_snd)))
  have hhb := zsp11e_hh (μ := μ) (u1 := uz) (v1 := vz) (u2 := uw) (v2 := vw)
    hu_z hv_z hu_w hv_w (measurable_const (a := (1 : ENNReal))) (κ := fun _ _ => (1 : ENNReal))
    (ε := ε) (Ra := C9) (Rb := Cs9 * (T * ε)) (A1 := C64) (B1 := Cs64 * (T * ε))
    (fun z => by simpa only [mul_one] using (hw9 0 le_rfl N hN1 s hs).1)
    (fun z => by
      have h2 := (hs9 0 le_rfl N hN1 s hs β hβ0).1
      rw [hbq] at h2
      simpa only [mul_one] using h2)
    (hw64 0 le_rfl N hN1 s hs).1
    (by
      have h2 := (hs64 0 le_rfl N hN1 s hs β hβ0).1
      rw [hbq] at h2
      exact h2)
  have hnum : Cs64 * (T * ε) * C9 + C64 * (Cs9 * (T * ε)) + ε * C64 * C9 = ε * Kc := by
    rw [hKc]; ring
  have hCbd : ∫⁻ p, C p ∂(μ.prod μ) ≤ ENNReal.ofReal (W * Cψ) * (ε * Kc) := by
    calc ∫⁻ p, C p ∂(μ.prod μ)
        = ∫⁻ p, ENNReal.ofReal (W * Cψ) *
            (vz p.1 * uw p.2 + uz p.1 * vw p.2 + ε * (uz p.1 * uw p.2)) ∂(μ.prod μ) :=
          lintegral_congr fun p => hCeq p
      _ = ENNReal.ofReal (W * Cψ) * ∫⁻ p, (vz p.1 * uw p.2 + uz p.1 * vw p.2
            + ε * (uz p.1 * uw p.2)) ∂(μ.prod μ) := lintegral_const_mul _ hYm
      _ ≤ ENNReal.ofReal (W * Cψ) * (ε * Kc) := by
          refine mul_le_mul' le_rfl ?_
          simp only [mul_one] at hhb
          exact hhb.trans_eq hnum
  have hJ2 : Measurable (fun p : Phase × Phase => ∫⁻ w, C (p.1, w) * κ (w, p.2) ∂μ) := by
    have hf : Measurable (fun q : (Phase × Phase) × Phase => C (q.1.1, q.2) * κ (q.2, q.1.2)) :=
      (hCm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (hκm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    exact hf.lintegral_prod_right'
  have hMfin : ∫⁻ p, ENNReal.ofReal |zsp11e_m3 α (F N) s Q p.1 p.2| ∂(μ.prod μ)
      ≤ ENNReal.ofReal (W * Cψ) * (ε * Kc) * R0 := by
    calc ∫⁻ p, ENNReal.ofReal |zsp11e_m3 α (F N) s Q p.1 p.2| ∂(μ.prod μ)
        ≤ ∫⁻ p, ∫⁻ w, C (p.1, w) * κ (w, p.2) ∂μ ∂(μ.prod μ) :=
          lintegral_mono fun p => hm3le p.1 p.2
      _ = ∫⁻ z, ∫⁻ z', ∫⁻ w, C (z, w) * κ (w, z') ∂μ ∂μ ∂μ :=
          lintegral_prod _ hJ2.aemeasurable
      _ ≤ ∫⁻ z, (∫⁻ w, C (z, w) ∂μ) * R0 ∂μ := lintegral_mono fun z => hstepA z
      _ = (∫⁻ z, ∫⁻ w, C (z, w) ∂μ ∂μ) * R0 := lintegral_mul_const _ hCm.lintegral_prod_right'
      _ = (∫⁻ p, C p ∂(μ.prod μ)) * R0 := by rw [lintegral_prod _ hCm.aemeasurable]
      _ ≤ ENNReal.ofReal (W * Cψ) * (ε * Kc) * R0 := mul_le_mul' hCbd le_rfl
  have hM : ENNReal.ofReal (W * Cψ) * (ε * Kc) * R0 ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ?_ hKc_ne)) ?_
    · rw [hε]; exact ENNReal.ofReal_ne_top
    · rw [hR0]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hm3meas : Measurable (fun p : Phase × Phase => zsp11e_m3 α (F N) s Q p.1 p.2) :=
    zsp11e_m3_meas (ν := vlasovMeasure (F N) s) α (F N) s Q hQm hLm
  have hmabs : Measurable (fun p : Phase × Phase =>
      |zsp11e_m3 α (F N) s Q p.1 p.2|) :=
    continuous_abs.measurable.comp hm3meas
  obtain ⟨hI, hbd⟩ := be_integral_le_of_lintegral (μ := μ.prod μ)
    (G := fun p : Phase × Phase => |zsp11e_m3 α (F N) s Q p.1 p.2|)
    (fun p => abs_nonneg _) hmabs.aestronglyMeasurable hM hMfin
  refine ⟨(integrable_norm_iff hm3meas.aestronglyMeasurable).1
    (by simpa only [Real.norm_eq_abs] using hI), ?_⟩
  calc ∫ p, |zsp11e_m3 α (F N) s Q p.1 p.2| ∂(μ.prod μ)
      ≤ (ENNReal.ofReal (W * Cψ) * (ε * Kc) * R0).toReal := hbd
    _ = Cψ * Kc.toReal * c0 * (zsp11e_RowC α + CE) * W * (N : ℝ) ^ (-(2 : ℝ)) := by
        rw [hR0]
        simp only [ENNReal.toReal_mul]
        rw [ENNReal.toReal_ofReal (mul_nonneg hW hCψ), hε, ENNReal.toReal_ofReal (by positivity),
          ENNReal.toReal_ofReal hc0, ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ zsp11e_RowC α + CE)]
        ring

end RieszChaos.ProofsB
