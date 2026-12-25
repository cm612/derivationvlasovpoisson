module

public import ChaosF.Final.Proofs.AdjUniA
public import Mathlib.Topology.Algebra.Order.Floor

/-! # ADJ, J6: uniqueness of the adjoint solution. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- Along a characteristic, an adjoint solution has derivative `K * J_{φ,s}`. -/
theorem adj_uni_char {T pad pad' K : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {φ : ℝ → Phase → ℝ}
    (hΦ : ReferenceFlow T pad f Φ) (hp : 0 < pad') (hle : pad' ≤ pad) (hw : adj_WeakTest T pad' K φ)
    (hL : ∀ t ∈ paddedWindow T pad', ∀ z, adj_linearisedGenerator f φ t z = 0)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (z : Phase) :
    HasDerivAt (fun r => φ r (Φ r t z))
      (adj_kernelConvolution (adj_testCurrent f φ s) (Φ s t z).1) s := by
  have hsw : s ∈ paddedWindow T pad' := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsp : s ∈ paddedWindow T pad := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have htp : t ∈ paddedWindow T pad := ⟨by linarith [ht.1, ht.2], by linarith [ht.2, ht.1]⟩
  set y : Phase := Φ s t z with hy
  set e : Pos := RepulsiveChaos.E f s y.1 with he
  have hγ : HasDerivAt (fun r => (r, Φ r t z)) ((1 : ℝ), (y.2, e)) s :=
    (hasDerivAt_id s).prodMk (hΦ.deriv t htp s hsp z)
  have hF : DifferentiableAt ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, y) :=
    (hw.time_C1.contDiffAt (((show IsOpen (paddedWindow T pad') from isOpen_Ioo).prod isOpen_univ).mem_nhds ⟨hsw, mem_univ _⟩)).differentiableAt
      one_ne_zero
  have h := hF.hasFDerivAt.comp_hasDerivAt s (f := fun r => (r, Φ r t z)) hγ
  have hφd : DifferentiableAt ℝ (φ s) y := (hw.smooth_phase s hsw).differentiable (by norm_num) y
  have h1 : fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, y) ((0 : ℝ), ((0 : Pos), e)) =
      fderiv ℝ (φ s) y (0, e) := by
    have hc := hF.hasFDerivAt.comp y (f := fun y' : Phase => (s, y')) (hasFDerivAt_prodMk_right s y)
    have hc' : HasFDerivAt (φ s) ((fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, y)).comp
        (ContinuousLinearMap.inr ℝ ℝ Phase)) y := hc
    rw [hc'.fderiv]
    rfl
  have h2 : fderiv ℝ (φ s) y (0, e) = inner ℝ e (adj_velocityGrad φ s y) := by
    have hc : HasFDerivAt (fun v : Pos => φ s (y.1, v))
        ((fderiv ℝ (φ s) y).comp (ContinuousLinearMap.inr ℝ Pos Pos)) y.2 :=
      hφd.hasFDerivAt.comp y.2 (hasFDerivAt_prodMk_right y.1 y.2)
    unfold adj_velocityGrad gradient
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, hc.fderiv]
    rfl
  have h3 : fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, y) (1, (y.2, e)) =
      adj_kernelConvolution (adj_testCurrent f φ s) y.1 := by
    have hsplit : ((1 : ℝ), ((y.2, e) : Phase)) = (1, (y.2, 0)) + (0, (0, e)) := by
      simp
    rw [hsplit, map_add, h1, h2]
    have h0 := hL s hsw y
    unfold adj_linearisedGenerator adj_timeTransport at h0
    rw [← he] at h0
    linarith
  rw [h3] at h
  exact h

/-- **J6**, with only the clause of J2 at order zero (tests with bounded derivative). -/
theorem adj_unique_of_zero {T pad : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} (hpad : 0 < pad)
    (hD : adj_Data T pad f) (hΦ : ReferenceFlow T pad f Φ)
    (h2 : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ u ∈ adj_I T pad, ∀ (h : Phase → ℝ) (M : ℝ), ContDiff ℝ 1 h →
      (∃ B : ℝ, ∀ z, ‖fderiv ℝ h z‖ ≤ B) → (∀ z, |h z| ≤ M) →
      ∀ x : Pos, |adj_kernelConvolution (adj_testCurrent f (fun _ => h) u) x| ≤ C₀ * M) :
    adj_J6Stmt T pad f Φ := by
  obtain ⟨C₀, hC₀, h3⟩ := h2
  intro τ hτ ψ _ φ φ' ⟨hφτ, p, K, hp, hple, hw, hL⟩ ⟨hφ'τ, p', K', hp', hp'le, hw', hL'⟩ t ht
  funext z0
  have hsub : ∀ s ∈ Icc 0 T, s ∈ paddedWindow T p ∧ s ∈ paddedWindow T p' ∧ s ∈ adj_I T pad ∧
      s ∈ paddedWindow T pad := by
    intro s hs
    exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      ⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  set M : ℝ := K + K' with hM
  have hM0 : 0 ≤ M := by linarith [hw.K_pos, hw'.K_pos]
  have hC1 : ∀ s ∈ Icc 0 T, ContDiff ℝ 1 (φ s) ∧ ContDiff ℝ 1 (φ' s) ∧
      (∀ z, ‖fderiv ℝ (φ s) z‖ ≤ K) ∧ (∀ z, ‖fderiv ℝ (φ' s) z‖ ≤ K') := by
    intro s hs
    refine ⟨(hw.smooth_phase s (hsub s hs).1).of_le (by norm_num),
      (hw'.smooth_phase s (hsub s hs).2.1).of_le (by norm_num), fun z => ?_, fun z => ?_⟩
    · have := hw.bounded s (hsub s hs).1 z 1 (by omega)
      rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this
    · have := hw'.bounded s (hsub s hs).2.1 z 1 (by omega)
      rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this
  have hind : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ z : Phase,
      |φ' t z - φ t z| ≤ M * C₀ ^ n * |t - τ| ^ n / n.factorial := by
    intro n
    induction n with
    | zero =>
      intro t ht z
      have h1 := hw.bounded t (hsub t ht).1 z 0 (by omega)
      have h1' := hw'.bounded t (hsub t ht).2.1 z 0 (by omega)
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1 h1'
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      exact (abs_sub _ _).trans (by linarith)
    | succ n ih =>
      intro t ht z
      have hIcc : uIcc t τ ⊆ Icc 0 T := (convex_Icc (0 : ℝ) T).ordConnected.uIcc_subset ht hτ
      set D : ℝ → ℝ := fun r => φ' r (Φ r t z) - φ r (Φ r t z) with hDf
      set g : ℝ → ℝ := fun s => adj_uni_G f s (fun y => φ' s y - φ s y) (Φ s t z).1 with hg
      have hder : ∀ s ∈ uIcc t τ, HasDerivAt D (g s) s := by
        intro s hs
        have hs' := hIcc hs
        obtain ⟨a, b, c, d⟩ := hC1 s hs'
        have h := (adj_uni_char hΦ hp' hp'le hw' hL' hs' ht z).sub
          (adj_uni_char hΦ hp hple hw hL hs' ht z)
        have e : g s = adj_kernelConvolution (adj_testCurrent f φ' s) (Φ s t z).1 -
            adj_kernelConvolution (adj_testCurrent f φ s) (Φ s t z).1 :=
          adj_uni_G_sub hpad hD (hsub s hs').2.2.1 b a d c _
        rw [e]
        exact h
      have hbd : ∀ s ∈ uIcc t τ, ‖g s‖ ≤ (C₀ * (M * C₀ ^ n / n.factorial)) * |s - τ| ^ n := by
        intro s hs
        have hs' := hIcc hs
        obtain ⟨a, b, c, d⟩ := hC1 s hs'
        have h := h3 s (hsub s hs').2.2.1 (fun y => φ' s y - φ s y) (M * C₀ ^ n * |s - τ| ^ n / n.factorial)
          (b.sub a) ⟨K' + K, fun y => by
            rw [fderiv_fun_sub (b.differentiable one_ne_zero y) (a.differentiable one_ne_zero y)]
            exact (norm_sub_le _ _).trans (add_le_add (d y) (c y))⟩ (fun y => ih s hs' y) (Φ s t z).1
        rw [Real.norm_eq_abs]
        exact h.trans_eq (by ring)
      have hbi : IntervalIntegrable (fun s => (C₀ * (M * C₀ ^ n / n.factorial)) * |s - τ| ^ n) volume t τ :=
        (by fun_prop : Continuous fun s : ℝ => (C₀ * (M * C₀ ^ n / n.factorial)) * |s - τ| ^ n).intervalIntegrable _ _
      have hgi : IntervalIntegrable g volume t τ := by
        rw [intervalIntegrable_iff]
        have hm : AEStronglyMeasurable g (volume.restrict (uIoc t τ)) := by
          refine (aestronglyMeasurable_deriv D _).congr ?_
          refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun s hs => ?_)
          exact (hder s (uIoc_subset_uIcc hs)).deriv
        refine (intervalIntegrable_iff.1 hbi).mono' hm ?_
        exact (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun s hs => hbd s (uIoc_subset_uIcc hs))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hgi
      have hDτ : D τ = 0 := by simp only [hDf, hφτ, hφ'τ, sub_self]
      have hDt : D t = φ' t z - φ t z := by simp only [hDf, hΦ.self t (hsub t ht).2.2.2]
      have hle : |(∫ s in t..τ, g s)| ≤ |(∫ s in t..τ, (C₀ * (M * C₀ ^ n / n.factorial)) * |s - τ| ^ n)| := by
        rw [← Real.norm_eq_abs]
        exact intervalIntegral.norm_integral_le_abs_of_norm_le
          ((ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun s hs => hbd s (uIoc_subset_uIcc hs))) hbi
      rw [hftc, hDτ, hDt, zero_sub, abs_neg] at hle
      refine hle.trans_eq ?_
      have hc : 0 ≤ C₀ * (M * C₀ ^ n / n.factorial) := by positivity
      rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hc, adj_uni_int_pow,
        Nat.factorial_succ]
      push_cast
      have hf : (n.factorial : ℝ) ≠ 0 := by positivity
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
  have hlim : Tendsto (fun n : ℕ => M * C₀ ^ n * |t - τ| ^ n / n.factorial) atTop (𝓝 0) := by
    have h := (FloorSemiring.tendsto_pow_div_factorial_atTop (C₀ * |t - τ|)).const_mul M
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    rw [mul_pow]
    ring
  have h0 : |φ' t z0 - φ t z0| ≤ 0 := ge_of_tendsto' hlim fun n => hind n t ht z0
  have := abs_nonpos_iff.1 h0
  linarith

/-- **J6**: uniqueness, from J2. -/
theorem adj_unique {T pad : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} (hpad : 0 < pad)
    (hD : adj_Data T pad f) (hΦ : ReferenceFlow T pad f Φ) (h2 : adj_J2Stmt T pad f) :
    adj_J6Stmt T pad f Φ := by
  obtain ⟨C₀, hC₀, _, _, h3⟩ := h2
  refine adj_unique_of_zero hpad hD hΦ ⟨C₀, hC₀, fun u hu h M hh hB hM x => ?_⟩
  apply h3 u hu h M <;> assumption

end ChaosF.Proofs
