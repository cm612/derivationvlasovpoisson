module

public import RieszChaos.ProofsB.Lead.FamDefs
public import RieszChaos.ProofsB.Lead.SfnB
public import RieszChaos.ProofsB.I1TraceLog.TraceLogPerturb

/-! # Abstract family theorem (prefix `sdfam_`), part (1)

`sdfam_abstract`: for `M₀ ≥ 1` there is `M ≥ 1` (depending only on `M₀`) such that every family
`Tt`, `V` on `[0,τ]` with the stated bounds, and every split `Tt s = P + R`, is a `LeadFamily`.
The Schatten-4 bound of `V s - 1` comes from the Riemann-sum argument of `sfn_duhamel_isSchatten4`,
specialised to a family `V` (the two-parameter propagator is not needed). -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A Hilbert–Schmidt operator is Schatten-4 with `S_4` norm at most its Hilbert–Schmidt norm. -/
lemma sdfam_hs_schatten4 {P : H →L[ℝ] H} (hP : IsHilbertSchmidt P) :
    ∃ h : IsSchatten4 P, schatten4Norm P h ≤ hsNorm P hP := by
  have hadj : IsHilbertSchmidt (ContinuousLinearMap.adjoint P) := ps_isHilbertSchmidt_adjoint P hP
  have hAB : IsHilbertSchmidt (ContinuousLinearMap.adjoint P ∘L P) :=
    hl_isHilbertSchmidt_comp_right hadj P
  have hsn : hsNorm (ContinuousLinearMap.adjoint P ∘L P) hAB ≤ ‖P‖ * hsNorm (ContinuousLinearMap.adjoint P) hadj :=
    sd_hsNorm_comp_right_le hadj hAB
  have hadjn : hsNorm (ContinuousLinearMap.adjoint P) hadj = hsNorm P hP := sd_hsNorm_adjoint_eq hP
  have hop : ‖P‖ ≤ hsNorm P hP := RieszChaos.I1.opNorm_le_hsNorm hP
  have hP0 : 0 ≤ hsNorm P hP := hsNorm_nonneg P hP
  have hsq : hsNorm (ContinuousLinearMap.adjoint P ∘L P) hAB ≤ hsNorm P hP ^ 2 := by
    rw [hadjn] at hsn
    nlinarith [mul_le_mul_of_nonneg_right hop hP0]
  refine ⟨hAB, ?_⟩
  unfold schatten4Norm
  calc Real.sqrt (hsNorm (ContinuousLinearMap.adjoint P ∘L P) hAB)
      ≤ Real.sqrt (hsNorm P hP ^ 2) := Real.sqrt_le_sqrt hsq
    _ = hsNorm P hP := Real.sqrt_sq hP0

/-- Schatten-4 bound of `V s - 1` and its adjoint for a family `V` with a uniform Schatten-4
bound on the generator `Tt` (Riemann sums as in `sfn_duhamel_isSchatten4`). -/
lemma sdfam_duhamel_S4 (τ C4 M : ℝ) (Tt V : ℝ → H →L[ℝ] H) (hτ : 0 < τ) (hC4 : 0 ≤ C4) (hM0 : 0 ≤ M)
    (hTc : ContinuousOn Tt (Icc 0 τ))
    (hVc : ∀ x : H, ContinuousOn (fun s : ℝ => V s x) (Icc 0 τ))
    (hVeq : ∀ s ∈ Icc (0 : ℝ) τ, ∀ x : H, V s x = x - ∫ r in (0 : ℝ)..s, Tt r (V r x))
    (hT4 : ∀ s ∈ Icc (0 : ℝ) τ, IsSchatten4 (Tt s))
    (hT4b : ∀ s (hs : s ∈ Icc (0 : ℝ) τ), schatten4Norm (Tt s) (hT4 s hs) ≤ C4)
    (hM : ∀ s ∈ Icc (0 : ℝ) τ, ‖V s‖ ≤ M) :
    ∀ t ∈ Icc (0 : ℝ) τ,
      (∃ h : IsSchatten4 (V t - 1), schatten4Norm (V t - 1) h ≤ C4 * M * t) ∧
      (∃ h : IsSchatten4 (ContinuousLinearMap.adjoint (V t - 1)),
        schatten4Norm (ContinuousLinearMap.adjoint (V t - 1)) h ≤ C4 * M * t) := by
  classical
  intro t ht
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) τ := ⟨le_rfl, hτ.le⟩
  have hU4 : ∃ h0 : IsSchatten4 (V t - 1), schatten4Norm (V t - 1) h0 ≤ C4 * M * t := by
    have hpair : ∀ N : ℕ, ∃ h : IsSchatten4 (sfn_duhamelRiemann Tt (fun a _ => V a) t N),
        schatten4Norm (sfn_duhamelRiemann Tt (fun a _ => V a) t N) h ≤ C4 * M * t :=
      fun N => sfn_duhamelRiemann_isSchatten4_bound τ hτ Tt (fun a _ => V a) hC4 hM0 hT4 hT4b hM ht N
    let hRS4 : ∀ N : ℕ, IsSchatten4 (sfn_duhamelRiemann Tt (fun a _ => V a) t N) :=
      fun N => (hpair N).choose
    have hRSb : ∀ N : ℕ, schatten4Norm (sfn_duhamelRiemann Tt (fun a _ => V a) t N) (hRS4 N)
        ≤ C4 * M * t := fun N => (hpair N).choose_spec
    have hconv : ∀ x : H,
        Tendsto (fun N : ℕ => (sfn_duhamelRiemann Tt (fun a _ => V a) t N) x) atTop
          (𝓝 ((V t - 1) x)) := by
      intro x
      have hTcont : ContinuousOn (fun s : ℝ => Tt s) (Set.Icc 0 t) :=
        hTc.mono (fun s hs => ⟨hs.1, by linarith [hs.2, ht.2]⟩)
      have hUcont : ContinuousOn (fun s : ℝ => V s x) (Set.Icc 0 t) :=
        (hVc x).mono (fun s hs => ⟨hs.1, by linarith [hs.2, ht.2]⟩)
      have hgcont : ContinuousOn (fun s : ℝ => Tt s (V s x)) (Set.Icc 0 t) :=
        hTcont.clm_apply hUcont
      have hR := sd_tendsto_riemannSum_left ht.1 hgcont
      have hInt : ∫ s in (0 : ℝ)..t, Tt s (V s x) = x - V t x := by
        have hin := hVeq t ht x
        calc ∫ s in (0 : ℝ)..t, Tt s (V s x)
            = x - (x - ∫ s in (0 : ℝ)..t, Tt s (V s x)) := by abel
          _ = x - V t x := by rw [← hin]
      have hneg : Tendsto (fun N : ℕ =>
            - ∑ i ∈ Finset.range (N + 1),
              (t / ((N : ℝ) + 1)) •
                Tt ((i : ℝ) * t / ((N : ℝ) + 1))
                  (V ((i : ℝ) * t / ((N : ℝ) + 1)) x)) atTop
          (𝓝 (- ∫ s in (0 : ℝ)..t, Tt s (V s x))) :=
        hR.neg
      rw [hInt] at hneg
      have hlim_eq : -(x - V t x) = (V t - 1) x := by
        change -(x - V t x) = V t x - x
        abel
      rw [hlim_eq] at hneg
      have hfun : (fun N : ℕ => (sfn_duhamelRiemann Tt (fun a _ => V a) t N) x) =
          fun N : ℕ =>
            - ∑ i ∈ Finset.range (N + 1),
              (t / ((N : ℝ) + 1)) •
                Tt ((i : ℝ) * t / ((N : ℝ) + 1))
                  (V ((i : ℝ) * t / ((N : ℝ) + 1)) x) := by
        funext N
        simp [sfn_duhamelRiemann]
      rw [hfun]
      exact hneg
    obtain ⟨hlim, hlimb⟩ := sd_isSchatten4_of_tendsto_strong_seq
      (Z := fun N => sfn_duhamelRiemann Tt (fun a _ => V a) t N) (Zlim := V t - 1)
      (C := C4 * M * t)
      (mul_nonneg (mul_nonneg hC4 hM0) ht.1) hRS4 hRSb hconv
    exact ⟨hlim, hlimb⟩
  obtain ⟨h0, h0b⟩ := hU4
  refine ⟨⟨h0, h0b⟩, ?_⟩
  refine ⟨sd_isSchatten4_adjoint _ h0, ?_⟩
  rw [sd_schatten4Norm_adjoint_eq (V t - 1) h0]
  exact h0b

/-- **Part (1): the abstract family theorem.** For `M₀ ≥ 1` the constant `M = M₀ + M₀²` works for
all `τ ∈ (0,1]`, all `K, w ≥ 0`, and every family satisfying the hypotheses. -/
theorem sdfam_abstract (M₀ : ℝ) (hM₀ : 1 ≤ M₀) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (τ K w : ℝ) (Tt V : ℝ → H →L[ℝ] H),
      0 < τ → τ ≤ 1 → 0 ≤ K → 0 ≤ w →
      ContinuousOn Tt (Icc 0 τ) →
      (∀ s ∈ Icc (0 : ℝ) τ, ∃ h : IsSchatten4 (Tt s), schatten4Norm (Tt s) h ≤ M₀) →
      (∀ s ∈ Icc (0 : ℝ) τ, ∃ h : IsSchatten4 (ContinuousLinearMap.adjoint (Tt s)),
        schatten4Norm (ContinuousLinearMap.adjoint (Tt s)) h ≤ M₀) →
      (∀ s ∈ Icc (0 : ℝ) τ, ∀ x : H, V s x = x - ∫ r in (0 : ℝ)..s, Tt r (V r x)) →
      (∀ s ∈ Icc (0 : ℝ) τ, ‖V s‖ ≤ M₀) →
      (∀ x : H, ContinuousOn (fun s : ℝ => V s x) (Icc 0 τ)) →
      (∀ s ∈ Icc (0 : ℝ) τ, ∀ x : H, ‖x‖ ≤ M₀ * ‖V s x‖) →
      (∀ s ∈ Icc (0 : ℝ) τ, ∃ P R : H →L[ℝ] H, Tt s = P + R ∧
        (∃ h : IsHilbertSchmidt P, hsNorm P h ≤ K) ∧
        (∃ h : IsSchatten4 R, schatten4Norm R h ≤ w)) →
      LeadFamily Tt V τ M K w := by
  refine ⟨M₀ + M₀ ^ 2, by nlinarith, ?_⟩
  intro τ K w Tt V hτ hτ1 hK hw hTc hT4 hT4adj hVeq hVb hVc hlow hsplit
  have hM0 : M₀ ≤ M₀ + M₀ ^ 2 := by nlinarith
  have hMM : M₀ * M₀ ≤ M₀ + M₀ ^ 2 := by nlinarith
  have hM1 : 1 ≤ M₀ + M₀ ^ 2 := by nlinarith
  have hτM : τ ≤ M₀ + M₀ ^ 2 := by linarith
  have hT4' : ∀ s (hs : s ∈ Icc (0 : ℝ) τ), IsSchatten4 (Tt s) := fun s hs => (hT4 s hs).choose
  have hT4b' : ∀ s (hs : s ∈ Icc (0 : ℝ) τ), schatten4Norm (Tt s) (hT4' s hs) ≤ M₀ :=
    fun s hs => (hT4 s hs).choose_spec
  have hVeq' : ∀ s ∈ Icc (0 : ℝ) τ, ∀ x : H, V s x = x - ∫ r in (0 : ℝ)..s, Tt r (V r x) :=
    fun s hs x => hVeq s hs x
  have hdu := sdfam_duhamel_S4 τ M₀ M₀ Tt V hτ (by linarith) (by linarith) hTc hVc hVeq' hT4' hT4b'
    hVb
  refine
    { tau_pos := hτ
      tau_le := hτM
      one_le := hM1
      K_nonneg := hK
      w_nonneg := hw
      T_cont := hTc
      U_cont := hVc
      U_eq := hVeq'
      U_bd := fun s hs => (hVb s hs).trans hM0
      U_lower := fun s hs x => (hlow s hs x).trans
        (mul_le_mul_of_nonneg_right hM0 (norm_nonneg _))
      T_four := fun s hs => by
        obtain ⟨h, hb⟩ := (hT4 s hs)
        exact ⟨h, hb.trans hM0⟩
      T_four_adj := fun s hs => by
        obtain ⟨h, hb⟩ := (hT4adj s hs)
        exact ⟨h, hb.trans hM0⟩
      X_four := fun s hs => by
        obtain ⟨⟨h, hb⟩, _⟩ := hdu s hs
        exact ⟨h, hb.trans (mul_le_mul_of_nonneg_right hMM hs.1)⟩
      X_four_adj := fun s hs => by
        obtain ⟨_, ⟨h, hb⟩⟩ := hdu s hs
        exact ⟨h, hb.trans (mul_le_mul_of_nonneg_right hMM hs.1)⟩
      split := hsplit }

end RieszChaos.ProofsB
