module

public import RieszChaos.ProofsB.InfoGram.ShortSchattenRiemann

/-! # Schatten-4 Duhamel on the library interval without a positive-path-loss horizon -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter Topology
open scoped InnerProduct InnerProductSpace RealInnerProductSpace ENNReal NNReal

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

theorem infoGram_short_duhamel_schatten4
    (D : LinearisedPropagatorData α T f)
    (M : ℝ) (hM0 : 0≤M) (hM : ∀ s∈profileTimeInterval T, ‖D.Ufam s 0‖≤M)
    (C4 : ℝ) (hC4 : 0 ≤ C4)
    (hT4 : ∀ s ∈ profileTimeInterval T, IsSchatten4 (D.Tfam s))
    (hT4b : ∀ s (hs : s ∈ profileTimeInterval T),
      schatten4Norm (D.Tfam s) (hT4 s hs) ≤ C4) :
    ∃ CU : ℝ, 0 ≤ CU ∧
      (∀ t (ht : t ∈ profileTimeInterval T),
        ∃ h0 : IsSchatten4 (D.Ufam t 0 - 1),
          schatten4Norm (D.Ufam t 0 - 1) h0 ≤ CU * t) ∧
      (∀ t (ht : t ∈ profileTimeInterval T),
        ∃ h0 : IsSchatten4 ((D.Ufam t 0 - 1)†),
          schatten4Norm ((D.Ufam t 0 - 1)†) h0 ≤ CU * t) := by
  classical
  have hU4 : ∀ t (ht : t ∈ profileTimeInterval T),
      ∃ h0 : IsSchatten4 (D.Ufam t 0 - 1),
        schatten4Norm (D.Ufam t 0 - 1) h0 ≤ C4 * M * t := by
    intro t ht
    have htp : t ∈ profileTimeInterval T := ht
    have hpair : ∀ N : ℕ, ∃ h : IsSchatten4 (sd_duhamelRiemann D t N),
        schatten4Norm (sd_duhamelRiemann D t N) h ≤ C4 * M * t :=
      fun N => infoGram_short_duhamel_riemann_bound D hC4 hM0 hT4 hT4b hM ht N
    let hRS4 : ∀ N : ℕ, IsSchatten4 (sd_duhamelRiemann D t N) := fun N => (hpair N).choose
    have hRSb : ∀ N : ℕ, schatten4Norm (sd_duhamelRiemann D t N) (hRS4 N) ≤ C4 * M * t :=
      fun N => (hpair N).choose_spec
    have hconv : ∀ x : Lp ℝ 2 (vlasovMeasure f 0),
        Tendsto (fun N : ℕ => (sd_duhamelRiemann D t N) x) atTop
          (𝓝 ((D.Ufam t 0 - 1) x)) := by
      intro x
      have h0mem : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, ht.1.trans ht.2⟩
      have hTcont : ContinuousOn (fun s : ℝ => D.Tfam s) (Set.Icc 0 t) :=
        D.T_continuous.mono (fun s hs =>
          ⟨hs.1, hs.2.trans ht.2⟩)
      have hUcont : ContinuousOn (fun s : ℝ => D.Ufam s 0 x) (Set.Icc 0 t) :=
        sd_U_continuousOn_apply D htp x
      have hgcont : ContinuousOn
          (fun s : ℝ => D.Tfam s (D.Ufam s 0 x)) (Set.Icc 0 t) :=
        hTcont.clm_apply hUcont
      have hR := sd_tendsto_riemannSum_left ht.1 hgcont
      have hInt : ∫ s in (0 : ℝ)..t, D.Tfam s (D.Ufam s 0 x) =
          x - D.Ufam t 0 x := by
        have hin := D.propagator.integral_eq 0 h0mem t htp x
        calc ∫ s in (0 : ℝ)..t, D.Tfam s (D.Ufam s 0 x)
            = x - (x - ∫ s in (0 : ℝ)..t, D.Tfam s (D.Ufam s 0 x)) := by abel
          _ = x - D.Ufam t 0 x := by rw [← hin]
      have hneg : Tendsto (fun N : ℕ =>
            - ∑ i ∈ Finset.range (N + 1),
              (t / ((N : ℝ) + 1)) •
                D.Tfam ((i : ℝ) * t / ((N : ℝ) + 1))
                  (D.Ufam ((i : ℝ) * t / ((N : ℝ) + 1)) 0 x)) atTop
          (𝓝 (- ∫ s in (0 : ℝ)..t, D.Tfam s (D.Ufam s 0 x))) :=
        hR.neg
      rw [hInt] at hneg
      have hlim_eq : -(x - D.Ufam t 0 x) = (D.Ufam t 0 - 1) x := by
        change -(x - D.Ufam t 0 x) = D.Ufam t 0 x - x
        abel
      rw [hlim_eq] at hneg
      have hfun : (fun N : ℕ => (sd_duhamelRiemann D t N) x) =
          fun N : ℕ =>
            - ∑ i ∈ Finset.range (N + 1),
              (t / ((N : ℝ) + 1)) •
                D.Tfam ((i : ℝ) * t / ((N : ℝ) + 1))
                  (D.Ufam ((i : ℝ) * t / ((N : ℝ) + 1)) 0 x) := by
        funext N
        simp [sd_duhamelRiemann]
      rw [hfun]
      exact hneg
    obtain ⟨hlim, hlimb⟩ := sd_isSchatten4_of_tendsto_strong_seq
      (Z := fun N => sd_duhamelRiemann D t N) (Zlim := D.Ufam t 0 - 1)
      (C := C4 * M * t)
      (mul_nonneg (mul_nonneg hC4 hM0) ht.1) hRS4 hRSb hconv
    exact ⟨hlim, by simpa [mul_assoc] using hlimb⟩
  refine ⟨C4 * M, mul_nonneg hC4 hM0, hU4, ?_⟩
  intro t ht
  obtain ⟨h0, h0b⟩ := hU4 t ht
  let h0adj : IsSchatten4 ((D.Ufam t 0 - 1)†) := sd_isSchatten4_adjoint _ h0
  refine ⟨h0adj, ?_⟩
  have hnorm : schatten4Norm ((D.Ufam t 0 - 1)†) h0adj =
      schatten4Norm (D.Ufam t 0 - 1) h0 :=
    sd_schatten4Norm_adjoint_eq (D.Ufam t 0 - 1) h0
  rw [hnorm]
  exact h0b



end RieszChaos.ProofsB
