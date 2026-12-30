module

public import RieszChaos.ProofsB.SchattenDuhamel
public import RieszChaos.Soft.Setup

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Left Riemann sum for `U_{t,0} - 1 = - ∫_0^t T_s U_{s,0} ds` (abstract). -/
noncomputable def sfn_duhamelRiemann (Tf : ℝ → E →L[ℝ] E) (U : ℝ → ℝ → E →L[ℝ] E)
    (t : ℝ) (N : ℕ) : E →L[ℝ] E :=
  - ∑ i ∈ Finset.range (N + 1),
      (t / ((N : ℝ) + 1)) •
        (Tf ((i : ℝ) * t / ((N : ℝ) + 1)) ∘L U ((i : ℝ) * t / ((N : ℝ) + 1)) 0)

/-- Strong continuity of `s ↦ U_{s,0} x` on `[0,t]` (abstract). -/
lemma sfn_U_continuousOn_apply (T0 : ℝ) (hT0 : 0 < T0) (Tf : ℝ → E →L[ℝ] E)
    (U : ℝ → ℝ → E →L[ℝ] E)
    (hintg : ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0, ∀ x : E,
      IntervalIntegrable (fun r : ℝ => Tf r (U r s x)) volume s t)
    (hint : ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0, ∀ x : E,
      U t s x = x - ∫ r in s..t, Tf r (U r s x))
    {t : ℝ} (ht : t ∈ softTimeInterval T0) (x : E) :
    ContinuousOn (fun s : ℝ => U s 0 x) (Set.Icc 0 t) := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  have hInt : IntervalIntegrable (fun r : ℝ => Tf r (U r 0 x)) volume 0 t :=
    hintg 0 h0 t ht x
  have hprim := intervalIntegral.continuousOn_primitive_interval' hInt Set.left_mem_uIcc
  rw [Set.uIcc_of_le ht.1] at hprim
  refine ((continuousOn_const (c := x)).sub hprim).congr ?_
  intro s hs
  have hsp : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans ht.2⟩
  exact hint 0 h0 s hsp x

/-- Riemann-sum `S_4` bound (abstract). -/
lemma sfn_duhamelRiemann_isSchatten4_bound (T0 : ℝ) (hT0 : 0 < T0)
    (Tf : ℝ → E →L[ℝ] E) (U : ℝ → ℝ → E →L[ℝ] E)
    {C4 M : ℝ} (hC4 : 0 ≤ C4) (hM0 : 0 ≤ M)
    (hT4 : ∀ s ∈ softTimeInterval T0, IsSchatten4 (Tf s))
    (hT4b : ∀ s (hs : s ∈ softTimeInterval T0), schatten4Norm (Tf s) (hT4 s hs) ≤ C4)
    (hM : ∀ s ∈ softTimeInterval T0, ‖U s 0‖ ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T0) (N : ℕ) :
    ∃ h : IsSchatten4 (sfn_duhamelRiemann Tf U t N),
      schatten4Norm (sfn_duhamelRiemann Tf U t N) h ≤ C4 * M * t := by
  classical
  let d : ℝ := (N : ℝ) + 1
  have hdpos : 0 < d := by positivity
  let c : ℝ := t / d
  have hc0 : 0 ≤ c := div_nonneg ht.1 hdpos.le
  let term : ℕ → E →L[ℝ] E := fun i =>
    if hi : i < N + 1 then
      c • (Tf ((i : ℝ) * t / d) ∘L U ((i : ℝ) * t / d) 0)
    else 0
  have hgrid_mem : ∀ i : ℕ, i < N + 1 →
      ((i : ℝ) * t / d) ∈ softTimeInterval T0 := by
    intro i hi
    have hi_le : (i : ℝ) ≤ d := by
      have hile : i ≤ N + 1 := Nat.le_of_lt hi
      simpa [d] using (show (i : ℝ) ≤ (N : ℝ) + 1 by exact_mod_cast hile)
    have hsi_nonneg : 0 ≤ (i : ℝ) * t / d := by
      refine div_nonneg ?_ hdpos.le
      exact mul_nonneg (Nat.cast_nonneg i) ht.1
    have hsi_le_t : (i : ℝ) * t / d ≤ t := by
      rw [div_le_iff₀ hdpos]
      calc (i : ℝ) * t ≤ d * t := mul_le_mul_of_nonneg_right hi_le ht.1
        _ = t * d := by ring
    exact ⟨hsi_nonneg, by linarith [hsi_le_t, ht.2, hT0]⟩
  have hterm4 : ∀ i, IsSchatten4 (term i) := by
    intro i
    by_cases hi : i < N + 1
    · have hsi := hgrid_mem i hi
      have hcomp : IsSchatten4
          (Tf ((i : ℝ) * t / d) ∘L U ((i : ℝ) * t / d) 0) :=
        sd_isSchatten4_comp_right_bounded (Tf ((i : ℝ) * t / d))
          (U ((i : ℝ) * t / d) 0) (hT4 _ hsi)
      have hsmul : IsSchatten4
          (c • (Tf ((i : ℝ) * t / d) ∘L U ((i : ℝ) * t / d) 0)) :=
        sd_isSchatten4_smul _ hcomp c
      have hterm_eq : term i =
          c • (Tf ((i : ℝ) * t / d) ∘L U ((i : ℝ) * t / d) 0) := by
        dsimp only [term]
        rw [dif_pos hi]
      rw [hterm_eq]
      exact hsmul
    · have hterm_eq : term i = 0 := by
        dsimp only [term]
        rw [dif_neg hi]
      rw [hterm_eq]
      exact isSchatten4_zero
  have hterm_bound : ∀ i ∈ Finset.range (N + 1),
      schatten4Norm (term i) (hterm4 i) ≤ c * (C4 * M) := by
    intro i hi_range
    have hi : i < N + 1 := Finset.mem_range.mp hi_range
    have hsi := hgrid_mem i hi
    have hcomp : IsSchatten4
        (Tf ((i : ℝ) * t / d) ∘L U ((i : ℝ) * t / d) 0) :=
      sd_isSchatten4_comp_right_bounded (Tf ((i : ℝ) * t / d))
        (U ((i : ℝ) * t / d) 0) (hT4 _ hsi)
    have hsmul : IsSchatten4
        (c • (Tf ((i : ℝ) * t / d) ∘L U ((i : ℝ) * t / d) 0)) :=
      sd_isSchatten4_smul _ hcomp c
    have hterm_eq : term i =
        c • (Tf ((i : ℝ) * t / d) ∘L U ((i : ℝ) * t / d) 0) := by
      dsimp only [term]
      rw [dif_pos hi]
    let X : E →L[ℝ] E :=
      Tf ((i : ℝ) * t / d) ∘L U ((i : ℝ) * t / d) 0
    have hnorm1 : schatten4Norm (term i) (hterm4 i) =
        schatten4Norm (c • X) hsmul := by
      exact sd_schatten4Norm_congr_op hterm_eq (hterm4 i) hsmul
    have hproofeq : schatten4Norm (c • X) hsmul =
        schatten4Norm (c • X) (sd_isSchatten4_smul X hcomp c) :=
      sd_schatten4Norm_congr_proof hsmul (sd_isSchatten4_smul X hcomp c)
    have hnorm2 : schatten4Norm (c • X) (sd_isSchatten4_smul X hcomp c) =
        |c| * schatten4Norm X hcomp := sd_schatten4Norm_smul X hcomp c
    rw [hnorm1, hproofeq, hnorm2, abs_of_nonneg hc0]
    refine mul_le_mul_of_nonneg_left ?_ hc0
    calc schatten4Norm X hcomp
        ≤ schatten4Norm (Tf ((i : ℝ) * t / d)) (hT4 _ hsi) *
            ‖U ((i : ℝ) * t / d) 0‖ := by
          exact sd_schatten4Norm_comp_right_bounded (Tf ((i : ℝ) * t / d))
            (U ((i : ℝ) * t / d) 0) (hT4 _ hsi)
      _ ≤ C4 * M := by
          exact mul_le_mul (hT4b _ hsi) (hM _ hsi) (norm_nonneg _) hC4
  have hsum4 := sd_schatten4_finset_sum (Finset.range (N + 1)) term hterm4
  have hsum_eq : (∑ i ∈ Finset.range (N + 1), term i) =
      ∑ i ∈ Finset.range (N + 1),
        c • (Tf ((i : ℝ) * t / d) ∘L U ((i : ℝ) * t / d) 0) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi_lt := Finset.mem_range.mp hi
    dsimp only [term]
    rw [dif_pos hi_lt]
  let S : E →L[ℝ] E :=
    ∑ i ∈ Finset.range (N + 1),
      c • (Tf ((i : ℝ) * t / d) ∘L U ((i : ℝ) * t / d) 0)
  have hS4 : IsSchatten4 S := by
    dsimp only [S]
    rw [← hsum_eq]
    exact hsum4.1
  have hSb : schatten4Norm S hS4 ≤ C4 * M * t := by
    have h1 : schatten4Norm S hS4 = schatten4Norm (∑ i ∈ Finset.range (N + 1), term i)
        hsum4.1 := sd_schatten4Norm_congr_op hsum_eq.symm hS4 hsum4.1
    rw [h1]
    calc schatten4Norm (∑ i ∈ Finset.range (N + 1), term i) hsum4.1
        ≤ ∑ i ∈ Finset.range (N + 1), schatten4Norm (term i) (hterm4 i) :=
          hsum4.2 hsum4.1
      _ ≤ ∑ i ∈ Finset.range (N + 1), c * (C4 * M) :=
          Finset.sum_le_sum hterm_bound
      _ = (N + 1 : ℝ) * (c * (C4 * M)) := by simp
      _ = C4 * M * t := by
          simp only [c, d]
          field_simp
  have hneg4 : IsSchatten4 (-S) := by
    have h := sd_isSchatten4_smul S hS4 (-1)
    have heq : (-1 : ℝ) • S = -S := neg_one_smul ℝ S
    have h4 : IsSchatten4 (-S) := by rw [← heq]; exact h
    exact h4
  have hnegb : schatten4Norm (-S) hneg4 ≤ C4 * M * t := by
    have heq : (-1 : ℝ) • S = -S := neg_one_smul ℝ S
    have hsmul := sd_isSchatten4_smul S hS4 (-1)
    have h1 : schatten4Norm (-S) hneg4 = schatten4Norm ((-1 : ℝ) • S) hsmul :=
      sd_schatten4Norm_congr_op heq.symm hneg4 hsmul
    rw [h1, sd_schatten4Norm_smul]
    have hcabs : |(-1 : ℝ)| = 1 := by norm_num
    rw [hcabs, one_mul]
    exact hSb
  have hRS_eq : sfn_duhamelRiemann Tf U t N = -S := by
    simp only [sfn_duhamelRiemann, S, c, d]
  have hRS4 : IsSchatten4 (sfn_duhamelRiemann Tf U t N) := by
    rw [hRS_eq]; exact hneg4
  refine ⟨hRS4, ?_⟩
  have hnorm : schatten4Norm (sfn_duhamelRiemann Tf U t N) hRS4 = schatten4Norm (-S) hneg4 :=
    sd_schatten4Norm_congr_op hRS_eq hRS4 hneg4
  rw [hnorm]
  exact hnegb

theorem sfn_duhamel_isSchatten4 (T0 : ℝ) (hT0 : 0 < T0)
    (Tf : ℝ → E →L[ℝ] E) (U : ℝ → ℝ → E →L[ℝ] E)
    (hTc : ContinuousOn Tf (softTimeInterval T0))
    (hint : ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0, ∀ x : E,
      U t s x = x - ∫ r in s..t, Tf r (U r s x))
    (hintg : ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0, ∀ x : E,
      IntervalIntegrable (fun r : ℝ => Tf r (U r s x)) volume s t)
    {C4 M : ℝ} (hC4 : 0 ≤ C4) (hM0 : 0 ≤ M)
    (hT4 : ∀ s ∈ softTimeInterval T0, IsSchatten4 (Tf s))
    (hT4b : ∀ s (hs : s ∈ softTimeInterval T0), schatten4Norm (Tf s) (hT4 s hs) ≤ C4)
    (hM : ∀ s ∈ softTimeInterval T0, ‖U s 0‖ ≤ M) :
    ∀ t ∈ softTimeInterval T0,
      (∃ h0 : IsSchatten4 (U t 0 - 1), schatten4Norm (U t 0 - 1) h0 ≤ C4 * M * t) ∧
      (∃ h0 : IsSchatten4 ((U t 0 - 1)†),
        schatten4Norm ((U t 0 - 1)†) h0 ≤ C4 * M * t) := by
  classical
  have hU4 : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) T0),
      ∃ h0 : IsSchatten4 (U t 0 - 1),
        schatten4Norm (U t 0 - 1) h0 ≤ C4 * M * t := by
    intro t ht
    have htp : t ∈ softTimeInterval T0 := ⟨ht.1, by linarith [ht.2, hT0]⟩
    have hpair : ∀ N : ℕ, ∃ h : IsSchatten4 (sfn_duhamelRiemann Tf U t N),
        schatten4Norm (sfn_duhamelRiemann Tf U t N) h ≤ C4 * M * t :=
      fun N => sfn_duhamelRiemann_isSchatten4_bound T0 hT0 Tf U hC4 hM0 hT4 hT4b hM ht N
    let hRS4 : ∀ N : ℕ, IsSchatten4 (sfn_duhamelRiemann Tf U t N) := fun N => (hpair N).choose
    have hRSb : ∀ N : ℕ, schatten4Norm (sfn_duhamelRiemann Tf U t N) (hRS4 N) ≤ C4 * M * t :=
      fun N => (hpair N).choose_spec
    have hconv : ∀ x : E,
        Tendsto (fun N : ℕ => (sfn_duhamelRiemann Tf U t N) x) atTop
          (𝓝 ((U t 0 - 1) x)) := by
      intro x
      have h0mem : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, by linarith [hT0]⟩
      have hTcont : ContinuousOn (fun s : ℝ => Tf s) (Set.Icc 0 t) :=
        hTc.mono (fun s hs =>
          ⟨hs.1, by linarith [hs.2, ht.2, hT0]⟩)
      have hUcont : ContinuousOn (fun s : ℝ => U s 0 x) (Set.Icc 0 t) :=
        sfn_U_continuousOn_apply T0 hT0 Tf U hintg hint htp x
      have hgcont : ContinuousOn
          (fun s : ℝ => Tf s (U s 0 x)) (Set.Icc 0 t) :=
        hTcont.clm_apply hUcont
      have hR := sd_tendsto_riemannSum_left ht.1 hgcont
      have hInt : ∫ s in (0 : ℝ)..t, Tf s (U s 0 x) =
          x - U t 0 x := by
        have hin := hint 0 h0mem t htp x
        calc ∫ s in (0 : ℝ)..t, Tf s (U s 0 x)
            = x - (x - ∫ s in (0 : ℝ)..t, Tf s (U s 0 x)) := by abel
          _ = x - U t 0 x := by rw [← hin]
      have hneg : Tendsto (fun N : ℕ =>
            - ∑ i ∈ Finset.range (N + 1),
              (t / ((N : ℝ) + 1)) •
                Tf ((i : ℝ) * t / ((N : ℝ) + 1))
                  (U ((i : ℝ) * t / ((N : ℝ) + 1)) 0 x)) atTop
          (𝓝 (- ∫ s in (0 : ℝ)..t, Tf s (U s 0 x))) :=
        hR.neg
      rw [hInt] at hneg
      have hlim_eq : -(x - U t 0 x) = (U t 0 - 1) x := by
        change -(x - U t 0 x) = U t 0 x - x
        abel
      rw [hlim_eq] at hneg
      have hfun : (fun N : ℕ => (sfn_duhamelRiemann Tf U t N) x) =
          fun N : ℕ =>
            - ∑ i ∈ Finset.range (N + 1),
              (t / ((N : ℝ) + 1)) •
                Tf ((i : ℝ) * t / ((N : ℝ) + 1))
                  (U ((i : ℝ) * t / ((N : ℝ) + 1)) 0 x) := by
        funext N
        simp [sfn_duhamelRiemann]
      rw [hfun]
      exact hneg
    obtain ⟨hlim, hlimb⟩ := sd_isSchatten4_of_tendsto_strong_seq
      (Z := fun N => sfn_duhamelRiemann Tf U t N) (Zlim := U t 0 - 1)
      (C := C4 * M * t)
      (mul_nonneg (mul_nonneg hC4 hM0) ht.1) hRS4 hRSb hconv
    exact ⟨hlim, by simpa [mul_assoc] using hlimb⟩
  intro t ht
  obtain ⟨h0, h0b⟩ := hU4 t ht
  refine ⟨⟨h0, h0b⟩, ?_⟩
  let h0adj : IsSchatten4 ((U t 0 - 1)†) := sd_isSchatten4_adjoint _ h0
  refine ⟨h0adj, ?_⟩
  have hnorm : schatten4Norm ((U t 0 - 1)†) h0adj =
      schatten4Norm (U t 0 - 1) h0 :=
    sd_schatten4Norm_adjoint_eq (U t 0 - 1) h0
  rw [hnorm]
  exact h0b

end RieszChaos.ProofsB
