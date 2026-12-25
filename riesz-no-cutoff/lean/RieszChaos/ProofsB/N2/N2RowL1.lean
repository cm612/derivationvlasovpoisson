module

public import RieszChaos.ProofsB.N2.N2RowAux

/-!
# N2: the row `L¹` bounds for `A` and `LU`

This file proves the first part of N2: with either mark fixed, the `L¹` row
norms of `A` and `LU` are bounded by `C₁ = L B^{1+d}`, up to the allowed
`N^η` losses.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

lemma norm_relPos_comm (Φ : ℝ → ℝ → Phase → Phase) (r s : ℝ) (p x : Phase) :
    ‖relPos Φ r s p x‖ = ‖relPos Φ r s x p‖ := by
  unfold relPos
  rw [show position (Φ r s p) - position (Φ r s x) =
    -(position (Φ r s x) - position (Φ r s p)) by abel, norm_neg]

lemma indicator_relPos_pair_left_col (Φ : ℝ → ℝ → Phase → Phase) (r s : ℝ)
    (p : Phase) (a : ℝ) (x : Phase) :
    Set.indicator {q : Phase × Phase | ‖relPos Φ r s q.1 q.2‖ ≤ a}
        (fun _ => (1 : ℝ)) (p, x) =
      Set.indicator {y : Phase | ‖relPos Φ r s y p‖ ≤ a} (fun _ => (1 : ℝ)) x := by
  rw [indicator_relPos_pair_left]
  have hsym : ∀ y : Phase, ‖relPos Φ r s p y‖ = ‖relPos Φ r s y p‖ :=
    norm_relPos_comm Φ r s p
  by_cases h : ‖relPos Φ r s p x‖ ≤ a
  · have h' : ‖relPos Φ r s x p‖ ≤ a := by rwa [← hsym x]
    simp [h, h']
  · have h' : ¬ ‖relPos Φ r s x p‖ ≤ a := by rwa [← hsym x]
    simp [h, h']

/-- The `L¹` row bounds of `A` and `LU` for fixed scales. -/
theorem RowL1Bound_n2A_LU_of_scales
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : 0 < α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c nu d L : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (hcB : c ≤ B) (h2B : 2 * B ≤ 1)
    (hdα : α ≤ 2 - d) (hd0 : 0 ≤ d) (hdhalf : d < 1 / 2)
    (hLpos : 0 < L) (hL1 : L ≤ 1)
    {s : ℝ} (hs : s ∈ Set.Icc 0 T)
    {Cv : ℝ} (hCv : 0 ≤ Cv)
    (hvisit : ∀ r ∈ profileTimeInterval T, ∀ a : ℝ, 0 < a → ∀ z' : Phase,
      (vlasovMeasure f s).real {z : Phase |
        ‖position (Φ r s z) - position (Φ r s z')‖ ≤ a} ≤ Cv * a ^ 3) :
    RowL1Bound (vlasovMeasure f s) (n2A α f χ B c nu L s Φ)
        (2 * (Cv * 16 * (shellJ B c : ℝ) * B ^ (1 + d)) * L) ∧
      RowL1Bound (vlasovMeasure f s) (n2LU α f χ B c nu L s Φ)
        (2 * (Cv * 16 * (shellJ B c : ℝ) * B ^ (1 + d)) * L) := by
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  let μ := vlasovMeasure f s
  let J : ℕ := shellJ B c
  let Ccent : ℝ := Cv * 16 * (J : ℝ) * B ^ (1 + d)
  have hBpow0 : 0 ≤ B ^ (1 + d) := Real.rpow_nonneg hB.le _
  have hCcent0 : 0 ≤ Ccent := by
    dsimp only [Ccent]
    positivity
  have hCcent_eq : Cv * 16 * (J : ℝ) * B ^ (1 + d) = Ccent := rfl
  -- common profile membership for `s + u`
  have hprof : ∀ u ∈ Set.Ioc (0:ℝ) L, s + u ∈ profileTimeInterval T := by
    intro u hu
    exact ⟨by linarith [hs.1, hu.1.le], by linarith [hs.2, hu.2, hL1]⟩
  -- pointwise bound for the centring at any fixed first argument
  have hcent_le : ∀ r ∈ profileTimeInterval T, ∀ p : Phase,
      ‖centring α f χ B c nu Φ r s p‖ ≤ Ccent := by
    intro r hr p
    have h := norm_centring_le hα hbase hframe hχ hB hc hnu hcB hdα hd0 hdhalf h2B
      hr hsprof hCv (hvisit r hr) p
    simpa [Ccent, J] using h
  -- pointwise bound for the centred kernel
  have hcentred_le : ∀ r ∈ profileTimeInterval T, ∀ p x : Phase,
      ‖centredKernel α f χ B c nu Φ r s p x‖ ≤ 2 * c ^ (-α) := by
    intro r hr p x
    have hraw := norm_rawKernel_le_cpow hα hχ hB hc hnu hcB Φ r s p x
    have hcen := norm_centring_le_cpow hα hbase hframe hχ hB hc hnu hcB hr hsprof p
    calc ‖centredKernel α f χ B c nu Φ r s p x‖
        ≤ ‖rawKernel α χ B c nu Φ r s p x‖ + ‖centring α f χ B c nu Φ r s p‖ := by
          unfold centredKernel
          exact norm_sub_le _ _
      _ ≤ c ^ (-α) + c ^ (-α) := add_le_add hraw hcen
      _ = 2 * c ^ (-α) := by ring
  -- the row bound for an arbitrary weight `φ` with `0 ≤ φ ≤ 1`
  have hRowPhi : ∀ (p : Phase) (φ : ℝ → ℝ), Continuous φ →
      (∀ u ∈ Set.Ioc (0:ℝ) L, 0 ≤ φ u) → (∀ u ∈ Set.Ioc (0:ℝ) L, φ u ≤ 1) →
      ∫ x : Phase, ‖∫ u in (0:ℝ)..L, φ u • centredKernel α f χ B c nu Φ (s + u) s p x
        ∂volume‖ ∂μ ≤ 2 * Ccent * L := by
    intro p φ hφ_cont hφ0 hφ1
    have hmeas : AEStronglyMeasurable
        (fun q : ℝ × Phase => centredKernel α f χ B c nu Φ (s + q.1) s p q.2)
        ((volume.restrict (Set.Ioc 0 L)).prod μ) :=
      aeStronglyMeasurable_centred_time_row (f := f) hframe hs hLpos.le hL1 hχ hB hc hnu p
    have hEmeas_t : ∀ u ∈ Set.Ioc (0:ℝ) L, ∀ j : ℕ,
        MeasurableSet {x : Phase | ‖relPos Φ (s + u) s x p‖ ≤ shellA B j} := by
      intro u hu j
      exact measurableSet_relPos_col hframe (hprof u hu) hsprof p (shellA B j)
    have hμE_t : ∀ u ∈ Set.Ioc (0:ℝ) L, ∀ j : ℕ,
        μ.real {x : Phase | ‖relPos Φ (s + u) s x p‖ ≤ shellA B j} ≤
          Cv * (shellA B j) ^ (3 : ℕ) := by
      intro u hu j
      have h := hvisit (s + u) (hprof u hu) (shellA B j) (shellA_pos hB j) p
      have hset : {x : Phase | ‖relPos Φ (s + u) s x p‖ ≤ shellA B j} =
          {x : Phase | ‖position (Φ (s + u) s x) - position (Φ (s + u) s p)‖ ≤
            shellA B j} := by
        ext x; rfl
      rw [hset]
      exact h
    have hbound_t : ∀ x : Phase, ∀ u ∈ Set.Ioc (0:ℝ) L,
        ‖centredKernel α f χ B c nu Φ (s + u) s p x‖ ≤
          Ccent + ∑ j ∈ Finset.range J,
            shellM B d j *
              (Set.indicator {x : Phase | ‖relPos Φ (s + u) s x p‖ ≤ shellA B j}
                (fun _ => (1 : ℝ)) x) := by
      intro x u hu
      have hr := hprof u hu
      have hraw := norm_rawKernel_le_shellSum hχ hB hc hnu hcB hdα hα h2B
        Φ (s + u) s p x
      have hraw' : ‖rawKernel α χ B c nu Φ (s + u) s p x‖ ≤
          ∑ j ∈ Finset.range J, shellM B d j *
            (Set.indicator {x : Phase | ‖relPos Φ (s + u) s x p‖ ≤ shellA B j}
              (fun _ => (1 : ℝ)) x) := by
        refine hraw.trans_eq ?_
        apply Finset.sum_congr rfl
        intro j _
        rw [indicator_relPos_pair_left_col Φ (s + u) s p (shellA B j) x]
      have hcen := hcent_le (s + u) hr p
      calc ‖centredKernel α f χ B c nu Φ (s + u) s p x‖
          ≤ ‖rawKernel α χ B c nu Φ (s + u) s p x‖ +
              ‖centring α f χ B c nu Φ (s + u) s p‖ := by
            unfold centredKernel
            exact norm_sub_le _ _
        _ ≤ (∑ j ∈ Finset.range J, shellM B d j *
              (Set.indicator {x : Phase | ‖relPos Φ (s + u) s x p‖ ≤ shellA B j}
                (fun _ => (1 : ℝ)) x)) + Ccent := add_le_add hraw' hcen
        _ = Ccent + ∑ j ∈ Finset.range J, shellM B d j *
              (Set.indicator {x : Phase | ‖relPos Φ (s + u) s x p‖ ≤ shellA B j}
                (fun _ => (1 : ℝ)) x) := by ring
    have htime := timeIntegral_norm_le_of_shell (μ := μ)
      (g := fun u x => centredKernel α f χ B c nu Φ (s + u) s p x) (φ := φ)
      (B := B) (d := d) (L := L) (Cv := Cv) (Cextra := Ccent) (J := J)
      (E := fun u j => {x : Phase | ‖relPos Φ (s + u) s x p‖ ≤ shellA B j})
      hB hd0 hdhalf hLpos hCv hCcent0 hφ_cont hφ0 hφ1 hEmeas_t hμE_t hmeas hbound_t
    have hsum : Ccent + Cv * 16 * (J : ℝ) * B ^ (1 + d) = 2 * Ccent := by
      dsimp only [Ccent]; ring
    rw [hsum] at htime
    exact htime
  -- the column bound for an arbitrary weight `φ`
  have hColPhi : ∀ (p : Phase) (φ : ℝ → ℝ), Continuous φ →
      (∀ u ∈ Set.Ioc (0:ℝ) L, 0 ≤ φ u) → (∀ u ∈ Set.Ioc (0:ℝ) L, φ u ≤ 1) →
      ∫ x : Phase, ‖∫ u in (0:ℝ)..L, φ u • centredKernel α f χ B c nu Φ (s + u) s x p
        ∂volume‖ ∂μ ≤ 2 * Ccent * L := by
    intro p φ hφ_cont hφ0 hφ1
    have hmeas : AEStronglyMeasurable
        (fun q : ℝ × Phase => centredKernel α f χ B c nu Φ (s + q.1) s q.2 p)
        ((volume.restrict (Set.Ioc 0 L)).prod μ) :=
      aeStronglyMeasurable_centred_time_col (f := f) hframe hs hLpos.le hL1 hχ hB hc hnu p
    have hEmeas_t : ∀ u ∈ Set.Ioc (0:ℝ) L, ∀ j : ℕ,
        MeasurableSet {x : Phase | ‖relPos Φ (s + u) s x p‖ ≤ shellA B j} := by
      intro u hu j
      exact measurableSet_relPos_col hframe (hprof u hu) hsprof p (shellA B j)
    have hμE_t : ∀ u ∈ Set.Ioc (0:ℝ) L, ∀ j : ℕ,
        μ.real {x : Phase | ‖relPos Φ (s + u) s x p‖ ≤ shellA B j} ≤
          Cv * (shellA B j) ^ (3 : ℕ) := by
      intro u hu j
      have h := hvisit (s + u) (hprof u hu) (shellA B j) (shellA_pos hB j) p
      have hset : {x : Phase | ‖relPos Φ (s + u) s x p‖ ≤ shellA B j} =
          {x : Phase | ‖position (Φ (s + u) s x) - position (Φ (s + u) s p)‖ ≤
            shellA B j} := by
        ext x; rfl
      rw [hset]
      exact h
    have hbound_t : ∀ x : Phase, ∀ u ∈ Set.Ioc (0:ℝ) L,
        ‖centredKernel α f χ B c nu Φ (s + u) s x p‖ ≤
          Ccent + ∑ j ∈ Finset.range J,
            shellM B d j *
              (Set.indicator {x : Phase | ‖relPos Φ (s + u) s x p‖ ≤ shellA B j}
                (fun _ => (1 : ℝ)) x) := by
      intro x u hu
      have hr := hprof u hu
      have hraw := norm_rawKernel_le_shellSum hχ hB hc hnu hcB hdα hα h2B
        Φ (s + u) s x p
      have hraw' : ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ≤
          ∑ j ∈ Finset.range J, shellM B d j *
            (Set.indicator {x : Phase | ‖relPos Φ (s + u) s x p‖ ≤ shellA B j}
              (fun _ => (1 : ℝ)) x) := by
        refine hraw.trans_eq ?_
        apply Finset.sum_congr rfl
        intro j _
        rw [indicator_relPos_pair_right Φ (s + u) s p (shellA B j) x]
      have hcen := hcent_le (s + u) hr x
      calc ‖centredKernel α f χ B c nu Φ (s + u) s x p‖
          ≤ ‖rawKernel α χ B c nu Φ (s + u) s x p‖ +
              ‖centring α f χ B c nu Φ (s + u) s x‖ := by
            unfold centredKernel
            exact norm_sub_le _ _
        _ ≤ (∑ j ∈ Finset.range J, shellM B d j *
              (Set.indicator {x : Phase | ‖relPos Φ (s + u) s x p‖ ≤ shellA B j}
                (fun _ => (1 : ℝ)) x)) + Ccent := add_le_add hraw' hcen
        _ = Ccent + ∑ j ∈ Finset.range J, shellM B d j *
              (Set.indicator {x : Phase | ‖relPos Φ (s + u) s x p‖ ≤ shellA B j}
                (fun _ => (1 : ℝ)) x) := by ring
    have htime := timeIntegral_norm_le_of_shell (μ := μ)
      (g := fun u x => centredKernel α f χ B c nu Φ (s + u) s x p) (φ := φ)
      (B := B) (d := d) (L := L) (Cv := Cv) (Cextra := Ccent) (J := J)
      (E := fun u j => {x : Phase | ‖relPos Φ (s + u) s x p‖ ≤ shellA B j})
      hB hd0 hdhalf hLpos hCv hCcent0 hφ_cont hφ0 hφ1 hEmeas_t hμE_t hmeas hbound_t
    have hsum : Ccent + Cv * 16 * (J : ℝ) * B ^ (1 + d) = 2 * Ccent := by
      dsimp only [Ccent]; ring
    rw [hsum] at htime
    exact htime
  -- bounds for the two weights
  have hφA_cont : Continuous (fun u : ℝ => 1 - u / L) :=
    continuous_const.sub (continuous_id.div_const L)
  have hφA0 : ∀ u ∈ Set.Ioc (0:ℝ) L, 0 ≤ 1 - u / L := by
    intro u hu
    rw [sub_nonneg, div_le_one hLpos]
    exact hu.2
  have hφA1 : ∀ u ∈ Set.Ioc (0:ℝ) L, 1 - u / L ≤ 1 := by
    intro u hu
    have : 0 ≤ u / L := div_nonneg hu.1.le hLpos.le
    linarith
  have hφLU_cont : Continuous (fun _ : ℝ => (1 : ℝ)) := continuous_const
  have hφLU0 : ∀ u ∈ Set.Ioc (0:ℝ) L, (0 : ℝ) ≤ 1 := fun _ _ => zero_le_one
  have hφLU1 : ∀ u ∈ Set.Ioc (0:ℝ) L, (1 : ℝ) ≤ 1 := fun _ _ => le_rfl
  -- integrability helpers
  have hbound2 : ∀ r ∈ profileTimeInterval T, ∀ p x : Phase,
      ‖centredKernel α f χ B c nu Φ r s p x‖ ≤ 2 * c ^ (-α) := hcentred_le
  have hA_int_row : ∀ p : Phase,
      Integrable (fun x : Phase => ‖n2A α f χ B c nu L s Φ p x‖) μ := by
    intro p
    have h := integrable_timeIntegral_norm_le_of_bound (μ := μ)
      (f := fun u x => centredKernel α f χ B c nu Φ (s + u) s p x)
      (φ := fun u => 1 - u / L) (L := L) (C := 2 * c ^ (-α)) hLpos.le (by positivity)
      hφA_cont
      (fun u hu => by rw [abs_of_nonneg (hφA0 u hu)]; exact hφA1 u hu)
      (aeStronglyMeasurable_centred_time_row (f := f) hframe hs hLpos.le hL1 hχ hB hc hnu p)
      (fun u hu x => hbound2 (s + u) (hprof u hu) p x)
    simpa [n2A] using h
  have hA_int_col : ∀ p : Phase,
      Integrable (fun x : Phase => ‖n2A α f χ B c nu L s Φ x p‖) μ := by
    intro p
    have h := integrable_timeIntegral_norm_le_of_bound (μ := μ)
      (f := fun u x => centredKernel α f χ B c nu Φ (s + u) s x p)
      (φ := fun u => 1 - u / L) (L := L) (C := 2 * c ^ (-α)) hLpos.le (by positivity)
      hφA_cont
      (fun u hu => by rw [abs_of_nonneg (hφA0 u hu)]; exact hφA1 u hu)
      (aeStronglyMeasurable_centred_time_col (f := f) hframe hs hLpos.le hL1 hχ hB hc hnu p)
      (fun u hu x => hbound2 (s + u) (hprof u hu) x p)
    simpa [n2A] using h
  have hLU_int_row : ∀ p : Phase,
      Integrable (fun x : Phase => ‖n2LU α f χ B c nu L s Φ p x‖) μ := by
    intro p
    have h := integrable_timeIntegral_norm_le_of_bound (μ := μ)
      (f := fun u x => centredKernel α f χ B c nu Φ (s + u) s p x)
      (φ := fun _ => (1 : ℝ)) (L := L) (C := 2 * c ^ (-α)) hLpos.le (by positivity)
      hφLU_cont (fun u hu => by simp)
      (aeStronglyMeasurable_centred_time_row (f := f) hframe hs hLpos.le hL1 hχ hB hc hnu p)
      (fun u hu x => hbound2 (s + u) (hprof u hu) p x)
    simpa [n2LU] using h
  have hLU_int_col : ∀ p : Phase,
      Integrable (fun x : Phase => ‖n2LU α f χ B c nu L s Φ x p‖) μ := by
    intro p
    have h := integrable_timeIntegral_norm_le_of_bound (μ := μ)
      (f := fun u x => centredKernel α f χ B c nu Φ (s + u) s x p)
      (φ := fun _ => (1 : ℝ)) (L := L) (C := 2 * c ^ (-α)) hLpos.le (by positivity)
      hφLU_cont (fun u hu => by simp)
      (aeStronglyMeasurable_centred_time_col (f := f) hframe hs hLpos.le hL1 hχ hB hc hnu p)
      (fun u hu x => hbound2 (s + u) (hprof u hu) x p)
    simpa [n2LU] using h
  -- bounds on the integrals
  have hArow_le : ∀ p : Phase,
      ∫ x : Phase, ‖n2A α f χ B c nu L s Φ p x‖ ∂μ ≤ 2 * Ccent * L := by
    intro p
    simpa [n2A] using hRowPhi p (fun u => 1 - u / L) hφA_cont hφA0 hφA1
  have hAcol_le : ∀ p : Phase,
      ∫ x : Phase, ‖n2A α f χ B c nu L s Φ x p‖ ∂μ ≤ 2 * Ccent * L := by
    intro p
    simpa [n2A] using hColPhi p (fun u => 1 - u / L) hφA_cont hφA0 hφA1
  have hLUrow_le : ∀ p : Phase,
      ∫ x : Phase, ‖n2LU α f χ B c nu L s Φ p x‖ ∂μ ≤ 2 * Ccent * L := by
    intro p
    simpa [n2LU] using hRowPhi p (fun _ => (1 : ℝ)) hφLU_cont hφLU0 hφLU1
  have hLUcol_le : ∀ p : Phase,
      ∫ x : Phase, ‖n2LU α f χ B c nu L s Φ x p‖ ∂μ ≤ 2 * Ccent * L := by
    intro p
    simpa [n2LU] using hColPhi p (fun _ => (1 : ℝ)) hφLU_cont hφLU0 hφLU1
  have hCfinal : 2 * Ccent * L = 2 * (Cv * 16 * (shellJ B c : ℝ) * B ^ (1 + d)) * L := by
    rfl
  constructor
  · refine ⟨hA_int_row, hA_int_col, ?_, ?_⟩
    · intro p; rw [← hCfinal]; exact hArow_le p
    · intro p; rw [← hCfinal]; exact hAcol_le p
  · refine ⟨hLU_int_row, hLU_int_col, ?_, ?_⟩
    · intro p; rw [← hCfinal]; exact hLUrow_le p
    · intro p; rw [← hCfinal]; exact hLUcol_le p

end RieszChaos.N2
