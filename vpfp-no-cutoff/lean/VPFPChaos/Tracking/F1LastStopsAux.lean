module

public import VPFPChaos.Tracking.F1.InitTail
public import VPFPChaos.Tracking.F1.EnergyAe
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Block F1: the last three stops cost `O(1/N)` given the maximal energy bound

This file proves the elementary reduction from the F1 maximal-energy estimate
`∫⁻ ω, ⨆ t ∈ [0,T], trkF1_energy N (Z ω) t ≤ C` and the initial spatial tail
to the probability bound for the last three stop conditions of `trkF1All`.
It is a partial F1 increment: the positive-diffusivity maximal-energy estimate
itself is not proved here.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- Finite union-bound for a maximum over `Fin n` under a product measure. -/
lemma trkF1_pi_iSup_tail {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) {f : α → ℝ} (hfm : Measurable f)
    {s M : ℝ}
    (htail : μ {x : α | s ≤ f x} ≤ ENNReal.ofReal M) :
    (Measure.pi fun _ : Fin n => μ) {X : Fin n → α | s ≤ ⨆ i : Fin n, f (X i)}
      ≤ ENNReal.ofReal ((n : ℝ) * M) := by
  classical
  have hsub : {X : Fin n → α | s ≤ ⨆ i : Fin n, f (X i)} ⊆
      ⋃ i : Fin n, {X : Fin n → α | s ≤ f (X i)} := by
    intro X hX
    change s ≤ ⨆ i : Fin n, f (X i) at hX
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hsup : (⨆ i : Fin n, f (X i)) =
        (Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty (fun i => f (X i)) :=
      (Finset.sup'_univ_eq_ciSup (fun i => f (X i))).symm
    rw [hsup] at hX
    obtain ⟨i, -, hi⟩ := (Finset.le_sup'_iff Finset.univ_nonempty).1 hX
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have hS : MeasurableSet {x : α | s ≤ f x} := measurableSet_le measurable_const hfm
  have hcoord : ∀ i : Fin n,
      (Measure.pi fun _ : Fin n => μ) {X : Fin n → α | s ≤ f (X i)}
        = μ {x : α | s ≤ f x} := by
    intro i
    have hset : {X : Fin n → α | s ≤ f (X i)} =
        (Function.eval i : (Fin n → α) → α) ⁻¹' {x : α | s ≤ f x} := rfl
    rw [hset, ← Measure.map_apply (measurable_pi_apply i) hS]
    rw [(MeasureTheory.measurePreserving_eval (fun _ : Fin n => μ) i).map_eq]
  calc (Measure.pi fun _ : Fin n => μ) {X : Fin n → α | s ≤ ⨆ i : Fin n, f (X i)}
      ≤ (Measure.pi fun _ : Fin n => μ) (⋃ i : Fin n, {X : Fin n → α | s ≤ f (X i)}) :=
        measure_mono hsub
    _ ≤ ∑ i : Fin n, (Measure.pi fun _ : Fin n => μ) {X : Fin n → α | s ≤ f (X i)} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin n, ENNReal.ofReal M := by
        exact Finset.sum_le_sum fun i _ => by rw [hcoord i]; exact htail
    _ = ENNReal.ofReal ((n : ℝ) * M) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]

/-- Union-bound tail for the initial positions under `sampleLaw`, from the one-particle
spatial tail bound. -/
lemma trkF1_sampleLaw_position_tail {n : ℕ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} [IsProbabilityMeasure W]
    (hmass : ∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 1)
    (hfm : Measurable fIn)
    {Cρ m : ℝ} (hCρ : 0 ≤ Cρ) (hm : 3 < m)
    (hρ : ∀ x : Pos, trkF1_rho fIn x ≤
      ENNReal.ofReal (Cρ * (1 + ‖x‖ ^ 2) ^ (-(m / 2))))
    {R : ℝ} (hR : 2 ≤ R) :
    (sampleLaw n fIn W) {ω : Config n × Noise n | ∃ i : Fin n, R ≤ ‖(ω.1 i).1‖}
      ≤ ENNReal.ofReal ((n : ℝ) * (Cρ * (3 * volume.real (Metric.ball (0 : Pos) 1)
          * ((R / 2) ^ (3 - m) / (m - 3))))) := by
  classical
  have hμprob : IsProbabilityMeasure (initialMeasure fIn) :=
    trkF1_initialMeasure_isProb hmass
  have hνprob : IsProbabilityMeasure (marginalX (initialMeasure fIn)) :=
    trkF1_marginal_isProb
  let νm : Measure Pos := marginalX (initialMeasure fIn)
  let S : Set (Fin n → Pos) := {X | ∃ i : Fin n, R ≤ ‖X i‖}
  have hSmeas : MeasurableSet S := by
    have hEq : S = ⋃ i : Fin n, {X : Fin n → Pos | R ≤ ‖X i‖} := by
      ext X
      simp [S]
    rw [hEq]
    refine MeasurableSet.iUnion fun i => ?_
    exact measurableSet_le measurable_const
      ((continuous_norm.measurable).comp (measurable_pi_apply i))
  have hlaw : (sampleLaw n fIn W)
      {ω : Config n × Noise n | ∃ i : Fin n, R ≤ ‖(ω.1 i).1‖} = (Measure.pi fun _ : Fin n => νm) S := by
    have h := trkF1_sampleLaw_init_event (n := n) (fIn := fIn) (W := W) hmass S hSmeas
    have hset : {ω : Config n × Noise n | trkF1_initPos ω ∈ S} =
        {ω : Config n × Noise n | ∃ i : Fin n, R ≤ ‖(ω.1 i).1‖} := by
      ext ω
      simp [S, trkF1_initPos]
    rw [hset] at h
    simpa [νm] using h
  rw [hlaw]
  have hsub : S ⊆ ⋃ i : Fin n, {X : Fin n → Pos | R ≤ ‖X i‖} := by
    intro X hX
    obtain ⟨i, hi⟩ := hX
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have hcoord : ∀ i : Fin n,
      (Measure.pi fun _ : Fin n => νm) {X : Fin n → Pos | R ≤ ‖X i‖}
        = νm {x : Pos | R ≤ ‖x‖} := by
    intro i
    have hset : {X : Fin n → Pos | R ≤ ‖X i‖} =
        (Function.eval i : (Fin n → Pos) → Pos) ⁻¹' {x : Pos | R ≤ ‖x‖} := rfl
    have hTmeas : MeasurableSet {x : Pos | R ≤ ‖x‖} :=
      measurableSet_le measurable_const continuous_norm.measurable
    rw [hset, ← Measure.map_apply (measurable_pi_apply i) hTmeas]
    rw [(MeasureTheory.measurePreserving_eval (fun _ : Fin n => νm) i).map_eq]
  have htail := trkF1_spatial_tail_le (fIn := fIn) hfm hCρ hm hρ hR
  have hnonneg : 0 ≤ Cρ * (3 * volume.real (Metric.ball (0 : Pos) 1)
      * ((R / 2) ^ (3 - m) / (m - 3))) := by
    have hV : 0 ≤ volume.real (Metric.ball (0 : Pos) 1) := measureReal_nonneg
    have hpow : 0 ≤ (R / 2) ^ (3 - m) := Real.rpow_nonneg (by linarith) _
    have hdiv : 0 ≤ (R / 2) ^ (3 - m) / (m - 3) := div_nonneg hpow (by linarith)
    positivity
  calc (Measure.pi fun _ : Fin n => νm) S
      ≤ (Measure.pi fun _ : Fin n => νm) (⋃ i : Fin n, {X : Fin n → Pos | R ≤ ‖X i‖}) :=
        measure_mono hsub
    _ ≤ ∑ i : Fin n, (Measure.pi fun _ : Fin n => νm) {X : Fin n → Pos | R ≤ ‖X i‖} :=
        measure_iUnion_fintype_le _ _
    _ = ∑ _i : Fin n, νm {x : Pos | R ≤ ‖x‖} := by
        refine Finset.sum_congr rfl fun i _ => hcoord i
    _ ≤ ∑ _i : Fin n, ENNReal.ofReal (Cρ * (3 * volume.real (Metric.ball (0 : Pos) 1)
          * ((R / 2) ^ (3 - m) / (m - 3)))) := by
        exact Finset.sum_le_sum fun i _ => htail
    _ = ENNReal.ofReal ((n : ℝ) * (Cρ * (3 * volume.real (Metric.ball (0 : Pos) 1)
          * ((R / 2) ^ (3 - m) / (m - 3))))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]

/-- A large velocity forces the truncated energy to be at least `N`. -/
lemma trkF1_energy_ge_of_speed {N n : ℕ} (hN : 0 < N) {Z : ℝ → Config n} {t : ℝ}
    {i : Fin n} (hspeed : (N : ℝ) ≤ ‖(Z t i).2‖) :
    ENNReal.ofReal (N : ℝ) ≤ trkF1_energy N Z t := by
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  unfold trkF1_energy
  have hkin : ENNReal.ofReal (N : ℝ) ≤
      ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ j : Fin n, ‖(Z t j).2‖ ^ 2) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have hsingle : ‖(Z t i).2‖ ^ 2 ≤ ∑ j : Fin n, ‖(Z t j).2‖ ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖(Z t j).2‖) (Finset.mem_univ i)
    have hNsq : (N : ℝ) ^ 2 ≤ ‖(Z t i).2‖ ^ 2 := by
      exact pow_le_pow_left₀ hNr.le hspeed 2
    have hsum : (N : ℝ) ^ 2 ≤ ∑ j : Fin n, ‖(Z t j).2‖ ^ 2 := hNsq.trans hsingle
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNr.le)
    have hleft : (N : ℝ)⁻¹ * (N : ℝ) ^ 2 = (N : ℝ) := by field_simp [hNr.ne']
    rwa [hleft] at hmul
  exact hkin.trans (le_add_of_nonneg_right bot_le)

/-- A close pair forces the truncated energy to be at least `N`. -/
lemma trkF1_energy_ge_of_close {N n : ℕ} (hN : 0 < N) {Z : ℝ → Config n} {t : ℝ}
    {i j : Fin n} (hij : i ≠ j) (hclose : ‖(Z t i).1 - (Z t j).1‖ ≤ (N : ℝ) ^ (-4 : ℝ)) :
    ENNReal.ofReal (N : ℝ) ≤ trkF1_energy N Z t := by
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN))
  unfold trkF1_energy
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · let a : Fin n := i
    let b : Fin n := j
    have hab : a < b := hlt
    have hterm : trkF1_invLen ((Z t a).1 - (Z t b).1) ≤
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          trkF1_invLen ((Z t i).1 - (Z t j).1) := by
      refine le_trans (Finset.single_le_sum (f := fun j : Fin n =>
          trkF1_invLen ((Z t a).1 - (Z t j).1))
        (fun j _ => bot_le) (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩)) ?_
      exact Finset.single_le_sum (f := fun i : Fin n =>
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            trkF1_invLen ((Z t i).1 - (Z t j).1))
        (fun i _ => Finset.sum_nonneg fun j _ => bot_le) (Finset.mem_univ a)
    have hcoef : ENNReal.ofReal (2 * ((N : ℝ) ^ 2)⁻¹) ≤
        2 * ((N : ℝ≥0∞) ^ 2)⁻¹ := by
      have hNsq : ((N : ℝ≥0∞) ^ 2)⁻¹ = ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹) := by
        rw [ENNReal.ofReal_inv_of_pos (by positivity)]
        congr 1
        rw [ENNReal.ofReal_pow hNr.le 2, ENNReal.ofReal_natCast]
      rw [hNsq, show ENNReal.ofReal (2 * ((N : ℝ) ^ 2)⁻¹) =
          ENNReal.ofReal (2 : ℝ) * ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹) by
        rw [← ENNReal.ofReal_mul (by norm_num)]]
      simp [ENNReal.ofReal_ofNat]
    by_cases hzero : ‖(Z t a).1 - (Z t b).1‖ = 0
    · have htop : trkF1_invLen ((Z t a).1 - (Z t b).1) = ⊤ := by
        simp [trkF1_invLen, hzero]
      have hsplit : 2 * ((N : ℝ≥0∞) ^ 2)⁻¹ * trkF1_invLen ((Z t a).1 - (Z t b).1) = ⊤ := by
        rw [htop]
        have hcoef_ne : 2 * ((N : ℝ≥0∞) ^ 2)⁻¹ ≠ 0 := by
          have : (N : ℝ≥0∞) ≠ 0 := by simp [hN.ne']
          simp [this]
        exact ENNReal.mul_top hcoef_ne
      have hsumtop : 2 * ((N : ℝ≥0∞) ^ 2)⁻¹ *
          ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            trkF1_invLen ((Z t i).1 - (Z t j).1) = ⊤ := by
        have hle := mul_le_mul_of_nonneg_left hterm
          (bot_le : (0 : ℝ≥0∞) ≤ 2 * ((N : ℝ≥0∞) ^ 2)⁻¹)
        have heq : (2 * ((N : ℝ≥0∞) ^ 2)⁻¹) *
            trkF1_invLen ((Z t a).1 - (Z t b).1) ≤
            (2 * ((N : ℝ≥0∞) ^ 2)⁻¹) *
              ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
                trkF1_invLen ((Z t i).1 - (Z t j).1) := hle
        rw [hsplit] at heq
        exact le_antisymm le_top heq
      rw [hsumtop]
      simp
    · have hpos : 0 < ‖(Z t a).1 - (Z t b).1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
      have hinv : (N : ℝ) ^ (4 : ℝ) ≤ ‖(Z t a).1 - (Z t b).1‖⁻¹ := by
        have hpowpos : 0 < (N : ℝ) ^ (-4 : ℝ) := Real.rpow_pos_of_pos hNr _
        have h1 : ((N : ℝ) ^ (-4 : ℝ))⁻¹ ≤ ‖(Z t a).1 - (Z t b).1‖⁻¹ :=
          inv_anti₀ hpos hclose
        have h2 : ((N : ℝ) ^ (-4 : ℝ))⁻¹ = (N : ℝ) ^ (4 : ℝ) := by
          rw [← Real.rpow_neg (Nat.cast_nonneg N)]
          norm_num
        simpa [h2] using h1
      have hpair : ENNReal.ofReal (N : ℝ) ≤
          2 * ((N : ℝ≥0∞) ^ 2)⁻¹ * trkF1_invLen ((Z t a).1 - (Z t b).1) := by
        have hinv_of : trkF1_invLen ((Z t a).1 - (Z t b).1) =
            ENNReal.ofReal (‖(Z t a).1 - (Z t b).1‖⁻¹) := by
          unfold trkF1_invLen
          rw [ite_eq_right (ne_of_gt hpos)]
        rw [hinv_of]
        have hreal : (N : ℝ) ≤ 2 * ((N : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ (4 : ℝ) := by
          have hEq : 2 * ((N : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ (4 : ℝ) = 2 * (N : ℝ) ^ 2 := by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            field_simp [hNr.ne']
          have hNle : (N : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by nlinarith [hN1, hNr]
          rw [hEq]
          exact hNle
        have hreal2 : (N : ℝ) ≤ 2 * ((N : ℝ) ^ 2)⁻¹ * ‖(Z t a).1 - (Z t b).1‖⁻¹ :=
          hreal.trans (mul_le_mul_of_nonneg_left hinv (by positivity))
        calc ENNReal.ofReal (N : ℝ)
            ≤ ENNReal.ofReal (2 * ((N : ℝ) ^ 2)⁻¹ * ‖(Z t a).1 - (Z t b).1‖⁻¹) :=
              ENNReal.ofReal_le_ofReal hreal2
          _ = ENNReal.ofReal (2 * ((N : ℝ) ^ 2)⁻¹) *
                ENNReal.ofReal (‖(Z t a).1 - (Z t b).1‖⁻¹) := by
              rw [ENNReal.ofReal_mul (by positivity)]
          _ ≤ (2 * ((N : ℝ≥0∞) ^ 2)⁻¹) *
                ENNReal.ofReal (‖(Z t a).1 - (Z t b).1‖⁻¹) :=
              mul_le_mul_of_nonneg_right hcoef bot_le
      have hpair_le_sum : 2 * ((N : ℝ≥0∞) ^ 2)⁻¹ * trkF1_invLen ((Z t a).1 - (Z t b).1) ≤
          2 * ((N : ℝ≥0∞) ^ 2)⁻¹ *
            ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
              trkF1_invLen ((Z t i).1 - (Z t j).1) :=
        mul_le_mul_of_nonneg_left hterm bot_le
      exact hpair.trans (hpair_le_sum.trans (le_add_of_nonneg_left bot_le))
  · have hclose' : ‖(Z t j).1 - (Z t i).1‖ ≤ (N : ℝ) ^ (-4 : ℝ) := by
      rw [show (Z t j).1 - (Z t i).1 = -((Z t i).1 - (Z t j).1) by abel, norm_neg]
      exact hclose
    exact trkF1_energy_ge_of_close (N := N) (n := n) hN (Z := Z) (t := t)
      (i := j) (j := i) (Ne.symm hij) hclose'

/-- If the real energy is below `N`, all velocities are below `N`. -/
lemma trkF1_velocity_lt_of_energyReal_lt {N n : ℕ} (hN : 0 < N) {z : Config n}
    (hE : trkF1_energyReal N z < (N : ℝ)) :
    ∀ i : Fin n, ‖(z i).2‖ < (N : ℝ) := by
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hkin_le : (N : ℝ)⁻¹ * ∑ j : Fin n, ‖(z j).2‖ ^ 2 ≤ trkF1_energyReal N z := by
    unfold trkF1_energyReal
    exact le_add_of_nonneg_right (by
      have hV : 0 ≤ ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b),
          ‖(z a).1 - (z b).1‖⁻¹ :=
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => inv_nonneg.mpr (norm_nonneg _)
      exact mul_nonneg (by positivity) hV)
  intro i
  have hsingle : ‖(z i).2‖ ^ 2 ≤ ∑ j : Fin n, ‖(z j).2‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖(z j).2‖) (Finset.mem_univ i)
  have hmul : (N : ℝ)⁻¹ * ‖(z i).2‖ ^ 2 ≤ (N : ℝ)⁻¹ * ∑ j : Fin n, ‖(z j).2‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hsingle (inv_nonneg.mpr hNr.le)
  have hsq : ‖(z i).2‖ ^ 2 < (N : ℝ) ^ 2 := by
    have hlt := lt_of_le_of_lt hmul (lt_of_le_of_lt hkin_le hE)
    have hleft : (N : ℝ) * ((N : ℝ)⁻¹ * ‖(z i).2‖ ^ 2) = ‖(z i).2‖ ^ 2 := by
      field_simp [hNr.ne']
    have hright : (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 := by ring
    have := mul_lt_mul_of_pos_left hlt hNr
    rwa [hleft, hright] at this
  nlinarith [norm_nonneg (z i).2, hNr, hsq]

/-- Under a strict `N` bound on the energy supremum, a particle cannot move from below
`N^J / 2` to at least `N^J` in time `T` when `T N ≤ N^J / 2`. -/
lemma trkF1_position_bound_of_energy_sup_lt {N n : ℕ} (hN : 0 < N) {T m : ℝ} (hT : 0 ≤ T)
    {ν : ℝ} {z0 : Config n} {w : Noise n} {Z : ℝ → Config n}
    (hZ : trkF1_IsSolN N ν T z0 w Z) (hw0 : ∀ j : Fin n, noiseAt (w j) 0 = 0)
    (hElt : (⨆ t ∈ Icc (0 : ℝ) T, trkF1_energy N Z t) < ENNReal.ofReal (N : ℝ))
    (hTN : T * (N : ℝ) ≤ (N : ℝ) ^ (trkF1_J m) / 2) :
    ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin n),
      ‖(Z 0 i).1‖ < (N : ℝ) ^ (trkF1_J m) / 2 →
      ‖(Z t i).1‖ < (N : ℝ) ^ (trkF1_J m) := by
  intro t ht i hinit
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hvel_bound : ∀ s ∈ Icc (0 : ℝ) T, ‖(Z s i).2‖ < (N : ℝ) := by
    intro s hs
    have hE_s_lt : trkF1_energy N Z s < ENNReal.ofReal (N : ℝ) := by
      have hle : trkF1_energy N Z s ≤ ⨆ u ∈ Icc (0 : ℝ) T, trkF1_energy N Z u :=
        le_iSup₂ (f := fun u (_ : u ∈ Icc (0 : ℝ) T) => trkF1_energy N Z u) s hs
      exact lt_of_le_of_lt hle hElt
    have hsep_s : ∀ a b : Fin n, a ≠ b → ‖(Z s a).1 - (Z s b).1‖ ≠ 0 := fun a b hab =>
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hZ.noCollision s hs a b hab))
    have hEq_s : trkF1_energy N Z s = ENNReal.ofReal (trkF1_energyReal N (Z s)) :=
      trkF1_energy_eq_ofReal N hN (Z := Z) (t := s) hsep_s
    have hEr_s_lt : trkF1_energyReal N (Z s) < (N : ℝ) := by
      rw [hEq_s] at hE_s_lt
      exact (ENNReal.ofReal_lt_ofReal_iff hNr).mp hE_s_lt
    exact trkF1_velocity_lt_of_energyReal_lt hN hEr_s_lt i
  have hint_le : ‖∫ s in (0 : ℝ)..t, (Z s i).2‖ ≤ (N : ℝ) * T := by
    have hraw := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (C := (N : ℝ)) (f := fun s => (Z s i).2) (by
        intro s hs
        rw [Set.uIoc_of_le ht.1] at hs
        exact (hvel_bound s ⟨hs.1.le, hs.2.trans ht.2⟩).le)
    have htabs : |t - (0 : ℝ)| = t := by rw [sub_zero, abs_of_nonneg ht.1]
    rw [htabs] at hraw
    exact hraw.trans (mul_le_mul_of_nonneg_left ht.2 hNr.le)
  have hpos_eq : (Z t i).1 = (Z 0 i).1 + ∫ s in (0 : ℝ)..t, (Z s i).2 := by
    have hp := hZ.position t ht i
    have hZ0 : Z 0 = z0 := by
      funext j
      have hp0 := hZ.position 0 ⟨le_rfl, hT⟩ j
      have hv0 := hZ.velocity 0 ⟨le_rfl, hT⟩ j
      simp only [intervalIntegral.integral_same, add_zero] at hp0 hv0
      rw [hw0 j, smul_zero, add_zero] at hv0
      exact Prod.ext hp0 hv0
    rw [← hZ0] at hp
    exact hp
  have hnorm_le : ‖(Z t i).1‖ ≤ ‖(Z 0 i).1‖ + ‖∫ s in (0 : ℝ)..t, (Z s i).2‖ := by
    rw [hpos_eq]
    exact norm_add_le _ _
  have hTN' : (N : ℝ) * T ≤ (N : ℝ) ^ (trkF1_J m) / 2 := by linarith [hTN]
  calc ‖(Z t i).1‖
      ≤ ‖(Z 0 i).1‖ + ‖∫ s in (0 : ℝ)..t, (Z s i).2‖ := hnorm_le
    _ ≤ ‖(Z 0 i).1‖ + (N : ℝ) * T := add_le_add_right hint_le _
    _ ≤ ‖(Z 0 i).1‖ + (N : ℝ) ^ (trkF1_J m) / 2 := add_le_add_right hTN' _
    _ < (N : ℝ) ^ (trkF1_J m) / 2 + (N : ℝ) ^ (trkF1_J m) / 2 := by linarith
    _ = (N : ℝ) ^ (trkF1_J m) := by ring

end VPFPChaos.Tracking.F1
