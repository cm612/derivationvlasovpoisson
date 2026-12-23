module

public import VPFPChaos.Forward.Semigroup
public import VPFPChaos.Infra.Dynkin.Glue
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic
public import VPFPChaos.Infra.ODE.Measurability
public import VPFPChaos.Infra.ODE.Uniqueness
public import VPFPChaos.Setting.Sanity
public import VPFPChaos.Infra.Wiener.MaxBound

/-! Smallness off the safe set, and identification of regularised paths. -/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Set Metric Topology
open scoped NNReal ENNReal

/-- The solution at time t, with junk value z0 after the lifetime (STOPS blueprint). -/
noncomputable def solAt (I : Interaction) {N : ℕ} (w : Fin N → C(ℝ≥0, Pos)) (z0 : Config N) (t : ℝ≥0) : Config N :=
  open Classical in if h : (t : ℝ≥0∞) < lifetime I w z0 then solOf I h t else z0

/-- The chosen solution agrees with any trajectory on the shorter horizon. -/
theorem solAt_eq_solOf (I : Interaction) {N : ℕ} {w : Fin N → C(ℝ≥0, Pos)}
    {z : Config N} {t s : ℝ≥0} (ht : (t : ℝ≥0∞) < lifetime I w z) (hs : s ≤ t) :
    solAt I w z s = solOf I ht s := by
  have hs' : (s : ℝ≥0∞) < lifetime I w z := (ENNReal.coe_le_coe.mpr hs).trans_lt ht
  unfold solAt
  rw [dite_eq_left hs']
  exact isParticleSol_unique I (solOf_spec I hs') (isParticleSol_restrict hs (solOf_spec I ht))
    s ⟨s.2, le_rfl⟩

section smallness

variable (I : Interaction) {N : ℕ}

private theorem Kcl_separated {ρ δ R : ℝ} {z : Config N} (hρδ : ρ < δ)
    (hz : z ∈ Kcl I N δ R) :
    ∀ i j, i ≠ j → ρ < perDist I ((z i).1 - (z j).1) :=
  fun i j hij => hρδ.trans_le (le_perDist_iff.mpr (hz.1 i j hij))

/-- Identification of a regularised trajectory with the true particle solution
while it stays in the strictly separated closed exhaustion set. -/
theorem Phi_eq_solAt (ρ : ℝ) (hρ : 0 < ρ) (n : ℕ) (hn : 1 ≤ n) (hρn : ρ < 1 / (n : ℝ)) (w : Fin N → C(ℝ≥0, Pos)) (hw0 : ∀ i, w i 0 = 0)
    (z : Config N) (t : ℝ≥0) :
    ((∀ s : ℝ≥0, s ≤ t → Phi I N ρ w s z ∈ Kcl I N (1 / (n : ℝ)) n) →
        (t : ℝ≥0∞) < lifetime I w z ∧ ∀ s : ℝ≥0, s ≤ t → solAt I w z s = Phi I N ρ w s z) ∧
    (((t : ℝ≥0∞) < lifetime I w z ∧ ∀ s : ℝ≥0, s ≤ t → solAt I w z s ∈ Kcl I N (1 / (n : ℝ)) n) →
        ∀ s : ℝ≥0, s ≤ t → Phi I N ρ w s z = solAt I w z s) := by
  obtain ⟨L,hF⟩ := forceReg_lipschitz (N := N) I hρ
  refine ⟨?_,?_⟩
  · intro h
    have hsep : ∀ s ∈ Icc (0:ℝ) t, ∀ i j, i ≠ j →
        ρ < perDist I ((regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) w z s i).1 -
          (regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) w z s j).1) := by
      intro s hs
      have hs' : s.toNNReal ≤ t := by
        have h : (s.toNNReal : ℝ) ≤ (t:ℝ) := by simpa [Real.coe_toNNReal _ hs.1] using hs.2
        exact_mod_cast h
      have hh := Kcl_separated I hρn (h s.toNNReal hs')
      simpa only [Phi, Real.coe_toNNReal _ hs.1] using hh
    have ht := lt_lifetime_of_sep I hρ hF hw0 z hsep
    have hreg := regSol_isParticleSol I hρ hF hw0 z hsep
    refine ⟨ht,fun s hs => ?_⟩
    rw [solAt_eq_solOf I ht hs]
    exact isParticleSol_unique I (solOf_spec I ht) hreg s ⟨s.2,hs⟩
  · rintro ⟨ht,h⟩ s hs
    have hsep : ∀ a ∈ Icc (0:ℝ) t, ∀ i j, i ≠ j →
        ρ < perDist I ((solOf I ht a i).1 - (solOf I ht a j).1) := by
      intro a ha
      have ha' : a.toNNReal ≤ t := by
        have h : (a.toNNReal : ℝ) ≤ (t:ℝ) := by simpa [Real.coe_toNNReal _ ha.1] using ha.2
        exact_mod_cast h
      have hh := h a.toNNReal ha'
      rw [solAt_eq_solOf I ht ha', Real.coe_toNNReal _ ha.1] at hh
      exact Kcl_separated I hρn hh
    rw [solAt_eq_solOf I ht hs]
    exact (solOf_eq_regSol I hρ hF hw0 z (solOf_spec I ht) hsep s ⟨s.2,hs⟩).symm

/-- A sufficiently short time interval has uniformly small noise increments
with arbitrarily high probability. Only continuity of the sample paths is
needed for this qualitative assertion. -/
private theorem smallNoise_exists (c : ℝ) (μ : Measure (Fin N → C(ℝ≥0, Pos)))
    [IsProbabilityMeasure μ] {d ε τ₀ : ℝ} (hd : 0 < d) (hε : 0 < ε) (hτ₀ : 0 < τ₀) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ τ₀ ∧
      MeasurableSet {w : Fin N → C(ℝ≥0, Pos) | ∀ i, ∀ s ∈ Icc 0 τ, ‖noiseInc c w s i‖ ≤ d} ∧
      (μ {w | ∀ i, ∀ s ∈ Icc 0 τ, ‖noiseInc c w s i‖ ≤ d}ᶜ).toReal ≤ ε := by
  let τ (k : ℕ) : ℝ := τ₀ / ((k:ℝ)+1)
  have hτpos (k : ℕ) : 0 < τ k := by dsimp [τ]; positivity
  have hτle (k : ℕ) : τ k ≤ τ₀ := by
    dsimp [τ]
    apply (div_le_iff₀ (by positivity : 0 < (k:ℝ)+1)).2
    nlinarith [hτ₀.le, (show 0 ≤ (k:ℝ) by positivity)]
  have hτmono : Antitone τ := fun k l hkl => by
    dsimp [τ]
    exact div_le_div_of_nonneg_left hτ₀.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkl 1)
  have hτlim : Tendsto τ atTop (𝓝 0) := by
    simpa [τ, div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul τ₀
  let E (k : ℕ) : Set (Fin N → C(ℝ≥0, Pos)) :=
    {w | ∀ i, ∀ s ∈ Icc 0 (τ k), ‖noiseInc c w s i‖ ≤ d}
  have hEm (k : ℕ) : MeasurableSet (E k) := by
    have he : E k = ⋂ i : Fin N, ⋂ s : Icc 0 (τ k),
        {w : Fin N → C(ℝ≥0, Pos) | ‖noiseInc c w s.1 i‖ ≤ d} := by
      ext w
      simp [E, Set.mem_iInter]
      constructor
      · intro h s hs i ht; exact h i s hs ht
      · intro h i s hs ht; exact h s hs i ht
    rw [he]
    apply IsClosed.measurableSet
    refine isClosed_iInter (fun i => isClosed_iInter fun s => ?_)
    apply isClosed_le _ continuous_const
    have hE (a : ℝ≥0) : Continuous (fun w : Fin N → C(ℝ≥0, Pos) => w i a) :=
      (continuous_eval_const a).comp (continuous_apply i)
    unfold noiseInc noiseAt
    have hc : Continuous (fun w : Fin N → C(ℝ≥0, Pos) => w i s.1.toNNReal - w i 0) := (hE _).sub (hE _)
    have hcs : Continuous (fun _ : Fin N → C(ℝ≥0, Pos) => c) := continuous_const
    have hc' := hcs.smul hc
    change Continuous (fun w : Fin N → C(ℝ≥0, Pos) => c • (w i s.1.toNNReal - w i 0)) at hc'
    simpa only [Real.toNNReal_zero] using hc'.norm
  have hEmono : Monotone E := fun k l hkl w hw i s hs =>
    hw i s ⟨hs.1,hs.2.trans (hτmono hkl)⟩
  have hunion : (⋃ k, E k) = univ := by
    apply Set.eq_univ_of_forall
    intro w
    have hi (i : Fin N) : ∀ᶠ k in atTop, ∀ s ∈ Icc 0 (τ k), ‖noiseInc c w s i‖ ≤ d := by
      obtain ⟨u,hu,hu'⟩ := Metric.continuousAt_iff.mp
        (noiseInc_continuous c w i).continuousAt d hd
      filter_upwards [hτlim.eventually (gt_mem_nhds hu)] with k hk s hs
      have hdist : dist s 0 < u := by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; exact hs.2.trans_lt hk
      have h := hu' hdist
      rw [noiseInc_zero, dist_zero_right] at h
      exact h.le
    obtain ⟨k,hk⟩ := (Filter.eventually_all.2 hi).exists
    exact mem_iUnion.mpr ⟨k,hk⟩
  have hinter : (⋂ k, (E k)ᶜ) = ∅ := by
    rw [← compl_iUnion, hunion, compl_univ]
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (fun k => (hEm k).compl.nullMeasurableSet)
    (fun k l hkl => compl_subset_compl.mpr (hEmono hkl))
    ⟨0,measure_ne_top μ _⟩
  rw [hinter, measure_empty] at hlim
  obtain ⟨k,hk⟩ := (hlim.eventually (Iio_mem_nhds (show (0:ℝ≥0∞) < ENNReal.ofReal ε by positivity))).exists
  refine ⟨τ k,hτpos k,hτle k,hEm k,?_⟩
  change (μ (E k)ᶜ).toReal ≤ ε
  have hle := ENNReal.toReal_mono (by simp : ENNReal.ofReal ε ≠ ⊤) (show μ (E k)ᶜ ≤ ENNReal.ofReal ε from hk.le)
  simpa [ENNReal.toReal_ofReal hε.le] using hle

private theorem forceReg_uniform_bound (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Config N, ∀ i, ‖forceReg I N ρ z i‖ ≤ C := by
  obtain ⟨C,hC⟩ := (regKernel_isRegKernel I hρ).bdd
  refine ⟨max C 0,le_max_right _ _,fun z i => ?_⟩
  rw [← Dynkin.forceKt_regKernel]
  exact Dynkin.forceKt_norm_le _ _ (fun x => (hC x).trans (le_max_left _ _)) (le_max_right _ _) z i

private theorem smalloff_no_entry (ρ : ℝ) (hρ : 0 < ρ)
    (n : ℕ) (hn : 1 ≤ n) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ z : Config N, ∀ i, ‖forceReg I N ρ z i‖ ≤ C)
    (w : Fin N → C(ℝ≥0, Pos)) (z : Config N) (τ : ℝ) (hτ : 0 < τ)
    (hτC : τ*C ≤ (1 / (16*(n:ℝ)))/4) (hτn : τ*((n:ℝ)+2) ≤ (1 / (16*(n:ℝ)))/2)
    (hw : ∀ i, ∀ s ∈ Icc 0 τ, ‖noiseInc (Real.sqrt (2 * I.σ)) w s i‖ ≤ (1/(16*(n:ℝ)))/4)
    (hz : z ∉ Kop I N (1/(4*(n:ℝ))) ((n:ℝ)+2)) :
    ∀ s ∈ Icc 0 τ, regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) w z s ∉
      Kop I N (1/(2*(n:ℝ))) ((n:ℝ)+1) := by
  obtain ⟨L,hF⟩ := forceReg_lipschitz (N := N) I hρ
  let c := Real.sqrt (2*I.σ)
  let Z := regSol c (forceReg I N ρ) w z
  let d : ℝ := 1/(16*(n:ℝ))
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1 := by
    dsimp [d]
    apply (div_le_iff₀ (by positivity : 0 < 16*(n:ℝ))).2
    linarith
  have hvel (s : ℝ) (hs : s ∈ Icc 0 τ) (i : Fin N) :
      ‖(Z s i).2 - (z i).2‖ ≤ d/2 := by
    have hv := regSol_velocity hF (fun _ _ h => forceReg_congr_pos I ρ h) c w z i s
    have he : (Z s i).2 - (z i).2 =
      (∫ u in (0:ℝ)..s, forceReg I N ρ (Z u) i) + noiseInc c w s i := by
      change (regSol c (forceReg I N ρ) w z s i).2 - (z i).2 = _
      rw [hv]
      dsimp [Z]; abel
    rw [he]
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := s) (C := C) (f := fun u => forceReg I N ρ (Z u) i)
      (fun u _ => hC _ i)
    rw [sub_zero, abs_of_nonneg hs.1] at hI
    have h1 := mul_le_mul_of_nonneg_left hs.2 hC0
    have h2 := hw i s hs
    change ‖noiseInc c w s i‖ ≤ d/4 at h2
    change τ*C ≤ d/4 at hτC
    refine (norm_add_le _ _).trans ?_
    nlinarith [hI]
  intro s hs hU
  change Z s ∈ Kop I N (1/(2*(n:ℝ))) ((n:ℝ)+1) at hU
  have hZvel (u : ℝ) (hu : u ∈ Icc 0 s) (i : Fin N) : ‖(Z u i).2‖ ≤ (n:ℝ)+2 := by
    have hs' := hU.2.1 i
    have hvs := hvel s hs i
    have hvu := hvel u ⟨hu.1,hu.2.trans hs.2⟩ i
    have hzv := norm_sub_le (Z s i).2 ((Z s i).2 - (z i).2)
    rw [sub_sub_cancel] at hzv
    have huv := norm_add_le ((Z u i).2 - (z i).2) (z i).2
    rw [sub_add_cancel] at huv
    linarith
  have hpos (i : Fin N) : ‖(Z s i).1 - (z i).1‖ ≤ d/2 := by
    have hp := regSol_position hF c w z i s
    have he : (Z s i).1 - (z i).1 = ∫ u in (0:ℝ)..s, (Z u i).2 := by
      change (regSol c (forceReg I N ρ) w z s i).1 - (z i).1 = _
      rw [hp]
      dsimp [Z]; abel
    rw [he]
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := s) (C := (n:ℝ)+2) (f := fun u => (Z u i).2)
      (fun u hu => hZvel u (by
        rw [uIoc_of_le hs.1] at hu
        exact ⟨hu.1.le,hu.2⟩) i)
    rw [sub_zero,abs_of_nonneg hs.1] at hI
    change τ*((n:ℝ)+2) ≤ d/2 at hτn
    have := mul_le_mul_of_nonneg_left hs.2 (show 0 ≤ (n:ℝ)+2 by positivity)
    nlinarith
  apply hz
  refine ⟨?_,?_,?_⟩
  · intro i j hij p hp
    have hUij := hU.1 i j hij p hp
    have he : (Z s i).1 - (Z s j).1 - p =
        ((z i).1 - (z j).1 - p) + (((Z s i).1 - (z i).1) - ((Z s j).1 - (z j).1)) := by abel
    have hnorm : ‖(Z s i).1 - (Z s j).1 - p‖ ≤ ‖(z i).1 - (z j).1 - p‖ + d := by
      rw [he]
      refine (norm_add_le _ _).trans (add_le_add_right ((norm_sub_le _ _).trans ?_) _)
      linarith [hpos i,hpos j]
    have h8 : 1/(2*(n:ℝ)) = 8*d := by dsimp [d]; field_simp; norm_num
    have h4 : 1/(4*(n:ℝ)) = 4*d := by dsimp [d]; field_simp; norm_num
    rw [h8] at hUij
    rw [h4]
    linarith
  · intro i
    have h := norm_sub_le (Z s i).2 ((Z s i).2 - (z i).2)
    rw [sub_sub_cancel] at h
    linarith [hvel s hs i,hU.2.1 i]
  · intro hg i
    have h := norm_sub_le (Z s i).1 ((Z s i).1 - (z i).1)
    rw [sub_sub_cancel] at h
    linarith [hpos i,hU.2.2 hg i]

/-- Uniform killing away from the safe region (F7). -/
theorem Pk_small_off (ρ : ℝ) (hρ : 0 < ρ) (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (n : ℕ) (hn : 1 ≤ n) (η ψ : Config N → ℝ) (B : ℝ)
    (hηc : Continuous η) (hψc : Continuous ψ)
    (hψ0 : ∀ z, 0 ≤ ψ z) (hψB : ∀ z, ψ z ≤ B) (hψD : ∀ z, ψ z ≠ 0 → z ∈ Kcl I N (1 / (n : ℝ)) n)
    (hη : ∀ z, 0 ≤ η z ∧ η z ≤ 1) (hηU : ∀ z, z ∉ Kop I N (1 / (2 * (n : ℝ))) ((n : ℝ) + 1) → η z = 1) (t : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ j0 : ℝ, ∀ j : ℝ, j0 ≤ j → ∀ r : ℝ≥0, r ≤ t → ∀ z : Config N, z ∉ Kop I N (1 / (4 * (n : ℝ))) ((n : ℝ) + 2) →
      Pk I N ρ W j η ψ r z ≤ δ := by
  obtain ⟨L,hF⟩ := forceReg_lipschitz (N := N) I hρ
  obtain ⟨C,hC0,hC⟩ := forceReg_uniform_bound (N := N) I ρ hρ
  let μ := Measure.pi fun _ : Fin N => W
  let : IsProbabilityMeasure μ := wienerPi_isProbabilityMeasure hW N
  have hB : 0 ≤ B := (hψ0 (0:Config N)).trans (hψB _)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  let d : ℝ := 1/(16*(n:ℝ))
  have hd : 0 < d := by dsimp [d]; positivity
  let c := Real.sqrt (2*I.σ)
  let ε := δ/(2*(B+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  let τ₀ := min (d/(4*(C+1))) (d/(2*((n:ℝ)+2)))
  have hτ₀ : 0 < τ₀ := lt_min (by positivity) (by positivity)
  obtain ⟨τ,hτ,hτle,hEm,hEmeasure⟩ := smallNoise_exists c μ (show 0 < d/4 by positivity) hε hτ₀
  let E : Set (Fin N → C(ℝ≥0, Pos)) :=
    {w | ∀ i, ∀ s ∈ Icc 0 τ, ‖noiseInc c w s i‖ ≤ d/4}
  change MeasurableSet E at hEm
  change (μ Eᶜ).toReal ≤ ε at hEmeasure
  have hτC : τ*C ≤ d/4 := by
    have hτ1 : τ ≤ d/(4*(C+1)) := hτle.trans (min_le_left _ _)
    have h := (le_div_iff₀ (show 0 < 4*(C+1) by positivity)).1 hτ1
    nlinarith
  have hτn : τ*((n:ℝ)+2) ≤ d/2 := by
    have hτ1 : τ ≤ d/(2*((n:ℝ)+2)) := hτle.trans (min_le_right _ _)
    have h := (le_div_iff₀ (show 0 < 2*((n:ℝ)+2) by positivity)).1 hτ1
    nlinarith
  have hψU (y : Config N) (hy : y ∉ Kop I N (1/(2*(n:ℝ))) ((n:ℝ)+1)) : ψ y = 0 := by
    by_contra hne
    have h := hψD y hne
    apply hy
    refine ⟨?_,?_,?_⟩
    · intro i k hik p hp
      have hh := h.1 i k hik p hp
      have hlt : 1/(2*(n:ℝ)) < 1/(n:ℝ) := by
        have hn0 : (0:ℝ) < n := by linarith
        apply (div_lt_div_iff₀ (by positivity) hn0).2
        linarith
      exact hlt.trans_le hh
    · intro i; linarith [h.2.1 i]
    · intro hg i; linarith [h.2.2 hg i]
  let j₀ := max 0 (-Real.log ε / τ)
  refine ⟨j₀,?_⟩
  intro j hj r hr z hz
  have hj0 : 0 ≤ j := (le_max_left _ _).trans hj
  have hje : Real.exp (-(j*τ)) ≤ ε := by
    have h := (div_le_iff₀ hτ).1 ((le_max_right _ _ : -Real.log ε / τ ≤ j₀).trans hj)
    rw [← Real.exp_log hε]
    exact Real.exp_le_exp.mpr (by linarith)
  let f (w : Fin N → C(ℝ≥0, Pos)) :=
    ψ (Phi I N ρ w r z) * Real.exp (-(j * ∫ a in (0:ℝ)..(r:ℝ), η (Phi I N ρ w a.toNNReal z)))
  have hfcont : Continuous f := Pk_integrand_continuous_noise I hρ j hηc hψc r z
  have hf0 (w : Fin N → C(ℝ≥0, Pos)) : 0 ≤ f w :=
    mul_nonneg (hψ0 _) (Real.exp_nonneg _)
  have hfB (w : Fin N → C(ℝ≥0, Pos)) : f w ≤ B := by
    have hI : 0 ≤ ∫ a in (0:ℝ)..(r:ℝ), η (Phi I N ρ w a.toNNReal z) :=
      intervalIntegral.integral_nonneg_of_forall r.2 (fun _ => (hη _).1)
    have he : Real.exp (-(j * ∫ a in (0:ℝ)..(r:ℝ), η (Phi I N ρ w a.toNNReal z))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hj0 hI))
    calc
      f w ≤ B * 1 := mul_le_mul (hψB _) he (Real.exp_nonneg _) hB
      _ = B := mul_one _
  have hfint : Integrable f μ :=
    (integrable_const B).mono' hfcont.aestronglyMeasurable
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (hf0 w)]; exact hfB w)
  have hgood (w : Fin N → C(ℝ≥0, Pos)) (hw : w ∈ E) :
      f w ≤ B*Real.exp (-(j*τ)) := by
    have hno := smalloff_no_entry I ρ hρ n hn hC0 hC w z τ hτ hτC hτn hw hz
    by_cases hrτ : (r:ℝ) ≤ τ
    · have hzero : ψ (Phi I N ρ w r z) = 0 := hψU _ (hno r ⟨r.2,hrτ⟩)
      change ψ (Phi I N ρ w r z) * _ ≤ _
      rw [hzero,zero_mul]
      positivity
    · have hτr : τ ≤ (r:ℝ) := le_of_not_ge hrτ
      have hη1 (a : ℝ) (ha : a ∈ Icc 0 τ) : η (Phi I N ρ w a.toNNReal z) = 1 := by
        apply hηU
        have h := hno a ha
        simpa only [Phi,Real.coe_toNNReal _ ha.1] using h
      have hI : τ ≤ ∫ a in (0:ℝ)..(r:ℝ), η (Phi I N ρ w a.toNNReal z) := by
        have hcη : Continuous (fun a : ℝ => η (Phi I N ρ w a.toNNReal z)) :=
          hηc.comp ((regSol_continuous hF c w z).comp (NNReal.continuous_coe.comp continuous_real_toNNReal))
        have hI₁ : (∫ a in (0:ℝ)..τ, η (Phi I N ρ w a.toNNReal z)) = τ := by
          calc
            _ = ∫ _ : ℝ in (0:ℝ)..τ, (1:ℝ) := by
              apply intervalIntegral.integral_congr
              intro a ha
              rw [uIcc_of_le hτ.le] at ha
              exact hη1 a ha
            _ = _ := by simp
        have hI₂ := intervalIntegral.integral_nonneg_of_forall (μ := volume) hτr
          (fun a => (hη (Phi I N ρ w a.toNNReal z)).1)
        have hsum := intervalIntegral.integral_add_adjacent_intervals
          (μ := volume) (hcη.intervalIntegrable 0 τ) (hcη.intervalIntegrable τ r)
        rw [hI₁] at hsum
        linarith
      have he : Real.exp (-(j * ∫ a in (0:ℝ)..(r:ℝ), η (Phi I N ρ w a.toNNReal z))) ≤
          Real.exp (-(j*τ)) := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hI hj0))
      exact mul_le_mul (hψB _) he (Real.exp_nonneg _) hB
  let H (w : Fin N → C(ℝ≥0, Pos)) := Eᶜ.indicator (fun _ => (1:ℝ)) w
  have hHint : Integrable H μ := (integrable_const (1:ℝ)).indicator hEm.compl
  have hmaj : ∀ w, f w ≤ B*(H w + Real.exp (-(j*τ))) := by
    intro w
    by_cases hw : w ∈ E
    · have hH : H w = 0 := indicator_of_notMem (by simpa using hw) _
      rw [hH,zero_add]
      exact hgood w hw
    · have hH : H w = 1 := indicator_of_mem hw _
      rw [hH]
      exact (hfB w).trans (by nlinarith [Real.exp_nonneg (-(j*τ))])
  have hfmaj : Integrable (fun w => B*(H w + Real.exp (-(j*τ)))) μ :=
    (hHint.add (integrable_const _)).const_mul B
  change (∫ w, f w ∂μ) ≤ δ
  calc
    _ ≤ ∫ w, B*(H w + Real.exp (-(j*τ))) ∂μ := integral_mono hfint hfmaj hmaj
    _ = B*((μ Eᶜ).toReal+Real.exp (-(j*τ))) := by
      rw [integral_const_mul, integral_add hHint (integrable_const _)]
      unfold H
      change B * ((∫ a, Eᶜ.indicator (1 : (Fin N → C(ℝ≥0, Pos)) → ℝ) a ∂μ) +
        ∫ a, Real.exp (-(j*τ)) ∂μ) = _
      rw [integral_indicator_one hEm.compl]
      simp [E,Measure.real]
    _ ≤ δ := by
      have h := mul_le_mul_of_nonneg_left (add_le_add hEmeasure hje) hB
      refine h.trans ?_
      dsimp [ε]
      have hden : 0 < 2*(B+1) := by positivity
      -- The algebraic bound B/(B+1) ≤ 1.
      calc
        _ = (B*2*δ)/(2*(B+1)) := by ring
        _ ≤ δ := (div_le_iff₀ hden).2 (by nlinarith)

end smallness

end VPFPChaos
