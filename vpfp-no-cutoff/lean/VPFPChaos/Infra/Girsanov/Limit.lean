module

public import VPFPChaos.Infra.Girsanov.Paths
public import VPFPChaos.Infra.Entropy.LowerSemicontinuity
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Entropy of the interpolated comparison paths and their convergence

Blueprint `harness/blueprint/GIRSANOV.md`, groups G7 and G8.

* G7 (`klDiv_meshPaths_le`): the law of the interpolated comparison paths `meshPaths` built from
  the shifted mesh steps satisfies `KL(P ∘ Z^h | R_n) ≤ (h/2) ∑_m E ∑_i |δ_m^i|²`, by data
  processing (`klDiv_map_le`) and the discrete Girsanov bound `klDiv_meshVec_le`.
* G8: the comparison paths of the mesh converge in probability to the true comparison paths
  (`tendstoInMeasure_meshPaths`), the reference laws `R_n` converge to the product law
  (`klDiv_mesh_le_pair`), and the energies converge (`tendsto_mesh_energy`).

Main declarations: `meshPaths`, `measurable_meshPaths`, `klDiv_meshPaths_le`.
-/

@[expose] public section

namespace VPFPChaos.Girsanov

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set VPFPChaos.Dynkin
open InformationTheory
open scoped NNReal ENNReal

section meshPaths

variable {U : Type*} [MeasurableSpace U] {N : ℕ} {ν : Measure U} [IsProbabilityMeasure ν]
  {W : Measure C(ℝ≥0, Pos)}

/-- Solution map of the `N` comparison particles from initial data and noise. -/
noncomputable def compMap (I : Interaction) (T : ℝ≥0) (E : ℝ → Pos → Pos)
    (q : Config N × (Fin N → C(ℝ≥0, Pos))) : Fin N → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) :=
  fun i => onePath I T E (q.1 i) (q.2 i)

/-- The interpolated comparison paths: initial data `z0 u` and the piecewise linear
interpolation of the `n` shifted steps. -/
noncomputable def meshPaths (I : Interaction) (T : ℝ≥0) (E : ℝ → Pos → Pos) (n : ℕ)
    (z0 : U → Config N) (q : U × (Fin n → Fin N → Pos)) : Fin N → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) :=
  compMap I T E (z0 q.1, interp T n q.2)

/-- The interpolated comparison paths are measurable in the initial data and the steps. -/
theorem measurable_meshPaths (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) (n : ℕ) (z0 : U → Config N) (hz0 : Measurable z0) :
    Measurable (meshPaths I T E n z0 : U × (Fin n → Fin N → Pos) → _) := by
  have heq : meshPaths I T E n z0 = fun q i => onePath I T E (z0 q.1 i)
      (shiftZero (interp T n q.2 i)) := by
    funext q i
    simp only [meshPaths, compMap]
    rw [← onePathS_of_zero I T E _ (interp_zero T n q.2 i)]
  rw [heq]
  refine measurable_pi_iff.2 fun i => ?_
  have h1 : Measurable fun q : U × (Fin n → Fin N → Pos) => z0 q.1 i :=
    (measurable_pi_apply i).comp (hz0.comp measurable_fst)
  have h2 : Measurable fun q : U × (Fin n → Fin N → Pos) => interp T n q.2 i :=
    (((continuous_apply i).comp (continuous_interp T n)).measurable).comp measurable_snd
  exact (measurable_onePathS I hF).comp (h1.prodMk h2)

/-- **G7: entropy of the interpolated comparison paths.** Data processing for the map `meshPaths`
applied to the discrete Girsanov bound `klDiv_meshVec_le`. The reference law `R_n` is the image of
the product `ν ⊗ γ_h^{⊗n}` under `meshPaths`. -/
theorem klDiv_meshPaths_le (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) (hW : IsWienerMeasure W)
    (hT : T ≠ 0) (z0 : U → Config N) (hz0 : Measurable z0) {n : ℕ} (hn : 0 < n)
    (δf : ℕ → Samp U N → Fin N → Pos) (hm : ∀ m, Measurable[filt (mesh 0 T n m)] (δf m))
    {Cδ : ℝ} (hb : ∀ m p i, ‖δf m p i‖ ≤ Cδ) :
    klDiv ((Pr ν W).map (fun p => meshPaths I T E n z0 (meshVec T n δf p)))
        ((ν.prod (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin N => gaussPos (T / n))).map
          (meshPaths I T E n z0))
      ≤ ENNReal.ofReal (((T / n : ℝ≥0) : ℝ) / 2 *
          ∑ m ∈ Finset.range n, ∫ p, ∑ i, ‖δf m p i‖ ^ 2 ∂(Pr ν W)) := by
  have hmv : Measurable (meshVec (U := U) (N := N) T n δf) :=
    measurable_meshVec T n δf fun m => (hm m).mono (filt_le _) le_rfl
  have hmp : Measurable (meshPaths I T E n z0) := measurable_meshPaths I hF n z0 hz0
  have hmap : (Pr ν W).map (fun p => meshPaths I T E n z0 (meshVec T n δf p)) =
      ((Pr ν W).map (meshVec T n δf)).map (meshPaths I T E n z0) := by
    rw [Measure.map_map hmp hmv]
    rfl
  rw [hmap]
  haveI := hW.isProbabilityMeasure
  haveI : IsProbabilityMeasure ((Pr ν W).map (meshVec T n δf)) :=
    (Measure.isProbabilityMeasure_map_iff hmv.aemeasurable).2 inferInstance
  have hK := klDiv_map_le ((Pr ν W).map (meshVec T n δf))
    (ν.prod (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin N => gaussPos (T / n))) hmp
  exact hK.trans (klDiv_meshVec_le hW hT hn δf hm hb)

end meshPaths

section drift

variable {N : ℕ}

/-- Bounded measurable `Pos`-valued functions of time are interval integrable. -/
theorem intervalIntegrable_of_bdd {f : ℝ → Pos} (hf : Measurable f) {B : ℝ}
    (hB : ∀ u, ‖f u‖ ≤ B) (a b : ℝ) : IntervalIntegrable f volume a b := by
  refine ⟨?_, ?_⟩ <;>
  exact Measure.integrableOn_of_bounded (M := B) measure_Ioc_lt_top.ne hf.aestronglyMeasurable
    (ae_of_all _ fun u => hB u)

/-- The step `h` times the window average over the `m`-th window is the integral over it. -/
theorem smul_winAvg_succ_eq_integral {f : ℝ → Pos} (T : ℝ≥0) (n : ℕ) (hT : T ≠ 0)
    (hn : 0 < n) (m : ℕ) :
    ((T / n : ℝ≥0) : ℝ) • winAvg T n f (m + 1)
      = ∫ u in (((T / n : ℝ≥0) : ℝ) * m)..(((T / n : ℝ≥0) : ℝ) * ((m : ℝ) + 1)), f u := by
  have hc : ((T / n : ℝ≥0) : ℝ) ≠ 0 := by
    have : (T / n : ℝ≥0) ≠ 0 := div_ne_zero hT (by exact_mod_cast hn.ne')
    exact_mod_cast this
  unfold winAvg
  rw [if_neg (Nat.succ_ne_zero m), Nat.add_sub_cancel, smul_inv_smul₀ hc, coe_mesh_div,
    coe_mesh_div]
  push_cast
  rfl

/-- Telescoping of the window averages: the sum of the first `k + 1` scaled window averages
is the integral over `[0, k h]`. -/
theorem sum_range_smul_winAvg {f : ℝ → Pos} {B : ℝ} (hf : Measurable f) (hB : ∀ u, ‖f u‖ ≤ B)
    (T : ℝ≥0) (n : ℕ) (hT : T ≠ 0) (hn : 0 < n) (k : ℕ) :
    k < n → ∑ m ∈ Finset.range (k + 1), ((T / n : ℝ≥0) : ℝ) • winAvg T n f m
      = ∫ u in (0 : ℝ)..(((T / n : ℝ≥0) : ℝ) * k), f u := by
  induction k with
  | zero =>
    intro _
    simp [winAvg]
  | succ k ih =>
    intro hk
    rw [Finset.sum_range_succ, ih (by omega), smul_winAvg_succ_eq_integral T n hT hn k,
      intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_of_bdd hf hB _ _)
        (intervalIntegrable_of_bdd hf hB _ _)]
    push_cast
    ring_nf

/-- The interpolation is additive in the steps. -/
theorem interp_add_apply (T : ℝ≥0) (n : ℕ) (a b : Fin n → Fin N → Pos) (i : Fin N)
    (s : ℝ≥0) :
    interp T n (fun m j => a m j + b m j) i s = interp T n a i s + interp T n b i s := by
  simp only [interp, ContinuousMap.coe_mk, smul_add, Finset.sum_add_distrib]

/-- On the `k`-th mesh interval `[k h, (k+1) h]` the interpolation is the sum of the first `k`
steps plus a fraction of the `k`-th step. -/
theorem interp_piece (T : ℝ≥0) (n : ℕ) (hT : T ≠ 0) (hn : 0 < n) (y : Fin n → Fin N → Pos)
    (i : Fin N) (k : ℕ) (hk : k < n) (s : ℝ≥0)
    (hs1 : ((T / n : ℝ≥0) : ℝ) * k ≤ (s : ℝ)) (hs2 : (s : ℝ) ≤ ((T / n : ℝ≥0) : ℝ) * (k + 1)) :
    interp T n y i s = ∑ m ∈ Finset.range k, (if h : m < n then y ⟨m, h⟩ i else 0)
      + ((((s : ℝ) - ((T / n : ℝ≥0) : ℝ) * k) / ((T / n : ℝ≥0) : ℝ)) •
        (if h : k < n then y ⟨k, h⟩ i else 0)) := by
  have hc : 0 < ((T / n : ℝ≥0) : ℝ) := by
    have : (T / n : ℝ≥0) ≠ 0 := div_ne_zero hT (by exact_mod_cast hn.ne')
    exact_mod_cast pos_iff_ne_zero.2 this
  set c : ℝ := ((T / n : ℝ≥0) : ℝ) with hc_def
  set yr : ℕ → Pos := fun m => if h : m < n then y ⟨m, h⟩ i else 0 with hyr
  set t : ℝ := ((s : ℝ) - c * k) / c with ht
  have key : ∀ m : ℕ, (max 0 (min 1 (((s : ℝ) - c * m) / c))) • yr m
      = (if m < k then yr m else 0) + (if m = k then t • yr m else 0) := by
    intro m
    rcases lt_trichotomy m k with h | h | h
    · have h1 : (1 : ℝ) ≤ ((s : ℝ) - c * m) / c := by
        rw [le_div_iff₀ hc]
        have : (m : ℝ) + 1 ≤ k := by exact_mod_cast h
        nlinarith
      rw [min_eq_left h1, max_eq_right zero_le_one, if_pos h, if_neg h.ne, one_smul, add_zero]
    · have h0 : 0 ≤ t := div_nonneg (by linarith) hc.le
      have h1 : t ≤ 1 := by
        rw [ht, div_le_one hc]; linarith
      have hcl : ((s : ℝ) - c * m) / c = t := by rw [h, ht]
      rw [hcl, min_eq_right h1, max_eq_right h0, if_neg (show ¬ m < k by omega), if_pos h,
        zero_add]
    · have h1 : ((s : ℝ) - c * m) / c ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg _ hc.le
        have : (k : ℝ) + 1 ≤ m := by exact_mod_cast h
        nlinarith
      rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1, if_neg (not_lt.2 h.le),
        if_neg h.ne', zero_smul, add_zero]
  have hsum : ∑ m : Fin n, (max 0 (min 1 ((((s : ℝ≥0) : ℝ) - ((mesh 0 T n m : ℝ≥0) : ℝ)) /
      ((T / n : ℝ≥0) : ℝ)))) • y m i
      = ∑ m ∈ Finset.range n, (max 0 (min 1 (((s : ℝ) - c * m) / c))) • yr m := by
    rw [← Fin.sum_univ_eq_sum_range (fun m => (max 0 (min 1 (((s : ℝ) - c * m) / c))) • yr m) n]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coe_mesh_div]
    simp [yr, m.isLt, hc_def]
  have hfilt : ∑ m ∈ Finset.range n, (if m < k then yr m else 0)
      = ∑ m ∈ Finset.range k, yr m := by
    rw [← Finset.sum_filter, show (Finset.range n).filter (fun m => m < k) = Finset.range k from ?_]
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hsing : ∑ m ∈ Finset.range n, (if m = k then t • yr m else 0) = t • yr k := by
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 hk)]
  unfold interp
  show ∑ m : Fin n, (max 0 (min 1 ((((s : ℝ≥0) : ℝ) - ((mesh 0 T n m : ℝ≥0) : ℝ)) /
      ((T / n : ℝ≥0) : ℝ)))) • y m i = _
  rw [hsum, Finset.sum_congr rfl fun m _ => key m, Finset.sum_add_distrib, hfilt, hsing]

/-- The drift bound: on `[0, T]` the interpolation of the window averages of a bounded
measurable drift differs from the integral of the drift by at most `3 h B`, where `h = T / n`.
(Deterministic: the mesh values differ from the primitive by one step, and both are Lipschitz.) -/
theorem interp_drift_close (T : ℝ≥0) (n : ℕ) (hT : T ≠ 0) (hn : 0 < n) {f : ℝ → Pos}
    (hf : Measurable f) {B : ℝ} (hB : ∀ u, ‖f u‖ ≤ B) (y : Fin n → Fin N → Pos) (i : Fin N)
    (hy : ∀ (m : ℕ) (hm : m < n), y ⟨m, hm⟩ i = ((T / n : ℝ≥0) : ℝ) • winAvg T n f m)
    (s : ℝ≥0) (hs : (s : ℝ) ≤ T) :
    ‖interp T n y i s - ∫ u in (0 : ℝ)..(s : ℝ), f u‖ ≤ 3 * ((T / n : ℝ≥0) : ℝ) * B := by
  have hc : 0 < ((T / n : ℝ≥0) : ℝ) := by
    have : (T / n : ℝ≥0) ≠ 0 := div_ne_zero hT (by exact_mod_cast hn.ne')
    exact_mod_cast pos_iff_ne_zero.2 this
  have hTc : (T : ℝ) = ((T / n : ℝ≥0) : ℝ) * n := by
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [NNReal.coe_div, NNReal.coe_natCast]
    field_simp
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨k, hk, hs1, hs2⟩ : ∃ k < n, ((T / n : ℝ≥0) : ℝ) * k ≤ (s : ℝ) ∧
      (s : ℝ) ≤ ((T / n : ℝ≥0) : ℝ) * (k + 1) := by
    set c : ℝ := ((T / n : ℝ≥0) : ℝ) with hc_def
    by_cases hfl : ⌊(s : ℝ) / c⌋₊ < n
    · refine ⟨⌊(s : ℝ) / c⌋₊, hfl, ?_, ?_⟩
      · have := Nat.floor_le (div_nonneg (NNReal.coe_nonneg s) hc.le)
        calc c * ⌊(s : ℝ) / c⌋₊ ≤ c * ((s : ℝ) / c) := by gcongr
          _ = s := by field_simp
      · have := Nat.lt_floor_add_one ((s : ℝ) / c)
        have h2 : (s : ℝ) / c ≤ ⌊(s : ℝ) / c⌋₊ + 1 := this.le
        calc (s : ℝ) = c * ((s : ℝ) / c) := by field_simp
          _ ≤ c * (⌊(s : ℝ) / c⌋₊ + 1) := by gcongr
    · refine ⟨n - 1, by omega, ?_, ?_⟩
      · have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
        have hfl' : (n : ℝ) ≤ (s : ℝ) / c := by
          have := Nat.floor_le (div_nonneg (NNReal.coe_nonneg s) hc.le)
          have h3 : (n : ℝ) ≤ ⌊(s : ℝ) / c⌋₊ := by exact_mod_cast (not_lt.1 hfl)
          linarith [Nat.floor_le (div_nonneg (NNReal.coe_nonneg s) hc.le)]
        rw [hn1]
        have : c * ((n : ℝ) - 1) ≤ c * n := by nlinarith
        have h4 : c * n ≤ (s : ℝ) := by
          calc c * n = c * n := rfl
            _ ≤ c * ((s : ℝ) / c) := by gcongr
            _ = s := by field_simp
        nlinarith
      · have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
        rw [hn1]
        exact hs.trans hTc.le
  set c : ℝ := ((T / n : ℝ≥0) : ℝ) with hc_def
  have hyk : ∀ m, m < k → (if h : m < n then y ⟨m, h⟩ i else 0) = c • winAvg T n f m := by
    intro m hm
    rw [dif_pos (by omega : m < n)]
    exact hy m (by omega)
  rw [interp_piece T n hT hn y i k hk s hs1 hs2, dif_pos hk, hy k hk,
    Finset.sum_congr rfl (fun m hm => hyk m (Finset.mem_range.1 hm))]
  have hcast1 : (c * ((0 : ℕ) : ℝ)) = 0 := by simp
  cases k with
  | zero =>
    have h0 : winAvg T n f 0 = 0 := by simp [winAvg]
    have hI : ‖(∫ u in (0 : ℝ)..(s : ℝ), f u)‖ ≤ B * |(s : ℝ) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => hB x)
    simp only [Finset.sum_range_zero, h0, smul_zero, zero_add, zero_sub, norm_neg, Nat.cast_zero,
      mul_zero, sub_zero]
    refine hI.trans ?_
    rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg s)]
    have hs' : (s : ℝ) ≤ c := by simpa using hs2
    nlinarith
  | succ j =>
    have hjn : j < n := by omega
    rw [sum_range_smul_winAvg hf hB T n hT hn j hjn, smul_smul, div_mul_cancel₀ _ hc.ne']
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_bdd hf hB (0 : ℝ) (c * j))
      (intervalIntegrable_of_bdd hf hB (c * j) (s : ℝ))
    rw [← hsplit]
    have e : (∫ u in (0 : ℝ)..(c * j), f u) + (s - c * ((j + 1 : ℕ) : ℝ)) • winAvg T n f (j + 1)
        - ((∫ u in (0 : ℝ)..(c * j), f u) + ∫ u in (c * j)..(s : ℝ), f u)
        = (s - c * ((j + 1 : ℕ) : ℝ)) • winAvg T n f (j + 1) - ∫ u in (c * j)..(s : ℝ), f u := by
      abel
    rw [e]
    push_cast at hs1 hs2 ⊢
    have hG : ‖winAvg T n f (j + 1)‖ ≤ B := norm_winAvg_le hB T hn (j + 1)
    have habs1 : |(s : ℝ) - c * (j + 1)| ≤ c := by
      rw [abs_le]
      constructor <;> nlinarith
    have habs2 : |(s : ℝ) - c * j| ≤ 2 * c := by
      rw [abs_le]
      constructor <;> nlinarith
    have hX : ‖(s - c * (j + 1)) • winAvg T n f (j + 1)‖ ≤ c * B := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul habs1 hG (norm_nonneg _) hc.le
    have hI : ‖(∫ u in (c * j)..(s : ℝ), f u)‖ ≤ B * |(s : ℝ) - c * j| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => hB x)
    have hfin := norm_sub_le ((s - c * (j + 1)) • winAvg T n f (j + 1))
      (∫ u in (c * j)..(s : ℝ), f u)
    have h2 := add_le_add hX (hI.trans (mul_le_mul_of_nonneg_left habs2 hB0))
    have h3 : c * B + B * (2 * c) = 3 * c * B := by ring
    linarith

end drift

section convergence

variable {U : Type*} [MeasurableSpace U] {N : ℕ} {ν : Measure U} [IsProbabilityMeasure ν]
  {W : Measure C(ℝ≥0, Pos)}

/-- The coordinate-wise window averages of the drift, frozen on the mesh (blueprint G3). -/
noncomputable def avgDrift (δ : ℝ≥0 → Samp U N → Fin N → Pos) (T : ℝ≥0) (n m : ℕ)
    (p : Samp U N) : Fin N → Pos :=
  fun j => winAvg T n (fun u : ℝ => δ u.toNNReal p j) m

/-- The window averages are filtration-measurable for a progressive drift. -/
theorem measurable_avgDrift {δ : ℝ≥0 → Samp U N → Fin N → Pos} (hδP : IsProg δ) (T : ℝ≥0)
    (n m : ℕ) : Measurable[filt (mesh 0 T n m)] (avgDrift δ T n m) := by
  letI : MeasurableSpace (Samp U N) := filt (mesh 0 T n m)
  refine measurable_pi_iff.2 fun j => ?_
  have hj : IsProg (fun u p => δ u p j) :=
    isProg_comp hδP (g := fun _ x => x j) ((measurable_pi_apply j).comp measurable_snd)
  exact measurable_winAvg_filt T n hj m

theorem coe_T_div_n (T : ℝ≥0) (n : ℕ) : ((T / n : ℝ≥0) : ℝ) = (T : ℝ) / n := by
  rw [NNReal.coe_div, NNReal.coe_natCast]

/-- Uniform continuity of a path on `[0, T]`, in the form used for the mesh. -/
theorem exists_modulus (T : ℝ≥0) (w : C(ℝ≥0, Pos)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s s' : ℝ≥0, s ≤ T → s' ≤ T → |(s : ℝ) - s'| < δ → ‖w s - w s'‖ < ε := by
  have hK : UniformContinuousOn (fun s : ℝ≥0 => w s) (Set.Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous w.continuous.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hK ε hε
  refine ⟨δ, hδ, fun s s' hs hs' hd => ?_⟩
  have := h s ⟨by positivity, hs⟩ s' ⟨by positivity, hs'⟩ (by rw [NNReal.dist_eq]; exact hd)
  rwa [dist_eq_norm] at this

/-- The supremum distance dominates each pointwise distance on `[0, T]`. -/
theorem norm_le_supDist (T : ℝ≥0) (A B : C(ℝ≥0, Pos)) {s : ℝ≥0} (hs : s ≤ T) :
    ‖A s - B s‖ ≤ supDist T A B := by
  have hbdd : BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) T => ‖A t - B t‖) := by
    haveI : CompactSpace (Set.Icc (0 : ℝ≥0) T) := isCompact_iff_compactSpace.1 isCompact_Icc
    exact (isCompact_range
      (((A.continuous.comp continuous_subtype_val).sub
        (B.continuous.comp continuous_subtype_val)).norm)).bddAbove
  exact le_ciSup hbdd ⟨s, by positivity, hs⟩

/-- A uniform pointwise bound gives a bound on the supremum distance. -/
theorem supDist_le_of_forall (T : ℝ≥0) {A B : C(ℝ≥0, Pos)} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ s : ℝ≥0, s ≤ T → ‖A s - B s‖ ≤ r) : supDist T A B ≤ r := by
  unfold supDist
  exact Real.iSup_le (fun t => h t t.2.2) hr

/-- The mesh increments of the noise are the increments of the interpolated path. -/
theorem interp_incr_eq (T : ℝ≥0) (n : ℕ) (hn : 0 < n) (p : Samp U N) (i : Fin N) (s : ℝ≥0) :
    interp T n (fun (m : Fin n) (j : Fin N) => incr (mesh 0 T n m) (T / n) p j) i s
      = interp T n (fun (m : Fin n) (_ : Fin N) =>
          p.2 i (mesh 0 T n ((m : ℕ) + 1)) - p.2 i (mesh 0 T n m)) i s := by
  simp only [interp, ContinuousMap.coe_mk]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 2
  unfold incr
  rw [mesh_succ_eq T hn]

/-- **Uniform estimate for one particle.** For a noise vanishing at `0` with modulus `η` at the
mesh scale, the interpolated mesh path with frozen drift is within `η + 3 h B` of the drifted noise
`w + ∫ δ`, uniformly on `[0, T]`. -/
theorem supDist_mesh_driftPath {T : ℝ≥0} {n : ℕ} (hT : T ≠ 0) (hn : 0 < n)
    {δ : ℝ≥0 → Samp U N → Fin N → Pos} {Cδ : ℝ}
    (hδ : Measurable fun q : ℝ≥0 × Samp U N => δ q.1 q.2) (hb : ∀ u p i, ‖δ u p i‖ ≤ Cδ)
    (p : Samp U N) (i : Fin N) (hw0 : p.2 i 0 = 0) {η : ℝ}
    (hη : ∀ s s' : ℝ≥0, s ≤ T → s' ≤ T → |(s : ℝ) - s'| ≤ ((T / n : ℝ≥0) : ℝ) →
      ‖p.2 i s - p.2 i s'‖ ≤ η) :
    supDist T (interp T n (fun (m : Fin n) (j : Fin N) =>
        incr (mesh 0 T n m) (T / n) p j + ((T / n : ℝ≥0) : ℝ) • avgDrift δ T n m p j) i)
      (driftPath δ p i) ≤ η + 3 * ((T / n : ℝ≥0) : ℝ) * Cδ := by
  have hc : 0 < ((T / n : ℝ≥0) : ℝ) := by
    have : (T / n : ℝ≥0) ≠ 0 := div_ne_zero hT (by exact_mod_cast hn.ne')
    exact_mod_cast pos_iff_ne_zero.2 this
  have hη0 : 0 ≤ η := by
    have h00 := hη 0 0 (by positivity) (by positivity) (by simp only [sub_self, abs_zero]; positivity)
    simpa using (norm_nonneg _).trans h00
  have hCδ : 0 ≤ Cδ := (norm_nonneg _).trans (hb 0 p i)
  refine supDist_le_of_forall T (add_nonneg hη0 (by positivity)) fun s hs => ?_
  rw [interp_add_apply, driftPath_apply hδ hb p i s]
  have h1 : ‖interp T n (fun (m : Fin n) (j : Fin N) => incr (mesh 0 T n m) (T / n) p j) i s
      - p.2 i s‖ ≤ η := by
    rw [interp_incr_eq T n hn p i s]
    refine (norm_le_supDist T _ (p.2 i) hs).trans ?_
    exact supDist_interp_le T n hn (p.2 i) hw0 η hη i
  have hf : Measurable fun u : ℝ => δ u.toNNReal p i :=
    ((measurable_pi_apply i).comp hδ).comp (measurable_real_toNNReal.prodMk measurable_const)
  have h2 : ‖interp T n (fun (m : Fin n) (j : Fin N) =>
        ((T / n : ℝ≥0) : ℝ) • avgDrift δ T n m p j) i s
      - ∫ u in (0 : ℝ)..(s : ℝ), δ u.toNNReal p i‖ ≤ 3 * ((T / n : ℝ≥0) : ℝ) * Cδ :=
    interp_drift_close T n hT hn hf (fun u => hb u.toNNReal p i) _ i (fun m hm => rfl) s hs
  have e : interp T n (fun (m : Fin n) (j : Fin N) =>
        incr (mesh 0 T n m) (T / n) p j) i s + interp T n (fun (m : Fin n) (j : Fin N) =>
        ((T / n : ℝ≥0) : ℝ) • avgDrift δ T n m p j) i s - (p.2 i s + ∫ u in (0 : ℝ)..(s : ℝ),
          δ u.toNNReal p i)
      = (interp T n (fun (m : Fin n) (j : Fin N) =>
          incr (mesh 0 T n m) (T / n) p j) i s - p.2 i s) + (interp T n (fun (m : Fin n) (j : Fin N) =>
        ((T / n : ℝ≥0) : ℝ) • avgDrift δ T n m p j) i s
          - ∫ u in (0 : ℝ)..(s : ℝ), δ u.toNNReal p i) := by
    abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- **G8(a): convergence in probability of the interpolated comparison paths.** Under the
original law `P`, the mesh paths converge in probability to the comparison paths `compPathsM`. -/
theorem tendstoInMeasure_meshPaths (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) (hW : IsWienerMeasure W) (hT : T ≠ 0)
    (z0 : U → Config N) (hz0 : Measurable z0)
    {δ : ℝ≥0 → Samp U N → Fin N → Pos} (hδP : IsProg δ)
    (hδ : Measurable fun q : ℝ≥0 × Samp U N => δ q.1 q.2) {Cδ : ℝ}
    (hb : ∀ u p i, ‖δ u p i‖ ≤ Cδ) :
    TendstoInMeasure (Pr ν W)
      (fun n p => meshPaths I T E n z0 (meshVec T n (avgDrift δ T n) p)) atTop
      (compPathsM I T E z0 δ) := by
  obtain ⟨Cg, hCg0, hL⟩ := onePath_lipschitz I hF
  haveI := hW.isProbabilityMeasure
  have hmeas : ∀ n : ℕ, Measurable (fun p : Samp U N =>
      meshPaths I T E n z0 (meshVec T n (avgDrift δ T n) p)) := by
    intro n
    exact (measurable_meshPaths I hF n z0 hz0).comp (measurable_meshVec T n _ fun m =>
      (measurable_avgDrift hδP T n m).mono (filt_le _) le_rfl)
  have he : Tendsto (fun n : ℕ => ((T / n : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simp_rw [coe_T_div_n]
    exact tendsto_const_div_atTop_nhds_zero_nat _
  set C' : ℝ := max Cδ 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hb' : ∀ u p i, ‖δ u p i‖ ≤ C' := fun u p i => (hb u p i).trans (le_max_left _ _)
  have he : Tendsto (fun n : ℕ => ((T / n : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simp_rw [coe_T_div_n]
    exact tendsto_const_div_atTop_nhds_zero_nat _
  refine tendstoInMeasure_of_tendsto_ae (fun n => (hmeas n).aestronglyMeasurable) ?_
  filter_upwards [ae_zero_samp (ν := ν) hW] with p hp
  refine tendsto_pi_nhds.2 fun i => ?_
  have hY : compPathsM I T E z0 δ p i = onePath I T E (z0 p.1 i) (driftPath δ p i) := by
    unfold compPathsM
    rw [shiftZero_of_zero (by rw [driftPath_zero hδ hb' p i]; exact hp i)]
  rw [hY, tendsto_iff_dist_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  set K : ℝ := Cg + 1 with hK
  have hKpos : 0 < K := by linarith
  set ε1 : ℝ := ε / (2 * K) with hε1
  have hε1pos : 0 < ε1 := by positivity
  have hKε1 : K * ε1 = ε / 2 := by
    rw [hε1]; field_simp
  obtain ⟨δ1, hδ1, hmod⟩ := exists_modulus T (p.2 i) hε1pos
  have h1 : ∀ᶠ n : ℕ in atTop, ((T / n : ℝ≥0) : ℝ) < δ1 := (tendsto_order.1 he).2 δ1 hδ1
  have h2 : Tendsto (fun n : ℕ => (3 * C' * K) * ((T / n : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simpa using he.const_mul (3 * C' * K)
  have h2' : ∀ᶠ n : ℕ in atTop, (3 * C' * K) * ((T / n : ℝ≥0) : ℝ) < ε / 2 :=
    (tendsto_order.1 h2).2 (ε / 2) (by positivity)
  filter_upwards [h1, h2', eventually_gt_atTop 0] with n hn1 hn2 hn0
  show dist (dist (onePath I T E (z0 p.1 i) (interp T n (fun (m : Fin n) (j : Fin N) =>
      incr (mesh 0 T n m) (T / n) p j + ((T / n : ℝ≥0) : ℝ) • avgDrift δ T n m p j) i))
      (onePath I T E (z0 p.1 i) (driftPath δ p i))) 0 < ε
  have hs := supDist_mesh_driftPath (n := n) hT hn0 hδ hb' p i (hp i) (η := ε1)
    (fun s s' hs hs' hd => (hmod s s' hs hs' (lt_of_le_of_lt hd hn1)).le)
  have hd := hL (z0 p.1 i) (z0 p.1 i) (interp T n (fun (m : Fin n) (j : Fin N) =>
      incr (mesh 0 T n m) (T / n) p j + ((T / n : ℝ≥0) : ℝ) • avgDrift δ T n m p j) i)
    (driftPath δ p i) (interp_zero _ _ _ _) (by rw [driftPath_zero hδ hb' p i]; exact hp i)
  rw [sub_self, norm_zero, zero_add] at hd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  have he0 : (0 : ℝ) ≤ ((T / n : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hA : Cg * supDist T (interp T n (fun (m : Fin n) (j : Fin N) =>
      incr (mesh 0 T n m) (T / n) p j + ((T / n : ℝ≥0) : ℝ) • avgDrift δ T n m p j) i)
      (driftPath δ p i) ≤ Cg * (ε1 + 3 * ((T / n : ℝ≥0) : ℝ) * C') :=
    mul_le_mul_of_nonneg_left hs hCg0
  have hB : Cg * (ε1 + 3 * ((T / n : ℝ≥0) : ℝ) * C') ≤ K * (ε1 + 3 * ((T / n : ℝ≥0) : ℝ) * C') :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hC : K * (ε1 + 3 * ((T / n : ℝ≥0) : ℝ) * C')
      = K * ε1 + (3 * C' * K) * ((T / n : ℝ≥0) : ℝ) := by ring
  linarith

end convergence

section reference

variable {N : ℕ}

/-- Bounded measurable real-or-vector valued functions are locally integrable on `ℝ`. -/
theorem locallyIntegrable_of_bdd_pos {f : ℝ → Pos} (hf : Measurable f) {B : ℝ}
    (hB : ∀ u, ‖f u‖ ≤ B) : LocallyIntegrable f volume := by
  intro x
  refine ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
  exact Measure.integrableOn_of_bounded (by simp) hf.aestronglyMeasurable
    (Eventually.of_forall fun u => hB u)

/-- With zero drift the mesh increments are i.i.d. Gaussian: `law_meshVec_density` with `δ = 0`. -/
theorem map_meshVec_zero {U : Type*} [MeasurableSpace U] {ν : Measure U} [IsProbabilityMeasure ν]
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) {T : ℝ≥0} (hT : T ≠ 0) {n : ℕ}
    (hn : 0 < n) :
    (Pr (N := N) ν W).map (meshVec T n (fun _ _ _ => (0 : Pos)))
      = ν.prod (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin N => gaussPos (T / n)) := by
  obtain ⟨_, hmap⟩ := law_meshVec_density (ν := ν) (N := N) hW hT hn
    (fun _ _ _ => (0 : Pos)) (fun _ => measurable_const) (Cδ := 0) (fun _ _ _ => by simp)
  have hL : ∀ p : Samp U N, Lam T n (fun _ _ _ => (0 : Pos)) p = 0 := fun p => by simp [Lam]
  simpa [hL] using hmap

/-- Relabelling the initial configuration: `(ν.map z0) ⊗ g` pushed by the mesh map with the identity
equals `ν ⊗ g` pushed by the mesh map with `z0`. -/
theorem map_prod_meshPaths {U : Type*} [MeasurableSpace U] {ν : Measure U}
    [IsProbabilityMeasure ν] (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) (z0 : U → Config N) (hz0 : Measurable z0) (n : ℕ)
    (g : Measure (Fin n → Fin N → Pos)) [SFinite g] :
    ((ν.map z0).prod g).map (meshPaths I T E n id) = (ν.prod g).map (meshPaths I T E n z0) := by
  have h : (ν.map z0).prod g = (ν.prod g).map (Prod.map z0 id) := by
    have := Measure.map_prod_map ν g hz0 measurable_id
    simpa using this
  rw [h, Measure.map_map (measurable_meshPaths I hF n id measurable_id)
    (hz0.prodMap measurable_id)]
  rfl

/-- The driftless path of a sample is the noise itself. -/
theorem driftPath_zero_eq (p : Samp (Config N) N) (i : Fin N) :
    driftPath (fun _ _ _ => (0 : Pos)) p i = p.2 i := by
  refine ContinuousMap.ext fun s => ?_
  rw [driftPath_apply (Cδ := 0) measurable_const (fun _ _ _ => by simp) p i]
  simp

/-- The comparison paths without drift, in the form `compPathsM`. -/
theorem compPathsM_zero (I : Interaction) (T : ℝ≥0) (E : ℝ → Pos → Pos)
    (p : Samp (Config N) N) :
    compPathsM I T E id (fun _ _ _ => (0 : Pos)) p
      = fun i => onePath I T E (p.1 i) (shiftZero (p.2 i)) := by
  funext i
  show onePath I T E (p.1 i) (shiftZero (driftPath (fun _ _ _ => (0 : Pos)) p i)) = _
  rw [driftPath_zero_eq]

/-- **Reference law (G8b).** Under `Pr(f_in^{⊗N}, W)` the driftless comparison paths have law
`onePathLaw^{⊗N}`. -/
theorem map_compPathsM_zero (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {fIn : Phase → ℝ} [IsProbabilityMeasure (initialMeasure fIn)] :
    (Pr (N := N) (Measure.pi fun _ : Fin N => initialMeasure fIn) W).map
        (compPathsM I T E id (fun _ _ _ => (0 : Pos)))
      = Measure.pi fun _ : Fin N => onePathLaw I T fIn E W := by
  haveI := hW.isProbabilityMeasure
  set g : Phase × C(ℝ≥0, Pos) → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) :=
    fun q => onePath I T E q.1 (shiftZero q.2) with hg
  have hgm : Measurable g := measurable_onePathS I hF
  have hFm : Measurable fun r : Fin N → Phase × C(ℝ≥0, Pos) => fun i => g (r i) :=
    measurable_pi_iff.2 fun i => hgm.comp (measurable_pi_apply i)
  have hmp := measurePreserving_arrowProdEquivProdArrow Phase C(ℝ≥0, Pos) (Fin N)
    (fun _ : Fin N => initialMeasure fIn) (fun _ : Fin N => W)
  have hpush : (Pr (N := N) (Measure.pi fun _ : Fin N => initialMeasure fIn) W).map
      (MeasurableEquiv.arrowProdEquivProdArrow Phase C(ℝ≥0, Pos) (Fin N)).symm
      = Measure.pi fun _ : Fin N => (initialMeasure fIn).prod W :=
    (MeasurePreserving.symm (MeasurableEquiv.arrowProdEquivProdArrow Phase C(ℝ≥0, Pos) (Fin N))
      hmp).map_eq
  have hc : compPathsM I T E id (fun _ _ _ => (0 : Pos))
      = (fun r : Fin N → Phase × C(ℝ≥0, Pos) => fun i => g (r i)) ∘
        (MeasurableEquiv.arrowProdEquivProdArrow Phase C(ℝ≥0, Pos) (Fin N)).symm := by
    funext p
    rw [compPathsM_zero]
    rfl
  have hlaw : ((initialMeasure fIn).prod W).map g = onePathLaw I T fIn E W := by
    unfold onePathLaw
    apply Measure.map_congr
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := initialMeasure fIn)
      (ν := W)).ae (wiener_ae_zero hW)] with q hq
    simp only [hg]
    rw [shiftZero_of_zero hq]
  have he : Measurable (MeasurableEquiv.arrowProdEquivProdArrow Phase C(ℝ≥0, Pos) (Fin N)).symm :=
    (MeasurableEquiv.arrowProdEquivProdArrow Phase C(ℝ≥0, Pos) (Fin N)).symm.measurable
  rw [hc, ← Measure.map_map hFm he, hpush,
    Measure.pi_map_pi (f := fun _ : Fin N => g) (fun _ => hgm.aemeasurable)]
  congr 1
  funext i
  exact hlaw

end reference

section energy

variable {U : Type*} [MeasurableSpace U] {ν : Measure U} [IsProbabilityMeasure ν]
  {W : Measure C(ℝ≥0, Pos)} {N : ℕ}

/-- Almost every real differs from a fixed point. -/
theorem ae_ne_pt (b : ℝ) : ∀ᵐ x : ℝ, x ≠ b := by
  rw [ae_iff]
  simpa using measure_singleton (μ := (volume : Measure ℝ)) b

/-- A function of `⌊u / c⌋₊` is measurable. -/
theorem measurable_floor_comp {E : Type*} [MeasurableSpace E] (ψ : ℕ → E) (c : ℝ) :
    Measurable (fun u : ℝ => ψ ⌊u / c⌋₊) :=
  measurable_from_nat.comp (Nat.measurable_floor.comp (measurable_id.div_const c))

/-- Step functions of the mesh index are interval integrable. -/
theorem intervalIntegrable_floor {c : ℝ} (ψ : ℕ → ℝ) {B : ℝ} (hψ : ∀ m, |ψ m| ≤ B)
    (a b : ℝ) : IntervalIntegrable (fun u : ℝ => ψ ⌊u / c⌋₊) volume a b := by
  refine ⟨?_, ?_⟩
  · exact Measure.integrableOn_of_bounded (by simp) (measurable_floor_comp ψ c).aestronglyMeasurable
      (Eventually.of_forall fun u => by simpa [Real.norm_eq_abs] using hψ _)
  · exact Measure.integrableOn_of_bounded (by simp) (measurable_floor_comp ψ c).aestronglyMeasurable
      (Eventually.of_forall fun u => by simpa [Real.norm_eq_abs] using hψ _)

/-- Summing a step function over the mesh: `∫_0^{cn} ψ(⌊u/c⌋) du = ∑_{m<n} c ψ(m)`. -/
theorem integral_step_floor {c : ℝ} (hc : 0 < c) (ψ : ℕ → ℝ) {B : ℝ}
    (hψ : ∀ m, |ψ m| ≤ B) (n : ℕ) :
    ∫ u in (0 : ℝ)..(c * n), ψ ⌊u / c⌋₊ = ∑ m ∈ Finset.range n, c * ψ m := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : (0 : ℝ) ≤ c * k := mul_nonneg hc.le (Nat.cast_nonneg k)
    have hk1 : c * k ≤ c * ((k : ℝ) + 1) := by nlinarith
    rw [Finset.sum_range_succ, ← ih]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := c * k)
      (intervalIntegrable_floor ψ hψ _ _) (intervalIntegrable_floor ψ hψ _ _)]
    congr 1
    push_cast
    have hae : ∀ᵐ x : ℝ, x ∈ Set.uIoc (c * k) (c * ((k : ℝ) + 1)) →
        ψ ⌊x / c⌋₊ = (fun _ => ψ k) x := by
      filter_upwards [ae_ne_pt (c * ((k : ℝ) + 1))] with x hx hxI
      rw [Set.uIoc_of_le hk1] at hxI
      have h1 : (k : ℝ) < x / c := by
        rw [lt_div_iff₀ hc]; nlinarith [hxI.1]
      have h2 : x / c < (k : ℝ) + 1 := by
        rw [div_lt_iff₀ hc]
        have := lt_of_le_of_ne hxI.2 hx
        nlinarith
      have hfl : ⌊x / c⌋₊ = k :=
        (Nat.floor_eq_iff (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])).2 ⟨h1.le, h2⟩
      simp only [hfl]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
    have hd : c * ((k : ℝ) + 1) - c * k = c := by ring
    rw [hd]

/-- For a fixed path, the mesh step integrals of the squared window averages converge to the
integral of the squared drift (Lebesgue differentiation with dominated convergence in `u`). -/
theorem tendsto_energy_pt {T : ℝ≥0} (hT : T ≠ 0) {g : ℝ → Fin N → Pos} (hgm : Measurable g)
    {Cg : ℝ} (hg : ∀ u i, ‖g u i‖ ≤ Cg) :
    Tendsto (fun n : ℕ => ∫ u in (0 : ℝ)..(T : ℝ),
        ∑ i, ‖winAvg T n (fun v => g v i) ⌊u / ((T / n : ℝ≥0) : ℝ)⌋₊‖ ^ 2) atTop
      (𝓝 (∫ u in (0 : ℝ)..(T : ℝ), ∑ i, ‖g u i‖ ^ 2)) := by
  have hT0 : (0 : ℝ) ≤ (T : ℝ) := NNReal.coe_nonneg T
  simp only [intervalIntegral.integral_of_le hT0]
  have hloc : ∀ i, LocallyIntegrable (fun v => g v i) volume := fun i =>
    locallyIntegrable_of_bdd_pos ((measurable_pi_apply i).comp hgm) (hg · i)
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ => ∑ i : Fin N, Cg ^ 2) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun n => by
      refine (Finset.measurable_sum _ fun i _ => ?_).aestronglyMeasurable
      exact ((measurable_floor_comp (fun m => winAvg T n (fun v => g v i) m)
        ((T / n : ℝ≥0) : ℝ)).norm).pow_const 2
  · refine (eventually_gt_atTop 0).mono fun n hn => Eventually.of_forall fun u => ?_
    have hb : ∀ i, ‖winAvg T n (fun v => g v i) ⌊u / ((T / n : ℝ≥0) : ℝ)⌋₊‖ ^ 2 ≤ Cg ^ 2 :=
      fun i => pow_le_pow_left₀ (norm_nonneg _)
        (norm_winAvg_le (fun v => hg v i) T hn _) 2
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    exact Finset.sum_le_sum fun i _ => hb i
  · exact integrableOn_const (by simp)
  · rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_all_iff.2 fun i => winAvg_tendsto (hloc i) T, ae_ne_pt (T : ℝ)]
      with u hu hne hIu
    have h0 : 0 < u := hIu.1
    have hlt : u < (T : ℝ) := lt_of_le_of_ne hIu.2 hne
    exact tendsto_finsetSum _ fun i _ => ((hu i h0 hlt).norm).pow 2

/-- The mesh energies: each mesh step sum equals the step integral of the squared window averages. -/
theorem mesh_energy_eq_integral {T : ℝ≥0} (hT : T ≠ 0) {n : ℕ} (hn : 0 < n)
    {δ : ℝ≥0 → Samp U N → Fin N → Pos} {Cδ : ℝ}
    (hb : ∀ u p i, ‖δ u p i‖ ≤ Cδ) (p : Samp U N) :
    ∑ m ∈ Finset.range n, ((T / n : ℝ≥0) : ℝ) * ∑ i, ‖avgDrift δ T n m p i‖ ^ 2
      = ∫ u in (0 : ℝ)..(T : ℝ),
          ∑ i, ‖winAvg T n (fun v => δ v.toNNReal p i) ⌊u / ((T / n : ℝ≥0) : ℝ)⌋₊‖ ^ 2 := by
  have hTr : (0 : ℝ) < T := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hT)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : (0 : ℝ) < ((T / n : ℝ≥0) : ℝ) := by rw [coe_T_div_n]; exact div_pos hTr hnr
  have hcn : ((T / n : ℝ≥0) : ℝ) * (n : ℝ) = T := by
    rw [coe_T_div_n, div_mul_cancel₀ _ hnr.ne']
  have hbd : ∀ m, ∑ i, ‖winAvg T n (fun v => δ v.toNNReal p i) m‖ ^ 2 ≤ ∑ i : Fin N, Cδ ^ 2 :=
    fun m => Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_winAvg_le (fun v => hb v.toNNReal p i) T hn m) 2
  have hφ : ∀ m, |∑ i, ‖winAvg T n (fun v => δ v.toNNReal p i) m‖ ^ 2| ≤ ∑ i : Fin N, Cδ ^ 2 :=
    fun m => by
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      exact hbd m
  have key := integral_step_floor hc (fun m => ∑ i, ‖winAvg T n (fun v => δ v.toNNReal p i) m‖ ^ 2)
    hφ n
  rw [hcn] at key
  beta_reduce at key
  rw [key]
  rfl

/-- **G8(c): convergence of the mesh energies.** The mesh energies `∫ ∑_m h ∑_i |δ̄_m|²` converge
to the energy `∫ ∫_0^T ∑_i |δ_u|² du` of the drift. -/
theorem tendsto_energy (hW : IsWienerMeasure W) {T : ℝ≥0} (hT : T ≠ 0)
    {δ : ℝ≥0 → Samp U N → Fin N → Pos} (hδP : IsProg δ)
    (hδ : Measurable fun q : ℝ≥0 × Samp U N => δ q.1 q.2) {Cδ : ℝ}
    (hb : ∀ u p i, ‖δ u p i‖ ≤ Cδ) :
    Tendsto (fun n : ℕ => ∫ p, ∑ m ∈ Finset.range n, ((T / n : ℝ≥0) : ℝ)
        * ∑ i, ‖avgDrift δ T n m p i‖ ^ 2 ∂(Pr (N := N) ν W)) atTop
      (𝓝 (∫ p, (∫ u in (0 : ℝ)..(T : ℝ), ∑ i, ‖δ u.toNNReal p i‖ ^ 2) ∂(Pr (N := N) ν W))) := by
  haveI := hW.isProbabilityMeasure
  have hA : ∀ n m, Measurable (avgDrift δ T n m) := fun n m =>
    (measurable_avgDrift hδP T n m).mono (filt_le _) le_rfl
  have hGm : ∀ n : ℕ, Measurable fun p : Samp U N =>
      ∑ m ∈ Finset.range n, ((T / n : ℝ≥0) : ℝ) * ∑ i, ‖avgDrift δ T n m p i‖ ^ 2 := fun n =>
    Finset.measurable_sum _ fun m _ => measurable_const.mul
      (Finset.measurable_sum _ fun i _ => (((measurable_pi_apply i).comp (hA n m)).norm).pow_const 2)
  have hpt : ∀ p : Samp U N, Tendsto
      (fun n : ℕ => ∑ m ∈ Finset.range n, ((T / n : ℝ≥0) : ℝ) * ∑ i, ‖avgDrift δ T n m p i‖ ^ 2)
      atTop (𝓝 (∫ u in (0 : ℝ)..(T : ℝ), ∑ i, ‖δ u.toNNReal p i‖ ^ 2)) := by
    intro p
    have hm1 : Measurable (fun u : ℝ => (u.toNNReal, p)) :=
      measurable_real_toNNReal.prodMk measurable_const
    refine (tendsto_energy_pt hT (g := fun u => δ u.toNNReal p) (hδ.comp hm1) (Cg := Cδ)
      fun u i => hb _ p i).congr' ?_
    exact (eventually_gt_atTop 0).mono fun n hn => (mesh_energy_eq_integral hT hn hb p).symm
  have hbound : ∀ n : ℕ, 0 < n → ∀ p : Samp U N,
      ‖∑ m ∈ Finset.range n, ((T / n : ℝ≥0) : ℝ) * ∑ i, ‖avgDrift δ T n m p i‖ ^ 2‖
        ≤ (∑ i : Fin N, Cδ ^ 2) * (T : ℝ) := by
    intro n hn p
    rw [mesh_energy_eq_integral hT hn hb p]
    have hTr : (0 : ℝ) ≤ T := NNReal.coe_nonneg T
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ∑ i : Fin N, Cδ ^ 2)
      (fun x _ => ?_)).trans_eq ?_
    · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      exact Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _)
          (norm_winAvg_le (fun v => hb v.toNNReal p i) T hn _) 2
    · rw [sub_zero, abs_of_nonneg hTr]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ => (∑ i : Fin N, Cδ ^ 2) * (T : ℝ)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun n => (hGm n).aestronglyMeasurable
  · exact (eventually_gt_atTop 0).mono fun n hn => Eventually.of_forall fun p => hbound n hn p
  · exact integrable_const _
  · exact Eventually.of_forall hpt

end energy

/-- The energy `∫ ∫_0^T ∑_i |δ_u|² du` of a drift under `Pr ν W` (blueprint `driftEnergy`). -/
noncomputable def driftEnergy {U : Type*} [MeasurableSpace U] (ν : Measure U)
    (W : Measure C(ℝ≥0, Pos)) {N : ℕ} (T : ℝ≥0) (δ : ℝ≥0 → Samp U N → Fin N → Pos) : ℝ :=
  ∫ p, (∫ u in (0 : ℝ)..(T : ℝ), ∑ i, ‖δ u.toNNReal p i‖ ^ 2) ∂(Pr (N := N) ν W)

end VPFPChaos.Girsanov
