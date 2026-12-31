module

public import VPFPChaos.Tracking.X2.MartingaleMesh
public import Mathlib.MeasureTheory.Measure.Continuity

/-!
# X2: dyadic mesh nesting and tail bounds

This file assembles the dyadic mesh level tail bounds `trkX2_mesh_level_tail` into a
tail bound for the dyadic supremum `trkX2_dyadicSup` using the nestedness of the
dyadic grids (`trkX2_mesh_maxAbs_mono_level`).
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Tracking.Interface CoulombCutoff MeasureTheory ProbabilityTheory Set Classical Filter Topology
open scoped NNReal ENNReal



/-- Doubling the mesh resolution preserves the even-indexed grid points. -/
lemma trkX2_meshTime_double (Tnn : ℝ≥0) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    trkX2_meshTime Tnn (2 * n) (2 * k) = trkX2_meshTime Tnn n k := by
  unfold trkX2_meshTime
  have h1 : min (2 * k) (2 * n) = 2 * k := by omega
  have h2 : min k n = k := by omega
  rw [h1, h2]
  have hn0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  have h2n : ((2 * n : ℕ) : ℝ≥0) = 2 * (n : ℝ≥0) := by push_cast; ring
  rw [h2n, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hn0]

/-- The dyadic maximal events are nested as the level increases. -/
lemma trkX2_mesh_maxAbs_mono_level {N : ℕ} (M : ℝ → (Config N × Noise N) → ℝ)
    (Tnn : ℝ≥0) (m : ℕ) (ω : Config N × Noise N) {u : ℝ}
    (hu : u ≤ trkX2_maxAbs (trkX2_meshSeq M Tnn (2 ^ m)) (2 ^ m) ω) :
    u ≤ trkX2_maxAbs (trkX2_meshSeq M Tnn (2 ^ (m + 1))) (2 ^ (m + 1)) ω := by
  rw [trkX2_maxAbs_eq_sup] at hu ⊢
  obtain ⟨k, hk, hval⟩ := hu
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
  have htime : trkX2_meshTime Tnn (2 ^ (m + 1)) (2 * k) = trkX2_meshTime Tnn (2 ^ m) k := by
    rw [hpow]
    exact trkX2_meshTime_double Tnn (by positivity) hk
  refine ⟨2 * k, by omega, ?_⟩
  simpa [trkX2_meshSeq, htime] using hval

/-- Tail bound for one dyadic mesh level. -/
theorem trkX2_mesh_level_tail {N : ℕ} {Tnn : ℝ≥0} {P : Measure (Config N × Noise N)}
    [IsProbabilityMeasure P] {M : ℝ → (Config N × Noise N) → ℝ} {C : ℝ}
    (h : trkX2_MartMeshHyp N Tnn P M C) (hC : 0 ≤ C) {m : ℕ} {u : ℝ} (hu : 0 < u)
    (hTpos : 0 < (Tnn : ℝ)) (hCpos : 0 < C) :
    P {ω | u ≤ trkX2_maxAbs (trkX2_meshSeq M Tnn (2 ^ m)) (2 ^ m) ω} ≤
      ENNReal.ofReal (2 * Real.exp (-(u ^ 2) / (2 * C * (Tnn : ℝ)))) := by
  set n : ℕ := 2 ^ m with hn
  have hnpos : 0 < n := by positivity
  set ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Config N × Noise N)) :=
    trkX2_meshFilt N Tnn n with hFdef
  set v : ℕ → ℝ := trkX2_meshV Tnn C n with hvdef
  have hMseq0 : ∀ ω, trkX2_meshSeq M Tnn n 0 ω = 0 := by
    intro ω
    unfold trkX2_meshSeq
    rw [trkX2_meshTime_zero]
    simpa using h.zero ω
  have hada : StronglyAdapted ℱ (trkX2_meshSeq M Tnn n) := by
    intro k
    have hk := h.adapted m k
    change StronglyMeasurable[VPFPChaos.Dynkin.filt (U := Config N) (N := N)
      (trkX2_meshTime Tnn n k)] (fun ω : Config N × Noise N =>
        M (((trkX2_meshTime Tnn n k : ℝ≥0) : ℝ)) ω)
    exact hk
  have hIntExp : ∀ (k : ℕ) (lam : ℝ),
      Integrable (fun ω => Real.exp (lam * trkX2_meshSeq M Tnn n k ω)) P := by
    intro k lam
    simpa [trkX2_meshSeq] using h.expIntegrable m k lam
  have hIntIncr : ∀ (k : ℕ) (lam : ℝ),
      Integrable (fun ω => Real.exp (lam * (trkX2_meshSeq M Tnn n (k + 1) ω -
        trkX2_meshSeq M Tnn n k ω))) P := by
    intro k lam
    simpa [trkX2_meshSeq] using h.incrIntegrable m k lam
  have hMGF : trkX2_CondMGF P ℱ (trkX2_meshSeq M Tnn n) v := by
    intro k lam
    by_cases hk : k < n
    · have hk2 : k < 2 ^ m := by simpa [hn] using hk
      have hk' := h.condMGF m k hk2 lam
      have hvmatch : v k = C * (Tnn : ℝ) / ((2 ^ m : ℕ) : ℝ) := by
        rw [hvdef]
        unfold trkX2_meshV
        rw [ite_eq_left hk]
      filter_upwards [hk'] with ω hω
      have hL : (P[fun ω' => Real.exp (lam * (trkX2_meshSeq M Tnn n (k + 1) ω' -
          trkX2_meshSeq M Tnn n k ω')) | ℱ k]) ω
          = (P[fun ω' => Real.exp (lam * (M ((trkX2_meshTime Tnn (2 ^ m) (k + 1) : ℝ≥0) : ℝ) ω' -
              M ((trkX2_meshTime Tnn (2 ^ m) k : ℝ≥0) : ℝ) ω')) |
              VPFPChaos.Dynkin.filt (U := Config N) (N := N)
                (trkX2_meshTime Tnn (2 ^ m) k)]) ω := rfl
      rw [hL, hvmatch]
      exact hω
    · have hkge : n ≤ k := Nat.le_of_not_lt hk
      have hsame : ∀ ω, trkX2_meshSeq M Tnn n (k + 1) ω - trkX2_meshSeq M Tnn n k ω = 0 := by
        intro ω
        unfold trkX2_meshSeq
        have h1 : trkX2_meshTime Tnn n (k + 1) = trkX2_meshTime Tnn n k := by
          unfold trkX2_meshTime
          rw [Nat.min_eq_right (by omega : n ≤ k + 1), Nat.min_eq_right hkge]
        rw [h1, sub_self]
      have hzero_fun : (fun ω' : Config N × Noise N => Real.exp (lam *
          (trkX2_meshSeq M Tnn n (k + 1) ω' - trkX2_meshSeq M Tnn n k ω')))
          = fun _ => (1 : ℝ) := by
        funext ω'
        rw [hsame ω', mul_zero, Real.exp_zero]
      rw [hzero_fun]
      have hce : (P[fun _ : Config N × Noise N => (1 : ℝ) | ℱ k]) = fun _ => 1 :=
        condExp_const (ℱ.le k) (1 : ℝ)
      rw [hce]
      have hvzero : v k = 0 := by simp [hvdef, trkX2_meshV, hk]
      rw [hvzero]
      simp
  have hvnn : ∀ k, 0 ≤ v k := fun k => trkX2_meshV_nonneg hC n k
  have hVpos : 0 < ∑ i ∈ Finset.range n, v i := by
    rw [hvdef, trkX2_meshV_sum hnpos]
    positivity
  have htail := trkX2_abs_tail_of_condMGF
    (M := trkX2_meshSeq M Tnn n) (v := v) hMseq0 hada hIntExp hIntIncr hMGF hvnn hu hVpos
  rw [hvdef, trkX2_meshV_sum hnpos] at htail
  convert htail using 2
  ring


/-- The dyadic supremum of a path functional on `[0,T]`. -/
noncomputable def trkX2_dyadicSup (N : ℕ) (Tnn : ℝ≥0)
    (M : ℝ → (Config N × Noise N) → ℝ) (ω : Config N × Noise N) : ℝ≥0∞ :=
  ⨆ m : ℕ, ENNReal.ofReal
    (trkX2_maxAbs (trkX2_meshSeq M Tnn (2 ^ m)) (2 ^ m) ω)

/-- Measurability of a dyadic level maximal function under `trkX2_MartMeshHyp`. -/
lemma trkX2_mesh_maxAbs_measurable_of_hyp {N : ℕ} {Tnn : ℝ≥0}
    {P : Measure (Config N × Noise N)} {M : ℝ → (Config N × Noise N) → ℝ} {C : ℝ}
    (h : trkX2_MartMeshHyp N Tnn P M C) (m : ℕ) :
    Measurable (trkX2_maxAbs (trkX2_meshSeq M Tnn (2 ^ m)) (2 ^ m)) := by
  have hmeas : ∀ k, Measurable
      (fun ω : Config N × Noise N => |trkX2_meshSeq M Tnn (2 ^ m) k ω|) := by
    intro k
    have hk := h.adapted m k
    have hkm : Measurable (fun ω : Config N × Noise N =>
        M ((trkX2_meshTime Tnn (2 ^ m) k : ℝ≥0) : ℝ) ω) :=
      (hk.mono (VPFPChaos.Dynkin.filt_le (trkX2_meshTime Tnn (2 ^ m) k))).measurable
    exact continuous_abs.measurable.comp hkm
  have hsup : Measurable (fun ω : Config N × Noise N => (Finset.range (2 ^ m + 1)).sup'
      Finset.nonempty_range_add_one
      (fun k => |trkX2_meshSeq M Tnn (2 ^ m) k ω|)) :=
    Finset.measurable_range_sup'' (f := fun k ω =>
      |trkX2_meshSeq M Tnn (2 ^ m) k ω|) (n := 2 ^ m) (fun k _ => hmeas k)
  unfold trkX2_maxAbs
  exact hsup

/-- Tail bound for the dyadic supremum under the mesh conditional-MGF hypothesis. -/
theorem trkX2_dyadicSup_tail {N : ℕ} {Tnn : ℝ≥0} {P : Measure (Config N × Noise N)}
    [IsProbabilityMeasure P] {M : ℝ → (Config N × Noise N) → ℝ} {C : ℝ}
    (h : trkX2_MartMeshHyp N Tnn P M C) (hC : 0 ≤ C) {u : ℝ} (hu1 : 1 ≤ u)
    (hTpos : 0 < (Tnn : ℝ)) (hCpos : 0 < C) :
    P {ω | ENNReal.ofReal u ≤ trkX2_dyadicSup N Tnn M ω} ≤
      ENNReal.ofReal (2 * Real.exp (-(u ^ 2) / (2 * C * (Tnn : ℝ)))) := by
  set b : ℝ → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (2 * Real.exp (-(x ^ 2) / (2 * C * (Tnn : ℝ)))) with hb
  set uj : ℕ → ℝ := fun j => u - 1 / ((j : ℝ) + 2) with huj
  set E : ℕ → ℕ → Set (Config N × Noise N) := fun j m =>
    {ω | uj j ≤ trkX2_maxAbs (trkX2_meshSeq M Tnn (2 ^ m)) (2 ^ m) ω} with hE
  set B : ℕ → Set (Config N × Noise N) := fun j => ⋃ m, E j m with hB
  have huj_pos : ∀ j, 0 < uj j := by
    intro j
    have hden : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have hle : (1 : ℝ) / ((j : ℝ) + 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hden (by norm_num)]
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := by positivity
      linarith
    rw [huj]
    linarith
  have hEmeas : ∀ j m, MeasurableSet (E j m) := by
    intro j m
    exact measurableSet_le measurable_const (trkX2_mesh_maxAbs_measurable_of_hyp h m)
  have hE_mono : ∀ j, Monotone (E j) := by
    intro j
    refine monotone_nat_of_le_succ fun m ω hω => ?_
    exact trkX2_mesh_maxAbs_mono_level M Tnn m ω hω
  have hE_bound : ∀ j m, P (E j m) ≤ b (uj j) := by
    intro j m
    exact trkX2_mesh_level_tail h hC (huj_pos j) hTpos hCpos
  have hB_bound : ∀ j, P (B j) ≤ b (uj j) := by
    intro j
    have hlim := tendsto_measure_iUnion_atTop (μ := P) (s := fun m => E j m) (hE_mono j)
    have hconst : Tendsto (fun _ : ℕ => b (uj j)) atTop (𝓝 (b (uj j))) := tendsto_const_nhds
    exact le_of_tendsto_of_tendsto hlim hconst (Eventually.of_forall (hE_bound j))
  have hBmeas : ∀ j, NullMeasurableSet (B j) P := by
    intro j
    exact (MeasurableSet.iUnion fun m => hEmeas j m).nullMeasurableSet
  have hBanti : Antitone B := by
    intro j k hjk ω hω
    rcases Set.mem_iUnion.mp hω with ⟨m, hm⟩
    refine Set.mem_iUnion.mpr ⟨m, ?_⟩
    have hdenj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have hdenk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hle : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / ((j : ℝ) + 2) := by
      rw [div_le_div_iff₀ hdenk hdenj]
      have hjk' : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
      linarith
    have hujle : uj j ≤ uj k := by
      rw [huj]
      linarith
    exact le_trans hujle hm
  have hInterlim := tendsto_measure_iInter_atTop (μ := P) (s := B) hBmeas hBanti
    ⟨0, measure_ne_top P (B 0)⟩
  have hsub : {ω | ENNReal.ofReal u ≤ trkX2_dyadicSup N Tnn M ω} ⊆ ⋂ j, B j := by
    intro ω hω
    rw [Set.mem_iInter]
    intro j
    have hlt : ENNReal.ofReal (uj j) < trkX2_dyadicSup N Tnn M ω := by
      refine lt_of_lt_of_le ?_ hω
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith : (0 : ℝ) < u)).mpr (by
        rw [huj]
        have hden : (0 : ℝ) < (j : ℝ) + 2 := by positivity
        have : 1 / ((j : ℝ) + 2) > 0 := by positivity
        linarith)
    rcases (lt_iSup_iff.mp hlt) with ⟨m, hm⟩
    have hposmax : 0 < trkX2_maxAbs (trkX2_meshSeq M Tnn (2 ^ m)) (2 ^ m) ω := by
      by_contra hneg
      have hzero : trkX2_maxAbs (trkX2_meshSeq M Tnn (2 ^ m)) (2 ^ m) ω = 0 :=
        le_antisymm (le_of_not_gt hneg) (trkX2_maxAbs_nonneg _ _ _)
      rw [hzero, ENNReal.ofReal_zero] at hm
      have h0 : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (uj j) := by positivity
      exact not_lt_of_ge h0 hm
    have hlt' : uj j < trkX2_maxAbs (trkX2_meshSeq M Tnn (2 ^ m)) (2 ^ m) ω :=
      (ENNReal.ofReal_lt_ofReal_iff hposmax).mp hm
    refine Set.mem_iUnion.mpr ⟨m, ?_⟩
    exact hlt'.le
  have huj_tendsto : Tendsto uj atTop (𝓝 u) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)
    have hcomp : Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 2)) atTop (𝓝 0) := by
      have hfun : ((fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) ∘ fun a : ℕ => a + 1) =
          fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 2) := by
        funext j
        have hcast : ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 := by push_cast; ring
        simp only [Function.comp_apply]
        rw [hcast]
      rw [hfun] at h1
      exact h1
    rw [huj]
    simpa using (tendsto_const_nhds (x := u)).sub hcomp
  have hbij : Tendsto (fun j => b (uj j)) atTop (𝓝 (b u)) := by
    have hcont' : Continuous b := by
      rw [show b = fun x : ℝ => ENNReal.ofReal (2 * Real.exp (-(x ^ 2) / (2 * C * (Tnn : ℝ)))) from rfl]
      exact ENNReal.continuous_ofReal.comp (by fun_prop)
    exact (hcont'.tendsto u).comp huj_tendsto
  have hInter_le : P (⋂ j, B j) ≤ b u :=
    le_of_tendsto_of_tendsto' hInterlim hbij (fun j => hB_bound j)
  exact (measure_mono hsub).trans hInter_le
