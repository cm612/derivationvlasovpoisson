module

public import VPFPChaos.Tracking.H2.Close.DynTimeMeas
public import VPFPChaos.Infra.Dynkin.Mesh
public import VPFPChaos.Infra.Dynkin.Glue

/-!
# H2 closing, step A2: cell integrands of the time-dependent surviving inequality

The cell integrands of the mesh argument: the generator part `trkH2c_cellG` with a frozen test,
and the derivative part `trkH2c_cellK` gated at a right mesh endpoint. Their joint measurability,
the cell-existence lemma and the identity turning a sum of cell integrals into a single
`q`-integral are proved here, together with uniform bounds.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open VPFPChaos.Dynkin CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

variable {U : Type*} [MeasurableSpace U] {N : ℕ}

/-- Clamp of a real time to `[0, t]`, as a non-negative real. -/
noncomputable def trkH2c_clamp (t : ℝ≥0) (q : ℝ) : ℝ≥0 := min q.toNNReal t

/-- Generator part of the cell integrand, with a frozen test function `ψ`. -/
noncomputable def trkH2c_cellG {k : ℕ} (σ : ℝ) (ψ : (Fin k → Phase) → ℝ)
    (ζ : Samp U N → ℝ≥0∞) (Z : ℝ≥0 → Samp U N → Fin k → Phase)
    (b : ℝ≥0 → Samp U N → Fin k → Pos) (c : ℝ≥0 → Samp U N → ℝ) (A : ℝ≥0 → Samp U N → ℝ)
    (q : ℝ) (p : Samp U N) : ℝ :=
  if live (ζ p) q then Real.exp (-A q.toNNReal p) *
    (genK σ ψ (Z q.toNNReal p) (b q.toNNReal p) - c q.toNNReal p * ψ (Z q.toNNReal p))
  else 0

/-- Derivative part of the cell integrand, gated at the right endpoint `v`. -/
noncomputable def trkH2c_cellK {k : ℕ} (t : ℝ≥0) (Ψ' : ℝ≥0 → (Fin k → Phase) → ℝ)
    (ζ : Samp U N → ℝ≥0∞) (Z : ℝ≥0 → Samp U N → Fin k → Phase) (A : ℝ≥0 → Samp U N → ℝ)
    (v : ℝ≥0) (q : ℝ) (p : Samp U N) : ℝ :=
  if (v : ℝ≥0∞) < ζ p then Real.exp (-A v p) * Ψ' (trkH2c_clamp t q) (Z v p) else 0

/-- Joint measurability of `(time, sample) ↦ Z (time⁺) sample`. -/
theorem trkH2c_meas_Z {k : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M) :
    Measurable fun x : ℝ × Samp U N => Z x.1.toNNReal x.2 :=
  measurable_uncurry_of_continuous_of_measurable
    (fun x => (hS.cont x).comp continuous_real_toNNReal)
    (fun i => (hS.adapted i.toNNReal).mono (filt_le _) le_rfl)

/-- Joint measurability of the drift `b` in `(time, sample)`. -/
theorem trkH2c_meas_b {k : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M) :
    Measurable fun x : ℝ × Samp U N => b x.1.toNNReal x.2 :=
  hS.b_meas.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)

/-- Joint measurability of the killing rate `c` in `(time, sample)`. -/
theorem trkH2c_meas_c {c : ℝ≥0 → Samp U N → ℝ}
    (hcm : Measurable fun q : ℝ≥0 × Samp U N => c q.1 q.2) :
    Measurable fun x : ℝ × Samp U N => c x.1.toNNReal x.2 :=
  hcm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)

/-- The set `{(time, sample) : time < ζ sample}` is measurable. -/
theorem trkH2c_meas_live {k : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M) :
    MeasurableSet {x : ℝ × Samp U N | live (ζ x.2) x.1} :=
  measurableSet_lt (measurable_real_toNNReal.coe_nnreal_ennreal.comp measurable_fst)
    (measurable_stopTime' hS.stop |>.comp measurable_snd)

/-- Joint measurability of the generator cell integrand with a measurable-in-time killing. -/
theorem trkH2c_meas_cellG {k : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M)
    {ψ : (Fin k → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K)
    {c : ℝ≥0 → Samp U N → ℝ} (hcm : Measurable fun q : ℝ≥0 × Samp U N => c q.1 q.2)
    {A : ℝ≥0 → Samp U N → ℝ} (hA : Measurable fun x : ℝ × Samp U N => A x.1.toNNReal x.2) :
    Measurable fun x : ℝ × Samp U N => trkH2c_cellG σ ψ ζ Z b c A x.1 x.2 := by
  have hψ2 : ContDiff ℝ 2 ψ := hψ.contDiff.of_le (by norm_num)
  have hCg := continuous_genK (k := k) hψ2 σ
  have hgk := hCg.measurable.comp ((trkH2c_meas_Z hS).prodMk (trkH2c_meas_b hS))
  have hψm := hψ.contDiff.continuous.measurable.comp (trkH2c_meas_Z hS)
  have hexp := Real.continuous_exp.measurable.comp hA.neg
  unfold trkH2c_cellG
  apply Measurable.ite (trkH2c_meas_live hS)
  · exact hexp.mul (hgk.sub ((trkH2c_meas_c hcm).mul hψm))
  · exact measurable_const

/-- Joint measurability of the derivative cell integrand. -/
theorem trkH2c_meas_cellK {k : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M)
    {t : ℝ≥0} {Ψ' : ℝ≥0 → (Fin k → Phase) → ℝ}
    (hΨ'c : ContinuousOn (fun p : ℝ≥0 × (Fin k → Phase) => Ψ' p.1 p.2) (Iic t ×ˢ univ))
    {A : ℝ≥0 → Samp U N → ℝ} (hAad : ∀ t, Measurable[filt (U := U) (N := N) t] (A t))
    (v : ℝ≥0) :
    Measurable fun x : ℝ × Samp U N => trkH2c_cellK t Ψ' ζ Z A v x.1 x.2 := by
  have hg : Continuous fun x : ℝ × (Fin k → Phase) => Ψ' (min x.1.toNNReal t) x.2 := by
    have hf : Continuous fun x : ℝ × (Fin k → Phase) => ((min x.1.toNNReal t, x.2) :
        ℝ≥0 × (Fin k → Phase)) :=
      (continuous_real_toNNReal.comp continuous_fst |>.min continuous_const).prodMk continuous_snd
    exact hΨ'c.comp_continuous hf (fun x => mem_prod.2 ⟨mem_Iic.2 (min_le_right _ _), mem_univ _⟩)
  have hZv : Measurable fun x : ℝ × Samp U N => Z v x.2 :=
    (hS.adapted v).mono (filt_le v) le_rfl |>.comp measurable_snd
  have hgm : Measurable fun x : ℝ × Samp U N => Ψ' (min x.1.toNNReal t) (Z v x.2) :=
    hg.measurable.comp (measurable_fst.prodMk hZv)
  have hexp : Measurable fun x : ℝ × Samp U N => Real.exp (-A v x.2) :=
    Real.continuous_exp.measurable.comp ((hAad v).mono (filt_le v) le_rfl).neg |>.comp measurable_snd
  have hset : MeasurableSet {x : ℝ × Samp U N | (v : ℝ≥0∞) < ζ x.2} :=
    measurableSet_lt measurable_const (measurable_stopTime' hS.stop |>.comp measurable_snd)
  unfold trkH2c_cellK trkH2c_clamp
  apply Measurable.ite hset
  · exact hexp.mul hgm
  · exact measurable_const

/-- Cell existence: a point of `(a 0, a n]` lies in some cell `(a j, a (j+1)]`, `j < n`. -/
theorem trkH2c_exists_cell (a : ℕ → ℝ) : ∀ (n : ℕ) (q : ℝ), a 0 < q → q ≤ a n →
    ∃ j < n, a j < q ∧ q ≤ a (j + 1)
  | 0, q, h0, h1 => absurd h1 (not_le.2 h0)
  | n + 1, q, h0, h1 => by
    by_cases h : q ≤ a n
    · obtain ⟨j, hj, hj'⟩ := trkH2c_exists_cell a n q h0 h
      exact ⟨j, by omega, hj'⟩
    · exact ⟨n, Nat.lt_succ_self n, not_le.1 h, h1⟩

/-- Uniform bound of the generator cell integrand at times `q.toNNReal ≤ t`. -/
theorem trkH2c_abs_cellG_le {k : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U}
    {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M)
    {ψ : (Fin k → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K)
    {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ} (hCc : 0 ≤ Cc) (hcb : ∀ u p, |c u p| ≤ Cc)
    {A : ℝ≥0 → Samp U N → ℝ}
    (hAdef : ∀ p (t : ℝ≥0), A t p = ∫ u in (0 : ℝ)..(t : ℝ), if live (ζ p) u then c u.toNNReal p
      else 0)
    {t : ℝ≥0} (q : ℝ) (hq : q.toNNReal ≤ t) (p : Samp U N) :
    |trkH2c_cellG σ ψ ζ Z b c A q p| ≤
      Real.exp (Cc * t) * (k * K * (M + C + 3 * |σ|) + Cc * K) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
  have hM := hS.M_nonneg
  have hC := hS.C_nonneg
  have hB : 0 ≤ (k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K := by positivity
  have hE : Real.exp (-A q.toNNReal p) ≤ Real.exp (Cc * t) := by
    apply Real.exp_le_exp.2
    have h1 := abs_le.1 (trkH2c_abs_A_le hcb hAdef q.toNNReal p)
    have h2 : Cc * (q.toNNReal : ℝ) ≤ Cc * t := mul_le_mul_of_nonneg_left (by exact_mod_cast hq) hCc
    linarith [h1.1]
  unfold trkH2c_cellG
  split_ifs with hl
  · rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    have hg := abs_genK_le hψ σ (Z q.toNNReal p) (b q.toNNReal p)
      (fun i => hS.v_bdd p q.toNNReal i hl) (fun i => hS.b_bdd p q.toNNReal i hl)
    have hc0 : |c q.toNNReal p * ψ (Z q.toNNReal p)| ≤ Cc * K := by
      rw [abs_mul]
      exact mul_le_mul (hcb _ _) (hψ.bound0 _) (abs_nonneg _) hCc
    have hsum : |genK σ ψ (Z q.toNNReal p) (b q.toNNReal p) - c q.toNNReal p * ψ (Z q.toNNReal p)|
        ≤ (k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K :=
      (abs_sub _ _).trans (add_le_add hg hc0)
    exact mul_le_mul hE hsum (abs_nonneg _) (Real.exp_pos _).le
  · simp only [abs_zero]
    exact mul_nonneg (Real.exp_pos _).le hB

/-- Uniform bound of the derivative cell integrand when the gate is open at `v ≤ t`. -/
theorem trkH2c_abs_cellK_le {k : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U}
    {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M)
    {Cc : ℝ} (hCc : 0 ≤ Cc) {c : ℝ≥0 → Samp U N → ℝ} (hcb : ∀ u p, |c u p| ≤ Cc)
    {A : ℝ≥0 → Samp U N → ℝ}
    (hAdef : ∀ p (t : ℝ≥0), A t p = ∫ u in (0 : ℝ)..(t : ℝ), if live (ζ p) u then c u.toNNReal p
      else 0)
    {t : ℝ≥0} {Ψ' : ℝ≥0 → (Fin k → Phase) → ℝ} {L : ℝ}
    (hΨL : ∀ u : ℝ≥0, u ≤ t → ∀ z : Fin k → Phase, (∀ i, ‖(z i).2‖ ≤ M) → |Ψ' u z| ≤ L)
    {v : ℝ≥0} (hv : v ≤ t) (q : ℝ) (p : Samp U N) :
    |trkH2c_cellK t Ψ' ζ Z A v q p| ≤ Real.exp (Cc * t) * |L| := by
  unfold trkH2c_cellK
  split_ifs with hl
  · rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    have hE : Real.exp (-A v p) ≤ Real.exp (Cc * t) := by
      apply Real.exp_le_exp.2
      have h1 := abs_le.1 (trkH2c_abs_A_le hcb hAdef v p)
      have h2 : Cc * (v : ℝ) ≤ Cc * t := mul_le_mul_of_nonneg_left (by exact_mod_cast hv) hCc
      linarith [h1.1]
    have hΨ := hΨL (trkH2c_clamp t q) (min_le_right _ _) (Z v p)
      (fun i => hS.v_bdd p v i hl)
    exact mul_le_mul hE (hΨ.trans (le_abs_self L)) (abs_nonneg _) (Real.exp_pos _).le
  · simp only [abs_zero]
    exact mul_nonneg (Real.exp_pos _).le (abs_nonneg L)

end VPFPChaos.Tracking.H2.Close
