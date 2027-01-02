module

public import VPFPChaos.Tracking.H2.Close.DynTimeLim

/-!
# H2 closing, step A6: measurability, bounds and pointwise limits of the mesh step functions

Joint measurability and uniform bounds of `trkH2c_Hn`, `trkH2c_Kn` on `[s, r]`, the monotonicity of
the mesh, cell integrability, and the pointwise convergence `Hn n q → H∞ q`, `Kn n q → K∞ q` for
`q ∈ (s, r]`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open VPFPChaos.Dynkin CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

variable {U : Type*} [MeasurableSpace U] {N : ℕ}

/-- The mesh is monotone in the index. -/
theorem trkH2c_mesh_mono (s r : ℝ≥0) {n : ℕ} (hn : 0 < n) (hsr : s ≤ r) :
    Monotone (mesh s r n) :=
  monotone_nat_of_le_succ fun m => by
    rw [mesh_step s r hn hsr m]
    exact le_self_add

/-- Integrability of a cell integral of a jointly measurable integrand with a uniform bound on the
cell. -/
theorem trkH2c_integrable_cellint (μ : Measure (Samp U N)) [IsFiniteMeasure μ] {F : ℝ → Samp U N → ℝ}
    (hF : Measurable fun x : ℝ × Samp U N => F x.1 x.2) {x y : ℝ} (hxy : x ≤ y) {B : ℝ}
    (hB : ∀ q p, q ∈ Ioc x y → |F q p| ≤ B) :
    Integrable (fun p => ∫ q in x..y, F q p) μ := by
  refine integrable_of_abs_le (measurable_intervalIntegral_path hF hxy) (c := B * |y - x|)
    fun p => ?_
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y) (C := B)
    (f := fun q => F q p) (fun q hq => by
      rw [Set.uIoc_of_le hxy] at hq
      rw [Real.norm_eq_abs]
      exact hB q p hq)
  rw [Real.norm_eq_abs] at h
  exact h

/-- Joint measurability of the step function `Hn`. -/
theorem trkH2c_meas_Hn {k : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M)
    {K : ℝ} {Ψ : ℝ≥0 → (Fin k → Phase) → ℝ} {c : ℝ≥0 → Samp U N → ℝ}
    (hcm : Measurable fun q : ℝ≥0 × Samp U N => c q.1 q.2)
    {A : ℝ≥0 → Samp U N → ℝ} (hA : Measurable fun x : ℝ × Samp U N => A x.1.toNNReal x.2)
    (s r : ℝ≥0) (n : ℕ) (hΨm : ∀ m < n, IsC3b (Ψ (mesh s r n m)) K) :
    Measurable fun x : ℝ × Samp U N => trkH2c_Hn σ Ψ ζ Z b c A s r n x.1 x.2 := by
  unfold trkH2c_Hn
  apply Finset.measurable_sum
  intro m hm
  apply Measurable.ite (measurableSet_Ioc.preimage measurable_fst)
    (trkH2c_meas_cellG hS (hΨm m (Finset.mem_range.1 hm)) hcm hA) measurable_const

/-- Joint measurability of the step function `Kn`. -/
theorem trkH2c_meas_Kn {k : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M)
    {t : ℝ≥0} {Ψ' : ℝ≥0 → (Fin k → Phase) → ℝ}
    (hΨ'c : ContinuousOn (fun p : ℝ≥0 × (Fin k → Phase) => Ψ' p.1 p.2) (Iic t ×ˢ univ))
    {A : ℝ≥0 → Samp U N → ℝ} (hAad : ∀ t, Measurable[filt (U := U) (N := N) t] (A t))
    (s r : ℝ≥0) (n : ℕ) :
    Measurable fun x : ℝ × Samp U N => trkH2c_Kn t Ψ' ζ Z A s r n x.1 x.2 := by
  unfold trkH2c_Kn
  apply Finset.measurable_sum
  intro m _
  apply Measurable.ite (measurableSet_Ioc.preimage measurable_fst)
    (trkH2c_meas_cellK hS hΨ'c hAad (mesh s r n (m + 1))) measurable_const

/-- Uniform bound of the step function `Hn` (the cells lie in `[0, t]`). -/
theorem trkH2c_Hn_bound {k : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M)
    {Ψ : ℝ≥0 → (Fin k → Phase) → ℝ} {K : ℝ} {t : ℝ≥0}
    (hΨK : ∀ u, u ≤ t → IsC3b (Ψ u) K)
    {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ} (hCc : 0 ≤ Cc) (hcb : ∀ u p, |c u p| ≤ Cc)
    {A : ℝ≥0 → Samp U N → ℝ}
    (hAdef : ∀ p (t : ℝ≥0), A t p = ∫ u in (0 : ℝ)..(t : ℝ), if live (ζ p) u then c u.toNNReal p
      else 0)
    (s r : ℝ≥0) (n : ℕ) (hn : 0 < n) (hsr : s ≤ r) (hmt : ∀ m < n, mesh s r n (m + 1) ≤ t)
    (q : ℝ) (p : Samp U N) :
    |trkH2c_Hn σ Ψ ζ Z b c A s r n q p|
      ≤ Real.exp (Cc * t) * ((k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans ((hΨK 0 zero_le).bound0 0)
  have hB0 : 0 ≤ Real.exp (Cc * t) * ((k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K) :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hK)
        (add_nonneg (add_nonneg hS.M_nonneg hS.C_nonneg) (mul_nonneg (by norm_num) (abs_nonneg _))))
      (mul_nonneg hCc hK))
  unfold trkH2c_Hn
  refine trkH2c_sum_ind_bound (trkH2c_pt s r n) (trkH2c_pt_mono s r hn hsr)
    (fun m q p => trkH2c_cellG σ (Ψ (mesh s r n m)) ζ Z b c A q p) n hB0 ?_ q p
  intro m hm q p hq
  have hmt' : ((mesh s r n (m + 1) : ℝ≥0) : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.2 (hmt m hm)
  have hqt : q.toNNReal ≤ t := by
    rw [Real.toNNReal_le_iff_le_coe]
    exact hq.2.trans hmt'
  have hmt0 : mesh s r n m ≤ t := (trkH2c_mesh_mono s r hn hsr (Nat.le_succ m)).trans (hmt m hm)
  exact trkH2c_abs_cellG_le hS (hΨK _ hmt0) hCc hcb hAdef q hqt p

/-- Uniform bound of the step function `Kn`. -/
theorem trkH2c_Kn_bound {k : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M)
    {t : ℝ≥0} {Ψ' : ℝ≥0 → (Fin k → Phase) → ℝ} {L : ℝ}
    (hΨL : ∀ u : ℝ≥0, u ≤ t → ∀ z : Fin k → Phase, (∀ i, ‖(z i).2‖ ≤ M) → |Ψ' u z| ≤ L)
    {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ} (hCc : 0 ≤ Cc) (hcb : ∀ u p, |c u p| ≤ Cc)
    {A : ℝ≥0 → Samp U N → ℝ}
    (hAdef : ∀ p (t : ℝ≥0), A t p = ∫ u in (0 : ℝ)..(t : ℝ), if live (ζ p) u then c u.toNNReal p
      else 0)
    (s r : ℝ≥0) (n : ℕ) (hn : 0 < n) (hsr : s ≤ r) (hmt : ∀ m < n, mesh s r n (m + 1) ≤ t)
    (q : ℝ) (p : Samp U N) :
    |trkH2c_Kn t Ψ' ζ Z A s r n q p| ≤ Real.exp (Cc * t) * |L| := by
  unfold trkH2c_Kn
  refine trkH2c_sum_ind_bound (trkH2c_pt s r n) (trkH2c_pt_mono s r hn hsr) _ n
    (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) ?_ q p
  intro m hm q p _
  exact trkH2c_abs_cellK_le hS hCc hcb hAdef hΨL (hmt m hm) q p

/-- Pointwise limit of `Hn` on `(s, r]`: the cell of `q` shrinks to `q`. -/
theorem trkH2c_Hn_tendsto {k : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M)
    {Ψ Ψ' : ℝ≥0 → (Fin k → Phase) → ℝ} {K L : ℝ} {t : ℝ≥0}
    (hGK : ContinuousOn (fun p : ℝ≥0 × (Fin k → Phase) × (Fin k → Pos) =>
      genK σ (Ψ p.1) p.2.1 p.2.2) (Iic t ×ˢ univ ×ˢ univ))
    (hΨL : ∀ u : ℝ≥0, u ≤ t → ∀ z : Fin k → Phase, (∀ i, ‖(z i).2‖ ≤ M) → |Ψ' u z| ≤ L)
    (hFTC : ∀ u v z, u ≤ v → v ≤ t → Ψ v z - Ψ u z = ∫ q in (u : ℝ)..(v : ℝ), Ψ' q.toNNReal z)
    {c : ℝ≥0 → Samp U N → ℝ} {A : ℝ≥0 → Samp U N → ℝ} (p : Samp U N)
    {s r : ℝ≥0} (hsr : s ≤ r) (hrt : r ≤ t) {q : ℝ} (hq : q ∈ Ioc (s : ℝ) (r : ℝ)) :
    Tendsto (fun n => trkH2c_Hn σ Ψ ζ Z b c A s r n q p) atTop
      (𝓝 (trkH2c_cellG σ (Ψ q.toNNReal) ζ Z b c A q p)) := by
  have hq0 : (0 : ℝ) ≤ q := (NNReal.coe_nonneg s).trans hq.1.le
  have hqt : q.toNNReal ≤ t := by
    rw [Real.toNNReal_le_iff_le_coe]
    exact hq.2.trans (by exact_mod_cast hrt)
  choose jf hjf using fun n => trkH2c_cell_choose s r hsr q hq.1 hq.2 n
  have hev : ∀ᶠ n in atTop, 0 < n := eventually_gt_atTop 0
  have hHeq : ∀ᶠ n in atTop, trkH2c_cellG σ (Ψ (mesh s r n (jf n))) ζ Z b c A q p
      = trkH2c_Hn σ Ψ ζ Z b c A s r n q p := by
    filter_upwards [hev] with n hn
    obtain ⟨hj, h1, h2⟩ := hjf n hn
    unfold trkH2c_Hn
    exact (trkH2c_sum_ind (trkH2c_pt s r n) (trkH2c_pt_mono s r hn hsr)
      (fun m q p => trkH2c_cellG σ (Ψ (mesh s r n m)) ζ Z b c A q p) n (jf n) hj q p h1 h2).symm
  -- the real positions of the chosen left endpoints converge to `q`
  have hreal : Tendsto (fun n => trkH2c_pt s r n (jf n)) atTop (𝓝 q) := by
    have hlow : Tendsto (fun n : ℕ => (q : ℝ) - ((r : ℝ) - s) / n) atTop (𝓝 q) := by
      simpa using (tendsto_const_nhds (x := (q : ℝ))).sub
        (tendsto_const_div_atTop_nhds_zero_nat ((r : ℝ) - s))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hev] with n hn
      obtain ⟨_, _, h2⟩ := hjf n hn
      have hstep := trkH2c_pt_sub s r hsr hn (jf n)
      show q - ((r : ℝ) - s) / n ≤ trkH2c_pt s r n (jf n)
      linarith
    · filter_upwards [hev] with n hn
      obtain ⟨_, h1, _⟩ := hjf n hn
      exact h1.le
  have hvq : Tendsto (fun n => mesh s r n (jf n)) atTop (𝓝 q.toNNReal) := by
    rw [← NNReal.tendsto_coe, Real.coe_toNNReal q hq0]
    exact hreal
  have hvt : ∀ᶠ n in atTop, mesh s r n (jf n) ≤ t := by
    filter_upwards [hev] with n hn
    obtain ⟨hj, _, _⟩ := hjf n hn
    exact ((trkH2c_mesh_mono s r hn hsr hj.le).trans_eq (mesh_last s r hn hsr)).trans hrt
  by_cases hl : (q.toNNReal : ℝ≥0∞) < ζ p
  · exact (trkH2c_cellG_tendsto (K := K) hS hGK hΨL hFTC p hl hqt hvt hvq).congr' hHeq
  · have hnl : ¬ live (ζ p) q := hl
    have h0 : trkH2c_cellG σ (Ψ q.toNNReal) ζ Z b c A q p = 0 := by
      unfold trkH2c_cellG
      rw [if_neg hnl]
    have hz : ∀ᶠ n in atTop, trkH2c_cellG σ (Ψ (mesh s r n (jf n))) ζ Z b c A q p = 0 := by
      refine Eventually.of_forall fun n => ?_
      unfold trkH2c_cellG
      rw [if_neg hnl]
    have hz2 : ∀ᶠ n in atTop, (0 : ℝ) = trkH2c_Hn σ Ψ ζ Z b c A s r n q p := by
      filter_upwards [hz, hHeq] with n h1 h2
      rw [← h2, h1]
    rw [h0]
    exact tendsto_const_nhds.congr' hz2

/-- Pointwise limit of `Kn` on `(s, r]`: the right endpoint of the cell of `q` shrinks to `q`. -/
theorem trkH2c_Kn_tendsto {k : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M)
    {t : ℝ≥0} {Ψ' : ℝ≥0 → (Fin k → Phase) → ℝ}
    (hΨ'c : ContinuousOn (fun p : ℝ≥0 × (Fin k → Phase) => Ψ' p.1 p.2) (Iic t ×ˢ univ))
    {c : ℝ≥0 → Samp U N → ℝ} (hcm : Measurable fun q : ℝ≥0 × Samp U N => c q.1 q.2)
    {Cc : ℝ} (hcb : ∀ u p, |c u p| ≤ Cc)
    {A : ℝ≥0 → Samp U N → ℝ}
    (hAdef : ∀ p (t : ℝ≥0), A t p = ∫ u in (0 : ℝ)..(t : ℝ), if live (ζ p) u then c u.toNNReal p
      else 0)
    (p : Samp U N) {s r : ℝ≥0} (hsr : s ≤ r) (hrt : r ≤ t) {q : ℝ} (hq : q ∈ Ioc (s : ℝ) (r : ℝ)) :
    Tendsto (fun n => trkH2c_Kn t Ψ' ζ Z A s r n q p) atTop
      (𝓝 (trkH2c_cellK t Ψ' ζ Z A q.toNNReal q p)) := by
  have hq0 : (0 : ℝ) ≤ q := (NNReal.coe_nonneg s).trans hq.1.le
  have hqt : q.toNNReal ≤ t := by
    rw [Real.toNNReal_le_iff_le_coe]
    exact hq.2.trans (by exact_mod_cast hrt)
  choose jf hjf using fun n => trkH2c_cell_choose s r hsr q hq.1 hq.2 n
  have hev : ∀ᶠ n in atTop, 0 < n := eventually_gt_atTop 0
  have hKeq : ∀ᶠ n in atTop, trkH2c_cellK t Ψ' ζ Z A (mesh s r n (jf n + 1)) q p
      = trkH2c_Kn t Ψ' ζ Z A s r n q p := by
    filter_upwards [hev] with n hn
    obtain ⟨hj, h1, h2⟩ := hjf n hn
    unfold trkH2c_Kn
    exact (trkH2c_sum_ind (trkH2c_pt s r n) (trkH2c_pt_mono s r hn hsr)
      (fun m q p => trkH2c_cellK t Ψ' ζ Z A (mesh s r n (m + 1)) q p) n (jf n) hj q p h1 h2).symm
  have hreal : Tendsto (fun n => trkH2c_pt s r n (jf n + 1)) atTop (𝓝 q) := by
    have hup : Tendsto (fun n : ℕ => (q : ℝ) + ((r : ℝ) - s) / n) atTop (𝓝 q) := by
      simpa using (tendsto_const_nhds (x := (q : ℝ))).add
        (tendsto_const_div_atTop_nhds_zero_nat ((r : ℝ) - s))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hev] with n hn
      obtain ⟨_, _, h2⟩ := hjf n hn
      exact h2
    · filter_upwards [hev] with n hn
      obtain ⟨_, h1, _⟩ := hjf n hn
      have hstep := trkH2c_pt_sub s r hsr hn (jf n)
      show trkH2c_pt s r n (jf n + 1) ≤ q + ((r : ℝ) - s) / n
      linarith
  have hvq : Tendsto (fun n => mesh s r n (jf n + 1)) atTop (𝓝 q.toNNReal) := by
    rw [← NNReal.tendsto_coe, Real.coe_toNNReal q hq0]
    exact hreal
  have hvle : ∀ᶠ n in atTop, q.toNNReal ≤ mesh s r n (jf n + 1) := by
    filter_upwards [hev] with n hn
    obtain ⟨_, _, h2⟩ := hjf n hn
    rw [Real.toNNReal_le_iff_le_coe]
    exact h2
  exact (trkH2c_cellK_tendsto hS hΨ'c hcm hcb hAdef p hqt hvle hvq).congr' hKeq

end VPFPChaos.Tracking.H2.Close
