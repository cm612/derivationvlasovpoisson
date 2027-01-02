module

public import VPFPChaos.Tracking.H2.Close.DynTimeTele

/-!
# H2 closing, step A5: pointwise limits along the mesh

Lipschitz continuity of the test in time (on velocity-bounded configurations), the pointwise
limits of the cell integrands along shrinking cells, and the cell choice for a point `q ∈ (s, r]`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open VPFPChaos.Dynkin CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

variable {U : Type*} [MeasurableSpace U] {N : ℕ}

/-- Lipschitz continuity of the test in time for velocity-bounded configurations. -/
theorem trkH2c_Psi_lip {k : ℕ} {Ψ Ψ' : ℝ≥0 → (Fin k → Phase) → ℝ} {L M : ℝ} {t : ℝ≥0}
    (hΨL : ∀ u : ℝ≥0, u ≤ t → ∀ z : Fin k → Phase, (∀ i, ‖(z i).2‖ ≤ M) → |Ψ' u z| ≤ L)
    (hFTC : ∀ u v z, u ≤ v → v ≤ t → Ψ v z - Ψ u z = ∫ q in (u : ℝ)..(v : ℝ), Ψ' q.toNNReal z)
    {z : Fin k → Phase} (hz : ∀ i, ‖(z i).2‖ ≤ M) {u v : ℝ≥0} (hu : u ≤ t) (hv : v ≤ t) :
    |Ψ v z - Ψ u z| ≤ |L| * |(v : ℝ) - u| := by
  have key : ∀ x y : ℝ≥0, x ≤ y → y ≤ t → |Ψ y z - Ψ x z| ≤ |L| * |(y : ℝ) - x| := by
    intro x y hxy hyt
    rw [hFTC x y z hxy hyt]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (x : ℝ)) (b := (y : ℝ))
      (C := |L|) (f := fun q : ℝ => Ψ' q.toNNReal z) (fun q hq => by
        have hq' : q ≤ (y : ℝ) := by
          rw [Set.uIoc_of_le (NNReal.coe_le_coe.2 hxy)] at hq
          exact hq.2
        rw [Real.norm_eq_abs]
        have hle : q.toNNReal ≤ t := by
          rw [Real.toNNReal_le_iff_le_coe]
          exact hq'.trans (by exact_mod_cast hyt)
        exact (hΨL _ hle z hz).trans (le_abs_self L))
    rw [Real.norm_eq_abs] at h
    exact h
  rcases le_total u v with h | h
  · exact key u v h hv
  · calc |Ψ v z - Ψ u z| = |Ψ u z - Ψ v z| := abs_sub_comm _ _
      _ ≤ |L| * |(u : ℝ) - v| := key v u h hu
      _ = |L| * |(v : ℝ) - u| := by rw [abs_sub_comm]

/-- Pointwise limit of the generator cell integrand along test points converging to `q.toNNReal`. -/
theorem trkH2c_cellG_tendsto {k : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U}
    {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M)
    {Ψ Ψ' : ℝ≥0 → (Fin k → Phase) → ℝ} {K L : ℝ} {t : ℝ≥0}
    (hGK : ContinuousOn (fun p : ℝ≥0 × (Fin k → Phase) × (Fin k → Pos) =>
      genK σ (Ψ p.1) p.2.1 p.2.2) (Iic t ×ˢ univ ×ˢ univ))
    (hΨL : ∀ u : ℝ≥0, u ≤ t → ∀ z : Fin k → Phase, (∀ i, ‖(z i).2‖ ≤ M) → |Ψ' u z| ≤ L)
    (hFTC : ∀ u v z, u ≤ v → v ≤ t → Ψ v z - Ψ u z = ∫ q in (u : ℝ)..(v : ℝ), Ψ' q.toNNReal z)
    {c : ℝ≥0 → Samp U N → ℝ} {A : ℝ≥0 → Samp U N → ℝ} (p : Samp U N) {q : ℝ}
    (hlive : (q.toNNReal : ℝ≥0∞) < ζ p) (hqt : q.toNNReal ≤ t) {v : ℕ → ℝ≥0}
    (hvt : ∀ᶠ n in atTop, v n ≤ t) (hv : Tendsto v atTop (𝓝 q.toNNReal)) :
    Tendsto (fun n => trkH2c_cellG σ (Ψ (v n)) ζ Z b c A q p) atTop
      (𝓝 (trkH2c_cellG σ (Ψ q.toNNReal) ζ Z b c A q p)) := by
  have hlive' : live (ζ p) q := hlive
  unfold trkH2c_cellG
  simp only [if_pos hlive']
  have hz : ∀ i, ‖(Z q.toNNReal p i).2‖ ≤ M := fun i => hS.v_bdd p _ i hlive
  have hG : Tendsto (fun n => genK σ (Ψ (v n)) (Z q.toNNReal p) (b q.toNNReal p)) atTop
      (𝓝 (genK σ (Ψ q.toNNReal) (Z q.toNNReal p) (b q.toNNReal p))) := by
    let pt0 : ℝ≥0 × (Fin k → Phase) × (Fin k → Pos) :=
      (q.toNNReal, Z q.toNNReal p, b q.toNNReal p)
    have hpt0 : pt0 ∈ Iic t ×ˢ univ ×ˢ univ := ⟨mem_Iic.2 hqt, mem_univ _, mem_univ _⟩
    have hc := hGK pt0 hpt0
    let ptn : ℕ → ℝ≥0 × (Fin k → Phase) × (Fin k → Pos) :=
      fun n => (v n, Z q.toNNReal p, b q.toNNReal p)
    have hmap : Tendsto ptn atTop (𝓝[Iic t ×ˢ univ ×ˢ univ] pt0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, hvt.mono fun n hn => ⟨mem_Iic.2 hn, mem_univ _, mem_univ _⟩⟩
      exact Tendsto.prodMk_nhds hv tendsto_const_nhds
    have := hc.tendsto.comp hmap
    exact this
  have hΨt : Tendsto (fun n => Ψ (v n) (Z q.toNNReal p)) atTop
      (𝓝 (Ψ q.toNNReal (Z q.toNNReal p))) := by
    have hlip : ∀ᶠ n in atTop, |Ψ (v n) (Z q.toNNReal p) - Ψ q.toNNReal (Z q.toNNReal p)|
        ≤ |L| * |(v n : ℝ) - q.toNNReal| := hvt.mono fun n hn =>
      trkH2c_Psi_lip hΨL hFTC hz hqt hn
    have h0 : Tendsto (fun n => |(v n : ℝ) - q.toNNReal|) atTop (𝓝 0) := by
      have := ((NNReal.tendsto_coe.2 hv).sub_const (q.toNNReal : ℝ)).abs
      simpa using this
    have h1 : Tendsto (fun n => |L| * |(v n : ℝ) - q.toNNReal|) atTop (𝓝 0) := by
      simpa using h0.const_mul |L|
    have h2 := squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) hlip h1
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.norm_eq_abs] using h2
  exact (tendsto_const_nhds.mul
    (hG.sub (tendsto_const_nhds.mul hΨt)))

/-- Pointwise limit of the derivative cell integrand when the gate point converges from above. -/
theorem trkH2c_cellK_tendsto {k : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U}
    {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M)
    {t : ℝ≥0} {Ψ' : ℝ≥0 → (Fin k → Phase) → ℝ} (hΨ'c : ContinuousOn
      (fun p : ℝ≥0 × (Fin k → Phase) => Ψ' p.1 p.2) (Iic t ×ˢ univ))
    {Cc : ℝ} {c : ℝ≥0 → Samp U N → ℝ} (hcm : Measurable fun q : ℝ≥0 × Samp U N => c q.1 q.2)
    (hcb : ∀ u p, |c u p| ≤ Cc)
    {A : ℝ≥0 → Samp U N → ℝ}
    (hAdef : ∀ p (t : ℝ≥0), A t p = ∫ u in (0 : ℝ)..(t : ℝ), if live (ζ p) u then c u.toNNReal p
      else 0)
    (p : Samp U N) {q : ℝ} (hqt : q.toNNReal ≤ t) {v : ℕ → ℝ≥0}
    (hvq : ∀ᶠ n in atTop, q.toNNReal ≤ v n) (hv : Tendsto v atTop (𝓝 q.toNNReal)) :
    Tendsto (fun n => trkH2c_cellK t Ψ' ζ Z A (v n) q p) atTop
      (𝓝 (trkH2c_cellK t Ψ' ζ Z A q.toNNReal q p)) := by
  by_cases hl : (q.toNNReal : ℝ≥0∞) < ζ p
  · have hclamp : trkH2c_clamp t q = q.toNNReal := by
      unfold trkH2c_clamp
      exact min_eq_left (by exact hqt)
    have hRHS : trkH2c_cellK t Ψ' ζ Z A q.toNNReal q p
        = Real.exp (-A q.toNNReal p) * Ψ' (q.toNNReal) (Z q.toNNReal p) := by
      unfold trkH2c_cellK
      rw [if_pos hl, hclamp]
    rw [hRHS]
    have hvlt : ∀ᶠ n in atTop, ((v n : ℝ≥0) : ℝ≥0∞) < ζ p :=
      Tendsto.eventually_lt_const hl (ENNReal.tendsto_coe.2 hv)
    have hA : Tendsto (fun n => -A (v n) p) atTop (𝓝 (-A q.toNNReal p)) := by
      have hd : ∀ n, |A (v n) p - A q.toNNReal p| ≤ Cc * |(v n : ℝ) - q.toNNReal| :=
        fun n => trkH2c_A_lip hcm hcb hAdef p _ _
      have hCc : 0 ≤ Cc := (abs_nonneg _).trans (hcb 0 p)
      have h0 : Tendsto (fun n => |(v n : ℝ) - q.toNNReal|) atTop (𝓝 0) := by
        have := ((NNReal.tendsto_coe.2 hv).sub_const (q.toNNReal : ℝ)).abs
        simpa using this
      have h1 : Tendsto (fun n => Cc * |(v n : ℝ) - q.toNNReal|) atTop (𝓝 0) := by
        simpa using h0.const_mul Cc
      have h2 := squeeze_zero (fun n => abs_nonneg _) hd h1
      have h3 : Tendsto (fun n => A (v n) p) atTop (𝓝 (A q.toNNReal p)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        simpa [Real.norm_eq_abs] using h2
      exact h3.neg
    have hE : Tendsto (fun n => Real.exp (-A (v n) p)) atTop
        (𝓝 (Real.exp (-A q.toNNReal p))) :=
      (Real.continuous_exp.tendsto _).comp hA
    have hZ : Tendsto (fun n => Z (v n) p) atTop (𝓝 (Z q.toNNReal p)) :=
      ((hS.cont p).tendsto _).comp hv
    have hΨ : Tendsto (fun n => Ψ' q.toNNReal (Z (v n) p)) atTop
        (𝓝 (Ψ' q.toNNReal (Z q.toNNReal p))) := by
      have hmap : Tendsto (fun n => (q.toNNReal, Z (v n) p)) atTop
          (𝓝[Iic t ×ˢ univ] (q.toNNReal, Z q.toNNReal p)) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨tendsto_const_nhds.prodMk_nhds hZ,
          Eventually.of_forall fun n => ⟨mem_Iic.2 hqt, mem_univ _⟩⟩
      have hc := hΨ'c (q.toNNReal, Z q.toNNReal p) ⟨mem_Iic.2 hqt, mem_univ _⟩
      exact hc.tendsto.comp hmap
    have hlim := hE.mul hΨ
    refine Tendsto.congr' ?_ hlim
    filter_upwards [hvlt] with n hn
    unfold trkH2c_cellK
    rw [if_pos hn, hclamp]
  · have hz : ∀ᶠ n in atTop, trkH2c_cellK t Ψ' ζ Z A (v n) q p = 0 := by
      filter_upwards [hvq] with n hn
      unfold trkH2c_cellK
      rw [if_neg]
      intro hn'
      have h1 : ζ p ≤ ((v n : ℝ≥0) : ℝ≥0∞) :=
        le_trans (not_lt.1 hl) (ENNReal.coe_le_coe.2 hn)
      exact absurd hn' (not_lt.2 h1)
    have h0 : trkH2c_cellK t Ψ' ζ Z A q.toNNReal q p = 0 := by
      unfold trkH2c_cellK
      rw [if_neg hl]
    rw [h0]
    exact tendsto_const_nhds.congr' (hz.mono fun n hn => hn.symm)

/-- The spacing of consecutive mesh points. -/
theorem trkH2c_pt_sub (s r : ℝ≥0) (hsr : s ≤ r) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    trkH2c_pt s r n (m + 1) - trkH2c_pt s r n m = ((r : ℝ) - s) / n := by
  unfold trkH2c_pt
  rw [mesh_step s r hn hsr m]
  push_cast [NNReal.coe_add, NNReal.coe_div, NNReal.coe_sub hsr, NNReal.coe_natCast]
  ring

/-- Every point of `(s, r]` lies in some cell of the mesh with `n ≥ 1` cells. -/
theorem trkH2c_cell_choose (s r : ℝ≥0) (hsr : s ≤ r) (q : ℝ) (hq : (s : ℝ) < q) (hqr : q ≤ r)
    (n : ℕ) : ∃ j : ℕ, 0 < n → j < n ∧ trkH2c_pt s r n j < q ∧ q ≤ trkH2c_pt s r n (j + 1) := by
  by_cases hn : 0 < n
  · obtain ⟨j, hj, h1, h2⟩ := trkH2c_exists_cell (trkH2c_pt s r n) n q
      (by rw [trkH2c_pt_zero]; exact hq) (by rw [trkH2c_pt_last s r hn hsr]; exact hqr)
    exact ⟨j, fun _ => ⟨hj, h1, h2⟩⟩
  · exact ⟨0, fun h => absurd h hn⟩

/-- A sum of indicator cells is bounded by `B` when each cell integrand is. -/
theorem trkH2c_sum_ind_bound (a : ℕ → ℝ) (ha : Monotone a) (g : ℕ → ℝ → Samp U N → ℝ) (n : ℕ)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ m < n, ∀ q p, q ∈ Ioc (a m) (a (m + 1)) → |g m q p| ≤ B)
    (q : ℝ) (p : Samp U N) :
    |∑ m ∈ Finset.range n, (if q ∈ Ioc (a m) (a (m + 1)) then g m q p else 0)| ≤ B := by
  by_cases h : ∃ j < n, q ∈ Ioc (a j) (a (j + 1))
  · obtain ⟨j, hj, hq⟩ := h
    rw [trkH2c_sum_ind a ha g n j hj q p hq.1 hq.2]
    exact hB j hj q p hq
  · rw [Finset.sum_eq_zero]
    · simpa using hB0
    · intro m hm
      rw [if_neg]
      exact fun hmem => h ⟨m, Finset.mem_range.1 hm, hmem⟩

end VPFPChaos.Tracking.H2.Close
