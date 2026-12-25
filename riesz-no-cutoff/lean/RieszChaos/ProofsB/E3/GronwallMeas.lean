module

public import RieszChaos.ProofsB.E3.RowSup

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.SoftGrad

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- Grönwall for an interval-integrable nonnegative function satisfying a
backward integral inequality with constant forcing. -/
lemma volterra_gronwall_integrable {G : ℝ → ℝ} {A K a b : ℝ}
    (hab : a ≤ b) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hG0 : ∀ s ∈ Set.Icc a b, 0 ≤ G s)
    (hGint : IntervalIntegrable G volume a b)
    (hbound : ∀ s ∈ Set.Icc a b, G s ≤ A + K * ∫ u in s..b, G u)
    {s : ℝ} (hs : s ∈ Set.Icc a b) :
    G s ≤ A * (1 + K * (b - a) * Real.exp (K * (b - a))) := by
  let H : ℝ → ℝ := fun r => ∫ u in r..b, G u
  have hsub_rb : ∀ r ∈ Set.Icc a b, Set.uIcc r b ⊆ Set.uIcc a b := by
    intro r hr
    have hrle : r ≤ b := hr.2
    have h1 : Set.uIcc r b ⊆ Set.Icc a b := by
      rw [Set.uIcc_of_le hrle]
      exact Set.Icc_subset_Icc hr.1 le_rfl
    simpa [Set.uIcc_of_le hab] using h1
  have hHcont : ContinuousOn H (Set.Icc a b) := by
    have hprim : ContinuousOn (fun x : ℝ => ∫ t in b..x, G t) (Set.Icc a b) := by
      have h := intervalIntegral.continuousOn_primitive_interval'
        (μ := volume) (f := G) hGint (Set.right_mem_uIcc (a := a) (b := b))
      rwa [Set.uIcc_of_le hab] at h
    refine (hprim.neg).congr ?_
    intro r hr
    dsimp [H]
    rw [intervalIntegral.integral_symm]
  have hH_nonneg : ∀ r ∈ Set.Icc a b, 0 ≤ H r := by
    intro r hr
    dsimp [H]
    refine intervalIntegral.integral_nonneg hr.2 ?_
    intro u hu
    exact hG0 u ⟨le_trans hr.1 hu.1, hu.2⟩
  let g : ℝ → ℝ := fun v => H (b - v)
  have hgcont : ContinuousOn g (Set.Icc 0 (b - a)) := by
    refine hHcont.comp (continuous_const.sub continuous_id).continuousOn ?_
    intro v hv
    exact ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hg_nonneg : ∀ v ∈ Set.Icc 0 (b - a), 0 ≤ g v := by
    intro v hv
    exact hH_nonneg (b - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hg_bound : ∀ v ∈ Set.Icc 0 (b - a),
      g v ≤ A * (b - a) + K * ∫ w in 0..v, g w := by
    intro v hv
    set r : ℝ := b - v with hrdef
    have hr : r ∈ Set.Icc a b := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have hrb : r ≤ b := by linarith [hv.1]
    have hGint_rb : IntervalIntegrable G volume r b := hGint.mono_set (hsub_rb r hr)
    have hHcont_rb : ContinuousOn H (Set.Icc r b) := by
      refine hHcont.mono ?_
      intro x hx
      exact ⟨le_trans hr.1 hx.1, hx.2⟩
    have hHInt : IntervalIntegrable H volume r b := by
      have : ContinuousOn H (Set.uIcc r b) := by rwa [Set.uIcc_of_le hrb]
      exact this.intervalIntegrable
    have hKHint : IntervalIntegrable (fun u => A + K * H u) volume r b :=
      intervalIntegrable_const.add (hHInt.const_mul K)
    have hmono : H r ≤ ∫ u in r..b, (A + K * H u) := by
      refine intervalIntegral.integral_mono_on hrb hGint_rb hKHint ?_
      intro u hu
      have huI : u ∈ Set.Icc a b := ⟨le_trans hr.1 hu.1, hu.2⟩
      exact hbound u huI
    have hsplit : ∫ u in r..b, (A + K * H u) =
        A * (b - r) + K * ∫ u in r..b, H u := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hHInt.const_mul K),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp [smul_eq_mul]
      ring
    have hvar : ∫ u in r..b, H u = ∫ w in 0..v, g w := by
      have h1 : ∫ w in 0..v, H (b - w) = ∫ u in r..b, H u := by
        rw [intervalIntegral.integral_comp_sub_left (f := H) (a := 0) (b := v) (d := b)]
        rw [show b - v = r by rw [hrdef], sub_zero]
      rw [← h1]
    have hb_r : b - r = v := by rw [hrdef]; ring
    rw [hsplit, hb_r, hvar] at hmono
    have hAv : A * v ≤ A * (b - a) := by
      refine mul_le_mul_of_nonneg_left ?_ hA
      linarith [hv.2]
    have hgv : g v = H r := rfl
    rw [hgv]
    linarith
  have hgr := RieszChaos.ProofsB.hsvolterra_integral_gronwall_bound
    (g := g) (a := 0) (b := b - a) (A := A * (b - a)) (K := K)
    (sub_nonneg.mpr hab) hK hgcont hg_nonneg
    (by
      intro v hv
      have hv' : v ∈ Set.Icc 0 (b - a) := hv
      simpa [sub_zero] using hg_bound v hv')
  have hv_mem : b - s ∈ Set.Icc 0 (b - a) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hHbound : H s ≤ A * (b - a) * Real.exp (K * (b - a)) := by
    have hvv := hgr (b - s) hv_mem
    have hgs : g (b - s) = H s := by
      dsimp [g]
      congr 1
      ring
    rw [hgs] at hvv
    have hexp : K * (b - s - 0) ≤ K * (b - a) := by
      refine mul_le_mul_of_nonneg_left ?_ hK
      linarith [hs.1]
    have hexp_le : Real.exp (K * (b - s - 0)) ≤ Real.exp (K * (b - a)) :=
      Real.exp_le_exp.mpr hexp
    have hnonneg : 0 ≤ A * (b - a) := mul_nonneg hA (sub_nonneg.mpr hab)
    calc H s ≤ A * (b - a) * Real.exp (K * (b - s - 0)) := hvv
      _ ≤ A * (b - a) * Real.exp (K * (b - a)) :=
          mul_le_mul_of_nonneg_left hexp_le hnonneg
  have hs_bound := hbound s hs
  have hK_nonneg : 0 ≤ K := hK
  calc G s ≤ A + K * H s := hs_bound
    _ ≤ A + K * (A * (b - a) * Real.exp (K * (b - a))) := by
        gcongr
    _ = A * (1 + K * (b - a) * Real.exp (K * (b - a))) := by ring

end RieszChaos.ProofsB.SoftGrad
