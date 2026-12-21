module

public import CoulombCutoff.Long.S4Pair.ShortAverageDeterministic
public import CoulombCutoff.Long.S4Pair.CapAux

/-! # Time integration and power counting for the rev3 short-time average -/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

/-- An upper bound by measurable pair envelopes can be summed in a lower integral,
even when the cost itself is only given as an arbitrary function. -/
theorem shortAvg_lintegral_le_sum {ι : Type*} (F : Finset ι)
    {μ : Measure ℝ} {S : Set ℝ} (hS : MeasurableSet S) {cost : ℝ → ℝ≥0∞}
    (b : ι → ℝ → ℝ≥0∞) (hb : ∀ i ∈ F, Measurable (b i))
    (hdom : ∀ t ∈ S, cost t ≤ ∑ i ∈ F, b i t) :
    (∫⁻ t in S, cost t ∂μ) ≤ ∑ i ∈ F, ∫⁻ t in S, b i t ∂μ := by
  refine (setLIntegral_mono' hS hdom).trans_eq ?_
  simpa only [Finset.sum_apply] using (lintegral_finsetSum (μ := μ.restrict S) F hb)

/-- A finite time-block cover may have overlapping endpoints. Its costs still add as
upper bounds for the lower integral on the original interval. -/
theorem shortAvg_lintegral_le_blocks {ι : Type*} (F : Finset ι) {μ : Measure ℝ}
    (I : ι → Set ℝ) (S : Set ℝ) (hS : S ⊆ ⋃ j ∈ F, I j) (cost : ℝ → ℝ≥0∞) :
    (∫⁻ t in S, cost t ∂μ) ≤ ∑ j ∈ F, ∫⁻ t in I j, cost t ∂μ := by
  classical
  refine (lintegral_mono' (Measure.restrict_mono hS le_rfl) le_rfl).trans ?_
  clear hS S
  induction F using Finset.induction_on with
  | empty => simp
  | insert j F hj ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hj]
    exact (lintegral_union_le cost _ _).trans (add_le_add_right ih _)

/-- A uniform polynomial cost on a short exceptional set is controlled without
requiring measurability of the cost. -/
theorem shortAvg_bad_time_cost {μ : Measure ℝ} (bad : Set ℝ)
    (cost : ℝ → ℝ≥0∞) {C ε : ℝ≥0∞} (hm : MeasurableSet bad) (hbad : μ bad ≤ ε)
    (hc : ∀ t ∈ bad, cost t ≤ C) :
    (∫⁻ t in bad, cost t ∂μ) ≤ C * ε := by
  calc _ ≤ (∫⁻ _ in bad, C ∂μ) := setLIntegral_mono' hm hc
    _ = _ := setLIntegral_const _ _
    _ ≤ _ := mul_le_mul' le_rfl hbad

/-- A reference-shell visit is charged to its larger actual time tube. The translate
`t + s` is the integration variable of the outer/inner window estimate. -/
theorem shortAvg_visitTime_le_window {c : AvgCtx} {E : Set ℝ} (hE : MeasurableSet E)
    {t t₀ r m : ℝ} (z z' : Phase)
    (hvisit : ∀ s ∈ Set.Ioc (0 : ℝ) m, ‖c.relPos t₀ s z z'‖ ≤ r → t + s ∈ E) :
    ENNReal.ofReal (visitTimeR c r m t₀ z z') ≤
      ∫⁻ s in Set.Icc (0 : ℝ) m, E.indicator (fun _ => (1 : ℝ≥0∞)) (t + s) := by
  let S := {s : ℝ | ‖c.relPos t₀ s z z'‖ ≤ r} ∩ Set.Ioc 0 m
  let H := (fun s : ℝ => t + s) ⁻¹' E
  have hH : MeasurableSet H := hE.preimage (measurable_const.add measurable_id)
  have heq : (fun s : ℝ => E.indicator (fun _ => (1 : ℝ≥0∞)) (t+s)) =
      H.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext s
    by_cases hs : t+s ∈ E
    · simp [H, Set.indicator_of_mem, hs]
    · simp [H, Set.indicator_of_notMem, hs]
  rw [heq, setLIntegral_indicator hH, setLIntegral_const, one_mul]
  change ENNReal.ofReal (volume S).toReal ≤ _
  refine ENNReal.ofReal_toReal_le.trans (measure_mono ?_)
  exact fun s hs => ⟨hvisit s hs.2 hs.1, ⟨hs.2.1.le, hs.2.2⟩⟩

/-- Turn domination by an enlarged actual time tube into an integrated bound for a
contributing pair. No measurability of the pair cost is required for the lower integral. -/
theorem shortAvg_integrated_shell_dom {X V : ℝ → Pos} (u : Pos)
    {a b J Cv r N m M A : ℝ} (hJ : 0 ≤ J) (hCv : 0 < Cv) (hr : 0 < r)
    (hN : 0 < N) (hm : 0 < m) (hm1 : m ≤ 1) (hu : 0 < ‖u‖) (hM : 0 ≤ M)
    (hMU : m*M ≤ ‖u‖) (hMR : m^2*M ≤ r) (hA : 0 ≤ A)
    (hX : ∀ s, HasDerivAt X (V s) s) (hv : ∀ s ∈ Set.Icc 0 J, ‖V s-u‖ ≤ ‖u‖/2)
    (cost : ℝ → ℝ≥0∞) :
    let E := {s : ℝ | s ∈ Set.Icc 0 J ∧ ‖X s‖ ≤ Cv*r}
    let K := ‖u‖/(N*m*r^2) + M/(N*r^2) + m*M/N*(1/r^2 + ‖u‖/r^3)
    (∀ t ∈ Set.Icc a b, cost t ≤ ENNReal.ofReal A * ENNReal.ofReal K *
      (∫⁻ s in Set.Icc 0 m, E.indicator (fun _ => (1 : ℝ≥0∞)) (t+s))) →
    (∫⁻ t in Set.Icc a b, cost t) ≤ ENNReal.ofReal (A * (32*Cv/(N*r))) := by
  intro E K hdom
  calc (∫⁻ t in Set.Icc a b, cost t)
      ≤ (∫⁻ t in Set.Icc a b, ENNReal.ofReal A * ENNReal.ofReal K *
          (∫⁻ s in Set.Icc 0 m, E.indicator (fun _ => (1 : ℝ≥0∞)) (t+s))) :=
        setLIntegral_mono' measurableSet_Icc hdom
    _ = ENNReal.ofReal A * (ENNReal.ofReal K * (∫⁻ t in Set.Icc a b, ∫⁻ s in Set.Icc 0 m,
            E.indicator (fun _ => (1 : ℝ≥0∞)) (t+s))) := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), mul_assoc]
    _ ≤ ENNReal.ofReal (A * (32*Cv/(N*r))) := by
          rw [ENNReal.ofReal_mul hA]
          exact mul_le_mul' le_rfl (shortAvg_shell_lintegral_le u hJ hCv hr hN hm hm1 hu hM
            hMU hMR hX hv)

/-- Weighting the two primitive derivatives and adding the averaged kernel gives
exactly the coefficient in the moving-window integral. The centring cost is separate. -/
theorem shortAvg_weighted_shell {N m r U M A C V b x v B e : ℝ}
    (hN : 0 < N) (hm : 0 < m) (hr : 0 < r)
    (hx : 0 ≤ x) (hv : 0 ≤ v) (hB0 : 0 ≤ B) (he0 : 0 ≤ e)
    (hb : b ≤ A * (U / (N*m*r^2)) * V + C*r/N)
    (hxb : x ≤ A * ((1/r^2 + U/r^3)/N) * V + C*m*r/N)
    (hvb : v ≤ A * ((1/r^2 + m*U/r^3)/N) * V + C*m*r/N)
    (hB : B ≤ m*M) (he : e ≤ M) :
    b + x*B + v*e ≤
      A * (U/(N*m*r^2) + M/(N*r^2) + m*M/N*(1/r^2 + U/r^3) +
        m*M*U/(N*r^3)) * V + C*r/N*(1 + m^2*M + m*M) := by
  have hmM : 0 ≤ m*M := hB0.trans hB
  have hM : 0 ≤ M := he0.trans he
  calc b + x*B + v*e ≤
      (A * (U / (N*m*r^2)) * V + C*r/N) +
        (A * ((1/r^2 + U/r^3)/N) * V + C*m*r/N)*(m*M) +
        (A * ((1/r^2 + m*U/r^3)/N) * V + C*m*r/N)*M :=
    add_le_add (add_le_add hb ((mul_le_mul_of_nonneg_left hB hx).trans
      (mul_le_mul_of_nonneg_right hxb hmM))) ((mul_le_mul_of_nonneg_left he hv).trans
        (mul_le_mul_of_nonneg_right hvb hM))
    _ = _ := by ring

/-- The extension lemma with only the pre-stop nonnegative-time assumption supplied
by the stated short-average theorem. -/
theorem shortAvgExtended_close_nonneg {N : ℕ} {ω : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → Config N → Config N} {φ : ℝ → ℝ → Phase → Phase}
    (hf : IsClassicalVPSolution ω f) (hφ : IsVlasovCharacteristic ω f φ)
    (hω : ω = 1 ∨ ω = -1) (ts : ℝ) (Z₀ : Config N) (i : Fin N)
    {s C δ : ℝ} (hC : 1 ≤ C) (hδ : 0 ≤ δ) (hs0 : 0 ≤ s) (hts0 : 0 ≤ ts)
    (hclose : ∀ t ∈ Set.Icc (0 : ℝ) ts, ‖Φ t Z₀ i - φ t 0 (Z₀ i)‖ ≤ δ)
    (hLip : ∀ z z', ‖φ s ts z - φ s ts z'‖ ≤ C * ‖z-z'‖) :
    ‖shortAvgExtended Φ φ ts Z₀ s i - φ s 0 (Z₀ i)‖ ≤ C * δ := by
  by_cases hs : s ≤ ts
  · rw [shortAvgExtended, ite_eq_left hs]
    exact (hclose s ⟨hs0,hs⟩).trans (le_mul_of_one_le_left hδ hC)
  · rw [shortAvgExtended, ite_eq_right hs, ← IsVlasovCharacteristic.comp hω hf hφ s ts 0 (Z₀ i)]
    exact (hLip _ _).trans (mul_le_mul_of_nonneg_left (hclose ts ⟨hts0,le_rfl⟩) (zero_le_one.trans hC))

/-- A visit and a relative speed bound control the phase distance at the beginning
of the block. The radius contribution is additive; no absolute velocities enter. -/
theorem shortAvg_phaseDist_at_block_start {X Y : ℝ → Phase} {a s R U : ℝ} (has : a ≤ s)
    (hX : ∀ t ∈ Set.Icc a s, HasDerivWithinAt (fun q => (X q).1) (X t).2 (Set.Icc a s) t)
    (hY : ∀ t ∈ Set.Icc a s, HasDerivWithinAt (fun q => (Y q).1) (Y t).2 (Set.Icc a s) t)
    (hV : ∀ t ∈ Set.Icc a s, ‖(X t).2 - (Y t).2‖ ≤ U) (hR : ‖(X s).1 - (Y s).1‖ ≤ R) :
    phaseDist (X a) (Y a) ≤ R + U * (s-a) + U := by
  have ha : a ∈ Set.Icc a s := ⟨le_rfl, has⟩
  have hs : s ∈ Set.Icc a s := ⟨has, le_rfl⟩
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => (X t).1 - (Y t).1) (f' := fun t => (X t).2 - (Y t).2)
    (fun t ht => (hX t ht).sub (hY t ht)) hV (convex_Icc a s) hs ha
  have Harr := norm_le_norm_add_norm_sub' ((X a).1 - (Y a).1) ((X s).1 - (Y s).1)
  unfold phaseDist
  rw [Real.norm_of_nonpos (sub_nonpos.mpr has)] at H
  linarith [hV a ha]

/-- The extra factor from counting distinct pairs over (L^{-13})-blocks
leaves a uniform power saving even at the extended cutoff endpoint. -/
theorem shortAvg_retained_block_scale {β κ : ℝ} (hβ : β ≤ 14 / 25)
    (hκ : κ < 1 / 100000) {N : ℕ} (hN : 1 ≤ N) :
    pLong β κ N / ((N : ℝ) * lScale N ^ (-(13 : ℝ)) * cutoffScale β N)
      ≤ lScale N ^ (-(1 / 4 : ℝ)) := by
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hL1 : 1 ≤ lScale N := by
    unfold lScale
    exact Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  have hL : 0 < lScale N := zero_lt_one.trans_le hL1
  have hNL : (N : ℝ) = lScale N ^ (42 : ℝ) := by
    unfold lScale
    rw [← Real.rpow_mul hn]
    norm_num
  have hεL : cutoffScale β N = lScale N ^ (-(42 * β)) := by
    unfold cutoffScale lScale
    rw [← Real.rpow_mul hn]
    congr 1
    ring
  have ha : aExp β κ ≤ 5.2082 := by
    unfold aExp aZero aStar yExp
    have hh : max ((42 + 4*(42*β-21))/11) ((29*(42*β-21)-21)/10) ≤ 5.208 :=
      max_le (by linarith) (by linarith)
    linarith
  have hden : (N : ℝ) * lScale N ^ (-(13 : ℝ)) * cutoffScale β N =
      lScale N ^ (29 - 42*β) := by
    rw [hεL]
    conv_lhs => arg 1; arg 1; rw [hNL]
    rw [← Real.rpow_add hL, ← Real.rpow_add hL]
    congr 1
    ring
  rw [hden]
  unfold pLong
  rw [← Real.rpow_sub hL]
  exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)

end CoulombCutoff
