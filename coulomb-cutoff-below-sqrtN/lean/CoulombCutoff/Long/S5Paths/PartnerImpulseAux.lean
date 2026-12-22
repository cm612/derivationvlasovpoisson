module

public import CoulombCutoff.Long.S5Paths.ImpulseAux
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- A relative velocity that changes by at most half its value at a contact has a common
positive projection throughout that window. -/
theorem partnerProjection_of_variation {R' : ℝ → Pos} {s₀ w : ℝ} {I : Set ℝ}
    (hw : 0 < w) (hcontact : w ≤ ‖R' s₀‖)
    (hvar : ∀ s ∈ I, ‖R' s₀ - R' s‖ ≤ w / 2) :
    ∃ e : Pos, ‖e‖ = 1 ∧ ∀ s ∈ I, w / 2 ≤ inner ℝ (R' s) e := by
  let v := R' s₀
  let e : Pos := ‖v‖⁻¹ • v
  have hv : 0 < ‖v‖ := hw.trans_le hcontact
  have he : ‖e‖ = 1 := by
    dsimp [e]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv), inv_mul_cancel₀ hv.ne']
  have hvE : inner ℝ v e = ‖v‖ := by
    dsimp [e]
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  refine ⟨e, he, fun s hs => ?_⟩
  have h := (abs_inner_unit_le (x := v - R' s) he).trans (hvar s hs)
  rw [inner_sub_left, hvE] at h
  linarith [le_abs_self (‖v‖ - inner ℝ (R' s) e), show w ≤ ‖v‖ from hcontact]

/-- Shell impulses can be bounded after an arbitrary additional restriction in time or speed.
Only an upper radius and a bound on the force within that shell enter the estimate. -/
theorem partnerImpulse_shell_le {R R' : ℝ → Pos} {e : Pos} {K l w t₀ t₁ : ℝ}
    (hK : 0 ≤ K) (hl : 0 < l) (hw : 0 < w) (he : ‖e‖ = 1) (ht : t₀ ≤ t₁)
    (hR : ∀ s ∈ Set.Icc t₀ t₁, HasDerivAt R (R' s) s)
    (hsp : ∀ s ∈ Set.Icc t₀ t₁, w / 2 ≤ inner ℝ (R' s) e)
    {F : ℝ → ℝ} (hF : ∀ s ∈ Set.Icc t₀ t₁,
      F s ≤ if ‖R s‖ ≤ l then K / l ^ 2 else 0) :
    (∫ s in t₀..t₁, F s) ≤ 16 * K / (w * l) := by
  have hd : ∀ s ∈ Set.Icc t₀ t₁,
      HasDerivAt (fun t => inner ℝ (R t) e) (inner ℝ (R' s) e) s :=
    fun s hs => proj_hasDerivAt (hR s hs)
  have hi := integral_le_of_le_proj (F := F) (K := 4 * K) (δ := l)
    (by positivity) hl hw ht hd hsp (fun s hs => ?_)
  · exact hi.trans_eq (by field_simp <;> ring)
  · refine (hF s hs).trans ?_
    split_ifs with hs'
    · have hp : |inner ℝ (R s) e| ≤ l := (abs_inner_unit_le he).trans hs'
      have hsq : (l + |inner ℝ (R s) e|) ^ 2 ≤ 4 * l ^ 2 := by
        calc _ ≤ (2 * l) ^ 2 := by gcongr; linarith
             _ = _ := by ring
      calc K / l ^ 2 = 4 * K * (4 * l ^ 2)⁻¹ := by field_simp
           _ ≤ _ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsq) (by positivity)
    · positivity

/-- Transfer a short-window derivative bound on the reference relative velocity to a positive
projection of the particle relative velocity. Here `E` already bounds the error of the pair. -/
theorem partnerProjection_of_reference {V Vref Vref' : ℝ → Pos}
    {t₀ t₁ s₀ E A w : ℝ} (hs₀ : s₀ ∈ Set.Icc t₀ t₁)
    (hw : 0 < w) (hcontact : w ≤ ‖V s₀‖) (hA : 0 ≤ A)
    (hclose : ∀ s ∈ Set.Icc t₀ t₁, ‖V s - Vref s‖ ≤ E)
    (href : ∀ s ∈ Set.Icc t₀ t₁, HasDerivAt Vref (Vref' s) s)
    (hderiv : ∀ s ∈ Set.Icc t₀ t₁, ‖Vref' s‖ ≤ A)
    (hbudget : 2 * E + A * (t₁ - t₀) ≤ w / 2) :
    ∃ e : Pos, ‖e‖ = 1 ∧ ∀ s ∈ Set.Icc t₀ t₁, w / 2 ≤ inner ℝ (V s) e := by
  apply partnerProjection_of_variation hw hcontact
  intro s hs
  have hn : ‖s₀ - s‖ ≤ t₁ - t₀ := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hs.1, hs.2, hs₀.1, hs₀.2]
  have hr : ‖Vref s₀ - Vref s‖ ≤ A * (t₁ - t₀) :=
    (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (href r hr).hasDerivWithinAt) hderiv (convex_Icc _ _) hs hs₀).trans
      (mul_le_mul_of_nonneg_left hn hA)
  have he : ‖Vref s - V s‖ ≤ E := by rw [norm_sub_rev]; exact hclose s hs
  calc ‖V s₀ - V s‖ =
      ‖(V s₀ - Vref s₀) + (Vref s₀ - Vref s) + (Vref s - V s)‖ := by
        congr 1
        abel
       _ ≤ ‖V s₀ - Vref s₀‖ + ‖Vref s₀ - Vref s‖ + ‖Vref s - V s‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
       _ ≤ w / 2 := by linarith [hclose s₀ hs₀]

/-- A fixed time mesh converts a short-window impulse bound into a full-window bound. -/
theorem partnerImpulse_partition_le {F : ℝ → ℝ} {a b δ C : ℝ}
    (hab : a ≤ b) (hδ : 0 < δ) (hint : IntervalIntegrable F volume a b)
    (hshort : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, u ≤ v → v - u ≤ δ →
      (∫ s in u..v, F s) ≤ C) :
    (∫ s in a..b, F s) ≤ (⌈(b - a) / δ⌉₊ : ℝ) * C := by
  let m := ⌈(b - a) / δ⌉₊
  let t (j : ℕ) := min b (a + (j : ℝ) * δ)
  have ht0 : t 0 = a := by simp [t, min_eq_right hab]
  have htm : t m = b := by
    have hm : (b - a) / δ ≤ m := Nat.le_ceil _
    have hh := (div_le_iff₀ hδ).1 hm
    exact min_eq_left (by linarith)
  have ht j : t j ∈ Set.Icc a b :=
    ⟨le_min hab (le_add_of_nonneg_right (by positivity)), min_le_left _ _⟩
  have htmono (j : ℕ) : t j ≤ t (j + 1) := by
    unfold t
    gcongr
    exact_mod_cast Nat.le_succ j
  have hstep (j : ℕ) : t (j + 1) - t j ≤ δ := by
    have hle : t (j + 1) ≤ t j + δ := by
      dsimp [t]
      rw [show a + ((j + 1 : ℕ) : ℝ) * δ = (a + (j : ℝ) * δ) + δ by push_cast; ring]
      by_cases hj : a + (j : ℝ) * δ ≤ b
      · rw [min_eq_right hj]
        exact min_le_right _ _
      · rw [min_eq_left (le_of_not_ge hj)]
        exact (min_le_left _ _).trans (le_add_of_nonneg_right hδ.le)
    linarith only [hle]
  have hi (j : ℕ) (_hj : j < m) : IntervalIntegrable F volume (t j) (t (j + 1)) := by
    apply hint.mono_set
    rw [Set.uIcc_of_le (htmono j), Set.uIcc_of_le hab]
    exact Set.Icc_subset_Icc (ht j).1 (ht (j + 1)).2
  calc
    _ = ∑ j ∈ Finset.range m, ∫ s in t j..t (j + 1), F s := by
      simpa only [ht0, htm] using (intervalIntegral.sum_integral_adjacent_intervals hi).symm
    _ ≤ ∑ j ∈ Finset.range m, C := Finset.sum_le_sum
      (fun j _ => hshort _ (ht j) _ (ht (j + 1)) (htmono j) (hstep j))
    _ = _ := by simp [m]

end CoulombCutoff
