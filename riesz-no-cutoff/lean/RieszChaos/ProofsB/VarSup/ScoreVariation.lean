module

public import RieszChaos.ProofsB.VarSup.ScoreLine
public import RieszChaos.ProofsB.VarSup.ScoreCharacteristic

/-! # Parameter variation with the characteristic kept fixed -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter Topology

variable {α κ H S Q r : ℝ} {g u : ℝ → ℝ → Phase → ℝ}
  {Φ : ℝ → ℝ → Phase → Phase}

private theorem force_slope_bound (G G' : ℝ → Pos) {M : ℝ}
    (hM : 0 ≤ M) (h₀ : (0:ℝ) ∈ Ioo (-r) r)
    (hd : ∀ a ∈ Ioo (-r) r, HasDerivAt G (G' a) a)
    (hb : ∀ a ∈ Ioo (-r) r, ‖G' a‖ ≤ M) (a : ℝ) (ha : a ∈ Ioo (-r) r) :
    ‖(a-0)⁻¹ • (G 0 - G a)‖ ≤ M := by
  by_cases hz : a = 0
  · simpa [hz] using hM
  have hsub := (convex_Ioo (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hd x hx).hasDerivWithinAt) hb ha h₀
  rw [norm_smul, norm_inv, sub_zero]
  rw [norm_sub_rev (0 : ℝ) a,sub_zero] at hsub
  exact (mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ ‖a‖⁻¹)).trans
    (by rw [mul_left_comm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz),mul_one])

/-- The derivative of the second field is evaluated at the reference
parameter only. A uniform bound on its nearby derivatives controls
the difference quotients for the whole time integration. -/
theorem varSup_score_variation (h : VarSupScoreLine α κ H S Q r g u)
    (hκ : 0 < κ+1) (hΦ : IsVlasovFrame α κ (g 0) Φ)
    (V : ℝ → ℝ → Pos → Pos) (M : ℝ) (hM : 0 ≤ M)
    (hd : ∀ a ∈ Ioo (-r) r, ∀ s ∈ profileTimeInterval κ, ∀ x,
      HasDerivAt (fun b => rieszField α (g b) s x) (V a s x) a ∧ ‖V a s x‖ ≤ M)
    {t : ℝ} (ht : t ∈ profileTimeInterval κ) (z : Phase) :
    u 0 t (Φ t 0 z) = u 0 0 z -
      ∫ s in (0:ℝ)..t, inner ℝ (velocityScore (g 0) s (Φ s 0 z)) (V 0 s (Φ s 0 z).1) := by
  let Ψ (a s : ℝ) := velocityScore (g a) s (Φ s 0 z)
  let F (a s : ℝ) := rieszField α (g a) s (Φ s 0 z).1
  let E (a s : ℝ) := F 0 s - F a s
  have h0 : (0:ℝ) ∈ profileTimeInterval κ := ⟨le_rfl,hκ.le⟩
  have hi {s : ℝ} (hs : s ∈ Ioc 0 t) : s ∈ profileTimeInterval κ :=
    ⟨hs.1.le, hs.2.trans ht.2⟩
  have htime : uIcc 0 t ⊆ profileTimeInterval κ := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have hc : ContinuousOn (fun s => Φ s 0 z) (profileTimeInterval κ) :=
    fun s hs => (hΦ.characteristics.deriv s hs 0 h0 z).continuousWithinAt
  have hF (a) (ha : a ∈ Ioo (-r) r) : ContinuousOn (F a) (profileTimeInterval κ) :=
    (h.fieldc a ha).comp (continuousOn_id.prodMk hc.fst) (fun _ hs => ⟨hs,mem_univ _⟩)
  have hI (a) (ha : a ∈ Ioo (-r) r) :
      IntervalIntegrable (fun s => inner ℝ (Ψ a s) (E a s)) volume 0 t := by
    have hp : ContinuousOn (Ψ a) (profileTimeInterval κ) :=
      (h.scorec a ha).comp (continuousOn_id.prodMk hc) (fun _ hs => ⟨hs,mem_univ _⟩)
    exact ((hp.inner (𝕜 := ℝ) ((hF 0 h.zero).sub (hF a ha))).mono htime).intervalIntegrable
  have hdif := varSup_log_parameter_slope ht.1
    (fun a => Real.log (g a 0 z)) (fun a => Real.log (g a t (Φ t 0 z)))
    (u 0 0 z) (h.deriv 0 h.zero 0 h0 z)
    Ψ E (fun s => -V 0 s (Φ s 0 z).1)
    (fun s _ => sub_self _) (fun s hs => h.vel s (hi hs) (Φ s 0 z))
    (fun s hs => ((hd 0 h.zero s (hi hs) (Φ s 0 z).1).1.const_sub (F 0 s)))
    (isOpen_Ioo.mem_nhds h.zero)
    (fun a ha => (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp (hI a ha))
    (fun _ => S*M) (integrableOn_const (by exact measure_Ioc_lt_top.ne))
    (by
      intro a ha s hs
      have hb : ‖(a-0)⁻¹ • E a s‖ ≤ M :=
        force_slope_bound (fun b => F b s) (fun b => V b s (Φ s 0 z).1) hM h.zero
          (fun b h' => (hd b h' s (hi hs) _).1) (fun b h' => (hd b h' s (hi hs) _).2) a ha
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (h.score a ha s (hi hs) _) hb (norm_nonneg _) h.hS))
    (fun a ha => varSup_log_characteristic hκ hΦ (h.classical a ha)
      (h.pos a ha) ht z (hI a ha))
  have he := (h.deriv 0 h.zero t ht (Φ t 0 z)).unique hdif
  simpa only [Ψ,inner_neg_right,intervalIntegral.integral_neg,sub_eq_add_neg] using he

end RieszChaos.ProofsB
