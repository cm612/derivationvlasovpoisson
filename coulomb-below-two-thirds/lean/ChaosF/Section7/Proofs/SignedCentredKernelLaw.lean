module
public import ChaosF.Section7.Proofs.SignedUniformRows

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory ChaosF.Proofs
open scoped ENNReal

/-- Uniform product-row Bernstein applied to the centred version of a
bounded two-mark kernel. The raw first moment is subtracted exactly. -/
theorem signed_centred_kernel_law {n : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    (Y : Phase → Phase → Phase) (hY : Measurable (Function.uncurry Y))
    (b V : ℝ) (hb : 0 < b) (hV : 0 ≤ V)
    (hB : ∀ x y, ‖Y x y‖ ≤ b) (hV' : ∀ x, ∫ y, ‖Y x y‖^2 ∂μ ≤ V)
    (t : ℝ) (ht : 0 ≤ t) :
    ∃ G : Set (Fin (n+1) → Phase), MeasurableSet G ∧
      (Measure.pi fun _ : Fin (n+1) => μ) Gᶜ ≤
        2*(∑ _i : Fin (n+1), ENNReal.ofReal (6*Real.exp (-t))) ∧
      ∀ Z∈G, ∀ i, ‖∑ j ∈ Finset.univ.erase i, (Y (Z i) (Z j)-∫ y, Y (Z i) y ∂μ)‖ <
        xt_thr n (4*V) (2*b) t := by
  classical
  let M := fun x => ∫ y, Y x y ∂μ
  let A := fun x y => Y x y-M x
  have hy (x) : Measurable (Y x) :=
    hY.comp ((measurable_const (a:=x)).prodMk measurable_id)
  have hm : Measurable M := hY.stronglyMeasurable.integral_prod_right'.measurable
  have ha : Measurable (fun p : Phase × Phase => A p.1 p.2) :=
    hY.sub (hm.comp measurable_fst)
  have hi (x) : Integrable (Y x) μ :=
    Integrable.of_bound (hy x).aestronglyMeasurable b (ae_of_all _ fun y => hB x y)
  have hi' (x) : Integrable (A x) μ := (hi x).sub (integrable_const _)
  have hc (x) : ∫ y, A x y ∂μ = 0 := by
    unfold A
    rw [integral_sub (hi x) (integrable_const _),integral_const,probReal_univ,one_smul]
    exact sub_self _
  have hMb (x) : ‖M x‖ ≤ b := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa using (integral_mono (hi x).norm (integrable_const b) (hB x))
  have hAb (x y) : ‖A x y‖ ≤ 2*b :=
    (norm_sub_le _ _).trans (by linarith [hB x y,hMb x])
  have hsq (x) : Integrable (fun y => ‖Y x y‖^2) μ :=
    Integrable.of_bound ((hy x).norm.pow_const 2).aestronglyMeasurable (b^2) (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB x y) _)
  have hm2 (x) : ‖M x‖^2 ≤ ∫ y, ‖Y x y‖^2 ∂μ := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans ?_
    exact (Even.convexOn_pow (𝕜:=ℝ) (n:=2) (by decide)).map_integral_le
      (continuous_pow 2).continuousOn isClosed_univ
      (ae_of_all _ fun _ => mem_univ _) (hi x).norm (hsq x)
  have hAv (x) : ∫ y, ‖A x y‖^2 ∂μ ≤ 4*V := by
    have hAi : Integrable (fun y => ‖A x y‖^2) μ := by
      apply Integrable.of_bound ((hi' x).aestronglyMeasurable.norm.pow 2) ((2*b)^2)
      exact ae_of_all _ fun y => by
        change ‖‖A x y‖^2‖ ≤ (2*b)^2
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hAb x y) _
    calc
      _ ≤ ∫ y, 2*‖Y x y‖^2+2*‖M x‖^2 ∂μ := by
        refine integral_mono hAi (((hsq x).const_mul _).add (integrable_const _)) (fun y => ?_)
        have hxy := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (Y x y) (M x)) 2
        change ‖Y x y-M x‖^2 ≤ _
        nlinarith [sq_nonneg (‖Y x y‖-‖M x‖)]
      _ = 2*(∫ y, ‖Y x y‖^2 ∂μ)+2*‖M x‖^2 := by
        rw [integral_add ((hsq x).const_mul _) (integrable_const _),integral_const_mul,integral_const,
          probReal_univ,one_smul]
      _ ≤ _ := by linarith [hV' x,hm2 x]
  obtain ⟨G,hG,hGp,hGt⟩ := signed_uniform_rows μ A ha hi' hc (show 0<2*b by positivity)
    (show 0≤4*V by positivity) hAb hAv ht Finset.univ
  refine ⟨G,hG,hGp,?_⟩
  intro Z hZ i
  have he : (Finset.univ.filter fun j : Fin (n+1) => j≠i) = Finset.univ.erase i := by ext j; simp [ne_comm]
  simpa only [he,A,M] using hGt Z hZ i

end ChaosF.S7
