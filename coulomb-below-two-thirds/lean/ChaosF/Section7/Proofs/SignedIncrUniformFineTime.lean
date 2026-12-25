module
public import ChaosF.Section7.Proofs.SignedIncrUniformTimeAssembly
public import ChaosF.Section7.Proofs.SignedIncrFineSegment

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6
open scoped ENNReal RealInnerProductSpace

/-- The fine force on a monotone shifted segment has a pointwise
increment cap proportional to the displacement, with two inverse
powers of the core radius. -/
theorem signed_incr_fine_time_cap_uniform (Bs : ℕ → ℝ) (Cf : ℝ) (hCf : 0 ≤ Cf) :
    ∃ C : ℝ, 0<C ∧ ∀ {F : Pred} {N : ℕ}, Cutoff F.E.ζ → CutoffBound Cf F.E.ζ →
    ∀ (hε : 0 < F.E.ε N) (hρ : F.E.ε N ≤ scRho N),
    IsSmoothed Bs (F.E.K N) (scRho N) F.Kt →
    ∀ (a b w B A : ℝ), 0<w → 0 ≤ B → 0 ≤ A →
    ∀ (Y Q V : ℝ → Pos) (e : Pos), ‖e‖=1 →
    (∀ t ∈ Icc a b, ‖Q t‖ ≤ B) →
    (∀ θ ∈ Icc (0:ℝ) 1, ∃ g' : ℝ → ℝ,
      (∀ t ∈ Icc a b, HasDerivAt (fun u => inner ℝ e (Y u+θ • Q u)) (g' t) t) ∧
      ∀ t ∈ Icc a b, w ≤ g' t) →
    let K := fineK F.E F.Kt N
    (IntegrableOn (fun t => inner ℝ (K (Y t+Q t)-K (Y t)) (V t)) (Icc a b)) →
    (∀ t ∈ Icc a b, K (Y t+Q t)-K (Y t) ≠ 0 → ‖V t‖ ≤ A*w) →
    (AEMeasurable (fun p : ℝ×ℝ => ENNReal.ofReal ‖fderiv ℝ K (Y p.1+p.2 • Q p.1)‖)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc (0:ℝ) 1)))) →
    |charge N*(∫ t in Icc a b, inner ℝ (K (Y t+Q t)-K (Y t)) (V t))| ≤ 
      C*A*(charge N/(F.E.ε N)^2)*B := by
  obtain ⟨C,hC,hcap⟩ := signed_incr_uniform_time_assembly Bs Cf hCf
  refine ⟨C,hC,?_⟩
  intro F N hcut hζb hε hρ hsm a b w B A hw hB hA Y Q V e he hQ hproj
  let K := fineK F.E F.Kt N
  let ε := F.E.ε N
  dsimp only
  intro hInt hV hMeas
  have hbound (x : Pos) : ‖fderiv ℝ F.Kt x‖ ≤ Bs 1*((scRho N+‖x‖)^3)⁻¹ := by
    have hh := hsm.bounds 1 x
    simp only [norm_iteratedFDeriv_one,Nat.cast_one] at hh
    norm_num at hh
    exact hh
  have hseg (t : ℝ) : K (Y t+Q t)-K (Y t) =
      ∫ θ in Icc (0:ℝ) 1, fderiv ℝ K (Y t+θ • Q t) (Q t) := by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one]
    exact signed_incr_fine_segment hcut hε hρ hsm (Y t) (Q t)
  have hh := hcap F.E.ζ hcut hζb ε (scRho N) hε hρ F.Kt hsm.smooth hbound
    a b w B A hw hB hA Y Q V e he hQ hproj (fun t _ => hseg t) hInt hV hMeas
  have hq : 0 ≤ charge N := by unfold charge; positivity
  rw [abs_mul,abs_of_nonneg hq]
  exact (mul_le_mul_of_nonneg_left hh hq).trans_eq (by unfold ε; ring)

end ChaosF.S7
